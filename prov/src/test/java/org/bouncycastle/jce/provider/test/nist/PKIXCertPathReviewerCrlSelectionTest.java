package org.bouncycastle.jce.provider.test.nist;

import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.math.BigInteger;
import java.net.InetAddress;
import java.net.ServerSocket;
import java.net.Socket;
import java.security.KeyPair;
import java.security.KeyPairGenerator;
import java.security.Security;
import java.security.cert.CertPath;
import java.security.cert.CertPathValidator;
import java.security.cert.CertPathValidatorException;
import java.security.cert.CertStore;
import java.security.cert.CertificateFactory;
import java.security.cert.CollectionCertStoreParameters;
import java.security.cert.PKIXParameters;
import java.security.cert.TrustAnchor;
import java.security.cert.X509CRL;
import java.security.cert.X509Certificate;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Date;
import java.util.List;

import junit.framework.TestCase;
import org.bouncycastle.asn1.ASN1ObjectIdentifier;
import org.bouncycastle.asn1.DERNull;
import org.bouncycastle.asn1.x509.BasicConstraints;
import org.bouncycastle.asn1.x509.CRLDistPoint;
import org.bouncycastle.asn1.x509.CRLNumber;
import org.bouncycastle.asn1.x509.CRLReason;
import org.bouncycastle.asn1.x509.DistributionPoint;
import org.bouncycastle.asn1.x509.DistributionPointName;
import org.bouncycastle.asn1.x509.Extension;
import org.bouncycastle.asn1.x509.ExtensionsGenerator;
import org.bouncycastle.asn1.x509.GeneralName;
import org.bouncycastle.asn1.x509.GeneralNames;
import org.bouncycastle.asn1.x509.IssuingDistributionPoint;
import org.bouncycastle.asn1.x509.KeyUsage;
import org.bouncycastle.asn1.x509.X509Extensions;
import org.bouncycastle.i18n.ErrorBundle;
import org.bouncycastle.jce.X509Principal;
import org.bouncycastle.jce.provider.BouncyCastleProvider;
import org.bouncycastle.x509.PKIXCertPathReviewer;
import org.bouncycastle.x509.X509V2CRLGenerator;
import org.bouncycastle.x509.X509V3CertificateGenerator;

/**
 * CVE-2026-103617: which CRL the bcprov org.bouncycastle.x509.PKIXCertPathReviewer lets decide a
 * certificate's status, and how it reads it, checked against CertPathValidator("PKIX", "BC"):
 * <ul>
 * <li>only a complete CRL decides: a delta CRL lists only the changes since its base (RFC 5280 sec.
 * 5.2.4), so taking a current delta as the answer reported a certificate revoked on an expired base
 * as not revoked;</li>
 * <li>a CRL with a critical extension that cannot be processed is not used (RFC 5280 sec. 5.2);</li>
 * <li>an entry of an indirect CRL is matched on the certificate issuer as well as the serial number
 * (RFC 5280 sec. 5.3.3).</li>
 * </ul>
 * <p>
 * Ported from upstream b7172ae1, restricted to the reviewer copy that ships in bcprov.
 */
public class PKIXCertPathReviewerCrlSelectionTest
    extends TestCase
{
    private static final long HOUR = 60 * 60 * 1000L;
    private static final long DAY = 24 * HOUR;

    private static final BigInteger EE_SERIAL = BigInteger.valueOf(7);

    private static final String CA_DN = "CN=CRL Selection Test CA";
    private static final String EE_DN = "CN=CRL Selection Test EE";

    private Date validationDate;

    private KeyPair caKp;
    private KeyPair eeKp;
    private X509Certificate caCert;
    private X509Certificate eeCert;

    public void setUp()
        throws Exception
    {
        if (Security.getProvider("BC") == null)
        {
            Security.addProvider(new BouncyCastleProvider());
        }

        validationDate = new Date(System.currentTimeMillis() - 10 * DAY);

        caKp = generateKeyPair();
        eeKp = generateKeyPair();

        X509V3CertificateGenerator caGen = new X509V3CertificateGenerator();

        caGen.setSerialNumber(BigInteger.valueOf(1));
        caGen.setIssuerDN(new X509Principal(CA_DN));
        caGen.setSubjectDN(new X509Principal(CA_DN));
        caGen.setNotBefore(at(-100 * DAY));
        caGen.setNotAfter(at(100 * DAY));
        caGen.setPublicKey(caKp.getPublic());
        caGen.setSignatureAlgorithm("SHA256withECDSA");
        caGen.addExtension(Extension.basicConstraints, true, new BasicConstraints(0));
        caGen.addExtension(Extension.keyUsage, true, new KeyUsage(KeyUsage.keyCertSign | KeyUsage.cRLSign));

        caCert = caGen.generate(caKp.getPrivate(), "BC");

        eeCert = createEECert(null);
    }

    /**
     * The base CRL revoking the certificate has expired and a current delta against it, listing no
     * changes, is all that is current: the delta is not an answer on its own.
     */
    public void testExpiredBaseWithCurrentDeltaIsNotProofOfNonRevocation()
        throws Exception
    {
        X509CRL expiredBase = createCRL(10, null, -3 * DAY, -DAY, true, false);
        X509CRL delta = createCRL(11, BigInteger.valueOf(10), -HOUR, DAY, false, false);

        X509CRL[] crls = new X509CRL[]{ expiredBase, delta };

        // with no current complete CRL the reviewer falls back to reading the expired base, and so reports its revocation
        assertEngineRejects(eeCert, crls);
        assertReviewerRejects(legacyReview(eeCert, crls), "CertPathReviewer.certRevoked");
    }

    /**
     * Two deltas against a base the reviewer is not given, the earlier one expired: neither decides.
     */
    public void testDeltasWithoutBaseAreNotProofOfNonRevocation()
        throws Exception
    {
        X509CRL expiredDelta = createCRL(11, BigInteger.valueOf(10), -2 * DAY, -HOUR, false, false);
        X509CRL delta = createCRL(12, BigInteger.valueOf(10), -HOUR, DAY, false, false);

        X509CRL[] crls = new X509CRL[]{ expiredDelta, delta };

        assertEngineRejects(eeCert, crls);
        assertReviewerRejects(legacyReview(eeCert, crls), "CertPathReviewer.noValidCrlFound");
    }

    /**
     * Compatibility: with a current complete CRL present, a current delta beside it changes nothing -
     * the revocation on the complete CRL is reported, and an unrevoked certificate stays valid.
     */
    public void testCurrentBaseDecidesBesideDelta()
        throws Exception
    {
        X509CRL delta = createCRL(11, BigInteger.valueOf(10), -HOUR, DAY, false, false);

        X509CRL[] revoking = new X509CRL[]{ delta, createCRL(10, null, -2 * DAY, 2 * DAY, true, false) };

        assertEngineRejects(eeCert, revoking);
        assertReviewerRejects(legacyReview(eeCert, revoking), "CertPathReviewer.certRevoked");

        X509CRL[] clean = new X509CRL[]{ delta, createCRL(10, null, -2 * DAY, 2 * DAY, false, false) };

        CertPathValidator.getInstance("PKIX", "BC").validate(certPath(eeCert), params(eeCert, clean));
        assertTrue("legacy reviewer rejected a current complete CRL", legacyReview(eeCert, clean).isValidCertPath());
    }

    /**
     * RFC 5280 sec. 5.2: a CRL carrying a critical extension that cannot be processed must not be
     * used to determine the status of a certificate.
     */
    public void testUnknownCriticalCrlExtensionIsRefused()
        throws Exception
    {
        X509CRL[] crls = new X509CRL[]{ createCRL(10, null, -2 * DAY, 2 * DAY, false, true) };

        assertEngineRejects(eeCert, crls);
        assertReviewerRejects(legacyReview(eeCert, crls), "CertPathReviewer.crlUnsupportedCriticalExt");
    }

    /**
     * An indirect CRL listing another issuer's certificate with the same serial number first: the
     * entry for this certificate's issuer, which revokes it, is the one that applies.
     */
    public void testIndirectCrlEntryIsMatchedOnIssuer()
        throws Exception
    {
        X509CRL[] crls = new X509CRL[]{ createIndirectCRL(true) };

        // not compared with CertPathValidator("PKIX", "BC") here: its own lookup of an indirect CRL
        // entry (org.bouncycastle.jce.provider.CertPathValidatorUtilities.getCertStatus) is not covered
        // by this change
        assertReviewerRejects(legacyReview(eeCert, crls), "CertPathReviewer.certRevoked");
    }

    /**
     * Compatibility, and the other half: another issuer's revoked certificate with the same serial
     * number does not revoke this one.
     */
    public void testIndirectCrlOtherIssuerEntryDoesNotRevoke()
        throws Exception
    {
        X509CRL[] crls = new X509CRL[]{ createIndirectCRL(false) };

        CertPathValidator.getInstance("PKIX", "BC").validate(certPath(eeCert), params(eeCert, crls));
        assertTrue("legacy reviewer applied another issuer's entry", legacyReview(eeCert, crls).isValidCertPath());
    }

    /**
     * The only local CRL is an expired base revoking the certificate, and the certificate's CRL
     * distribution point serves a current delta against it: the delta fetched online is not an
     * answer on its own either, it is reported and skipped.
     */
    public void testOnlineDeltaIsNotProofOfNonRevocation()
        throws Exception
    {
        X509CRL expiredBase = createCRL(10, null, -3 * DAY, -DAY, true, false);
        X509CRL delta = createCRL(11, BigInteger.valueOf(10), -HOUR, DAY, false, false);

        CrlServer server = new CrlServer(delta.getEncoded());
        Thread serverThread = new Thread(server);

        serverThread.setDaemon(true);
        serverThread.start();

        PKIXCertPathReviewer reviewer;
        try
        {
            X509Certificate dpCert = createEECert("http://127.0.0.1:" + server.getPort() + "/delta.crl");
            X509CRL[] crls = new X509CRL[]{ expiredBase };

            assertEngineRejects(dpCert, crls);
            reviewer = legacyReview(dpCert, crls);

            // the review runs on first use - run it while the distribution point is up
            reviewer.isValidCertPath();
        }
        finally
        {
            server.close();
            serverThread.join(30000);
        }

        assertTrue("the delta CRL was not fetched from the distribution point:"
            + describe(reviewer.getNotifications(0)) + " /" + describe(reviewer.getErrors(0)), server.isServed());
        assertReviewerRejects(reviewer, "CertPathReviewer.certRevoked");
        assertTrue("legacy reviewer did not report the online delta CRL",
            hasId(reviewer.getNotifications(0), "CertPathReviewer.onlineDeltaCRL"));
        assertFalse("legacy reviewer took the online delta CRL as valid",
            hasId(reviewer.getNotifications(0), "CertPathReviewer.onlineValidCRL"));
    }

    private void assertReviewerRejects(PKIXCertPathReviewer legacy, String errorId)
        throws Exception
    {
        assertFalse("legacy reviewer accepted the path:" + describe(legacy.getNotifications(0)),
            legacy.isValidCertPath());
        assertTrue("legacy reviewer did not report " + errorId + ":" + describe(legacy.getErrors(0)),
            hasId(legacy.getErrors(0), errorId));
        assertFalse("legacy reviewer reported the certificate as not revoked",
            hasId(legacy.getNotifications(0), "CertPathReviewer.notRevoked"));
    }

    private void assertEngineRejects(X509Certificate cert, X509CRL[] crls)
        throws Exception
    {
        try
        {
            CertPathValidator.getInstance("PKIX", "BC").validate(certPath(cert), params(cert, crls));
            fail("CertPathValidator accepted the path");
        }
        catch (CertPathValidatorException e)
        {
            // expected
        }
    }

    private PKIXCertPathReviewer legacyReview(X509Certificate cert, X509CRL[] crls)
        throws Exception
    {
        PKIXCertPathReviewer reviewer = new PKIXCertPathReviewer();

        reviewer.init(certPath(cert), params(cert, crls));

        return reviewer;
    }

    private CertPath certPath(X509Certificate cert)
        throws Exception
    {
        return CertificateFactory.getInstance("X.509", "BC").generateCertPath(Collections.singletonList(cert));
    }

    private PKIXParameters params(X509Certificate cert, X509CRL[] crls)
        throws Exception
    {
        List store = new ArrayList();

        store.add(caCert);
        store.add(cert);
        for (int i = 0; i != crls.length; i++)
        {
            store.add(crls[i]);
        }

        PKIXParameters params = new PKIXParameters(Collections.singleton(new TrustAnchor(caCert, null)));

        params.addCertStore(CertStore.getInstance("Collection", new CollectionCertStoreParameters(store), "BC"));
        params.setRevocationEnabled(true);
        params.setDate(validationDate);

        return params;
    }

    private X509Certificate createEECert(String crlDistPointUrl)
        throws Exception
    {
        X509V3CertificateGenerator eeGen = new X509V3CertificateGenerator();

        eeGen.setSerialNumber(EE_SERIAL);
        eeGen.setIssuerDN(new X509Principal(CA_DN));
        eeGen.setSubjectDN(new X509Principal(EE_DN));
        eeGen.setNotBefore(at(-50 * DAY));
        eeGen.setNotAfter(at(50 * DAY));
        eeGen.setPublicKey(eeKp.getPublic());
        eeGen.setSignatureAlgorithm("SHA256withECDSA");
        eeGen.addExtension(Extension.basicConstraints, true, new BasicConstraints(false));
        eeGen.addExtension(Extension.keyUsage, true, new KeyUsage(KeyUsage.digitalSignature));

        if (crlDistPointUrl != null)
        {
            DistributionPointName dpName = new DistributionPointName(
                new GeneralNames(new GeneralName(GeneralName.uniformResourceIdentifier, crlDistPointUrl)));

            eeGen.addExtension(Extension.cRLDistributionPoints, false,
                new CRLDistPoint(new DistributionPoint[]{ new DistributionPoint(dpName, null, null) }));
        }

        return eeGen.generate(caKp.getPrivate(), "BC");
    }

    private X509CRL createCRL(int number, BigInteger baseNumber, long thisUpdate, long nextUpdate,
                              boolean revokeEE, boolean unknownCriticalExtension)
        throws Exception
    {
        X509V2CRLGenerator crlGen = new X509V2CRLGenerator();

        crlGen.setIssuerDN(new X509Principal(CA_DN));
        crlGen.setThisUpdate(at(thisUpdate));
        crlGen.setNextUpdate(at(nextUpdate));
        crlGen.setSignatureAlgorithm("SHA256withECDSA");
        crlGen.addExtension(Extension.cRLNumber, false, new CRLNumber(BigInteger.valueOf(number)));

        if (baseNumber != null)
        {
            crlGen.addExtension(Extension.deltaCRLIndicator, true, new CRLNumber(baseNumber));
        }
        if (unknownCriticalExtension)
        {
            crlGen.addExtension(new ASN1ObjectIdentifier("1.3.6.1.4.1.22554.99.1"), true, DERNull.INSTANCE);
        }
        if (revokeEE)
        {
            crlGen.addCRLEntry(EE_SERIAL, at(-5 * DAY), CRLReason.keyCompromise);
        }

        return crlGen.generate(caKp.getPrivate(), "BC");
    }

    /*
     * An indirect CRL whose first entry with the serial number belongs to another issuer, followed by an
     * entry naming the CA as certificate issuer and, when revokeEE, the CA's own entry for the serial,
     * which inherits the CA as its certificate issuer from the entry before it (RFC 5280 sec. 5.3.3).
     * The other issuer's entry is dated so that a lookup by serial number alone gets the wrong answer
     * either way: after the validation date when the certificate is revoked, before it when it is not.
     */
    private X509CRL createIndirectCRL(boolean revokeEE)
        throws Exception
    {
        X509V2CRLGenerator crlGen = new X509V2CRLGenerator();

        crlGen.setIssuerDN(new X509Principal(CA_DN));
        crlGen.setThisUpdate(at(-2 * DAY));
        crlGen.setNextUpdate(at(2 * DAY));
        crlGen.setSignatureAlgorithm("SHA256withECDSA");
        crlGen.addExtension(Extension.cRLNumber, false, new CRLNumber(BigInteger.valueOf(10)));
        crlGen.addExtension(Extension.issuingDistributionPoint, true,
            new IssuingDistributionPoint(null, false, false, null, true, false));

        ExtensionsGenerator other = new ExtensionsGenerator();
        other.addExtension(Extension.reasonCode, false, CRLReason.lookup(CRLReason.superseded));
        other.addExtension(Extension.certificateIssuer, true,
            new GeneralNames(new GeneralName(new X509Principal("CN=Other CA"))));
        crlGen.addCRLEntry(EE_SERIAL, at(revokeEE ? 2 * DAY : -5 * DAY), X509Extensions.getInstance(other.generate()));

        ExtensionsGenerator own = new ExtensionsGenerator();
        own.addExtension(Extension.certificateIssuer, true, new GeneralNames(new GeneralName(new X509Principal(CA_DN))));
        crlGen.addCRLEntry(BigInteger.valueOf(100), at(-5 * DAY), X509Extensions.getInstance(own.generate()));

        if (revokeEE)
        {
            ExtensionsGenerator inherits = new ExtensionsGenerator();
            inherits.addExtension(Extension.reasonCode, false, CRLReason.lookup(CRLReason.keyCompromise));
            crlGen.addCRLEntry(EE_SERIAL, at(-3 * DAY), X509Extensions.getInstance(inherits.generate()));
        }

        return crlGen.generate(caKp.getPrivate(), "BC");
    }

    private Date at(long offset)
    {
        return new Date(validationDate.getTime() + offset);
    }

    private static KeyPair generateKeyPair()
        throws Exception
    {
        KeyPairGenerator kpg = KeyPairGenerator.getInstance("EC", "BC");

        kpg.initialize(256);

        return kpg.generateKeyPair();
    }

    private static boolean hasId(List bundles, String id)
    {
        for (int i = 0; i != bundles.size(); i++)
        {
            if (id.equals(((ErrorBundle)bundles.get(i)).getId()))
            {
                return true;
            }
        }

        return false;
    }

    private static String describe(List bundles)
    {
        StringBuffer sb = new StringBuffer();

        for (int i = 0; i != bundles.size(); i++)
        {
            ErrorBundle msg = (ErrorBundle)bundles.get(i);
            Object[] args = msg.getArguments();

            sb.append(' ').append(msg.getId());
            if (args != null && args.length != 0)
            {
                sb.append(Arrays.asList(args));
            }
        }

        return sb.toString();
    }

    /**
     * Serves one CRL over HTTP on the loopback interface, standing in for a CRL distribution point.
     */
    private static class CrlServer
        implements Runnable
    {
        private final ServerSocket serverSocket;
        private final byte[] body;

        private volatile boolean served = false;

        CrlServer(byte[] body)
            throws IOException
        {
            this.serverSocket = new ServerSocket(0, 1, InetAddress.getByName("127.0.0.1"));
            this.serverSocket.setSoTimeout(30000);
            this.body = body;
        }

        int getPort()
        {
            return serverSocket.getLocalPort();
        }

        boolean isServed()
        {
            return served;
        }

        void close()
        {
            try
            {
                serverSocket.close();
            }
            catch (IOException e)
            {
                // ignore
            }
        }

        public void run()
        {
            try
            {
                Socket socket = serverSocket.accept();
                try
                {
                    socket.setSoTimeout(30000);

                    // read the request up to the blank line ending its headers
                    InputStream in = socket.getInputStream();
                    int last = 0;
                    int b;
                    while ((b = in.read()) >= 0)
                    {
                        last = (last << 8) | b;
                        if (last == 0x0d0a0d0a)
                        {
                            break;
                        }
                    }

                    OutputStream out = socket.getOutputStream();
                    out.write(("HTTP/1.0 200 OK\r\n"
                        + "Content-Type: application/pkix-crl\r\n"
                        + "Content-Length: " + body.length + "\r\n"
                        + "Connection: close\r\n\r\n").getBytes("US-ASCII"));
                    out.write(body);
                    out.flush();

                    served = true;
                }
                finally
                {
                    socket.close();
                }
            }
            catch (IOException e)
            {
                // the test fails on isServed()
            }
            finally
            {
                close();
            }
        }
    }
}
