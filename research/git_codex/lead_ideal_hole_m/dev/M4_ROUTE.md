# M4 route — unproved obligations

Do not confuse this note with evidence. Revised M3 provides geometric inputs.

1. For the M3 open B containing disk and hole, prove a uniform upper ratio L>1
   such that all model face rays at ratios in [0,L] remain in B. Compactness of
   the level-one face set and the continuous bundle flow give this extension.
   Set Lambda0 < min(L,9/8) and the H3 constant.
2. Contract the compact model base to a small rho>0 with all points in B.
   Define g into Z=range(qm o placedBundle o bundlePolar(_,rho)). Z is compact
   metric. Prove its kernel exactly describes projected face classes, using
   IsHoleModQuotient, exact face-ray radius, and injectivity on B. Every
   nontrivial g fibre consists of face directions, hence q0=1 throughout it.
3. Descend q0 to q on Z. It is upper semicontinuous because g is a closed
   quotient map from a compact space. Prove exact radial quotient equivalence
   on B at radii below lam1.
4. Choose a continuous positive r:Z->R above q, below lam1 and 9/8, such that
   every lifted ray segment up to r(z) lies in B. A direct fibre version of
   exists_continuous_radius avoids proving a global cone-map closedness theorem:
   for z0 the compact fibre g^-1{z0} times [0,q(z0)] lies in the open pullback B;
   generalized_tube_lemma plus the closed-map property of g gives a common local
   admissible constant. The admissible intervals are convex. The October
   partition-of-unity insertion proof then supplies continuous r.
5. Define the capped flow at min(max(t,0),r(g(z0))) into coreK, then qm. It is
   continuous and constant on ConeRel and on g-fibres at each radius. Quotient
   lift first through g x id_R (closed quotient since g is proper), then through
   Cone.mk, or use compact stars and quotient descent on the compact product.
   The resulting map closedStar r -> Xm is continuous and injective, hence a
   homeomorphism onto its image (compact source, Hausdorff target).
6. The image of openStar r is open: its full qm preimage is the open ambient
   image of the corresponding positive model rays together with the disk,
   relative to coreK, and is saturated by the exact radial quotient equivalence.
   Restrict the compact-star homeomorphism, invert, extend as a partial chart.
   Its hole image is starLike q. Audit exact idealHoleMTarget and all own modules.
