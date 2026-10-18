# Closed-margin transport through the original punctured chart

Original inputs are M with its actual topology and T2 separation, u:E4→M an ACTUAL open embedding, and the original puncture p=u0. P0 is literally ({0}^c:Set E4). The map punctureMap u hu sends x to u(x) in the literal original puncture ({u0}^c:Set M). No topology replacement or full-chart properness is assumed.

The critical geometric theorem is closed_margin_embedding: on the entire punctured closed ball {x:P0 | norm(x)≤R}, this map is a CLOSED embedding. Its image equals the original-puncture subtype preimage of u''closedBall(0,R). Compactness of the actual finite-dimensional closed ball and original M's T2 separation make that image closed. Arbitrary real R is allowed; the meaningful calibration uses R=1.

The actual datatype is LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart, NOT a newly defined surrogate. Its five original fields ray/F/openEmbedding/properHalf/axis are preserved by transportRegularRayChart. Given r:RegularRayChart P0 k and norm(r.F x)≤R for EVERY x in the original closed half-space HalfSpace k, construct r':RegularRayChart ({u0}^c) k, with r'.F=punctureMap∘r.F, r'.ray=punctureMap∘r.ray and r'.center=punctureMap(r.center). Properness is derived from the closed-margin embedding and the original r.properHalf. The full ambient r.F need not have bounded image or be proper. The whole ambient open embedding is the actual composite on its entire domain.

The entire transported tube is exactly punctureMap''r.tube. For any original index type iota, a family of these tubes that is locally finite and disjoint remains locally finite and disjoint after the SAME u and uniform R transport. The generic locallyFinite_transfer theorem also handles arbitrary original set families under a common closed margin; no finite/countable index restriction is inserted.

Nonvacuity is ACTUAL u=id:E4→E4. identitySeedChart is constructed from the accepted primitive exponential escape and radial inversion at the original0, not supplied as a hypothesis. Its whole closed half-space has norm≤1. identity_chart_calibration transports it through u=id and returns the same full parametrization, same exact center and nonempty full image; properness and openness are literal fields of the produced actual chart.

This is transport from the explicitly given actual chart/regular rays and their uniform closed margin. It does not produce a common margin for an arbitrary family, arbitrary ray straightening, whole disjoint holes, global S2 or Poincare.
