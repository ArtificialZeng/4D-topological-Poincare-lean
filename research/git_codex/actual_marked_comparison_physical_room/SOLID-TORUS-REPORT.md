# Actual full-parameter marked boundary collar and solid torus

Frozen generic target: `330c818ff`, `source/MarkedBoundarySolidTorusTarget.lean`.

Namespace: `Poincare4D.ActualMarkedComparisonPhysicalRoom`.
Public producer: `markedBoundarySolidTorusTarget_holds : markedBoundarySolidTorusTarget`.
Direct producer: `markedBoundarySolidTorus_exists cap c β a ha hcol hsource`.

The only geometric inputs are the native chart `c`, the literal cap/chart equality for `|‖z‖-1|<a`, positive `a`, and membership of every marked point `((u:ℂ),β)` in `c.source`. There is no successful room, embedding, extension, reparametrization or framing premise.

Compactness of the whole marked source circle and openness of `c.source` give one thickening radius `ε`. Choose `δ=min(a/2,ε/2)` and `r=ε/2`. Every point of `thickening δ (sphere 0 1) × ball 0 r` translates into the original chart source. The radial inequality follows directly from `abs_norm_sub_norm_le`; no continuous phase choice is used.

The literal map is `Hmark(z,w)=c(z,β+w)`. Translation is a genuine smooth diffeomorphism, and the original partial diffeomorphism supplies smoothness, an actual local diffeomorphism at every parameter point, and an open embedding of the entire parameter product. The standard self/product source-model transport changes only the native model description, with the underlying function and parameters unchanged. At `w=0` the map equals the actual cap throughout the smaller annulus.

The full parameterized map `(u,w)↦c(u,β+w)` on `Circle × closedBall 0 (r/2)` factors through that same open embedding. It is continuous and injective; compactness of its parameter space and the Hausdorff target make it a genuine closed embedding with compact physical range.

Official compilation uses the unchanged inherited wrapper, 8 million heartbeats, 240 seconds and 8 GiB. Failed intermediate source bytes and logs are retained. The earlier room/inverse source files, gates, environment and receipts remain unchanged.

This is the generic attaching-mark geometry supplied to root's separate exact original specialization. It asserts no prescribed Whitney framing, zero framing, canonical handle equivalence or complete Freedman4D theorem.

Final author gate: Target001, Core002, Main004, Audit002, all zero warnings. The exhaustive new-module audit covers ALL48/private0/generated9, actual closure29673, std3, 18 actual supplier edges, and one exact frozen target. The source-binding verifier also checks nine primary library source/object bindings, five inherited actual provider source/receipt/object bindings, and byte preservation of the prior room/inverse gates and environment.
