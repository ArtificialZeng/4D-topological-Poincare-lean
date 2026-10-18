# Primitive actual puncture seed

Preserve the exact original target: for every Hausdorff topological four-manifold M and original p:M, construct actual F:ℝ×E3→({p}ᶜ:Set M), open embedding, proper restriction to the genuine closed half-space, and actual continuous ray(t)=F(1+t,0). No F/chart/properness/contractibility/compactness of M is a terminal input.

Only elementary Mathlib imports are used. The original chart is constructed from chartAt and univBall. Its actual closed unit ball is compact and embeds closedly into M; restricting that embedding away from p and composing the genuine inversion exterior/punctured-closed-ball homeomorphism supplies properness.

The prior seed and peer remain frozen with their honest 821-input provenance boundary. This is a distinct minimal-import implementation, not a changed old receipt. Fresh library reference: verbatim Mathlib.Geometry.Euclidean.Inversion.Basic; all other actual source/main pairs must match the frozen prior bank. No DG/PoincareLib imports.
