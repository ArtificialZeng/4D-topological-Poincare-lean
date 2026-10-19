# Actual puncture ray-chart seed

The target is a genuine open embedding `F : ℝ × EuclideanSpace ℝ (Fin 3) → ({p}ᶜ : Set M)` whose restriction to the actual DS closed half-space `{z | 0 ≤ z.1}` is proper. The ray is defined by `F (1+t,0)`, rather than assumed. A centered chart disk is produced from the original Hausdorff topological four-manifold atlas. No global Euclidean puncture homeomorphism, contractibility, arbitrary prescribed ray, flat tube certificate, or compactness of M is an input.

Construction: split four Euclidean coordinates into `ℝ × ℝ³`, apply `(t,z) ↦ (2+exp t,z)`, invert in the unit sphere, and use the original centered chart disk. Closed-half properness is derived from the actual closed epigraph/half-space `x₀ ≥ 3`, the existing chart-tail inversion homeomorphism, and the closedness of that tail inside the puncture.

This supplies an initial chart only. It does not provide locally finite simultaneous tubes for arbitrary proper rays, their local flatness, or the whole Lashof tube geometry. DS005 still has its stated contractibility/engulfing inputs.
