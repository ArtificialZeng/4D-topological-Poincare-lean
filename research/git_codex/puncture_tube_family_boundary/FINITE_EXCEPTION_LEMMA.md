# What compactness really proves for the original puncture

Let M be the original compact Hausdorff manifold, p its original removed point, P=M\{p}, and U an open neighborhood of p in M. Let `S : ι → Set P` be locally finite **in P**. Then

```text
J = {i | S i intersects (Subtype.val ⁻¹' Uᶜ)} is finite,
and i ∉ J implies S i ⊆ Subtype.val ⁻¹' U.
```

Proof, without a new Lean claim: M\U is closed in compact M and hence compact; it avoids p. Its inclusion into P is continuous, so its image K is compact in P. Apply the existing theorem `LocallyFinite.finite_nonempty_inter_compact` to K. Its literal signature is in Mathlib/Topology/Compactness/LocallyFinite.lean:26. For i outside J, a point of S i outside U would belong to S i∩K, a contradiction.

For centers `b : ι → P`, take `S i = {b i}`. This gives finitely many original center indices outside every puncture neighborhood. Injectivity is unnecessary for this finiteness argument; it is necessary if distinct indices are to have disjoint tubes containing their centers. The omitted disjoint disks supply distinct centers in the intended application.

For **already supplied locally finite whole closed balls** D_i, take `S i = D_i`. Only finitely many balls fail to be wholly inside U. This stronger conclusion needs local finiteness of the whole ball family, not just of its center points. Finite exceptional balls need not be disjoint from U: a boundary-crossing ball is exceptional too.

For the benchmark hypotheses `(h : M ≃ₕ Sphere4)`, compactness of M is the already named theorem `Poincare4D.compactSpace_of_homotopyEquiv_sphere4` (BasicTopology.lean:33). P itself is noncompact. Local finiteness in P does not supply a neighborhood of p meeting only finitely many centers, since p is not a point of P. It therefore cannot be substituted into `LocallyFinite.finite_of_compact` with ambient space M. The conclusion above is finite **outside each chosen end neighborhood**, not finite overall.

Choose U as a sufficiently small centered original chart ball. The end U\{p} has the concrete model a punctured Euclidean ball. The local chart transports the usual smooth structure to this open end alone; it does not give a smooth structure or local homeomorphism on all P, or a formal/actual comparison fixed on the end. No global smoothing, PL structure, arbitrary compact engulfment or tube family occurs in this argument.
