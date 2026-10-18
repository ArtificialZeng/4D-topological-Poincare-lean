# Actual original-center compression

This scope is new mathematics under development, not a completed reduction or full-family result.

## Original terminal target (not yet proved)

```lean
-- E4 := EuclideanSpace ℝ (Fin 4)
theorem exists_original_center_compression
    {M ι : Type*} [MetricSpace M] [ChartedSpace E4 M] [ContractibleSpace M]
    (f : ι → M) (hf : Function.Injective f)
    (hLF : LocallyFinite (fun i => ({f i} : Set M)))
    (E : Set M) (hE : IsOpen E) (hEn : E.Nonempty)
    (hbad : {i | f i ∉ E}.Finite) :
    ∃ H : M ≃ₜ M,
      IsCompact (closure {x : M | H x ≠ x}) ∧
      (∀ i, H (f i) ∈ E) ∧
      (∀ i, f i ∈ E → H (f i) = f i)
```

M, its topology, f and the target E remain the original ones. No fitted chart, engulfer, destination configuration, point move, desired H, whole-hole containment, global PL/smooth structure, or stronger arbitrary-compact engulfing is an input. Empty bad-index sets and arbitrary index types are included. If any bad index exists, H≠id is a direct output consequence, not a premise.

## First independent producer

For the actual `E4`, a nonempty open `W : Set E4`, any finite set `F : Set E4`, and every `n : ℕ`, construct `b : Fin n → E4` with `Function.Injective b` and `∀ i, b i ∈ W \ F`. This is actual selection, not an input of fresh points or an infinite-open-set hypothesis. W is infinite because it is an open neighborhood in the connected nontrivial Hausdorff E4; delete F and restrict a native natural embedding. The eventual consumer uses W=u⁻¹'E and F=u⁻¹'range(f), whose finiteness is to be derived from local finiteness and the compact closure of range(u).

## Exact main assembly after the two separately owned prerequisites

1. Choose an actual anchor a∈E. DS010 must construct a relatively compact full cell u containing a and every original bad center. DS010 is active under DeepSeek Desktop claim6480c5fd; its terminal is NOT yet a premise we can treat as proved.
2. Derive the index set J={i|f i∈range(u)} is finite using hLF and compact closure(range(u)). Therefore `u⁻¹'range(f)` is finite. W=u⁻¹'E is open/nonempty using the anchor; select genuinely fresh distinct targets there avoiding ALL original center coordinates.
3. Enumerate actual bad indices by Fin n. Their original coordinates a_i under u are injective. Protect all original good-center coordinates in range(u), and choose one coordinate ball containing the finite source and selected destination configurations.
4. Consume the separately authored `BoundedFinitePointMove.exists_finite_point_move` only after its independent acceptance. Its actual e maps all source coordinates to their fresh destinations, fixes the protected finite coordinates, and has compact moved closure. Do not reproduce its point-move induction here.
5. Apply the accepted reference `DifferentialGeometry.Topology.exists_homeomorph_extension_of_compact_moved_closure` to original u and this actual e. The output has the exact formula `H(u y)=u(e y)` and fixes the complement of `u''closure(moved e)`. This supplies original bad-center movement and original good-center fixing both inside and outside the chart. The image of the compact moved closure is compact/closed, so closure(moved H) is its closed subset and is compact.

This does not pre-assume a global H or substitute image centers for the originals. A future nonempty calibration should have both an actual bad center and an actual good center (e.g. two original points in E4), prove the good one fixed and H≠id.

## Mathematical source and boundary

Direct source for the finite-cell step is the accepted n4/p1 one-dimensional DS005 engulfing producer and the actual DS010 finite induction/shrink, not a theorem about arbitrary compact subsets. Lashof Aarhus1970 printed pp307–309 motivates retention of original centers and later escaping tubes; the present center-compression route is a new explicit consumer construction, not a quoted statement in those pages. See the source-grounded `end_center_compression_review` for the later role.

The final family, local flatness/trivial normal tubes, containment of already prescribed whole holes, S2 and the original Poincare theorem are not claimed. The current global terminal remains pending until real named DS010 and mover proofs are accepted and the actual composition is compiled/audited.
