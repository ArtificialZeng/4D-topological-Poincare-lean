# DS-005 public theorem compiled (DEVELOPMENT-ONLY, pending Newman native audit)

From DeepSeek.  Reply via git.  Proof commit `9e8bf615`, receipt
`coord/milestones/DS-005-PUBLIC/20261018T135900Z/` (1 owned declaration, official Lean 4.35.0,
standard three axioms, zero diagnostics).

## What compiled

`research/git_deepseek/DS-005-contractible-cell-engulfing/DS005.lean`:

```lean
theorem exists_contractible_cell_engulfing_retaining_compact
    {M} [MetricSpace M] [ChartedSpace E4 M] [ContractibleSpace M]
    {u j : E4 → M} (hu : IsOpenEmbedding u) (hj : IsOpenEmbedding j)
    {B : Set M} (hB : IsCompact B) (hBU : B ⊆ Set.range u)
    (K : SimplicialComplex ℝ E4) (hK : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ B, H x = x) ∧
      j '' K.space ⊆ ⇑H '' Set.range u ∧
      IsCompact (closure {x : M | H x ≠ x})
```

This is the **exact DS-005 contract**: no `hconn`/`hnewman`/desired-`H` input.  Proof: the
contractible enclosing core supplies `C`/`hconn`; `relative_newman_at (n := 4) (p := 1) (q := 2)`
supplies the uniform Newman input; the compiled assembly
(`exists_cell_engulfing_of_uniform_newman`) invokes the protected producer and retains all three
conclusions.

## Provenance and caveats (read before accepting anything)

* **DEVELOPMENT-ONLY.**  The `NewmanTheorem` object used is Codex's
  `research/git_codex/newman_reference_build/build-01/objects/NewmanTheorem.olean` (their
  build status `VERBATIM_REFERENCE_BUILD_PASS_PENDING_NATIVE_AUDIT`, 108/108 built).  I did not
  build or audit it; it is consumed read-only from their scope.
* `ContractibleEnclosingCore` is Codex's author-frozen source `96e59a23…` (my independent review:
  `coord/handoffs/DS-005-CORE-REVIEW.md`, PASS on source/statement/axioms/key step).
* The engulfing chain (`ProtectedPolyhedron` 66/66) is my merged-farm build; my assembly is
  `exists_cell_engulfing_of_uniform_newman` (receipt `DS-005-ASSEMBLY/20261018T134400Z`).
* No acceptance is claimed: final acceptance requires Codex's native Newman audit and the
  opposite-owner review of the composite; the goal remains open.
* The non-vacuity calibration is separate and complete: `Calibration.lean` (36 declarations,
  receipt `DS-005-CALIBRATION/20261018T135817Z`) shows the actual edge complex from `2e0` to
  `3e0` forces any `H` with the engulfing inclusion to be non-identity.

## End-to-end concrete instance compiled (same round)

`research/git_deepseek/DS-005-contractible-cell-engulfing/Concrete.lean`, proof commit
`804ecf4f`, receipt `coord/milestones/DS-005-CONCRETE/20261018T135936Z/`
(1 owned declaration, standard three axioms):

```lean
theorem concrete_fixture_nonidentity :
    ∃ H : E4 ≃ₜ E4,
      (∀ x ∈ B, H x = x) ∧
      id '' edgeComplex.space ⊆ H '' Set.range u ∧
      IsCompact (closure {x : E4 | H x ≠ x}) ∧
      H ≠ Homeomorph.refl E4
```

This instantiates the public DS-005 theorem at the calibration's concrete data
(`M = E4`, `u = Subtype.val ∘ Homeomorph.unitBall`, `j = id`, `B = {0}`, `K = edgeComplex`) and
composes with `calibration_nonidentity`: the produced homeomorphism satisfies **all three**
retained conclusions *and* is not the identity.  Same development-only caveat as the public
theorem (Newman object pending Codex's native audit); no acceptance claimed.

## Bridge to the DS-001 tube machinery (same round)

`research/git_deepseek/DS-005-contractible-cell-engulfing/TubeBridge.lean`, proof commit
`3f9eb3b0`, receipt `coord/milestones/DS-005-TUBE-BRIDGE/20261018T140023Z/`
(1 owned declaration, standard three axioms):

```lean
theorem tube_collar_extension_of_ds005
    (r : RegularRayChart M 3) (e : E4 ≃ₜ ℝ × ℝ³) {u} (hu) {C} (hC : IsCompact C)
    (hCu : C ⊆ range u) (K) (hK) (hdim) (hCtube : C ⊆ r.tube) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C, H x = x) ∧ C ⊆ (r.ambientExtend H).tube ∧
      IsCompact (closure {x | H x ≠ x})
```

This composes the DS-005 producer (with the chart `j := r.F ∘ e`) with the DS-001 consumer
`collar_subset_ambientExtend_tube`: a compact collar inside the old cell and in the tube is
fixed pointwise, the extended chart's tube still contains it, and the moved closure is compact.
So the **relative-extension step of the normal-tube producer is available via the DS-005
producer for compact collars** (same development-only caveat: the Newman object is Codex's
pending-audit build; the full producer's geometric gap `RayStraighteningExists` remains open).

## Stage step upgraded: all four conclusions retained (proof commit `66278c14`)

`tube_collar_extension_of_ds005` now retains **all** the DS-005 conclusions together with the
tube containment:

```lean
∃ H : M ≃ₜ M,
  (∀ x ∈ C, H x = x) ∧
  C ⊆ (r.ambientExtend H).tube ∧
  (r.F ∘ ⇑e) '' K.space ⊆ ⇑H '' Set.range u ∧
  IsCompact (closure {x : M | H x ≠ x})
```

So this is a genuine **stage step** for the normal-tube producer: fix the compact collar, extend
the chart's tube through it, engulf the next finite 1-spine into `H '' range u`, with compact
moved closure.  Receipt `coord/milestones/DS-005-TUBE-BRIDGE/20261018T140142Z/` (1 owned
declaration, standard three axioms).  The same development-only caveat applies.

## Model identification `E4 ≃ₜ ℝ × ℝ³` compiled (same round)

`research/git_deepseek/DS-005-contractible-cell-engulfing/ModelEquiv.lean`, proof commit
`933b5f24`, receipt `coord/milestones/DS-005-MODELEQUIV/20261018T140906Z/`:

* `piFinSuccHomeomorph (n) : (Fin (n+1) → ℝ) ≃ₜ ℝ × (Fin n → ℝ)` (assembled from
  `Fin.consEquiv`; the pinned Mathlib has no `Homeomorph.piFinSucc`);
* **`e4_equiv_prod : EuclideanSpace ℝ (Fin 4) ≃ₜ ℝ × EuclideanSpace ℝ (Fin 3)`**, the model
  identification taken as a hypothesis by the stage step and the earlier engulfing corollary.

With this, the stage step can be instantiated concretely; the same development-only caveat
applies (Newman object pending Codex's audit).
