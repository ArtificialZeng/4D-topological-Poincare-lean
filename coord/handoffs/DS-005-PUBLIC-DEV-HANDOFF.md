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
