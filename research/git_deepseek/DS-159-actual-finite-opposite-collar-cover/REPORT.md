# DS-159 actual finite opposite physical collar cover

DeepSeek mathematical author (`deepseek-flash/max`). Task
`DS-159-ACTUAL-FINITE-OPPOSITE-COLLAR-COVER` owns only this directory and
branch `agent/deepseek-4`. The real geometric pointwise supplier is Codex's
already compiled `ActualOppositeClosedCollarData`; no DS-158 mathematics is
redone.

## Inputs consumed unchanged

* **Codex pointwise actual outside supplier**:
  `Poincare4D.ActualOppositeClosedCollarData.exists_actual_closed_opposite_physical_collar_patch F n x`.
  Its single source was read for the exact namespace/type. It supplies, for
  `C = oppositePhysicalTail F n` and every `x : frontier C`, ONE
  `d : ClosedCollarPatch C (oppositePhysicalTail_isClosed F n) (actualBand F n) x`
  with time-zero actual frontier, whole-compact patch control in the SAME
  original protected band, and BOTH literal physical-end laws on the SAME `d`.
  Its object was consumed, not rebuilt.
* **DS-158 actual outside side** (submitted `37fe72be9`, main `003`/std3 final
  audit `002`; no math redo): `oppositePhysicalTail`,
  `oppositePhysicalTail_isClosed`, `oppositePhysicalTail_frontier`, and the
  original physical-frontier compactness used for the compact base.
* **DS-157 CP2/CP3** (submitted `361834535`): the already-proved compact-choice
  template. Only the actual outside base `C` was substituted; the finite
  subcover choice, `Fintype.equivFin` restriction and same-index peaked-cutoff
  step are the same argument.
* **`ConnellyPeakedCutoffs`**: the supplied already-compiled
  `Poincare4D.ConnellyFiniteCoverLowering.exists_peaked_cutoffs_of_compact_finite_cover`,
  consumed on the exact finite family `(d i).inner`.

No chart geometry, atlas reconstruction, global `G`, outside collar, Connelly
assembly, exhaustion, `Q`, desired cutoff family, cover premise, collar premise
or `CompactSpace` hypothesis was added.

## Exact output

Namespace `Poincare4D.ActualFiniteOppositePhysicalCollarCover`; module
`ActualFiniteOppositePhysicalCollarCover`. The terminal theorem has only the
original `F : CofinalFamily R` and `n : ℕ` as explicit inputs:

```
exists_actual_finite_opposite_physical_collar_cover F n :
  ∃ m : ℕ, ∃ centers : Fin m → frontier (oppositePhysicalTail F n),
    ∃ d : ∀ i, ClosedCollarPatch (oppositePhysicalTail F n)
      (oppositePhysicalTail_isClosed F n) (actualBand F n) (centers i),
      (∀ b, ∃ i, b ∈ (d i).inner) ∧
      (∀ i z, (d i).collar z ∈ range (frontierInA (oppositePhysicalTail_isClosed F n)) ↔
        (z.2 : ℝ) = 0) ∧
      (∀ i z, ((d i).collar z : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P)) ↔
        (z.1 : CappedCylinder (U:Set P)) ∈ range (bottom (U:Set P))) ∧
      (∀ i z, ((d i).collar z : CappedCylinder (U:Set P)) ∈ range (top (U:Set P)) ↔
        (z.1 : CappedCylinder (U:Set P)) ∈ range (top (U:Set P))) ∧
      ∃ l : Fin m → C(frontier (oppositePhysicalTail F n), ℝ),
        (∀ i, tsupport (l i) ⊆ (d i).inner) ∧
        (∀ i b, l i b ∈ Icc (0:ℝ) 1) ∧
        (∀ b, ∃ i, l i b = 1)
```

The module also proves the auxiliary finite-cover package
`exists_finite_actual_opposite_physical_collar_cover` (the DS-157 CP2 analogue)
and the internal compactness lemma `oppositePhysicalFrontier_isCompact`, whose
proof is exactly `oppositePhysicalTail_frontier F n` followed by
`physicalFrontier_isCompact F (n+1)`. No compactness is assumed.

## Proof shape

The compact base is installed internally as
`CompactSpace (frontier (oppositePhysicalTail F n))` from
`oppositePhysicalFrontier_isCompact F n`. At every point `x` one patch is
chosen exactly once from the Codex supplier, and the SAME patch family is
restricted after `IsCompact.elim_finite_subcover` by
`Fintype.equivFin t`. The cover is
`∀ b, ∃ i, b ∈ (patch b).inner` via each patch's `center_mem`. The terminal
theorem installs the same compactness and applies
`exists_peaked_cutoffs_of_compact_finite_cover` to the SAME `(d i).inner` with
`(d i).inner_open`, exposing the three requested cutoff laws. The empty
frontier is admitted with `m = 0`; no nonempty premise was introduced.

## Build and audit evidence

* Official Lean 4.35.0, `autoImplicit=false`, `maxHeartbeats=8000000`.
* Final primary math build
  `build/ActualFiniteOppositePhysicalCollarCover-001.json`: exit 0, empty log
  `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`,
  source sha256
  `b15c4a37185b35841885c70d9eb087615463a4c3ed07fa84b6fb5a53ff599826`,
  olean sha256
  `87f7f5104cc6033dff5a092372aa5eed168eeee03caa74fe64df510e080a643e`.
  `source_sha256_after` equals `source_sha256`; the source was not modified
  after this build.
* ONE final all-owned audit, run after that final math source compile:
  `build/Audit-001.json`: exit 0, audit source sha256
  `2794d6ea1d38451adb0d4ea5ebf0451e93d6116dd5ea19ec12c7732c32ae9b75`,
  log sha256
  `bee391cefc2b73e308aeae5282d3c59857f1b55215516e807406e06dfadf36f9`,
  olean sha256
  `46116d0af941be89573858193378646d9fa28d10128518afd6ce8ff8fe838fcd`.
  The scan reports `MODULE ActualFiniteOppositePhysicalCollarCover 3`,
  `COUNT 3`, `STD3 #[propext, Classical.choice, Quot.sound]`; every owned
  declaration is non-private, non-internal, non-unsafe, non-partial, not
  `implementedBy`, not an owned axiom, and has exactly the standard three
  axioms. Three `#print axioms` queries all return
  `[propext, Classical.choice, Quot.sound]`, and the exact terminal `#print`
  confirms the required `F`, `n`, cover, frontier/bottom/top and same-index
  cutoff shape. No failed scratch probe was retained.

## Scope

This packet asserts only the finite actual closed-collar cover of the actual
opposite physical frontier and its same-index peaked cutoffs, on the SAME
original `F`, `n`, `C` and `actualBand F n`. It does **not** assert a global
outside collar, actual outside `G`, ambient bicollar/gluing, product
homeomorphism, shell-manifold/rounding structure, relative exchange,
Whitney/DET or the original Poincare theorem. Root owns Git, host commit,
integration and independent semantic acceptance. The actual outside global
collar and ambient bicollar remain separate consumers; the original Poincare
theorem remains incomplete.

Status: AUTHOR_COMPILED. Root host Git handles the exact commit.
