# DS-083: finish actual bottom formulas, build TOP quotient, assemble both endpoints

DS082 actual accepted author proof: `05b0fb413585d9102198c10d4ff8f87915770708`. It proves the **bottom quotient identification only**, not top and not the final paired producer. Preserve this truthful scope.

Author scope ONLY `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-083-original-top-boundary-adjunction/`. Root registers, starts, and administratively commits. No editing earlier authors, index, Engine, accounts, permissions, or other tasks; no GUI or new model calls. Preseeded environment/compile/finalize helpers contain no new mathematics. Write a small first new Lean checkpoint early instead of a giant speculative source.

## Exact narrow dependencies

Import `OriginalBoundaryAdjunction` and `OriginalAdjunctionEndRestrictions`, both namespace `Poincare4D.ActualAllStrataPairPasting`. Read only those two saved actual sources initially:

- DS4/research/git_deepseek/DS-082-original-boundary-adjunction/OriginalBoundaryAdjunction.lean (340 lines, actual bottom proof).
- DS4/research/git_deepseek/DS-081-original-adjunction-end-restrictions/OriginalAdjunctionEndRestrictions.lean (actual both trace→f₀/f₁ sublevels producer).

Their object prefixes are inherited. No predecessor rebuild or whole project scan. All original cell classifications already exist in `AllStrataEndTrace` (`1e353c1193fd5add1da9bf68fe1524775b6c29f0`): consume, do not reprove. Keep original A.cut, charts, CutData radii/E/s/δ and all cells.

## CP1: COMPLETE bottom COMPOSITE point formulas

DS082 already defines:

```lean
bottomBoundaryAdjunctionHomeomorph A hbottom hg :
  bottomBoundaryAdjunction (T:=A.cut) hbottom ≃ₜ
    {z : A.cut.adjunction // originalBottomTrace A z}
```

Its `bottomBoundaryUnionHomeomorph_lower/cell` only concern the FIRST union stage. Now prove the true complete COMPOSITE formulas, including the inverse original union identification:

```lean
-- x : bottomBoundaryLower (T:=A.cut)
(bottomBoundaryAdjunctionHomeomorph A hbottom hg
  (adjunctionLower (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
    (bottomBoundaryAttaching (T:=A.cut) hbottom) x)).val
  = A.cut.lowerCopy ⟨bottom (U:Set P) x.val,
      by change g (bottom (U:Set P) x.val) ≤ c-A.cut.δ
         rw [hbottom]; exact x.property⟩

-- q : BottomBoundaryCells (F:=F) (c:=c)
(bottomBoundaryAdjunctionHomeomorph A hbottom hg
  (adjunctionCell (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c))
    (bottomBoundaryAttaching (T:=A.cut) hbottom) q)).val
  = A.cut.cellCopy (bottomBoundaryCellInclusion (T:=A.cut) q)
```

These are target shapes: use the actual inherited signatures/implicit parameters, not extra geometric premises. A robust proof applies the injectivity of actual `A.cut.unionHomeomorph hg`, then its actual lower/cell formulas and the already proved union stage values plus `bottom_bottomBoundaryCellMap`. Avoid unfolding the whole quotient recursor. Compile and checkpoint these two real results promptly.

## CP2: genuine TOP four-dimensional quotient OVER U

Mirror the actual bottom mathematical pattern, not just its names:

```lean
abbrev TopBoundaryCells :=
  (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) ×
    StandardHandle (F.top.k p.val) (4-F.top.k p.val)
def topBoundaryCellInclusion (q : TopBoundaryCells (F:=F) (c:=c)) : T.cells :=
  ⟨.inr (.inr q.1),(q.2,0)⟩
abbrev topBoundaryLower := {x : U | f₁ x ≤ c-T.δ}
abbrev topBoundaryFace :=
  {q : TopBoundaryCells (F:=F) (c:=c) //
    onFace F c (.inr (.inr q.1)) (q.2,0)}
```

The actual topBoundaryCellMap must be **U-valued**. Original `(T.allCellMap ...).val.1` is only P-valued. Prove its membership in U from `T.top_cell_mem_top_iff p (q,0)` and the literal original top inclusion: if `top U y = originalCell`, first-coordinate equality transports y.property. Do NOT introduce an arbitrary chosen point of U, require Nonempty U, or silently use a different P-valued target. Another clean option is the literal U-valued `closedHandle (F.top.D p.val) (parameters (T.d (.inr (.inr p))) (q,0)).1`, with its actual equality to the original top cell proved using F.top.zero. The latter keeps original reparameterization/radii intact.

Then prove exact `top U (topBoundaryCellMap T q) = T.allCellMap(topBoundaryCellInclusion T q)` and lower iff by original htop and `T.cellMap_lower_iff`. Define genuine attaching map, actual `AdjunctionSpace`, and construct:

```lean
topBoundaryAdjunction (T:=A.cut) htop ≃ₜ
  {z : A.cut.adjunction // originalTopTrace A z}
```

The compact dependent Sigma and injection patterns are already ACTUALLY proved in DS082 bottom: `let := F.top.finite.fintype; infer_instance`, `continuous_sigma`, and original `A.cut.allCellMap_injective`. No searching for a CompactSpaceSigma name, no repeated chart-separation arguments. TopCritical can be empty; U can be empty.

For the top spatial-union→end-union identification, prefer `originalTopEndHomeomorph.subtype` with predicates on the ACTUAL W-valued end object. A useful P-free predicate on its actual range point is `g w.val ≤ c-T.δ ∨ w.val ∈ range (fun q => T.allCellMap(topBoundaryCellInclusion T q))`. This directly restricts originalTopEndHomeomorph and avoids erroneous nested projections from P to U. Use actual htop and the zero-time formula to prove this matches the U lower/cell union. Regroup nested subtypes only with existing `subtypeInterHomeomorph` and actual set equality.

Supply TOP full composite lower/cell point formulas analogous to CP1, through the actual inverse union map; proving only the initial union-stage formulas does not finish this CP.

## CP3: one selected actual A, both boundary-quotient→upper maps

Invoke `exists_originalAdjunction_end_restrictions` from DS081 ONCE with its EXACT original inputs F/hends/c/hc/η/hη/hg/hsub/hbottom/htop and existing smooth-P/T2 assumptions. Its real output is ρ,hρ,hρη,A,E,Φ,eB,eT followed by `he,hlow,hcell,hB,hT,hBforward,hTforward,hBinverse,hTinverse`. Check the actual source rather than inventing an input Φ.

Let QB be the original bottom quotient, QT the new original top quotient. Compose:

```lean
EB := (bottomBoundaryAdjunctionHomeomorph A hbottom hg.continuous).trans eB
ET := (topBoundaryAdjunctionHomeomorph A htop hg.continuous).trans eT
```

Produce a final theorem internally selecting everything, with BOTH maps on the SAME A:

```lean
∃ ρ, 0<ρ ∧ ρ≤η ∧ ∃ A : JointRoundings F c ρ,
  ∃ E : W ≃ₜ W,
  ∃ Φ : A.cut.adjunction ≃ₜ ({w : W | g w≤c+A.b/4} : Set W),
  ∃ EB : bottomBoundaryAdjunction (T:=A.cut) hbottom ≃ₜ
    {x : P // f₀ x≤c+A.b/4},
  ∃ ET : topBoundaryAdjunction (T:=A.cut) htop ≃ₜ
    {x : U // f₁ x≤c+A.b/4},
  -- actual values for arbitrary quotient input and original lower/cell copies
  ...
```

Use literal `W=CappedCylinder (U:Set P)`. Required arbitrary-point values are `bottom U (EB z).val = (Φ (bottomBoundaryAdjunctionHomeomorph ... z).val).val` and top analogue. Required lower/cell formulas replace that inner original adjunction point using CP1/CP2. Keep E/Φ whole-cell value formulas from DS081 if needed to express true ambient-pasted values. Include genuine inverse compatibility through original eB/eT inverse laws, using actual homeomorphism laws rather than a supplied certificate. Do not construct A twice, add desired Φ/homeomorphism as a final input, or assume a lower-fixing theorem.

This closes relative finite four-dimensional boundary-cell attachment on original objects; it is NOT Whitney move/cancellation, HC, DET, smoothing, full critical-level iteration, or final Poincare. Bottom CP1 alone is not full DS082/DS083 completion.

## Bounded execution, reproducible acceptance

Immediately write small new Lean after bounded reading. Suggested first module `BottomCompositeValues.lean`; then `OriginalTopBoundaryAdjunction.lean`; then `BothBoundaryAdjunctionUpper.lean`. Smaller checkpoints let successful results survive limits. No giant speculative source, wrappers solely for activity, predecessor recompiles, or ordinary repeated reviews.

Compile helper creates own objects and trackable `.txt` logs. Use `python3 compile.py MODULE` (no .lean suffix). Official435, zero warnings, no sorry/admit/new axioms. Owned Audit must include every private/generated declaration of actual new math modules and allow only propext/Classical.choice/Quot.sound transitively; print exact main type. Existing Audit from C/all_strata_pair_boundary_preservation is a small all-owned pattern if needed; do not replace it with only #check lines.

FIRST substantive saved-source checkpoint + Audit + READY no later than step24 of40. Reserve final8 for successful final saved sources, Audit, READY **before REPORT**. No need to hand-write a large manifest: supplied deterministic `finalize.py --main MODULE --next-step 'honest status' --inherited SHA ...` reads actual latest own build receipts/logs and hashes, refuses missing/failing/stale/warning-bearing results, and creates metadata only. It executes no commands from receipts. ALL remaining own .lean files including Audit/Probe require a latest successful matching receipt; compile or fix them rather than hide failure. Don't manufacture READY on unproved work. `python3 finalize.py --self-test` uses isolated fake fixtures only, no Lean/model/Git; root may run it.

The helper is a metadata consistency tool, not an independent Lean/semantic proof audit. Root handles actual administrative commits, integration and milestone decisions. Worker performs no staging/commit/Engine operations. Preserve predecessor sources, every attempt, correct model attribution and truthful partial status.
