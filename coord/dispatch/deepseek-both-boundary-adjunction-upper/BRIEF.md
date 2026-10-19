# DS-085: SAME-A original bottom/top boundary adjunction → actual f₀/f₁ upper sublevels

Writable author scope ONLY `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-085-both-boundary-adjunction-upper/`. Root controls registration/start, existing cumulative call budget/daily cap, and administrative commits; this task does not reset runtime/history or start a new external call. No GUI, Desktop, Engine/index operations, accounts, new agents, author-source edits outside this scope, worktree/clone traversal or broad repository grep.

## Real accepted dependencies (read only these exact actual sources)

- DS084 `b29d2409ccbcf312ddab8ea5d7a43b18d711f358`: `DS-084-original-top-quotient/TopBoundaryQuotient.lean`. TOP quotient and FULL composite lower/cell values actually completed; no longer pending or failed.
- DS083 `94c9ea1ecedfd3005b3c1df1c6712c359a537861`: `DS-083-original-top-boundary-adjunction/BottomCompositeValues.lean`. BOTTOM FULL composite lower/cell values actually completed.
- DS081 `d30747b0a`: `DS-081-original-adjunction-end-restrictions/OriginalAdjunctionEndRestrictions.lean`. Actual internally produced common A/E/Φ and both original trace→boundary-sublevel maps.

All are in DS4/research/git_deepseek. Required objects were checked to exist; inherited environment includes their objects. No predecessor rebuild. Bottom quotient itself is the inherited DS082 `OriginalBoundaryAdjunction` (`05b0fb413585d9102198c10d4ff8f87915770708`). No new quotient/map/model/radius, top-U membership proof, cell classification or Sigma theorem is needed in DS085.

## Known working context (copy, do not search)

```lean
import BottomCompositeValues
import TopBoundaryQuotient
import OriginalAdjunctionEndRestrictions
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataPairPasting
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open Poincare4D.ProperCobordism Poincare4D.ProperJointHandles
open Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCCommonEndCutContract Poincare4D.HCAllStrataCriticalValueContract
open Poincare4D.NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [ChartedSpace Poincare4D.Euclidean4 P]
  [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] [T2Space P]
attribute [local instance] Poincare4D.CappedBoundary.cappedChartedSpace
  Poincare4D.CappedBoundary.isManifold_capped TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}
```

## Exact final INPUT list (unchanged original F only)

```lean
(F : JointFamily U g f₀ f₁ u v N)
(hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
(c : ℝ) (hc : c∈allCriticalValues F) (η : ℝ) (hη : 0<η)
(hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
(hsub : ∀a : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
(hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
(htop : ∀x : U, g (top (U:Set P) x)=f₁ x)
```

No caller-supplied A/Φ/eB/eT/field/flow/desired homeomorphism or trace certificate in the FINAL producer. Existing smooth-P/T2 assumptions remain explicit. Invoke `exists_originalAdjunction_end_restrictions F hends c hc η hη hg hsub hbottom htop` **ONCE**. Its actual output order is

`ρ,hρ,hρη,A,E,Φ,eB,eT,he,hlow,hcell,hB,hT,hBforward,hTforward,hBinverse,hTinverse`.

Do not independently invoke for each end or select two different A. No wrapper claiming an already-existing map is new mathematics: this task is the missing genuine both-quotient consumer, including point/inverse/lower/cell compatibility on the same original data.

## Actual compositions and first small checkpoint

The exact inherited maps are:

```lean
let QB := bottomBoundaryAdjunctionHomeomorph A hbottom hg.continuous
let QT := topBoundaryAdjunctionHomeomorph A htop hg.continuous
let EB := QB.trans eB
let ET := QT.trans eT
```

They give real homeomorphisms

```lean
EB : bottomBoundaryAdjunction (T:=A.cut) hbottom ≃ₜ
  {x : P // f₀ x≤c+A.b/4}
ET : topBoundaryAdjunction (T:=A.cut) htop ≃ₜ
  {x : U // f₁ x≤c+A.b/4}
```

First compile a small internally-produced theorem returning BOTH EB/ET on that single A, retaining he and arbitrary-point/inverse formulas below. Run owned Audit and finalize IMMEDIATELY before expanding lower/cell compatibility. Suggested module `BothBoundaryAdjunctionUpper.lean`; no giant preliminary framework.

## Exact OUTPUT compatibility required

Final statement explicitly returns

```lean
∃ρ : ℝ, 0<ρ ∧ ρ≤η ∧ ∃A : JointRoundings F c ρ,
  ∃E : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P),
  ∃Φ : A.cut.adjunction ≃ₜ
    ({w : CappedCylinder (U:Set P) | g w≤c+A.b/4} : Set _),
  ∃EB : bottomBoundaryAdjunction (T:=A.cut) hbottom ≃ₜ
    {x : P // f₀ x≤c+A.b/4},
  ∃ET : topBoundaryAdjunction (T:=A.cut) htop ≃ₜ
    {x : U // f₁ x≤c+A.b/4},
  -- write the following explicit conjunctions in Lean, not an opaque new Prop:
  ...
```

1. Preserve DS081 he: `∀z, (Φ z).val = E (allStrataPastingHomeomorph A (A.cut.unionHomeomorph hg.continuous z) : CappedCylinder (U:Set P))`. E is thus the actual same produced ambient map, not an arbitrary unused witness.
2. Every bottom quotient point z:
   `bottom (U:Set P) ((EB z).val) = (Φ ((bottomBoundaryAdjunctionHomeomorph A hbottom hg.continuous z).val)).val`.
3. Every top quotient point z: same with top/ET/topBoundaryAdjunctionHomeomorph.
4. Every actual f₀ upper point x:
   `(Φ ((bottomBoundaryAdjunctionHomeomorph A hbottom hg.continuous (EB.symm x)).val)).val = bottom (U:Set P) x.val`.
5. Every actual f₁ upper point x: corresponding top inverse formula.
6. Bottom original lower-copy x (`x : bottomBoundaryLower (T:=A.cut)`):
   `bottom U ((EB (adjunctionLower (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c)) (bottomBoundaryAttaching (T:=A.cut) hbottom) x)).val)` equals
   `(Φ (A.cut.lowerCopy ⟨bottom U x.val, by change g(bottom U x.val)≤c-A.cut.δ; rw[hbottom]; exact x.property⟩)).val`.
7. Bottom original cell-copy q (`q : BottomBoundaryCells (F:=F) (c:=c)`):
   `bottom U ((EB (adjunctionCell (i:=bottomBoundaryFaceInclusion (F:=F) (c:=c)) (bottomBoundaryAttaching (T:=A.cut) hbottom) q)).val)` equals
   `(Φ (A.cut.cellCopy (bottomBoundaryCellInclusion (T:=A.cut) q))).val`.
8. Top original lower-copy x (`x : topBoundaryLower (T:=A.cut)`): mirror (6) with top, ET, topBoundaryFaceInclusion/topBoundaryAttaching and htop.
9. Top original cell-copy q (`q : TopBoundaryCells (F:=F) (c:=c)`): mirror (7) with top and topBoundaryCellInclusion.

Here every `bottom U`/`top U` abbreviates the literal original inclusion at `(U:Set P)`, not a new map. Keep both zero-time original cell inclusions and the same original A.cut. You may retain DS081 hlow/hcell too, but do not spend steps rewriting the proved ambient formula unnecessarily.

## Proof plan with ACTUAL inherited APIs

- Arbitrary-point (2)/(3): directly apply hBforward/hTforward to QB z/QT z; composition is definitional (`Homeomorph.trans_apply`).
- Inverse (4)/(5): prove `QB (EB.symm x)=eB.symm x` and top via `simp [EB]`/`simp [ET]`, exactly DS081's successful composition-inverse pattern, then consume hBinverse/hTinverse. This uses true inverse laws, no extra inverse assumption.
- Bottom lower/cell: specialize arbitrary-point identity and rewrite using DS083 `bottomBoundaryAdjunctionHomeomorph_lower` / `_cell`.
- Top lower/cell: specialize and rewrite DS084 `topBoundaryAdjunctionHomeomorph_lower` / `_cell`.
- Exact lower/cell definitions are inherited; no new continuity, finiteSigma, embedding, set equality or quotient proofs are needed here.

## Strict execution and honest boundaries

No broad grep: all needed imports/signatures/context are above and in the three exact dependency sources. No full-routine review or Engine lock fiddling. No claims of deep-fixing, all critical values, proper∞, Whitney, cancellation, HC product, DET, smoothing, smooth Poincare, or original topological Poincare. This is a same-A two-boundary finite original-cell crossing consumer.

Helpers only were preseeded. `python3 compile.py BothBoundaryAdjunctionUpper` saves .txt logs; `python3 make_audit.py BothBoundaryAdjunctionUpper` generates exact all-private/generated-owned standard-three-axiom/unsafe/partial/implementedBy/owned-axiom gate without searching. Then `python3 compile.py Audit`, and `python3 finalize.py --main BothBoundaryAdjunctionUpper --next-step 'exact checkpoint status' --inherited b29d2409ccbcf312ddab8ea5d7a43b18d711f358 94c9ea1ecedfd3005b3c1df1c6712c359a537861 d30747b0a`.

First substantive producer checkpoint+Audit+READY before step20-24 of40; reserve last8 for final successful saved source/Audit/READY before REPORT. All own .lean including Probe require latest successful matching receipts; helpers do not run model/Lean/Git commands except explicit compile invocation. Root keeps existing cumulative bounded-call history/dailycap; no reset or spawning allowed. If the first producer compiles, checkpoint before adding four lower/cell formulas. Partial completion must be marked partial; do not lose a valid result to a limit before manifest.
