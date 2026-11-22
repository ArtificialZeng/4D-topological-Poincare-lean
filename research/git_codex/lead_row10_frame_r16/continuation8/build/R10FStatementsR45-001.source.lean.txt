import R10FRepairsR44
import R10FProperProofR44
import RGXActual

/-!
# R4.5 Statements (`Poincare4D.R10F.R45`)

Revised Row 10 leaf statements adopting the compiled continuation-7 repairs:
1. Transparent (non-opaque) `explicitRetainedGeometryR4` exposing `offLimitCharts`.
2. Transparent `protectedEngulfingR45` exposing both interior-ball placement
   (`EngulfingBallsInInterior`), spine protection (`EngulfingBallsProtectedR45`),
   and strict interior engulfing (`StrictUpperInterior`).
3. `ClosedFrameLeafR45 F` on `F : R44.RepairedFramedTower N Q` (Rank 2 repair,
   chosen BEFORE the iteration `J` so `S₅₁` protects `F.base.frame`).
4. `SmoothIterationDataR45` carrying `SmoothEmbedding4 (base.finite n)` (Rank 5:
   smoothness placed in the selected iteration data, eliminating false wild-input
   readings of `RegularReadLeaf`).
5. `CollarAlignmentR45` + `RepairedBallIterationLeafR45` adopting `R44.RepairedBallControl`
   (Rank 1 repair) and coupling `J` to `CF` via `covers_collar`.

All frozen definitions (`row10Target`, `MeetingR4`, `DefinesActual`, `PlacementFamilyLeaf`,
and all accepted R4.1–R4.4 modules) are untouched.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric Topology TopologicalSpace Function
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.R45

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 PlacementContractR4
open ActualStableStage (definingData region_eq)
open ActualOffLimitStage
open ActualMitosis (placedUpperSix isCompact_placedUpperSix)
open CorrectedPresentation (definingQuotientT2 actualEndRepresentative root_openAttaching_mem)
open R41 R42 R43 R44

/-- Transparent explicit retained geometry on `ActualStableStage.definingData T hT`,
avoiding the opaque `Nonempty.some` in `R41.IterationData.geometry`.
Its `regular` locus is definitionally `offLimit hT` and its `regularCharts` is
definitionally `offLimitCharts hT`. -/
def explicitRetainedGeometryR4 (T : LevelTree) (hT : NoTerminalVertices T) :
    RetainedGeometryR4 (definingData T hT) where
  hausdorff := definingQuotientT2 _ (region_eq hT)
  dense := (retainedGeometryR4_explicit hT).some.dense
  endPoint := actualEndRepresentative _ (region_eq hT)
  attaching_mem := root_openAttaching_mem _ (region_eq hT)
  finiteCharts := ActualStableStage.finiteChart hT
  source_eq := ActualStableStage.finiteChart_source hT
  value_eq := ActualStableStage.finiteChart_value hT
  charts := ActualStableStage.retainedCharts hT
  atlas_eq := ActualStableStage.retainedCharts_atlas hT
  manifold := ActualStableStage.retainedManifold hT
  regular := offLimit hT
  regular_eq := rfl
  retained_regular := fun x => retained_subset_offLimit hT x.property
  regularCharts := offLimitCharts hT
  regularManifold := offLimitManifold hT
  regular_chart_eq := fun n c =>
    ⟨offLimitChart hT n c, ⟨⟨n, c⟩, rfl⟩, retainedFiniteChart_extends hT n c⟩
  retained_smooth := retainedIntoOffLimit_smoothEmbedding hT

/-- Every engulfing ball avoids both the host physical boundary and the lower three spines. -/
def EngulfingBallsProtectedR45 {P : PlacementFamilyLeaf} (E : RelativeEngulfingLeaf P) : Prop :=
  ∀ Q G pin ε hε v,
    range ((engulf P E (Q := Q) G pin ε hε).ball v).chart ⊆
      (physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ

/-- Step-level construction of an engulfed placement from `ProtectedUpperCharts`,
exposing boundary/spine protection and strict interior engulfing simultaneously. -/
theorem engulfed_protected_strict_R45 {Q : LevelTree} {G : GeometricTower Q 5}
    {P : PlacementThirteen G} (U : ProtectedUpperCharts P) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Engulfed P ε,
      (∀ v, range (H.ball v).chart ⊆
        (physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ) ∧
      (∀ v, H.move '' placedUpperSix P.into v ⊆
        (H.ball v).chart '' {z : FourBall | ‖z.val‖ < 1}) := by
  letI := G.smoothStage.charts
  have h v := shrink_chart_compact_strict (U.opens v) (U.chart v)
    (isCompact_placedUpperSix P.into v) (U.upper v) hε
  choose A B hfix hball hsmall hcarries using h
  obtain ⟨move, hmove, houtside⟩ := disjoint_motions
    (fun v => (U.opens v : Set (Stage Q 5))) U.disjoint A hfix
  have hprotected (x : Stage Q 5) (hx :
      x ∈ physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩) : move x = x := by
    apply houtside
    rintro hmem
    obtain ⟨v, hv⟩ := mem_iUnion.mp hmem
    exact U.avoids_protected v hv hx
  refine ⟨{
    move := move.toHomeomorph
    smooth := move.contMDiff
    inverse_smooth := move.symm.contMDiff
    fixes_boundary := fun x hx => hprotected x (Or.inl hx)
    fixes_spines := fun j x hx => hprotected x (Or.inr
      (lowerSpine_monoR3 G.spines (show j.val ≤ (2 : ℕ) by omega) hx))
    ball := B
    disjoint_ball := fun v w hne => (U.disjoint hne).mono (hball v) (hball w)
    small_ball := hsmall
    carries_upper := fun v y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨z, _, hz⟩ := hcarries v ⟨x, hx, rfl⟩
      change move x ∈ range (B v).chart
      rw [hmove v (U.upper v hx), ← hz]
      exact mem_range_self z },
    fun v => (hball v).trans (U.avoids_protected v),
    fun v y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      change move x ∈ _
      rw [hmove v (U.upper v hx)]
      exact hcarries v ⟨x, hx, rfl⟩⟩

/-- Canonical R4.5 relative engulfing family built from `U : ProtectedUpperChartLeaf P`,
retaining full protection (boundary + lower three spines) and strict interior engulfing. -/
def protectedEngulfingR45 {P : PlacementFamilyLeaf} (U : ProtectedUpperChartLeaf P) :
    RelativeEngulfingLeaf P :=
  fun Q G pin _ε hε => (engulfed_protected_strict_R45 (U Q G pin).some hε).choose

theorem protectedEngulfingR45_protected {P : PlacementFamilyLeaf}
    (U : ProtectedUpperChartLeaf P) :
    EngulfingBallsProtectedR45 (protectedEngulfingR45 U) :=
  fun Q G pin _ε hε => (engulfed_protected_strict_R45 (U Q G pin).some hε).choose_spec.1

theorem protectedEngulfingR45_interior {P : PlacementFamilyLeaf}
    (U : ProtectedUpperChartLeaf P) :
    EngulfingBallsInInterior (protectedEngulfingR45 U) :=
  fun Q G pin ε hε v _ hy hb =>
    protectedEngulfingR45_protected U Q G pin ε hε v hy (Or.inl hb)

theorem protectedEngulfingR45_strict {P : PlacementFamilyLeaf}
    (U : ProtectedUpperChartLeaf P) :
    StrictUpperInterior (protectedEngulfingR45 U) :=
  fun Q G pin _ε hε => (engulfed_protected_strict_R45 (U Q G pin).some hε).choose_spec.2

/-- Rank 2 repair (part 1): closed collar of a `RepairedFramedTower`, selected BEFORE
the finite-ball iteration `J` so that `S₅₁` is constructed relative to `F.base.frame`. -/
abbrev ClosedFrameLeafR45 {N : Type} [TopologicalSpace N] {Q : LevelTree}
    (F : RepairedFramedTower N Q) : Type :=
  R10F.Corrected.ClosedFrame F.base

/-- Rank 5 repair: smoothness of the finite-stage embeddings belongs inside the
selected iteration data, ruling out wild continuous `IterationData` inputs. -/
structure SmoothIterationDataR45 (P : PlacementFamilyLeaf) (E : RelativeEngulfingLeaf P)
    (Q : LevelTree) (hQ : NoTerminalVertices Q) where
  base : IterationData P E Q hQ
  finite_smooth : ∀ n,
    letI := (base.defining.smoothStage (chunkDepth n)).charts
    letI := (sourceHost Q hQ).smoothStage.charts
    SmoothEmbedding4 (base.finite n)

/-- Smooth ambient diffeomorphism of `Stage Q 5` fixing the physical boundary pointwise
and preserving the lower three spines setwise; allows aligning `S₅₁` to a wide closed
collar `CF` without altering any `SourcePlacement` invariant. -/
structure CollarAlignmentR45 (Q : LevelTree) (hQ : NoTerminalVertices Q) where
  move : letI := (sourceHost Q hQ).smoothStage.charts
    Stage Q 5 ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Stage Q 5
  fixes_boundary : ∀ x ∈ physicalBoundary Q 5, move x = x
  preserves_spines : ∀ j : Fin 3,
    move '' lowerSpine (sourceHost Q hQ).spines ⟨j.val, by omega⟩ =
      lowerSpine (sourceHost Q hQ).spines ⟨j.val, by omega⟩

/-- Canonical identity alignment on every nonterminal `Stage Q 5`. -/
def CollarAlignmentR45.id (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    CollarAlignmentR45 Q hQ where
  move := letI := (sourceHost Q hQ).smoothStage.charts
    Diffeomorph.refl (𝓡∂ 4) (Stage Q 5) ∞
  fixes_boundary := fun _ _ => rfl
  preserves_spines := fun _ => image_id _

/-- Rank 1 + Rank 2 (order fix) + Rank 5 repaired iteration leaf:
adopts `RepairedBallControl` (compatible with `StrictUpperInterior`), carries smooth
finite-stage embeddings (`SmoothIterationDataR45`), and chooses the source relative to
the already-fixed closed collar `CF : ClosedFrameLeafR45 F`. -/
structure RepairedBallIterationLeafR45
    (P : PlacementFamilyLeaf) (E : RelativeEngulfingLeaf P)
    {N : Type} [TopologicalSpace N] {Q : LevelTree}
    (F : RepairedFramedTower N Q) (hQ : NoTerminalVertices Q)
    (CF : ClosedFrameLeafR45 F) where
  selected : SmoothIterationDataR45 P E Q hQ
  control : RepairedBallControl selected.base
  align : CollarAlignmentR45 Q hQ
  covers_collar : range CF.map ⊆
    range (align.move ∘ (selected.base.reads control.toIterationControl).read)

end Poincare4D.R10F.R45
