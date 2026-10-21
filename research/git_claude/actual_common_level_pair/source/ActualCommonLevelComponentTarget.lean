import ActualCommonLevelPairTarget
import ActualTransverseCornerChart
import ActualDETSphereConsumer

/-!
# CL-W11-ACTUAL-COMMON-LEVEL frozen target (CP3)

Contract `0158acbfb`. The inputs are the SAME raw original data as CP1/CP2 (`ActualCommonLevelPairTarget`, frozen
`d2484107c`). For the SAME kind of single transport `B` as in CP2:

* **Component.** Both actual spheres are exposed in the ORIGINAL level component
  `LevelComponent U g m v₀ = connectedComponent v₀` of the literal level `FullLevel U g m`. This is the codex-3
  `ActualDETLevelComponent` API (`6985f7782`), not an ambient copy. The chosen resident is
  `v₀ = bandBeltSphere … spherePoint3` on the actual belt sphere, and `ComponentEnvironment` holds for it. The belt
  sphere lifts by connectedness of its source `S²`. The attaching sphere lifts into the SAME component whenever it
  actually meets the belt sphere; the membership is derived, not assumed.
* **Corner chart.** At an actual transverse meeting `bandBeltSphere u = bandAttachingSphere v`, with
  `MeetTransverseAt` on the ACTUAL maps, the existing `ActualTransverseSphereCornerChart` API gives a simultaneous
  smooth ambient chart. In it the actual belt and attaching spheres are the two coordinate planes, and the meeting
  point is their only common point inside the chart source. No corner chart is assumed.

Global single incidence (one transverse intersection overall), Whitney/DET, M3 and actual cancellation are NOT
claimed.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCommonLevelPair
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment DifferentialGeometry.Topology.Morse.CellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open OriginalSmoothSphereTubes CountableMorseSupplier FramedSphereTransport RegularMorseSphereLevels
open ActualTransverseSphereCornerChart ActualDETLevelComponent TransverseSphereIntersections

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- CP3: the SAME CP2 transport, with both actual spheres exposed in the original level component of a chosen
resident on the actual belt sphere, and the existing corner-chart API at an actual transverse meeting. -/
def cp3Target (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ) : Prop :=
  ∀ (A : OriginalMorseData U g f₀ f₁) {c₂ c₃ : ℝ}
    (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g) (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (G : AdjacentGap U g f₀ f₁ c₂ c₃),
  let D₂' := gapChart D₂ (sub_pos.2 G.lt)
  let D₃' := gapChart D₃ (sub_pos.2 G.lt)
  let m := (c₂+c₃)/2
  ∃ (a b : ℝ) (hs₂ : c₂+(handleRadius D₂')^2/2 ∈ Icc a b) (hs₃ : c₃-handleHeight D₃' ∈ Icc a b) (hm : m ∈ Icc a b),
    a = c₂+(handleRadius D₂')^2/2 ∧ b = c₃-handleHeight D₃' ∧ Icc a b ⊆ Ioo c₂ c₃ ∧
    ∃ (R : RegularBand U g a b) (B : SmoothTransportFamily U g A.smooth a b R),
      HasBandBeltFramedTransport B D₂' hs₂ m hm ∧
      HasBandAttachingFramedTransport B D₃' hs₃ m hm ∧
      -- the original level component of the chosen resident on the actual belt sphere
      ComponentEnvironment U g m (bandBeltSphere D₂' hs₂ B m hm spherePoint3) ∧
      (∃ β : C(CellBoundary 3, LevelComponent U g m (bandBeltSphere D₂' hs₂ B m hm spherePoint3)),
        IsClosedEmbedding β ∧ ∀ u, (β u).val = bandBeltSphere D₂' hs₂ B m hm u) ∧
      -- the attaching sphere lies in the SAME component once it actually meets the belt sphere
      (∀ u v, bandBeltSphere D₂' hs₂ B m hm u = bandAttachingSphere D₃' hs₃ B m hm v →
        ∃ α : C(CellBoundary 3, LevelComponent U g m (bandBeltSphere D₂' hs₂ B m hm spherePoint3)),
          IsClosedEmbedding α ∧ ∀ w, (α w).val = bandAttachingSphere D₃' hs₃ B m hm w) ∧
      -- existing simultaneous corner chart at an actual transverse meeting of the ACTUAL maps
      (let _ := bandLevelChartedSpace R A.smooth (c₂+(handleRadius D₂')^2/2) hs₂
       let _ := bandLevelChartedSpace R A.smooth (c₃-handleHeight D₃') hs₃
       let _ := bandLevelChartedSpace R A.smooth m hm
       let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g m) := actualFullLevel_isManifold U g A.smooth m
         (bandInteriorRegular R m hm) (bandBottomRegular R m hm) (bandTopRegular R m hm)
       let O₂ := transportedTubeOpen (B.maps _ hs₂ m hm) (beltTubeOpen U g D₂')
       let O₃ := transportedTubeOpen (B.maps _ hs₃ m hm) (attachingTubeOpen U g D₃')
       let T₂ := bandBeltTube D₂' hs₂ B m hm
       let T₃ := bandAttachingTube D₃' hs₃ B m hm
       let z₂ : NormalBall (handleRadius D₂') := ⟨0, by simpa using beltNormalRadius_pos D₂'⟩
       let z₃ : NormalBall (handleRadius D₃') := ⟨0, by simpa using beltNormalRadius_pos D₃'⟩
       ∀ u v (h : bandBeltSphere D₂' hs₂ B m hm u = bandAttachingSphere D₃' hs₃ B m hm v),
        MeetTransverseAt (bandBeltSphere D₂' hs₂ B m hm) (bandAttachingSphere D₃' hs₃ B m hm) u v h →
        ∃ C : ActualCornerChart O₂ T₂ O₃ T₃ z₂ z₃ (bandBeltSphere D₂' hs₂ B m hm u),
          (∀ x ∈ C.chart.source, (C.chart x).1 = 0 ↔ x ∈ range (bandBeltSphere D₂' hs₂ B m hm)) ∧
          (∀ x ∈ C.chart.source, (C.chart x).2 = 0 ↔ x ∈ range (bandAttachingSphere D₃' hs₃ B m hm)) ∧
          (∀ x ∈ C.chart.source,
            (x ∈ range (bandBeltSphere D₂' hs₂ B m hm) ∧ x ∈ range (bandAttachingSphere D₃' hs₃ B m hm)) ↔
              x = bandBeltSphere D₂' hs₂ B m hm u))

end Poincare4D.ActualCommonLevelPair

#print Poincare4D.ActualCommonLevelPair.cp3Target
