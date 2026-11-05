import RefinedAdjacentCountBandCore
import ActualJointFamilyRefinement
import AllCommonValueOrder
import ActualSmoothLevelTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRefinedAdjacentCountBand
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualJointRoundingContract HCAllStrataCriticalValueContract NativeComparisonTransport
open RegularLevelSmoothTransport ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open CountableMorseSupplier RegularMorseSphereLevels RegularChartFamilyRefinement
open FiniteCommonCriticalAttachments ActualModelZeroCocoreAxis
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual original refined-adjacent count band and complete transport,
with all current small/native/attaching/working-level conditions supplied. -/
theorem actual_refined_adjacent_count_band : refinedAdjacentCountBandTarget :=
  refinedAdjacentCountBandTarget_holds

/-- Whole expanded original-data consumer; no successful band premise. -/
theorem actual_refined_adjacent_count_band_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ) (f₀ : P → ℝ) (f₁ : U → ℝ),
∀ (A₀ : OriginalMorseData U g f₀ f₁)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
  (u v : ℝ) (N : Set (CappedCylinder (U : Set P))) (F₀ : JointFamily U g f₀ f₁ u v N)
  (_hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v)),
  let F := refinedJointFamily A₀ F₀
  ∀ (i j : valueIndex F) (_hadj : i.val+1=j.val),
  let c₂ := value F i
  let c₃ := value F j
  ∀ (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂)
    (hk₂ : F.interior.k p₂.val=2)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃)
    (hk₃ : F.interior.k p₃.val=3)
    (ρ₂ ρ₃ : ℝ) (A₂ : JointRoundings F c₂ ρ₂) (A₃ : JointRoundings F c₃ ρ₃),
  let D₂ := indexTwoChart (F.interior.D p₂.val) hk₂
  let D₃ := indexThreeChart (F.interior.D p₃.val) hk₃
  let alpha₂ := c₂+A₂.b/4
  let beta₃ := c₃-A₃.cut.δ
  let sigma₂ := g p₂.val.val+(handleRadius D₂)^2/2
  let sigma₃ := g p₃.val.val-handleHeight D₃
  let t := (c₂+c₃)/2
  ∃ Rband : RegularBand U g alpha₂ beta₃,
    ∃ _B : SmoothTransportFamily U g hg alpha₂ beta₃ Rband,
      c₂<alpha₂ ∧ alpha₂<sigma₂ ∧ sigma₂<t ∧
      t<sigma₃ ∧ sigma₃<beta₃ ∧ beta₃<c₃ ∧
      alpha₂∈Icc alpha₂ beta₃ ∧ sigma₂∈Icc alpha₂ beta₃ ∧
      sigma₃∈Icc alpha₂ beta₃ ∧ t∈Icc alpha₂ beta₃ ∧
      alpha₂≤t ∧ t≤c₃-A₃.cut.δ := actual_refined_adjacent_count_band

#print axioms actual_refined_adjacent_count_band
#print axioms actual_refined_adjacent_count_band_literal
end Poincare4D.ActualRefinedAdjacentCountBand
