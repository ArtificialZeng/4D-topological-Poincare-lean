import CorrectionTarget
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRelativeMarkedNormalCorrection
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualCommonLevelPair RelativeMarkedTrace ActualTubeCorrection
open FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing ActualIndexThreeIncomingMarking
open ActualTwoCriticalComposition FramedSphereTransport NormalTubeParallelTransversality
open TransverseSphereIntersections ActualMeridianLocalNormalForm ActualSupportedMeridianStraightening
open ActualMarkedTubeGerm (straighteningLaws germLaws normalBlock couplingBlock)
open ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}
#check @toIndexTwo
theorem toIndexTwo_handleRadius' {k : ℕ} {hk : k ≤ 5} {c' c : ℝ}
    (D : MorseChart 5 k hk c' fiveModel g) (hk2 : k = 2) (hc : c' = c) :
    handleRadius (toIndexTwo D hk2 hc) = handleRadius D := by
  subst hk2; subst hc; rfl
theorem toIndexTwo_χ' {k : ℕ} {hk : k ≤ 5} {c' c : ℝ}
    (D : MorseChart 5 k hk c' fiveModel g) (hk2 : k = 2) (hc : c' = c) :
    (toIndexTwo D hk2 hc).χ = D.χ := by
  subst hk2; subst hc; rfl

open ActualRegularMiddleLevelSmooth in
theorem beltTube_avoids_ends (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N) {c₂ : ℝ}
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2) {lo hi : ℝ}
    (R₃ : RegularBand U g lo hi) (hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo hi)
    (w : NormalSphereProduct (handleRadius (indexTwoChart F p₂ hk2))) :
    letI := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
    (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
        (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs) w).val.val ∉
        range (bottom (U:Set P)) ∧
      (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
        (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs) w).val.val ∉
        range (top (U:Set P)) := by
  let _ := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
  have hmem := ActualMorseLevelSpheres.beltModelPoint_mem_source (indexTwoChart F p₂ hk2) w
  have hχ := toIndexTwo_χ' (F.interior.D p₂.val) hk2 p₂.property
  have hmem' : ActualMorseLevelSpheres.beltModelPoint ActualSmoothMorseNormalProducts.two_le_five
      (handleRadius (indexTwoChart F p₂ hk2)) w.1.val w.2 ∈ (F.interior.D p₂.val).χ.source := by
    have : (indexTwoChart F p₂ hk2).χ = (F.interior.D p₂.val).χ := hχ
    rw [this] at hmem; exact hmem
  have hI := F.interior.interior p₂.val _ ((F.interior.D p₂.val).χ.map_source hmem')
  have hv : (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
        (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs) w).val.val =
      (F.interior.D p₂.val).χ (ActualMorseLevelSpheres.beltModelPoint ActualSmoothMorseNormalProducts.two_le_five
        (handleRadius (indexTwoChart F p₂ hk2)) w.1.val w.2) := by
    show (indexTwoChart F p₂ hk2).χ _ = _
    rw [show (indexTwoChart F p₂ hk2).χ = (F.interior.D p₂.val).χ from hχ]
  rw [hv]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    have hb := ActualGlobalBoundaryRegularity.bottom_isBoundaryPoint (U := U) x
    rw [hx] at hb
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hI hb
  · rintro ⟨x, hx⟩
    have hb := ActualGlobalBoundaryRegularity.top_isBoundaryPoint (U := U) x
    rw [hx] at hb
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hI hb

example (F : JointFamily U g f₀ f₁ u v N) (c₂ η₂ : ℝ) (C₂ : CommonCrossing F c₂ η₂)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2) :
    Real.sqrt (3*C₂.scales.b/4) < handleRadius (indexTwoChart F p₂ hk2) := by
  have hq := (C₂.scales.qI p₂).big
  have hR := (C₂.scales.boundI p₂).1
  obtain ⟨he, hr, hd, -, -⟩ := C₂.scales.ratiosI p₂
  have h01 := (C₂.scales.qI p₂).R₀_R₁
  have h12 := (C₂.scales.qI p₂).R₁_R₂
  have hR0 := (C₂.scales.qI p₂).R₀_nonneg
  have hδ := (C₂.scales.qI p₂).δ_pos
  have hb := C₂.scales.positive
  rw [he, hr, div_pow, Real.sq_sqrt hb.le] at hq
  have hrad : handleRadius (indexTwoChart F p₂ hk2) = handleRadius (F.interior.D p₂.val) := by
    show handleRadius (toIndexTwo (F.interior.D p₂.val) hk2 p₂.property) = _
    exact toIndexTwo_handleRadius' (F.interior.D p₂.val) hk2 p₂.property
  rw [hrad, Real.sqrt_lt' (by linarith)]
  nlinarith
end Poincare4D.ActualRelativeMarkedNormalCorrection
