import IsolationRawTarget
import IsolationCore

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCompactTubeIsolation
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualCommonLevelPair RelativeMarkedTrace ActualTubeCorrection
open FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing ActualIndexThreeIncomingMarking
open ActualTwoCriticalComposition FramedSphereTransport
open ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)
open ActualMeridianLocalNormalForm

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}


variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.isManifold_capped

/-- Same actual N3/N4a pair: all old incoming markings retained, output small whole-tube radii. -/
theorem cutTubeIsolationRawTarget_holds :
    cutTubeIsolationRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂,C₃,H₂,lo₃,hi₃,R₃,B₃,L,Θ₃,hτ,hs,hΘ,hχ,hRad,hκ,hrest⟩ :=
    cutTubeRawTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  letI := bandLevelChartedSpace R₃ A₀.smooth (c₃ - C₃.scales.cut.δ) hτ
  letI := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
  obtain ⟨Oτ,Tτ,Os,Ts,hTf,hTs,hInv,hMark⟩ := hrest
  refine ⟨C₂,C₃,H₂,lo₃,hi₃,R₃,B₃,L,Θ₃,hτ,hs,hΘ,hχ,hRad,hκ,?_⟩
  refine ⟨Oτ,Tτ,Os,Ts,hTf,hTs,hInv,hMark,?_⟩
  dsimp only
  let T₂ := actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
    (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
  intro y₀ m₀ V₂ V₃ hV₂ hV₃ hy₀ hm₀ hUnique
  have hr₂ : 0 < handleRadius (indexTwoChart F p₂ hk2) := beltNormalRadius_pos _
  have hr₃ : 0 < 9/8 * handleRadius (indexThreeChart F p₃ hk3) := by
    have := beltNormalRadius_pos (indexThreeChart F p₃ hk3); positivity
  obtain ⟨e₂,e₃,he₂,he₂r,he₃,he₃r,hIsolate⟩ :=
    nativeTubeIsolationTarget_holds _ _ hr₂ hr₃ (fun z => (T₂ z).val) (fun z => (Ts z).val)
      (continuous_subtype_val.comp T₂.continuous) (continuous_subtype_val.comp Ts.continuous)
      y₀ m₀ V₂ V₃ hV₂ hV₃ hy₀ hm₀ hUnique
  have hk₂pos : 0 < Real.sqrt (3*C₂.scales.b/4) := by
    apply Real.sqrt_pos.2; have := C₂.scales.positive; positivity
  have hk₃pos : 0 < handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s :=
    mul_pos (beltNormalRadius_pos _) (C₃.scales.cut.d (.inl p₃)).s_pos
  let ε₂ := min e₂ (Real.sqrt (3*C₂.scales.b/4)/2)
  let ε₃ := min e₃ (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s/2)
  have hε₂pos : 0 < ε₂ := lt_min he₂ (half_pos hk₂pos)
  have hε₃pos : 0 < ε₃ := lt_min he₃ (half_pos hk₃pos)
  have hε₂le : ε₂ ≤ e₂ := min_le_left _ _
  have hε₃le : ε₃ ≤ e₃ := min_le_left _ _
  refine ⟨ε₂,ε₃,hε₂pos,hε₂le.trans_lt he₂r,?_,hε₃pos,hε₃le.trans_lt he₃r,?_,?_⟩
  · exact (min_le_right _ _).trans_lt (half_lt_self hk₂pos)
  · exact (min_le_right _ _).trans_lt (half_lt_self hk₃pos)
  · intro n₂ y n₃ m hn₂ hn₃ hEq
    exact hIsolate n₂ y n₃ m (hn₂.trans hε₂le) (hn₃.trans hε₃le) hEq

end Poincare4D.ActualCompactTubeIsolation
#print axioms Poincare4D.ActualCompactTubeIsolation.cutTubeIsolationRawTarget_holds
