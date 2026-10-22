import SelectionCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalBoundaryTwistInsertion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}



def interpolate (sg : Bool) (p : (ℝ×ℝ)×ℝ) : ActualBoundaryTwistStrip.Four :=
  straightBaseline (p.1.1,p.2)+p.1.2 • (patch sg (p.1.1,p.2)-straightBaseline (p.1.1,p.2))

theorem interpolate_continuous (sg : Bool) : Continuous (interpolate sg) := by
  have hq : Continuous (fun p : (ℝ×ℝ)×ℝ=>(p.1.1,p.2)) := by fun_prop
  exact (ActualNativeTwistFitting.baseline_smooth.continuous.comp hq).add
    ((by fun_prop : Continuous (fun p : (ℝ×ℝ)×ℝ=>p.1.2)).smul
      (((ActualNativeTwistFitting.patch_smooth sg).continuous.comp hq).sub (ActualNativeTwistFitting.baseline_smooth.continuous.comp hq)))

theorem one_sign_negative_strip (room : NativeRoom A E W F N B) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V) (sg : Bool) :
    ∃ d : ℝ, 0<d ∧ ∀ u∈Icc (0:ℝ) 1, ∀ v∈Icc (-d) 0, ∀ l∈Icc (0:ℝ) 1,
      (u,v)∈V ∧ affine τ ε (interpolate sg ((u,l),v))∈room.chart.source := by
  let K : Set (ℝ×ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  let H : Set ((ℝ×ℝ)×ℝ) :=
    (fun p=> (p.1.1,p.2)) ⁻¹' V ∩ (affine τ ε ∘ interpolate sg) ⁻¹' room.chart.source
  have hH : IsOpen H :=
    (hf.2.1.preimage (by fun_prop)).inter
      (room.chart.open_source.preimage ((affine_smooth τ ε).continuous.comp (interpolate_continuous sg)))
  have hbottom : K ×ˢ ({0}:Set ℝ) ⊆ H := by
    rintro ⟨⟨u,l⟩,v⟩ ⟨⟨hu,hl⟩,hv⟩
    have hv0 : v=0 := mem_singleton_iff.mp hv
    subst v
    have hq : (u,(0:ℝ))∈rectangle := ⟨hu,⟨le_rfl,by norm_num⟩⟩
    have hfit := hf.2.2.2.2.1 _ (hf.2.2.1 hq)
    refine ⟨hf.2.2.1 hq,?_⟩
    simpa [interpolate,ActualNativeTwistFitting.patch_bottom] using hfit.1
  obtain ⟨G,J,_hG,hJ,hKG,h0,hsub⟩ := generalized_tube_lemma
    (show IsCompact K from isCompact_Icc.prod isCompact_Icc) isCompact_singleton hH hbottom
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds (h0 (mem_singleton 0)))
  refine ⟨d/2,by positivity,?_⟩
  intro u hu v hv l hl
  change ((u,l),v)∈H
  apply hsub
  refine ⟨hKG ⟨hu,hl⟩,hball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith [hv.1,hv.2]

theorem both_signs_negative_strip (room : NativeRoom A E W F N B) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V) :
    ∃ η : ℝ, 0<η ∧ ∀ sg u, u∈Icc (0:ℝ) 1 → ∀ v∈Icc (-η) 0, ∀ l∈Icc (0:ℝ) 1,
      (u,v)∈V ∧ affine τ ε (interpolate sg ((u,l),v))∈room.chart.source := by
  obtain ⟨d,hd,hminus⟩ := one_sign_negative_strip room hf false
  obtain ⟨e,he,hplus⟩ := one_sign_negative_strip room hf true
  refine ⟨min d e,lt_min hd he,?_⟩
  intro sg u hu v hv l hl
  cases sg
  · exact hminus u hu v ⟨by linarith [min_le_left d e,hv.1],hv.2⟩ l hl
  · exact hplus u hu v ⟨by linarith [min_le_right d e,hv.1],hv.2⟩ l hl
end Poincare4D.ActualGlobalBoundaryTwistInsertion
