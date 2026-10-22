import IntegerFitting
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerGlobalInsertion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualOriginalDiskIsolation ActualImmersionSelfPairs ActualFiniteTripleExclusion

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


open ActualIntegerGlobalInsertionSpec
@[fun_prop] theorem multi_cut_smooth (η : ℝ) (m : ℤ) : ContDiff ℝ ∞ (multiCut η m) := by
  unfold multiCut
  exact ActualNativeTwistFitting.baseline_smooth.add
    (((negativeCutoff_smooth η).comp contDiff_snd).smul
      ((integerFrequencyGeometryTarget_holds.2.2 m).1.sub ActualNativeTwistFitting.baseline_smooth))

theorem multi_cut_plateau {η : ℝ} (hη : 0<η) (m : ℤ) (q : ActualBoundaryTwistStrip.Plane)
    (hq : -η/2≤q.2) : multiCut η m q=multiPatch m q := by
  rw [multiCut,negativeCutoff_one hη hq,one_smul,add_sub_cancel]

theorem multi_cut_positive {η : ℝ} (hη : 0<η) (m : ℤ) (q : ActualBoundaryTwistStrip.Plane)
    (hq : 0≤q.2) : multiCut η m q=multiPatch m q := multi_cut_plateau hη m q (by linarith)

theorem multi_cut_bottom (η : ℝ) (m : ℤ) (u : ℝ) :
    multiCut η m (u,0)=straightBaseline (u,0) := by
  simp [multiCut,multi_bottom,straightBaseline]

theorem multi_cut_off_support {η : ℝ} (hη : 0<η) (m : ℤ) (q : ActualBoundaryTwistStrip.Plane)
    (hq : q∉sourceSupport η) : multiCut η m q=straightBaseline q := by
  by_cases hg : q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2
  · simp [multiCut,multi_fixed_germs m hg]
  · have hu : 1/4≤q.1 ∧ q.1≤3/4 ∧ q.2≤1 := by push Not at hg; exact hg
    have hv : q.2 < -η := by
      by_contra hn
      exact hq ⟨⟨hu.1,hu.2.1⟩,⟨le_of_not_gt hn,hu.2.2⟩⟩
    simp [multiCut,negativeCutoff_zero hη hv.le]

def multiInterpolate (m : ℤ) (p : (ℝ×ℝ)×ℝ) : ActualBoundaryTwistStrip.Four :=
  straightBaseline (p.1.1,p.2)+p.1.2 • (multiPatch m (p.1.1,p.2)-straightBaseline (p.1.1,p.2))

theorem multi_interpolate_continuous (m : ℤ) : Continuous (multiInterpolate m) := by
  have hq : Continuous (fun p : (ℝ×ℝ)×ℝ=>(p.1.1,p.2)) := by fun_prop
  exact (ActualNativeTwistFitting.baseline_smooth.continuous.comp hq).add
    ((by fun_prop : Continuous (fun p : (ℝ×ℝ)×ℝ=>p.1.2)).smul
      (((integerFrequencyGeometryTarget_holds.2.2 m).1.continuous.comp hq).sub
        (ActualNativeTwistFitting.baseline_smooth.continuous.comp hq)))

theorem multi_negative_strip (room : NativeRoom A E W F N B) {U : Set X} {τ ε : ℝ}
    (m : ℤ) {V : Set ActualBoundaryTwistStrip.Plane} (hU : IsOpen U)
    (hf : multiFittingLaws room U τ ε m V) :
    ∃ d : ℝ, 0<d ∧ ∀ u∈Icc (0:ℝ) 1, ∀ v∈Icc (-d) 0, ∀ l∈Icc (0:ℝ) 1,
      (u,v)∈V ∧ affine τ ε (multiInterpolate m ((u,l),v))∈room.chart.source ∧
      room.chart (affine τ ε (multiInterpolate m ((u,l),v)))∈U := by
  let K : Set (ℝ×ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  let H : Set ((ℝ×ℝ)×ℝ) :=
    (fun p=>(p.1.1,p.2)) ⁻¹' V ∩
    (affine τ ε ∘ multiInterpolate m) ⁻¹' (room.chart.source ∩ room.chart ⁻¹' U)
  have hH : IsOpen H :=
    (hf.2.1.preimage (by fun_prop)).inter
      ((room.chart.continuousOn.isOpen_inter_preimage room.chart.open_source hU).preimage
        ((affine_smooth τ ε).continuous.comp (multi_interpolate_continuous m)))
  have hbottom : K ×ˢ ({0}:Set ℝ) ⊆ H := by
    rintro ⟨⟨u,l⟩,v⟩ ⟨⟨hu,_⟩,hv⟩
    have hv0 : v=0 := mem_singleton_iff.mp hv
    subst v
    have hq : (u,(0:ℝ))∈rectangle := ⟨hu,⟨le_rfl,by norm_num⟩⟩
    have hfit := hf.2.2.2.2.1 _ (hf.2.2.1 hq)
    refine ⟨hf.2.2.1 hq,?_⟩
    simpa [multiInterpolate,multi_bottom,straightBaseline,nativeBaseline] using ⟨hfit.1,hfit.2.2.1⟩
  obtain ⟨G,J,_,hJ,hKG,h0,hsub⟩ := generalized_tube_lemma
    (show IsCompact K from isCompact_Icc.prod isCompact_Icc) isCompact_singleton hH hbottom
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds (h0 (mem_singleton 0)))
  refine ⟨d/2,by positivity,?_⟩
  intro u hu v hv l hl
  change ((u,l),v)∈H
  apply hsub
  refine ⟨hKG ⟨hu,hl⟩,hball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith [hv.1,hv.2]

theorem multi_extension_domain (room : NativeRoom A E W F N B) {U : Set X} {τ ε : ℝ}
    (m : ℤ) {V : Set ActualBoundaryTwistStrip.Plane} (hU : IsOpen U)
    (hf : multiFittingLaws room U τ ε m V) :
    ∃ η : ℝ, 0<η ∧ ∃ D : Set ActualBoundaryTwistStrip.Plane,
      IsOpen D ∧ rectangle⊆D ∧ sourceSupport η⊆D ∧ D⊆V ∧
      ∀ q∈D, affine τ ε (multiCut η m q)∈room.chart.source ∧
        room.chart (affine τ ε (multiCut η m q))∈U := by
  obtain ⟨η,hη,hstrip⟩ := multi_negative_strip room m hU hf
  let f := affine τ ε ∘ multiCut η m
  let D := V ∩ f ⁻¹' (room.chart.source ∩ room.chart ⁻¹' U)
  have hcont : Continuous f := (affine_smooth τ ε).continuous.comp (multi_cut_smooth η m).continuous
  have hopen : IsOpen D := hf.2.1.inter
    ((room.chart.continuousOn.isOpen_inter_preimage room.chart.open_source hU).preimage hcont)
  have hrect : rectangle⊆D := by
    intro q hq
    have hs := hf.2.2.2.2.1 q (hf.2.2.1 hq)
    refine ⟨hf.2.2.1 hq,?_⟩
    change affine τ ε (multiCut η m q)∈room.chart.source ∧ room.chart (affine τ ε (multiCut η m q))∈U
    rw [multi_cut_positive hη m q hq.2.1]
    exact ⟨hs.2.1,hs.2.2.2⟩
  have hsupport : sourceSupport η⊆D := by
    intro q hq
    by_cases hv : 0≤q.2
    · exact hrect ⟨⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩,⟨hv,by linarith [hq.2.2]⟩⟩
    · have hu : q.1∈Icc (0:ℝ) 1 := ⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩
      have hv0 : q.2∈Icc (-η) 0 := ⟨hq.2.1,le_of_not_ge hv⟩
      exact hstrip q.1 hu q.2 hv0 (negativeCutoff η q.2) (negativeCutoff_bounds η q.2)
  exact ⟨η,hη,D,hopen,hrect,hsupport,fun _ hq=>hq.1,fun q hq=>hq.2⟩
theorem integer_negative_extension (U : Set X) (hU : IsOpen U)
    (hc : A.arcs.leftExtension (1/2)∈U) (m : ℤ) :
    ∃ (room : NativeRoom A E W F N B) (Ui : Set X) (τ ε η : ℝ)
      (V D : Set ActualBoundaryTwistStrip.Plane),
      room.chart ActualNativeTwistRoom.center=B.beta p0 ∧ collarReadout room ∧
      IsOpen Ui ∧ B.beta p0∈Ui ∧ Ui⊆U ∧
      Disjoint Ui (B.beta '' (complexLens \ sourcePatch room.delta)) ∧
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      multiFittingLaws room Ui τ ε m V ∧
      0<η ∧ IsOpen D ∧ rectangle⊆D ∧ sourceSupport η⊆D ∧ D⊆V ∧
      ∀ q∈D, affine τ ε (multiCut η m q)∈room.chart.source ∧
        room.chart (affine τ ε (multiCut η m q))∈Ui := by
  obtain ⟨room,Ui,τ,ε,V,hcenter,hread,hUi,hp,hsub,hdis,h0,h1,ht,hder,hf⟩ :=
    selected_integer_isolated_fit (B:=B) U hU hc m
  obtain ⟨η,hη,D,hD,hrect,hK,hDV,hsource⟩ := multi_extension_domain room m hUi hf
  exact ⟨room,Ui,τ,ε,η,V,D,hcenter,hread,hUi,hp,hsub,hdis,h0,h1,ht,hder,hf,
    hη,hD,hrect,hK,hDV,hsource⟩
#print axioms integer_negative_extension
#print axioms multi_extension_domain
end Poincare4D.ActualIntegerGlobalInsertion
