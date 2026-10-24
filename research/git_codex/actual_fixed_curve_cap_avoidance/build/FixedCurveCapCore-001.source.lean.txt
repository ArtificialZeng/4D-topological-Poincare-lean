import FixedCurveChoice

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedCurveCapAvoidance
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFiniteTripleExclusion ActualGenericMasterStability ActualProtectedDiskReplacement
open CoreReembedding.WhitneyGeneralPosition FiniteNativePatchFamily ActualFiniteSelfTransversality
open ActualFiniteProtectedCurveAvoidance ActualProtectedCurveAvoidance
open ActualCrossPreparationOpenControl

/-- One finite native master and one actual Sard-selected parameter avoid all
fixed target curves and retain every original cap invariant simultaneously. -/
theorem fixedCurveCapAvoidanceTarget_holds : fixedCurveCapAvoidanceTarget := by
  classical
  intro X _ _ _ _ κ _ c K d hc hK hd S U A B O hS hU hA hAS himm hint htrans htriple hclean hfixed hB hO hdBO
  let E : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let cf : Fin (Fintype.card κ) → ℝ → X := fun i => c (E.symm i)
  let Kf : Fin (Fintype.card κ) → Set ℝ := fun i => K (E.symm i)
  have hcf : ∀ i,ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (cf i) := fun i => hc (E.symm i)
  have hKf : ∀ i,IsCompact (Kf i) := fun i => hK (E.symm i)
  have hfixedf : ∀ i,∀ z∈S\U,∀ t∈Kf i,d z≠cf i t := fun i => hfixed (E.symm i)
  obtain ⟨n,D,_hcenters,hcover⟩ := exists_finite_fixed_curve_cover d hd S U hS hU hint cf hcf Kf hKf hfixedf
  let e := fixedCurveMasterCharts D
  let ρ := fixedCurveMasterBumps D
  let C := fixedCurveMasterBuffers D
  let label := fun j => (D j).curveIndex
  let cores := fun j => (D j).data.core
  let f := masterFamily e ρ d
  have hρ : ∀ j,ContDiff ℝ ∞ (ρ j) := fun j => (D j).data.smooth
  have hC : ∀ j,IsCompact (C j) := fun j => (D j).data.compact_source
  have hsupp : ∀ j,tsupport (ρ j)⊆C j := fun j => (D j).data.support_buffer
  have hbound : ∀ j z,‖ρ j z‖≤1 := by
    intro j z
    change ‖(D j).data.bump z‖≤1
    rw [Real.norm_of_nonneg ((D j).data.bounds z).1]
    exact ((D j).data.bounds z).2
  have hchart : ∀ j,MapsTo d (C j) (e j).source := fun j => (D j).data.source_safe
  obtain ⟨η,hη,ε,hε,hprefix,hcontrols⟩ := genericMasterStabilityTarget_holds X n d hd
    e ρ hρ C hC hsupp hbound hchart S hS himm hint htrans htriple
  have hj : ContMDiffOn (JointModel n) JFour ∞ (uncurry f) (ball 0 η ×ˢ univ) := by
    have h := hprefix ⟨n,Nat.lt_succ_self n⟩
    change ContMDiffOn (JointModel n) JFour ∞ (uncurry (prefixFamily e ρ d n)) _ at h
    rw [prefix_length] at h
    exact h
  have hzero : f 0=d := ordered_zero e ρ d (List.finRange n)
  have hopen : ∀ᶠ v : Parameters n in 𝓝 0,MapsTo (f v) B O := by
    apply eventually_compact_open_constraint_parameters f 0 B hB O hO
    · intro z _
      exact (hj.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨by simpa only [mem_ball,dist_self] using hη,mem_univ z⟩)).continuousAt
    · rw [hzero]
      exact hdBO
  obtain ⟨θO,hθO,hopenθO⟩ := Metric.eventually_nhds_iff.mp hopen
  have hj0 (z : ℂ) (_hz : z∈S) : ContinuousAt (uncurry f) (0,z) :=
    (hj.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨by simpa only [mem_ball,dist_self] using hη,mem_univ z⟩)).continuousAt
  have hclean0 : ∀ x∈A,∀ y∈S,f 0 x=f 0 y → x=y := by
    rw [hzero]
    exact hclean
  obtain ⟨θb,hθb,hθbη,hcleanθb⟩ := boundary_clean_common_ball f A S hA hS hAS hj0 hclean0
    η ε hη hε (fun v hv => (hcontrols v hv).2.2.2.2.1)
  let θ := min θb θO
  have hθ : 0<θ := lt_min hθb hθO
  have hθη : θ≤η := (min_le_left _ _).trans hθbη
  have hjθ : ContMDiffOn (JointModel n) JFour ∞ (uncurry f) (ball 0 θ ×ˢ univ) :=
    hj.mono (prod_mono (ball_subset_ball hθη) Subset.rfl)
  have hcurrentChart : ∀ v : Parameters n,‖v‖<θ → ∀ j,
      MapsTo (f v) (D j).data.sourceBuffer (D j).data.chart.source := by
    intro v hv j
    have h := (hcontrols v (hv.trans_le hθη)).2.2.2.2.2 ⟨n,Nat.lt_succ_self n⟩ j
    change MapsTo (prefixFamily e ρ d n v) (C j) (e j).source at h
    rw [prefix_length] at h
    exact h
  let R := fixedResidualRegion Kf S label cores
  have hR : ∀ i,IsCompact (R i) := fixedResidualRegion_compact Kf hKf S hS label cores
  have hinit : ∀ i,FixedCurveFreeOn d (cf i) (R i) :=
    fixed_original_residual_free d cf Kf S label cores hcover
  obtain ⟨v,hv,hfree⟩ := exists_finite_fixed_curve_clean_master_parameter d cf hcf U D θ hθ R hR
    hinit hjθ hcurrentChart
  let β := f v
  have hvη : ‖v‖<η := hv.trans_le hθη
  have hβ : ContMDiff IPlane JFour ∞ β := master_slice_smooth e ρ d η hj v hvη
  have hfull : ∀ i,FixedCurveFreeOn β (cf i) (Kf i ×ˢ S) := by
    intro i q hq
    apply hfree i q
    by_cases hcovered : q∈curveCoreCover label cores i
    · obtain ⟨j,hji,hjcore⟩ := mem_iUnion.mp hcovered
      exact Or.inr (mem_iUnion.mpr ⟨j,hji,j.isLt,interior_subset hjcore⟩)
    · exact Or.inl ⟨hq,hcovered⟩
  have hdisjoint : ∀ i,Disjoint (β '' S) (cf i '' Kf i) := by
    intro i
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨t,ht,heq⟩
    exact hfull i (t,z) ⟨ht,hz⟩ heq
  let support := ⋃ j,tsupport (ρ j)
  have hsupport : IsCompact support := isCompact_iUnion (fun j => (D j).data.compact_support)
  have hsupportU : support⊆U := iUnion_subset (fun j => (D j).data.support_permitted)
  have hfixedMaster : ∀ p z,z∉support → f p z=d z := by
    intro p z hz
    exact ordered_fixed e ρ d (List.finRange n) p z (fun j hj => hz (mem_iUnion.mpr ⟨j,hj⟩))
  have hrel : RelativeReplacement d β U := family_relative_replacement f d η hj
    (fun z => congrFun hzero z) support U hsupport hsupportU hfixedMaster v hvη
  have hp := hcontrols v hvη
  refine ⟨β,hβ,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,
    hcleanθb v (hv.trans_le (min_le_left _ _)),hrel,?_,?_⟩
  · intro i
    have h := hdisjoint (E i)
    simpa only [cf,Kf,E.symm_apply_apply] using h
  · exact hopenθO (by simpa only [dist_zero_right] using hv.trans_le (min_le_right θb θO))

end Poincare4D.ActualFixedCurveCapAvoidance
#print axioms Poincare4D.ActualFixedCurveCapAvoidance.fixedCurveCapAvoidanceTarget_holds
