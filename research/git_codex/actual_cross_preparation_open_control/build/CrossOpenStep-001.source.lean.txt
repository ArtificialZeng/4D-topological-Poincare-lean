import CrossOpenTarget
import FixedSheetFiniteChoiceMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCrossPreparationOpenControl
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion ActualGenericMasterStability ActualProtectedDiskReplacement
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
open FiniteNativePatchFamily ActualFiniteSelfTransversality ActualFixedSheetFiniteChoice
open ActualMixedMasterStability

/-- Compact-open control for arbitrary parameter spaces, not just the old
single ambient vector. It applies directly to Parameters n without a restriction
on where B lies in the original source. -/
lemma eventually_compact_open_constraint_parameters
    {P Z X : Type} [TopologicalSpace P] [TopologicalSpace Z] [TopologicalSpace X]
    (F : P → Z → X) (p : P) (B : Set Z) (hB : IsCompact B)
    (O : Set X) (hO : IsOpen O)
    (hF : ∀ z∈B, ContinuousAt (uncurry F) (p,z))
    (h0 : MapsTo (F p) B O) : ∀ᶠ v in 𝓝 p, MapsTo (F v) B O := by
  apply hB.eventually_forall_of_forall_eventually
  intro z hz
  exact (hF z hz).eventually (hO.mem_nhds (h0 hz))

/-- One actual finite family and one parameter simultaneously give mixed
transversality and preserve the original disk's generic and boundary data. -/
theorem fixedSheetRetainingOpenControlTarget_holds : fixedSheetRetainingOpenControlTarget := by
  classical
  intro X _ _ _ _ κ _ old t d g hold hd hg S C U A B O hS hC hCS hCU hU hA hAS himm hint htrans htriple hclean hreg hB hO hdBO
  obtain ⟨n,center,data,_hcenters,_hcover,hR,_hno,hinit⟩ :=
    fixedSheetFiniteCoverTarget_holds X d g hd hg C U hC hU
      (fun q hq => ⟨hCU hq.1.1,hint q.1 (hCS hq.1.1)⟩)
  let e := fun i => (data i).chart
  let ρ := fun i => (data i).bump
  let K := fun i => (data i).pairCore
  let f := masterFamily e ρ d
  let R := mixedResidual C K
  have hbound : ∀ i z, ‖ρ i z‖ ≤ 1 := by
    intro i z
    rw [Real.norm_of_nonneg ((data i).bump_bounds z).1]
    exact ((data i).bump_bounds z).2
  obtain ⟨η,hη,ε,hε,hjoint,hcontrols⟩ :=
    genericMasterStabilityTarget_holds X n d hd e ρ
      (fun i => (data i).smooth_bump.contDiff)
      (fun i => (data i).sourceBuffer) (fun i => (data i).compact_sourceBuffer)
      (fun i => (data i).support_subset_source) hbound (fun i => (data i).chart_safe)
      S hS himm hint htrans htriple
  have hj : ContMDiffOn (JointModel n) JFour ∞ (uncurry f) (ball 0 η ×ˢ univ) := by
    have h := hjoint ⟨n,Nat.lt_succ_self n⟩
    change ContMDiffOn (JointModel n) JFour ∞ (uncurry (prefixFamily e ρ d n)) _ at h
    rw [prefix_length] at h
    exact h
  have hzero : f 0 = d := ordered_zero e ρ d (List.finRange n)
  have hopen : ∀ᶠ v : Parameters n in 𝓝 0, MapsTo (f v) B O := by
    apply eventually_compact_open_constraint_parameters f 0 B hB O hO
    · intro z _
      exact (hj.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨by simpa only [mem_ball,dist_self] using hη,mem_univ z⟩)).continuousAt
    · rw [hzero]
      exact hdBO
  obtain ⟨θO,hθO,hopenθO⟩ := Metric.eventually_nhds_iff.mp hopen
  have hc (z : ℂ) (_hz : z ∈ S) : ContinuousAt (uncurry f) (0,z) :=
    (hj.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨by simpa only [mem_ball,dist_self] using hη,mem_univ z⟩)).continuousAt
  have hclean0 : ∀ x∈A, ∀ y∈S, f 0 x=f 0 y → x=y := by
    rw [hzero]
    exact hclean
  obtain ⟨θb,hθb,hθbη,hcleanθb⟩ := boundary_clean_common_ball f A S hA hS hAS hc hclean0
    η ε hη hε (fun v hv => (hcontrols v hv).2.2.2.2.1)
  have hkeep : ∀ᶠ v : Parameters n in 𝓝 0,
      ∀ i∈t, NativeMixedSurjectiveOn (f v) (old i) (C ×ˢ univ) := by
    apply (Filter.eventually_all_finset t).mpr
    intro i hi
    obtain ⟨δ,hδ,_hδη,hgood⟩ := finite_master_mixed_stability_ball n X d (old i)
      e ρ C hC (hold i) η hη hj (hreg i hi)
    filter_upwards [Metric.ball_mem_nhds (0 : Parameters n) hδ] with v hv
    exact hgood v (by simpa only [mem_ball,dist_zero_right] using hv)
  obtain ⟨θm,hθm,hkeepθm⟩ := Metric.eventually_nhds_iff.mp hkeep
  let θ := min (min θb θm) θO
  have hθ : 0<θ := lt_min (lt_min hθb hθm) hθO
  have hθ_to_b : θ≤θb := (min_le_left _ _).trans (min_le_left _ _)
  have hθ_to_m : θ≤θm := (min_le_left _ _).trans (min_le_right _ _)
  have hθη : θ≤η := hθ_to_b.trans hθbη
  have hcleanθ (v : Parameters n) (hv : ‖v‖<θ) :=
    hcleanθb v (hv.trans_le hθ_to_b)
  have hsmall (v : Parameters n) (hv : ‖v‖ < θ) : ‖v‖ < η :=
    lt_of_lt_of_le hv hθη
  have hsmooth (v : Parameters n) (hv : ‖v‖<θ) : ContMDiff IPlane JFour ∞ (f v) :=
    master_slice_smooth e ρ d η hj v (hsmall v hv)
  have hrank (v : Parameters n) (hv : ‖v‖<θ) :
      ∀ z∈S, Injective (mfderiv IPlane JFour (f v) z) := (hcontrols v (hsmall v hv)).1
  have hchart (v : Parameters n) (hv : ‖v‖<θ) (j : Fin n) :
      MapsTo (f v) (data j).sourceBuffer (e j).source := by
    have h := (hcontrols v (hsmall v hv)).2.2.2.2.2 ⟨n,Nat.lt_succ_self n⟩ j
    change MapsTo (prefixFamily e ρ d n v) (data j).sourceBuffer (e j).source at h
    rw [prefix_length] at h
    exact h
  obtain ⟨v,hv,hselected⟩ := fixedSheetFiniteChoiceTarget_holds X n d g hg
    S U hS center data θ hθ R hR hinit hsmooth hrank hchart
  let β := f v
  have hβ : ContMDiff IPlane JFour ∞ β := hsmooth v hv
  have hall : NativeMixedSurjectiveOn β g (C ×ˢ univ) := by
    intro q hq heq
    apply hselected q _ heq
    by_cases hp : q∈⋃ i,interior (K i)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      exact Or.inr (mem_iUnion.mpr ⟨i,interior_subset hi⟩)
    · exact Or.inl ⟨hq,hp⟩
  let D := ⋃ i,tsupport (ρ i)
  have hD : IsCompact D := by
    apply isCompact_iUnion
    intro i
    exact (data i).compact_support
  have hDU : D⊆U := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact (data i).support_permitted hi
  have hfixed : ∀ w z, z∉D → f w z=d z := by
    intro w z hz
    exact ordered_fixed e ρ d (List.finRange n) w z
      (fun i hi => hz (mem_iUnion.mpr ⟨i,hi⟩))
  have hrel : RelativeReplacement d β U :=
    family_relative_replacement f d η hj (fun z => congrFun hzero z)
      D U hD hDU hfixed v (hsmall v hv)
  have hp := hcontrols v (hsmall v hv)
  refine ⟨β,hβ,hrank v hv,hp.2.1,hp.2.2.1,hp.2.2.2.1,hcleanθ v hv,hrel,hall,?_,?_⟩
  · exact hkeepθm (by simpa only [dist_zero_right] using hv.trans_le hθ_to_m)
  · exact hopenθO (by simpa only [dist_zero_right] using hv.trans_le (min_le_right (min θb θm) θO))

#print axioms fixedSheetRetainingOpenControlTarget_holds
end Poincare4D.ActualCrossPreparationOpenControl
