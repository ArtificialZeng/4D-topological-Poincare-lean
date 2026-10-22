import FiniteTransverseChoice
import MasterRelativeReplacement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteSelfTransversality
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualRelativePairCover ActualLocalPairTransversality FiniteNativePatchFamily
open CoreReembedding.WhitneyGeneralPosition

/-- Original actual map → one noncircular finite family → one common
separation scale → actual finite Sard selection → genuine global relative
self-transversality and finite actual pair geometry. -/
theorem finiteSelfTransversalityTarget_holds : finiteSelfTransversalityTarget := by
  intro X _ _ _ _ d hd S U hS hU himm hint hprotected
  obtain ⟨n,center,data,_hcenters,hcover⟩ :=
    exists_indexed_original_pair_data d hd S U hS hU himm hint hprotected
  let e := fun i => nativeInteriorChart (d (center i).1)
  let ρ := fun i => (data i).bump
  let A := fun i => (data i).pairCore
  let B := fun i => (data i).sourceBuffer
  let f := masterFamily e ρ d
  obtain ⟨η,hη,ε,hε,hjoint,hcontrols⟩ := exists_original_master_ball
    d hd S U hS himm hint center data
  have hj : ContMDiffOn (JointModel n) JFour ∞ (uncurry f) (ball 0 η ×ˢ univ) := by
    have h := hjoint ⟨n,Nat.lt_succ_self n⟩
    change ContMDiffOn (JointModel n) JFour ∞ (uncurry (prefixFamily e ρ d n)) _ at h
    rw [prefix_length] at h
    exact h
  have hsmooth (v : Parameters n) (hv : ‖v‖<η) : ContMDiff IPlane JFour ∞ (f v) :=
    master_slice_smooth e ρ d η hj v hv
  have hrank (v : Parameters n) (hv : ‖v‖<η) :
      ∀ z∈S, Injective (mfderiv IPlane JFour (f v) z) := (hcontrols v hv).1
  have hchart (v : Parameters n) (hv : ‖v‖<η) (j : Fin n) :
      MapsTo (f v) (B j) (e j).source := by
    have h := (hcontrols v hv).2.2.2 ⟨n,Nat.lt_succ_self n⟩ j
    change MapsTo (prefixFamily e ρ d n v) (B j) (e j).source at h
    rw [prefix_length] at h
    exact h
  let R := residualPairRegion S ε A
  have hR : IsCompact R := residualPairRegion_compact S hS ε A
  have hinit : NativePairSurjectiveOn d R := original_residual_surjective d S A hcover ε hε
  obtain ⟨v,hv,htrans⟩ := exists_finite_transverse_master_parameter
    d S U hS center data η hη R hR hinit hsmooth hrank hchart
  let β := f v
  have hβ : ContMDiff IPlane JFour ∞ β := hsmooth v hv
  have hβrank : ∀ z∈S, Injective (mfderiv IPlane JFour β z) := hrank v hv
  have hβint : ∀ z∈S, JFour.IsInteriorPoint (β z) := (hcontrols v hv).2.1
  have hsep : ∀ x∈S, ∀ y∈S, dist x y<ε → β x=β y → x=y := (hcontrols v hv).2.2.1
  change NativePairSurjectiveOn β (processedPairRegion R A n) at htrans
  rw [processedPairRegion_length] at htrans
  have hres : NativePairSurjectiveOn β R := pair_surjective_mono β htrans (fun _ h=>Or.inl h)
  have hcores (i : Fin n) : NativePairSurjectiveOn β (A i) :=
    pair_surjective_mono β htrans (fun p hp=>Or.inr (mem_iUnion.mpr ⟨i,hp⟩))
  have hall := finite_self_pairs_of_residual_and_cores β hβ S hS hβrank hβint A ε hε hsep hres hcores
  let C := ⋃ i,tsupport (ρ i)
  have hC : IsCompact C := by
    apply isCompact_iUnion
    intro i
    exact (data i).compact_support
  have hCU : C⊆U := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact (data i).support_permitted hi
  have hzero : ∀ z, f 0 z=d z := fun z => congrFun (ordered_zero e ρ d (List.finRange n)) z
  have hfixed : ∀ w z, z∉C → f w z=d z := by
    intro w z hz
    exact ordered_fixed e ρ d (List.finRange n) w z
      (fun i hi=>hz (mem_iUnion.mpr ⟨i,hi⟩))
  have hrel : RelativeReplacement d β U :=
    family_relative_replacement f d η hj hzero C U hC hCU hfixed v hv
  exact ⟨β,hβ,hβrank,hβint,hrel,hall⟩

#print axioms finiteSelfTransversalityTarget_holds
end Poincare4D.ActualFiniteSelfTransversality
