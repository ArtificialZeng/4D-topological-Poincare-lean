import FiniteMasterJointSmooth

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteNativePatchFamily
open ManifoldRelativeImmersion CoreReembedding.WhitneyGeneralPosition

/-- All actual intermediate ordered folds and all future chart constraints
hold on ONE common open parameter neighborhood. -/
theorem finiteNativePatchFamilyTarget_holds : finiteNativePatchFamilyTarget := by
  intro n X _ _ _ _ d hd e ρ hρ K hK hsupp _hbound hchart
  refine ⟨fun x=>congrFun (ordered_zero e ρ d (List.finRange n)) x,?_,?_⟩
  · intro v x hx
    apply ordered_fixed e ρ d (List.finRange n) v x
    intro i hi
    exact hx (mem_iUnion.mpr ⟨i,hi⟩)
  · have H (k : Fin (n+1)) :
        ∃V : Set (Parameters n),IsOpen V ∧ (0:Parameters n)∈V ∧
          ContMDiffOn (JointModel n) JFour ∞ (uncurry (prefixFamily e ρ d k.val)) (V ×ˢ univ) ∧
          (∀v∈V,∀j,MapsTo (prefixFamily e ρ d k.val v) (K j) (e j).source) ∧
          ∀v∈V,∀j x,prefixFamily e ρ d k.val v x∈(e j).source →
            e j (prefixFamily e ρ d k.val v x)-ρ j x • v j∈(e j).target := by
      obtain ⟨U,hUo,h0U,hf⟩ := exists_ordered_joint_smooth e ρ d hd hρ K hK hsupp hchart
        ((List.finRange n).take k.val)
      exact exists_finite_family_control e ρ d hρ K hK hsupp hchart
        (prefixFamily e ρ d k.val) U hUo h0U hf
        (fun x=>congrFun (ordered_zero e ρ d ((List.finRange n).take k.val)) x)
    choose V hVo h0V hsm hfuture htarget using H
    let W : Set (Parameters n) := ⋂k,V k
    refine ⟨W,isOpen_iInter_of_finite hVo,mem_iInter.mpr h0V,?_,?_,?_⟩
    · intro k
      exact (hsm k).mono (prod_mono (iInter_subset V k) subset_rfl)
    · intro v hv k j
      exact hfuture k v (mem_iInter.mp hv k) j
    · intro v hv i x hx
      exact htarget i.castSucc v (mem_iInter.mp hv i.castSucc) i x hx

end Poincare4D.FiniteNativePatchFamily
