import UnitComplementCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitSourceComplementRetraction
open Set Function Filter Metric Topology
open scoped Classical
lemma unitSourceComparisonExtensionTarget_holds : unitSourceComparisonExtensionTarget := by
  intro P hrect hside Y _ U0 g hg hU
  obtain ⟨R,hR,hfix⟩ := unitSourceComplementRetractionTarget_holds P hrect hside
  let r : UnitDisk → ℂ := fun z=>(R z).val.val
  have hr : Continuous r := continuous_subtype_val.comp (continuous_subtype_val.comp hR)
  have hmem : ∀ z : UnitDisk,r z∈unchanged P := fun z=>⟨(R z).val.property,(R z).property⟩
  have hgr : Continuous (fun z : UnitDisk=>g (r z)) :=
    hg.comp_continuous hr (fun z=>hU (hmem z))
  let f : ℂ → Y := fun z=>if hz : z∈UnitDisk then g (r ⟨z,hz⟩) else g z
  refine ⟨f,?_,?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact hgr.congr (fun z=>by
      change g (r z)=(if h : z.val∈UnitDisk then g (r ⟨z.val,h⟩) else g z.val)
      rw [dite_eq_left z.property])
  · intro z hz
    have hh := congrArg (fun p : UnitComplement P=>p.val.val)
      (hfix ⟨⟨z,hz.1⟩,hz.2⟩)
    change (if h : z∈UnitDisk then g (r ⟨z,h⟩) else g z)=g z
    rw [dite_eq_left hz.1]
    exact congrArg g hh
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨r ⟨z,hz⟩,hmem ⟨z,hz⟩,?_⟩
    change g (r ⟨z,hz⟩)=(if h : z∈UnitDisk then g (r ⟨z,h⟩) else g z)
    rw [dite_eq_left hz]
end Poincare4D.ActualUnitSourceComplementRetraction
#print axioms Poincare4D.ActualUnitSourceComplementRetraction.unitSourceComparisonExtensionTarget_holds
