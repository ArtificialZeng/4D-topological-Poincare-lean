import BoxCP3Target
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoxCP3Transfer
open Set Topology Geometric23Cancellation StandardPair

theorem body_subset_whole : Body ⊆ Whole := by
  intro p hp
  rcases hp with (hb | h2) | h3
  · exact Or.inl (Or.inl hb.1)
  · exact Or.inl (Or.inr h2)
  · exact Or.inr h3

theorem body_bounds {p : Pt} (hp : p ∈ Body) :
    ‖p.1.1‖ ≤ 2 ∧ ‖p.1.2‖ ≤ 2 := by
  rcases hp with (hb | h2) | h3
  · exact hb.2
  · rcases h2 with ⟨h0, _, ha, hc⟩
    exact ⟨by linarith, by linarith⟩
  · rcases h3 with ⟨h0, ha, hc⟩
    exact ⟨by linarith, by linarith⟩

def restrictProduct (h : Whole ≃ₜ slab Base)
    (hbase : ∀ p : Whole, (h p).val.1 = p.val.1) : Body ≃ₜ Box where
  toFun p := ⟨h ⟨p.val,body_subset_whole p.property⟩,
    (h ⟨p.val,body_subset_whole p.property⟩).property,
    by simpa only [hbase] using body_bounds p.property⟩
  invFun p := ⟨h.symm ⟨p.val,p.property.1⟩, by
    have hb : (h.symm ⟨p.val,p.property.1⟩).val.1 = p.val.1 := by
      simpa only [Homeomorph.apply_symm_apply] using
        (hbase (h.symm ⟨p.val,p.property.1⟩)).symm
    rcases (h.symm ⟨p.val,p.property.1⟩).property with (hs | h2) | h3
    · exact Or.inl (Or.inl ⟨hs, by simpa only [hb] using p.property.2⟩)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3⟩
  left_inv p := by
    apply Subtype.ext
    exact congrArg (fun q : Whole => (q : Pt))
      (h.symm_apply_apply ⟨p.val, body_subset_whole p.property⟩)
  right_inv p := by
    apply Subtype.ext
    exact congrArg (fun q : slab Base => (q : Pt))
      (h.apply_symm_apply ⟨p.val, p.property.1⟩)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem restrictProduct_val (h : Whole ≃ₜ slab Base)
    (hb : ∀ p : Whole, (h p).val.1 = p.val.1) (p : Body) :
    (restrictProduct h hb p).val = (h ⟨p.val,body_subset_whole p.property⟩).val := rfl

theorem boxCP3Target_holds : boxCP3Target := by
  obtain ⟨_, _, h, _, _, _, hb, hl, ho, hs⟩ := ReferencePair.cp3Target_holds
  refine ⟨h, hb, hl, ho, restrictProduct h hb, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; exact ⟨body_subset_whole p.property,rfl⟩
  · intro p; exact hb _
  · intro p hp; exact hl _ hp
  · intro p hp; exact ho _ hp
  · intro p hp
    apply ho
    by_contra hn
    have hz := hs p.val.1 hn
    rcases hp with hp | hp
    · exact (not_lt_of_ge hp) hz.1
    · exact (not_lt_of_ge hp) hz.2

#print axioms boxCP3Target_holds
end Poincare4D.ActualBoxCP3Transfer
