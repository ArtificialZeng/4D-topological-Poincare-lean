import SingleDiskClearingCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold
namespace Poincare4D.ActualSingleDiskRegularClearing
open ManifoldArcRealization.FiniteFamilyDiskClearing

/-- A genuine regular clearing of one disk, obtained from the existing
noncompact finite-family theorem with the literal index type Unit. -/
theorem singleDiskRegularClearingTarget_holds : singleDiskRegularClearingTarget := by
  intro V _ _ _ H' M _ _ _ _ J _ _ _ H N _ _ _ _ I hdim metric
    δ hδcont E hE hδ hδimm hδunique q hq hqE f hf P hP
  have hfamily : FamilyPosition (I:=I) (J:=J) f (fun _ : Unit => δ)
      (fun _ : Unit => E) (fun _ : Unit => q) :=
    singleton_family_position f δ E q hf
  have hqother : ∀ i : Unit, δ q ∉ otherDisks (fun _ : Unit => δ) i := by
    intro i
    rw [singleton_otherDisks]
    exact fun h => h
  have hPfamily : ∀ x ∈ P, f x ∈ boundaries (fun _ : Unit => δ) := by
    intro x hx
    rw [singleton_boundaries]
    exact hP hx
  obtain ⟨g, hg, hclear, hH, hfix, hagree, hregular⟩ :=
    ManifoldArcRealization.Noncompact.FiniteFamilyDiskClearing.exists_finite_family_regular_clearing
      (I:=I) (J:=J) (ι:=Unit) hdim metric
      (fun _ : Unit => δ) (fun _ => hδcont)
      (fun _ : Unit => E) (fun _ => hE) (fun _ => hδ)
      (fun _ => hδimm) (fun _ => hδunique) (singleton_cross δ)
      (fun _ : Unit => q) (fun _ => hq) (fun _ => hqE) hqother
      f hf.smooth hf.immersion hf.proper hfamily P hPfamily
  exact ⟨g, hg.position (), hclear (), hH, hfix, hagree, hregular⟩

end Poincare4D.ActualSingleDiskRegularClearing
#print axioms Poincare4D.ActualSingleDiskRegularClearing.singleDiskRegularClearingTarget_holds
