import SphereFiniteAvoidance

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped unitInterval

namespace Poincare4D.CleanSphereArcs
universe u
open ActualWhitneyCircle

/-- Produce one whole arc on the original sphere image, meeting the finite
specified ambient set only at its permitted endpoints. -/
theorem exists_one_sheet_arc {V : Type u} [TopologicalSpace V]
    (f : C(SphereTwo,V)) (hf : Injective f) (K : Set V) (hK : K.Finite)
    (x y : V) (hx : x ∈ range f) (hy : y ∈ range f) (hxy : x ≠ y) :
    ∃ α : C(unitInterval,V), Injective α ∧ α 0 = x ∧ α 1 = y ∧
      (∀ t, α t ∈ range f) ∧ (∀ t, α t ∈ K → α t = x ∨ α t = y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  let F : Set SphereTwo := f ⁻¹' (K \ {x,y})
  have hF : F.Finite := hK.sdiff.preimage hf.injOn
  have haf : a ∉ F := by
    intro h
    apply h.2
    rw [ha]
    exact Or.inl rfl
  have hbf : b ∉ F := by
    intro h
    apply h.2
    rw [hb]
    exact Or.inr rfl
  have hab : a ≠ b := by
    intro he
    apply hxy
    rw [←ha,←hb,he]
  obtain ⟨γ,hinj,hzero,hone,havoid⟩ := sphereFiniteAvoidanceTarget_holds F hF a b hab haf hbf
  let α : C(unitInterval,V) := f.comp γ
  have hα0 : α 0 = x := by change f (γ 0) = x; rw [hzero,ha]
  have hα1 : α 1 = y := by change f (γ 1) = y; rw [hone,hb]
  refine ⟨α,hf.comp hinj,hα0,hα1,(fun t => ⟨γ t,rfl⟩),?_⟩
  intro t ht
  have hmem : α t ∈ ({x,y} : Set V) := by
    by_contra hn
    exact havoid t ⟨ht,hn⟩
  exact hmem

/-- Exact paired-sheet raw Target. The actual finite intersection is used
to choose both source arcs; no clean-arc success input is retained. -/
theorem cleanSphereSheetArcsTarget_holds : cleanSphereSheetArcsTarget.{u} := by
  intro V _ _ f g hf hg hfinite x y hx hy hxy
  obtain ⟨α,hαinj,hα0,hα1,hαrange,hαcommon⟩ :=
    exists_one_sheet_arc f hf _ hfinite x y hx.1 hy.1 hxy
  obtain ⟨β,hβinj,hβ0,hβ1,hβrange,hβcommon⟩ :=
    exists_one_sheet_arc g hg _ hfinite x y hx.2 hy.2 hxy
  have hcross : ∀ s t, α s = β t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
    intro s t he
    have hi : α s ∈ range f ∩ range g := ⟨hαrange s,he.symm ▸ hβrange t⟩
    rcases hαcommon s hi with h|h
    · exact Or.inl ⟨hαinj (h.trans hα0.symm),hβinj ((he.symm.trans h).trans hβ0.symm)⟩
    · exact Or.inr ⟨hαinj (h.trans hα1.symm),hβinj ((he.symm.trans h).trans hβ1.symm)⟩
  let A : CleanArcPair V :=
    ⟨α,β,hαinj,hβinj,hα0.trans hβ0.symm,hα1.trans hβ1.symm,hcross⟩
  refine ⟨A,hα0,hα1,hβ0,hβ1,hαrange,hβrange,?_,?_⟩
  · intro t ht0 ht1 hi
    rcases hαcommon t hi with h|h
    · exact ht0 (hαinj (h.trans hα0.symm))
    · exact ht1 (hαinj (h.trans hα1.symm))
  · intro t ht0 ht1 hi
    rcases hβcommon t hi with h|h
    · exact ht0 (hβinj (h.trans hβ0.symm))
    · exact ht1 (hβinj (h.trans hβ1.symm))

end Poincare4D.CleanSphereArcs
