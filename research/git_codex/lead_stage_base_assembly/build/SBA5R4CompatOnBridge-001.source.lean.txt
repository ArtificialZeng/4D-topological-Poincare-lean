import SBA5R4BoundaryReduction
noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R4
open SmoothStageLead
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)
open ThreeStageSmoothAtlas (compatOn)

theorem compatOn_to_contDiffOn {X : Type*} {S T : Set Ambient}
    (c : S → X) (d : T → X) (hc : compatOn c d) (V : Set E4)
    (F : E4 → Ambient) (G : Ambient → E4) (f : E4 → E4)
    (hF : ∀ y ∈ V, ContDiffAt ℝ ∞ F y)
    (hG : ∀ q : T, ContDiffAt ℝ ∞ G q.val)
    (hrep : ∀ y ∈ V, ∃ p : S, ∃ q : T,
      F y = p.val ∧ c p = d q ∧ f y = G q.val) : ContDiffOn ℝ ∞ f V := by
  obtain ⟨t,ht,he⟩ := hc
  let U := {p : Ambient | ∃ hp : p ∈ S, c ⟨p,hp⟩ ∈ range d}
  have hmap : MapsTo F V U := by
    intro y hy
    obtain ⟨p,q,hp,hpq,_⟩ := hrep y hy
    rw [hp]
    exact ⟨p.property,q,hpq.symm⟩
  have heq : ∀ y ∈ V, f y = G (t (F y)) := by
    intro y hy
    obtain ⟨p,q,hp,hpq,hf⟩ := hrep y hy
    rw [hp,← he p q hpq]
    exact hf
  have hs : ContDiffOn ℝ ∞ (fun y => G (t (F y))) V := by
    intro y hy
    obtain ⟨p,q,hp,hpq,_⟩ := hrep y hy
    have hinner := (ht (F y) (hmap hy)).comp y (hF y hy).contDiffWithinAt hmap
    have hg : ContDiffAt ℝ ∞ G (t (F y)) := by rw [hp,← he p q hpq]; exact hG q
    exact hg.comp_contDiffWithinAt y hinner
  exact hs.congr heq

theorem compatOn_to_groupoid {X : Type*} [TopologicalSpace X]
    (e f : OpenPartialHomeomorph X H4) {S T : Set Ambient}
    (c : S → X) (d : T → X) (hc : compatOn c d) (hd : compatOn d c)
    (F F' : E4 → Ambient) (G G' : Ambient → E4)
    (hF : ∀ y ∈ (𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ f).source ∩ range (𝓡∂ 4), ContDiffAt ℝ ∞ F y)
    (hF' : ∀ y ∈ (𝓡∂ 4).symm ⁻¹' (f.symm ≫ₕ e).source ∩ range (𝓡∂ 4), ContDiffAt ℝ ∞ F' y)
    (hG : ∀ q : T, ContDiffAt ℝ ∞ G q.val) (hG' : ∀ p : S, ContDiffAt ℝ ∞ G' p.val)
    (hrep : ∀ y ∈ (𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ f).source ∩ range (𝓡∂ 4),
      ∃ p : S, ∃ q : T, F y = p.val ∧ c p = d q ∧
        ((𝓡∂ 4) ∘ (e.symm ≫ₕ f) ∘ (𝓡∂ 4).symm) y = G q.val)
    (hrep' : ∀ y ∈ (𝓡∂ 4).symm ⁻¹' (f.symm ≫ₕ e).source ∩ range (𝓡∂ 4),
      ∃ q : T, ∃ p : S, F' y = q.val ∧ d q = c p ∧
        ((𝓡∂ 4) ∘ (f.symm ≫ₕ e) ∘ (𝓡∂ 4).symm) y = G' p.val) : Compat e f := by
  apply mem_groupoid_of_pregroupoid.mpr
  refine ⟨compatOn_to_contDiffOn c d hc _ F G _ hF hG hrep,?_⟩
  have h := compatOn_to_contDiffOn d c hd _ F' G' _ hF' hG' hrep'
  change ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (e.symm ≫ₕ f).symm ∘ (𝓡∂ 4).symm)
    ((𝓡∂ 4).symm ⁻¹' (e.symm ≫ₕ f).target ∩ range (𝓡∂ 4))
  rw [← OpenPartialHomeomorph.symm_source,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm]
  exact h
end Poincare4D.SBA5.R4
