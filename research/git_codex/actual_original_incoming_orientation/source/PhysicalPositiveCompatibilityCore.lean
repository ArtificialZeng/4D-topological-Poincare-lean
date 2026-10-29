import IncomingPositiveCompatibilityTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Filter Topology
open scoped ContDiff
open GlobalSelfPlumbing (Ambient)

/-- Exact local physical formulas glue to a positive physical transition on an OPEN overlap. -/
theorem positiveCompatOn_of_local {S₁ S₂ : Set Ambient} {X : Type*} {f : S₁ → X} {g : S₂ → X}
    (ho : IsOpen {p | ∃ hp : p ∈ S₁, f ⟨p,hp⟩ ∈ range g})
    (h : ∀ (p : S₁) (q : S₂), f p = g q → ∃ φ : Ambient → Ambient,
      ContDiffAt ℝ ∞ φ p ∧ 0 < LinearMap.det (fderiv ℝ φ p).toLinearMap ∧
      ∀ᶠ p' in 𝓝 (p : Ambient), ∀ (hp' : p' ∈ S₁) (q' : S₂),
        f ⟨p',hp'⟩ = g q' → (q' : Ambient) = φ p') : positiveCompatOn f g := by
  let P : Ambient → Ambient → Prop := fun p q => ∃ hp : p ∈ S₁, ∃ hq : q ∈ S₂, f ⟨p,hp⟩ = g ⟨q,hq⟩
  let τ : Ambient → Ambient := fun p => Classical.epsilon (P p)
  have hτ : ∀ (p : S₁) (q : S₂), f p = g q → (q : Ambient) = τ p := by
    intro p q hpq
    obtain ⟨φ,_,_,hev⟩ := h p q hpq
    have h0 := hev.self_of_nhds
    obtain ⟨hp,hq,he⟩ := Classical.epsilon_spec (p := P p) ⟨q,p.2,q.2,hpq⟩
    exact (h0 p.2 q hpq).trans (h0 hp ⟨_,hq⟩ he).symm
  have hG : ∀ p ∈ {p | ∃ hp : p ∈ S₁, f ⟨p,hp⟩ ∈ range g},
      ContDiffAt ℝ ∞ τ p ∧ 0 < LinearMap.det (fderiv ℝ τ p).toLinearMap := by
    rintro p hp
    obtain ⟨hps,q,hpq⟩ := hp
    obtain ⟨φ,hφ,hpos,hev⟩ := h ⟨p,hps⟩ q hpq.symm
    have heq : τ =ᶠ[𝓝 p] φ := by
      filter_upwards [ho.mem_nhds ⟨hps,q,hpq⟩,hev] with p' hp' hv
      obtain ⟨hs,q',hq'⟩ := hp'
      exact (hτ ⟨p',hs⟩ q' hq'.symm).symm.trans (hv hs q' hq'.symm)
    refine ⟨hφ.congr_of_eventuallyEq heq,?_⟩
    rwa [heq.fderiv_eq]
  exact ⟨τ,fun p hp => (hG p hp).1.contDiffWithinAt,hτ,fun p hp => (hG p hp).2⟩

/-- An actual open source and open-embedding target chart give an ordinary OPEN overlap. -/
theorem isOpen_physical_overlap {S₁ S₂ : Set Ambient} {X : Type*} [TopologicalSpace X]
    {f : S₁ → X} {g : S₂ → X} (hS₁ : IsOpen S₁) (hf : Continuous f) (hg : IsOpenEmbedding g) :
    IsOpen {p | ∃ hp : p ∈ S₁, f ⟨p,hp⟩ ∈ range g} := by
  have heq : {p | ∃ hp : p ∈ S₁, f ⟨p,hp⟩ ∈ range g} = Subtype.val '' (f ⁻¹' range g) := by
    ext p
    constructor
    · rintro ⟨hp,hg⟩
      exact ⟨⟨p,hp⟩,hg,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.2,hp⟩
  rw [heq]
  exact hS₁.isOpenMap_subtype_val _ (hg.isOpen_range.preimage hf)

theorem positiveCompatOn_of_pointwise {S₁ S₂ : Set Ambient} {X : Type*} {f : S₁ → X} {g : S₂ → X}
    (τ : Ambient → Ambient)
    (h : ∀ (p : S₁) (q : S₂), f p = g q →
      ContDiffAt ℝ ∞ τ p ∧ (q : Ambient) = τ p ∧ 0 < LinearMap.det (fderiv ℝ τ p).toLinearMap) :
    positiveCompatOn f g := by
  refine ⟨τ,?_,fun p q he => (h p q he).2.1,?_⟩
  · rintro p ⟨hp,q,he⟩
    exact (h ⟨p,hp⟩ q he.symm).1.contDiffWithinAt
  · rintro p ⟨hp,q,he⟩
    exact (h ⟨p,hp⟩ q he.symm).2.2

theorem positiveCompatOn_of_empty {S₁ S₂ : Set Ambient} {X : Type*} {f : S₁ → X} {g : S₂ → X}
    (h : ∀ (p : S₁) (q : S₂), f p = g q → False) : positiveCompatOn f g := by
  refine positiveCompatOn_of_pointwise id ?_
  intro p q he
  exact (h p q he).elim

/-- Ordinary chain rule for the full real determinant, used only for physical coordinate compositions. -/
theorem physical_comp_det_positive (F G : Ambient → Ambient) (q : Ambient)
    (hF : DifferentiableAt ℝ F q) (hG : DifferentiableAt ℝ G (F q))
    (hpF : 0 < LinearMap.det (fderiv ℝ F q).toLinearMap)
    (hpG : 0 < LinearMap.det (fderiv ℝ G (F q)).toLinearMap) :
    0 < LinearMap.det (fderiv ℝ (G ∘ F) q).toLinearMap := by
  rw [fderiv_comp q hG hF]
  change 0 < LinearMap.det ((fderiv ℝ G (F q)).toLinearMap.comp (fderiv ℝ F q).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos hpG hpF

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.positiveCompatOn_of_local
#print axioms Poincare4D.ActualOriginalIncomingOrientation.isOpen_physical_overlap
#print axioms Poincare4D.ActualOriginalIncomingOrientation.physical_comp_det_positive
