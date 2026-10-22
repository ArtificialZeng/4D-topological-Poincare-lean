import LinearCoveringHomotopy

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Bundle Set Function Filter Topology unitInterval
open scoped Classical
namespace Poincare4D.CompactContractibleLinearBundle

variable {B : Type*} [TopologicalSpace B] (E : B → Type*)
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace ℂ E)]
  [FiberBundle ℂ E] [VectorBundle ℝ ℂ E]

/-- Actual linear bundle transport along a homotopy from a compact Hausdorff base. -/
theorem linear_pullback_iso {B' : Type*} [TopologicalSpace B'] [CompactSpace B']
    [T2Space B'] [Nonempty B'] {f₁ f₂ : C(B',B)} (h : f₁.Homotopic f₂) :
    ∃ e : f₁ *ᵖ E ≃ₜᶠ[ℂ,ℂ] f₂ *ᵖ E, ∀ b, IsLinearMap ℝ (e b) := by
  obtain ⟨H⟩ := h
  replace ⟨H,hH₁,hH₂⟩ :
      ∃ H : C(B' × I,B), (∀ b, H (b,0)=f₁ b) ∧ (∀ b, H (b,1)=f₂ b) := by
    exact ⟨.comp H .prodSwap,by simp,by simp⟩
  letI (b : B' × I) : AddCommGroup ((H *ᵖ E) b) := inferInstanceAs (AddCommGroup (E (H b)))
  obtain ⟨e,he⟩ := linear_covering_homotopy (H *ᵖ E)
  let e₀ : ((ContinuousMap.prodMk (.id B') (.const B' 0)) *ᵖ (H *ᵖ E)) ≃ₜᶠ[ℂ,ℂ]
      ((ContinuousMap.prodMk (.id B') (.const B' 0)) *ᵖ
        ((ContinuousMap.prodMap (.id B') (.const I 1)) *ᵖ (H *ᵖ E))) :=
    e.pullbackCongr (e := Homeomorph.refl (B' × I)) (.prodMk (.id B') (.const B' 0))
    (.prodMk (.id B') (.const B' 0)) (.refl B') (by simp)
  have he₀ : ∀ b, IsLinearMap ℝ (e₀ b) := by
    intro b
    change IsLinearMap ℝ (e (b,0))
    exact he (b,0)
  have : CompTriple (Equiv.refl B').symm (Equiv.refl B') (Equiv.refl B') := ⟨by simp⟩
  have : CompTriple (Equiv.refl B') (Equiv.refl B') (Equiv.refl B') := ⟨by simp⟩
  let e₁ := (ContinuousBundleIso.pullbackPullbackIso (F := ℂ) (E := E)
    H (.prodMk (.id B') (.const B' 0))).symm.trans e₀
    |>.trans (ContinuousBundleIso.pullbackPullbackIso _ _)
    |>.trans (ContinuousBundleIso.pullbackPullbackIso _ _)
  have he₁ : ∀ b, IsLinearMap ℝ (e₁ b) := by
    intro b
    change IsLinearMap ℝ (e (b,0))
    exact he (b,0)
  have hleft : H.comp (.prodMk (.id B') (.const B' 0)) = f₁ := by
    ext b; exact hH₁ b
  have hright : H.comp ((ContinuousMap.prodMap (.id B') (.const I 1)).comp
      (.prodMk (.id B') (.const B' 0))) = f₂ := by
    ext b; exact hH₂ b
  subst f₁
  subst f₂
  exact ⟨e₁,he₁⟩

end Poincare4D.CompactContractibleLinearBundle
