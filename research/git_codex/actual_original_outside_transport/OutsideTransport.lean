import OutsideTransportTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalOutsideTransport
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient

/-- The same reflection is used in source and normal coordinates. -/
def reflected (ψ : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph.trans ψ

theorem reflected_apply (ψ : ℂ ≃ₜ ℂ) (z : ℂ) : reflected ψ z = ψ (star z) := rfl

theorem conjugation_closedBall (a : ℝ) :
    Complex.conjCLE '' closedBall (0:ℂ) a = closedBall 0 a := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    apply mem_closedBall_zero_iff.mpr
    change ‖star w‖ ≤ a
    simpa only [norm_star] using (mem_closedBall_zero_iff.mp hw)
  · intro hz
    refine ⟨star z, ?_, ?_⟩
    · simpa only [mem_closedBall_zero_iff, norm_star] using hz
    · simp

theorem reflected_closedBall (ψ : ℂ ≃ₜ ℂ) (a A : ℝ)
    (h : ψ '' closedBall (0:ℂ) a = closedBall 0 A) :
    reflected ψ '' closedBall (0:ℂ) a = closedBall 0 A := by
  calc
    reflected ψ '' closedBall (0:ℂ) a = ψ '' (Complex.conjCLE '' closedBall (0:ℂ) a) := by
      rw [Set.image_image]
      rfl
    _ = closedBall 0 A := by rw [conjugation_closedBall, h]

theorem reflected_zero (ψ : ℂ ≃ₜ ℂ) (h : ψ 0 = 0) : reflected ψ 0 = 0 := by
  simpa only [reflected_apply, star_zero] using h

theorem reflected_conj (ψ : ℂ ≃ₜ ℂ)
    (h : ∀ z, ψ (Complex.conjCLE z) = Complex.conjCLE (ψ z)) :
    ∀ z, reflected ψ (Complex.conjCLE z) = Complex.conjCLE (reflected ψ z) := by
  intro z
  change ψ (star (star z)) = star (ψ (star z))
  change ∀ z, ψ (star z) = star (ψ z) at h
  exact h (star z)

theorem reflected_sphere (ψ : ℂ ≃ₜ ℂ) (a A : ℝ)
    (h : ∀ z, ‖z‖ = a → ψ z = (A/a) • z) :
    ∀ z, ‖z‖ = a → reflected ψ z = (A/a) • star z := by
  intro z hz
  exact h (star z) (by simpa only [norm_star] using hz)

/-- Both complete port squares, including the entire closed normal rim. -/
theorem outsideTransportTarget_holds : outsideTransportTarget := by
  intro X _ _ _ _ d S P G n κ a r ha h B hBmap χ hA hB hχ hroom
  let N := setTransport χ (closedBall (0:ℂ) (r/2))
    (closedBall 0 GlobalSelfPlumbing.normalRadius) hB
  let U := sphereTransport χ a GlobalSelfPlumbing.portRadius hA
  let O : Outside G a r ≃ₜ FiniteKinkPorts.Outside n := B.prodCongr N
  let E : Label P ≃ FiniteKinkPorts.Label n := κ.prodCongr (Equiv.refl Bool)
  let F := U.prodCongr N
  let f : Trace P a r → FiniteKinkPorts.Trace n := Sigma.map E (fun _ => F)
  have hf : IsHomeomorph f := IsHomeomorph.sigmaMap E.bijective (fun _ => F.isHomeomorph)
  let T : Trace P a r ≃ₜ FiniteKinkPorts.Trace n := hf.homeomorph
  refine ⟨O,T,?_,?_,?_⟩
  · intro p
    exact ⟨rfl,rfl⟩
  · intro i side u w
    rfl
  · rintro ⟨⟨i,side⟩,u,w⟩
    apply Prod.ext
    · apply Subtype.ext
      change (B (outsidePort G ha (⟨(i,side),(u,w)⟩ : Trace P a r)).1).val =
        FiniteKinkPorts.center (κ i,side) + χ u.val
      rw [hBmap]
      have hu : ‖u.val‖ = a := mem_sphere_zero_iff_norm.mp u.property
      rw [hχ u.val hu]
      exact hroom i side u.val hu.le
    · rfl

#print axioms outsideTransportTarget_holds
#print axioms reflected_closedBall
#print axioms reflected_conj
end Poincare4D.ActualOriginalOutsideTransport
