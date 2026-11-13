import IdealAmbientCore
import AnnularSaturation
noncomputable section
set_option autoImplicit false
open Set
open Poincare4D.IdealDesign Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel
open Poincare4D.BingShrinking.Whitehead (Ambient)
namespace Review
-- Equality of composite fibres is the needed direction for descending saturation.
theorem factor_saturation {X Y Z : Type} (f : X → Y) (g : Y → Z)
    (hf : Function.Surjective f) (S : Set X)
    (h : ∀ x y, g (f x) = g (f y) → (x ∈ S ↔ y ∈ S)) :
    f ⁻¹' (f '' S) = S ∧ g ⁻¹' (g '' (f '' S)) = f '' S := by
  constructor
  · ext x
    constructor
    · rintro ⟨y, hy, he⟩
      exact (h y x (congrArg g he)).mp hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  · ext u
    constructor
    · rintro ⟨v, ⟨y, hy, hyv⟩, hgu⟩
      obtain ⟨x, rfl⟩ := hf u
      refine ⟨x, ?_, rfl⟩
      exact (h y x (by rw [hyv, hgu])).mp hy
    · intro hu
      exact ⟨u, hu, rfl⟩

theorem core_composite_saturation {P : List Bool → Set (List Step)}
    {θ : List Bool → List Step → ℝ × ℝ → ℝ}
    (M : AlphaCoreModel P θ) (hA : AdmissibleDesign P θ) (x y : ↥coreK)
    (he : M.F x = M.F y) :
    ((x : Ambient) ∈ annularDomain ↔ (y : Ambient) ∈ annularDomain) := by
  have hA_saved := hA
  obtain ⟨hP, hn, ρ, ε, κ, W, hρ, hF, _⟩ := hA
  exact ambientMinusRel_annular_iff hA_saved ((M.fibres hP hn hρ hF x y).mp he)

-- Geometric meaning of D_K, including the spatial boundary.
theorem core_annular (x : Ambient) :
    x ∈ annularDomain ∩ coreK ↔ 0 < x.2.1 ∧ x.2.1 < 1 ∧ ‖x.2.2‖ ≤ 3 := by
  constructor
  · intro hx
    exact ⟨hx.1.1, hx.1.2.1, hx.2.2⟩
  · rintro ⟨ht, ht', hw⟩
    exact ⟨⟨ht, ht', by linarith⟩, ⟨⟨by linarith, by linarith⟩, hw⟩⟩
#print axioms Review.factor_saturation
#print axioms Review.core_composite_saturation
end Review
