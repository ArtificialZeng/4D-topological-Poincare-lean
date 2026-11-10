import IdealStepThreeTarget
import IdealHoleCone
import StarLikeSubtype

/-!
# Step 3 for a path design: reduction to the three comparison statements (CONDITIONAL)

`idealStepThree_reduce : idealHoleETarget → idealHoleCTarget → idealHoleMTarget → idealStepThreeTarget`.

This is a conditional statement: its three hypotheses ((E′), (C′), (M); leaves H4, H6, H8 of `SPEC.md`) are NOT
proved by this module. With quotients `qc`, `qm` of the core by `𝒢_c` and `𝒢_mod` (they exist by
`idealHoleCone_holds`), `Θ = a'⁻¹ ≫ b' : Xm ≃ₜ X₂` carries the image of the hole in `Xm` onto the hole image in
the Step 2 quotient, and star-like charts pass through homeomorphisms (`starLikeSubtype_holds`).
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking (restrictPiece StarLikeChart)
open Poincare4D.BingShrinking.Whitehead (Ambient)
open Poincare4D.StarLikeSubtype (starLikeSubtype_holds)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- The hole image is the image of the hole of the core under the composite of Steps 1 and 2. -/
theorem holeImage_eq {Q : Type} [MetricSpace Q] (f : Ambient → Q) {X₂ : Type} (α₂ : ↥(f '' coreK) → X₂)
    (e : List Bool) (p : List Step) :
    holeImage f α₂ e p = (fun x : ↥coreK => α₂ (restrictPiece f coreK x)) '' holeSet e p := by
  ext y
  constructor
  · rintro ⟨u, ⟨X, hX, hXu⟩, rfl⟩
    have hXK : X ∈ coreK := coreU_subset_coreK (closedHole_subset_coreU e p hX)
    refine ⟨⟨X, hXK⟩, hX, ?_⟩
    show α₂ (restrictPiece f coreK ⟨X, hXK⟩) = α₂ u
    congr 1
    exact Subtype.ext hXu
  · rintro ⟨x, hx, rfl⟩
    exact ⟨restrictPiece f coreK x, ⟨x, hx, rfl⟩, rfl⟩

/-- **Step 3 from (E′), (C′), (M)** (conditional reduction). -/
theorem idealStepThree_reduce (hE : idealHoleETarget) (hC : idealHoleCTarget) (hM : idealHoleMTarget) :
    idealStepThreeTarget := by
  intro P hP hne ρ ε κ W θ hρ hF hsep Q _ f hf X₂ _ α₂ hα₂ e p hp
  obtain ⟨-, hcone⟩ := idealHoleCone_holds
  obtain ⟨-, -, -, -, ⟨Λ₁, hΛ₁, hmod⟩, ⟨Xc, hXc, qc, hqc⟩⟩ := hcone P hP hne ρ ε κ W θ hρ hF e p hp
  obtain ⟨Λ₂, hΛ₂, hC'⟩ := hC P hP hne ρ ε κ W θ hρ hF e p hp
  obtain ⟨Λ₃, hΛ₃, hM'⟩ := hM P hP hne ρ ε κ W θ hρ hF e p hp
  set Λ := min Λ₁ (min Λ₂ Λ₃) with hΛ
  have hΛ1 : 1 < Λ := lt_min hΛ₁ (lt_min hΛ₂ hΛ₃)
  set lam₁ := (1 + Λ) / 2 with hlam
  have h1 : 1 < lam₁ := by rw [hlam]; linarith
  have h2 : lam₁ < Λ := by rw [hlam]; linarith
  obtain ⟨-, -, -, -, -, -, ⟨Xm, hXm, qm, hqm⟩⟩ := hmod lam₁ h1 (h2.trans_le (min_le_left _ _))
  obtain ⟨a', ha'⟩ := hC' lam₁ h1 (h2.trans_le ((min_le_right _ _).trans (min_le_left _ _))) qc hqc qm hqm
  obtain ⟨c⟩ := hM' lam₁ h1 (h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))) qm hqm
  obtain ⟨b', hb'⟩ := hE P hP hne ρ ε κ W θ hρ hF hsep e p hp f hf α₂ hα₂ qc hqc
  have himg : (a'.symm.trans b') '' (qm '' holeSet e p) = holeImage f α₂ e p := by
    rw [holeImage_eq, ← ha']
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      show α₂ (restrictPiece f coreK x) = b' (a'.symm (a' (qc x)))
      rw [Homeomorph.symm_apply_apply, hb' x hx]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨a' (qc x), ⟨qc x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      show b' (a'.symm (a' (qc x))) = α₂ (restrictPiece f coreK x)
      rw [Homeomorph.symm_apply_apply, hb' x hx]
  rw [← himg]
  exact starLikeSubtype_holds.2 (a'.symm.trans b') ⟨c⟩

end Poincare4D.IdealDesign
