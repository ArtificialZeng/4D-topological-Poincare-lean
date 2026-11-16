import PCA2CoreReduce10
import PCA2Noncore10

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas

/-- Quantified only over the preparation actually selected by this construction. -/
def CoreConeInteriorProduced (hJ : junctionSmallTarget) : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀),
    CoreConeInteriorCase (chosenTube hJ sign k ε₀ hε₀) N

/-- Conditional assembly with the single still-open assigned subcase explicit.
This does not claim the requested two-outsourced-input producer. -/
theorem fundamentalInjectivityProduced_of_gamma_coneLocal_coreInterior (hJ : junctionSmallTarget)
    (hγ : OutsideGammaInjective)
    (hL : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀),
      ConeLocalRemainingCase (chosenTube hJ sign k ε₀ hε₀) N)
    (hC : CoreConeInteriorProduced hJ) : FundamentalInjectivityProduced hJ := by
  apply fundamentalInjectivityProduced_of_remaining_cases hJ
  exact {
    core_other := fun n sign k N ε₀ hε₀ =>
      coreOther_of_interior hγ (chosenTube hJ sign k ε₀ hε₀) N (hC n sign k N ε₀ hε₀)
    cone_local := hL
    cone_far := fun _ sign k N ε₀ hε₀ => coneFarOutsideCase_holds (chosenTube hJ sign k ε₀ hε₀) N
    outside := fun _ sign k N ε₀ hε₀ => outsideDiagonal_of_gamma hγ (chosenTube hJ sign k ε₀ hε₀) N }

theorem coreConeInteriorProduced_of_fundamental (hJ : junctionSmallTarget)
    (hI : FundamentalInjectivityProduced hJ) : CoreConeInteriorProduced hJ := by
  intro n sign k N ε₀ hε₀ j q r hq hr hc ht hz hann hpos hsmall he
  let T := chosenTube hJ sign k ε₀ hε₀
  have htr : 0 ≤ r.1.re ∧ r.1.re < 1 := by
    have hη := T.coordinates.η_small
    change jSide j*(r.1.re-jTau j) < T.coordinates.η at hsmall
    cases j <;> simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul] at hpos hsmall <;>
      constructor <;> linarith
  have heq := hI n sign k N ε₀ hε₀ q r hq hr ⟨ht.1.le,by linarith [ht.2]⟩ htr he
  have hnorm := hc.2
  rw [heq] at hnorm
  exact (not_le.mpr hann) hnorm

/-- With the two outsourced inputs fixed, the remaining gap is exactly the named
local-core/interior-cone annulus statement; it is not silently assumed away. -/
theorem fundamentalInjectivityProduced_iff_coreInterior (hJ : junctionSmallTarget)
    (hγ : OutsideGammaInjective)
    (hL : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀),
      ConeLocalRemainingCase (chosenTube hJ sign k ε₀ hε₀) N) :
    FundamentalInjectivityProduced hJ ↔ CoreConeInteriorProduced hJ :=
  ⟨coreConeInteriorProduced_of_fundamental hJ,
    fundamentalInjectivityProduced_of_gamma_coneLocal_coreInterior hJ hγ hL⟩

end Poincare4D.ParentCollarLead.PCA2
