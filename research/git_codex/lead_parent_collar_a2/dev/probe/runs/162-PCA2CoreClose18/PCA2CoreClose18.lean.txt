import PCA2CoreApproach18
import PCA2AnnularOpen18
import PCA2CoreBarrier10
import PCA2InjFinal2

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas

private theorem strict_cone_phase_fundamental {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    {ε₀ : ℝ} (T : PreparedTube sign k ε₀) (j : Bool) (x : ℂ × ℂ)
    (hl : 0 < jSide j*(x.1.re-jTau j))
    (hu : jSide j*(x.1.re-jTau j) < T.coordinates.η) :
    0 ≤ x.1.re ∧ x.1.re < 1 := by
  have hη := T.coordinates.η_small
  cases j <;> simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul] at hl hu <;>
    constructor <;> linarith

/-- The actual zero-depth annulus is separated from the local-interior core.
The only inputs beyond the prepared tube are the two known noncore suppliers. -/
theorem coreConeInteriorCase_of_noncore_suppliers (hγ : OutsideGammaInjective)
    {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (hL : ConeLocalRemainingCase T N) :
    CoreConeInteriorCase T N := by
  intro j q r hq hr hc ht _ hann hpos hsmall
  obtain ⟨S,hrS,hopen,hS⟩ := annular_cone_open_image T N j r hr hann hpos hsmall
  let A : Set (ℂ × ℂ) := {p | ParentCond T p ∧
    (0 ≤ p.1.re ∧ p.1.re < 1) ∧ ¬CoreCond sign k p}
  let C : Set (ℂ × ℂ) := {p | ParentCond T p ∧ p.1.re = q.1.re ∧ p.1.im < 0 ∧
    ‖p.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k}
  have hSA : S ⊆ A := by
    intro x hx
    obtain ⟨hp,ha,hl,hu⟩ := hS x hx
    exact ⟨hp,strict_cone_phase_fundamental T j x hl hu,fun h => (not_le.mpr ha) h.2⟩
  have hCA : C ⊆ A := by
    intro x hx
    rcases hx with ⟨hp,he,hn,_⟩
    exact ⟨hp,⟨by rw [he]; exact ht.1.le,by rw [he]; linarith [ht.2]⟩,fun h => hn.ne h.1⟩
  have hd : Disjoint S C := by
    rw [disjoint_left]
    intro x hx hx'
    exact ((hS x hx).2.1.not_ge) hx'.2.2.2
  have hi : InjOn (pieceMap T.coordinates N) A := by
    intro x hx y hy he
    exact noncore_fundamental_inj hγ T N hL x y hx.1 hy.1 hx.2.2 hy.2.2 hx.2.1 hy.2.1 he
  exact core_ne_open_annular_image (pieceMap T.coordinates N) A S C hSA hCA hd hi hopen q r
    (core_mem_closure_negative_column T N q hq hc ht) hrS

theorem coreConeInteriorProduced_of_noncore_suppliers (hJ : junctionSmallTarget)
    (hγ : OutsideGammaInjective)
    (hL : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀),
      ConeLocalRemainingCase (chosenTube hJ sign k ε₀ hε₀) N) :
    CoreConeInteriorProduced hJ := by
  intro n sign k N ε₀ hε₀
  exact coreConeInteriorCase_of_noncore_suppliers hγ (chosenTube hJ sign k ε₀ hε₀) N
    (hL n sign k N ε₀ hε₀)

theorem fundamentalInjectivityProduced_of_noncore_suppliers (hJ : junctionSmallTarget)
    (hγ : OutsideGammaInjective)
    (hL : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀),
      ConeLocalRemainingCase (chosenTube hJ sign k ε₀ hε₀) N) :
    FundamentalInjectivityProduced hJ :=
  fundamentalInjectivityProduced_of_gamma_coneLocal_coreInterior hJ hγ hL
    (coreConeInteriorProduced_of_noncore_suppliers hJ hγ hL)

end Poincare4D.ParentCollarLead.PCA2
