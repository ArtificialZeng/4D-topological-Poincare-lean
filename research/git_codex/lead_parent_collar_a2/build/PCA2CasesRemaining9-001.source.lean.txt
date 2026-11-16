import PCA2NearOutside9
import PCA2CoreCase9
import PCA2ConeLocalTest
import PCA2OutsideCase9

/-! The remaining case families, quantified only over the actual chosen preparations below. -/
noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas

abbrev CoreCond {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (q : ℂ × ℂ) : Prop :=
  q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k

abbrev ParentCond {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (q : ℂ × ℂ) : Prop :=
  q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε

abbrev LocalCond {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (q : ℂ × ℂ) : Prop := T.coordinates.η ≤ q.1.re ∧ q.1.re ≤ 1/2-T.coordinates.η

abbrev ConeCond {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ) : Prop :=
  0 ≤ jSide j*(q.1.re-jTau j) ∧ jSide j*(q.1.re-jTau j) < T.coordinates.η

def CoreOtherCase {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) : Prop :=
  ∀ q q' : ℂ × ℂ, ParentCond T q → ParentCond T q' →
    (0 ≤ q.1.re ∧ q.1.re < 1) → (0 ≤ q'.1.re ∧ q'.1.re < 1) →
    CoreCond sign k q → ¬CoreCond sign k q' → ¬LocalCond T q' →
    pieceMap T.coordinates N q ≠ pieceMap T.coordinates N q'

def ConeLocalRemainingCase {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) : Prop :=
  ∀ (j : Bool) (q q' : ℂ × ℂ), ParentCond T q → ParentCond T q' →
    ¬CoreCond sign k q → ¬CoreCond sign k q' → ConeCond T j q → LocalCond T q' →
    (sign k = true ∨ jWeightR j T.coordinates.lam q ≠ 0) →
    pieceMap T.coordinates N q ≠ pieceMap T.coordinates N q'

def ConeFarOutsideCase {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) : Prop :=
  ∀ (j : Bool) (q q' : ℂ × ℂ), ParentCond T q → ParentCond T q' →
    ¬CoreCond sign k q → ¬CoreCond sign k q' → ConeCond T j q →
    q'.1.re ∈ Ioo (1/2 : ℝ) 1 → T.coordinates.η ≤ |(q'-jLift j).1.re-jTau j| →
    pieceMap T.coordinates N q ≠ pieceMap T.coordinates N q'

def OutsideDiagonalCase {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) : Prop :=
  ∀ q q' : ℂ × ℂ, ParentCond T q → ParentCond T q' →
    ¬CoreCond sign k q → ¬CoreCond sign k q' →
    q.1.re ∈ Ioo (1/2 : ℝ) 1 → q'.1.re ∈ Ioo (1/2 : ℝ) 1 →
    pieceMap T.coordinates N q = pieceMap T.coordinates N q' → q = q'

theorem outsideDiagonal_of_gamma (hγ : OutsideGammaInjective)
    {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) : OutsideDiagonalCase T N := by
  intro q q' hq hq' hc hc' ht ht' he
  exact outside_piece_inj_of_gamma hγ T.coordinates N q q' hq hq'
    (parent_noncore_depth T.coordinates q hq hc) (parent_noncore_depth T.coordinates q' hq' hc')
    ⟨ht.1.le,ht.2.le⟩ ⟨ht'.1.le,ht'.2.le⟩ he

/-- No quantification over arbitrary preparations: each field is instantiated only at chosenTube. -/
structure RemainingInjectionCases (hJ : junctionSmallTarget) : Prop where
  core_other : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀),
    CoreOtherCase (chosenTube hJ sign k ε₀ hε₀) N
  cone_local : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀),
    ConeLocalRemainingCase (chosenTube hJ sign k ε₀ hε₀) N
  cone_far : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀),
    ConeFarOutsideCase (chosenTube hJ sign k ε₀ hε₀) N
  outside : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀),
    OutsideDiagonalCase (chosenTube hJ sign k ε₀ hε₀) N

end Poincare4D.ParentCollarLead.PCA2
