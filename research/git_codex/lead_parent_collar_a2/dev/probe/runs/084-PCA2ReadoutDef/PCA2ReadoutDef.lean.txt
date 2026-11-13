import PCA2EmbMain

/-! Exact requirements of a single complex-valued readout; no existence is asserted. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ParentCollarLead
namespace PCA2

/-- Recovery of the normal coordinate, depth, and phase modulo the period. -/
def ReadoutLaw {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (R : FiniteKinkPlumbing.Space sign → ℂ × ℂ) : Prop :=
  ∀ q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε,
    (R (pieceMap C N q)).2 = q.2 ∧ (R (pieceMap C N q)).1.im = q.1.im ∧
      ∃ z : ℤ, (R (pieceMap C N q)).1.re = q.1.re + z

/-- The same R is continuous on the image of every phase window, including windows over the cut. -/
def WindowReadoutContinuous {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (R : FiniteKinkPlumbing.Space sign → ℂ × ℂ) : Prop :=
  ∀ τ : ℝ, ContinuousOn R (pieceMap C N ''
    (parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε ∩ SmoothStageLead.phaseWindow τ))

theorem readout_fundamental_inj {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (R : FiniteKinkPlumbing.Space sign → ℂ × ℂ)
    (hR : ReadoutLaw C N R) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (ht : 0 ≤ q.1.re ∧ q.1.re < 1) (ht' : 0 ≤ q'.1.re ∧ q'.1.re < 1)
    (heq : pieceMap C N q = pieceMap C N q') : q = q' := by
  obtain ⟨hζ,him,z,hre⟩ := hR q hq
  obtain ⟨hζ',him',z',hre'⟩ := hR q' hq'
  rw [← heq] at hζ' him' hre'
  have hm : ((z-z' : ℤ) : ℝ) = q'.1.re-q.1.re := by push_cast; linarith only [hre,hre']
  have hl : (-1 : ℤ) < z-z' := by
    have hl : (-1 : ℝ) < ((z-z' : ℤ) : ℝ) := by rw [hm]; linarith only [ht.2,ht'.1]
    exact_mod_cast hl
  have hu : z-z' < (1 : ℤ) := by
    have hu : ((z-z' : ℤ) : ℝ) < 1 := by rw [hm]; linarith only [ht.1,ht'.2]
    exact_mod_cast hu
  have hz : z-z' = 0 := by omega
  have hreal : q.1.re = q'.1.re := by rw [hz,Int.cast_zero] at hm; linarith only [hm]
  exact Prod.ext (Complex.ext hreal (him.symm.trans him')) (hζ.symm.trans hζ')

theorem fundamentalInjectivityProduced_of_readouts (hJ : junctionSmallTarget)
    (hR : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀),
      ∃ R : FiniteKinkPlumbing.Space sign → ℂ × ℂ,
        ReadoutLaw (chosenTube hJ sign k ε₀ hε₀).coordinates N R) : FundamentalInjectivityProduced hJ := by
  intro n sign k N ε₀ hε₀ q q' hq hq' ht ht' heq
  obtain ⟨R,hR⟩ := hR n sign k N ε₀ hε₀
  exact readout_fundamental_inj _ N R hR q q' hq hq' ht ht' heq

end PCA2
end Poincare4D.ParentCollarLead
