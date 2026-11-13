import SBA5R4JunctionInverse
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open ParentCollarLead ThreeStageSmoothAtlas
open SmoothStageLead
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem parent_width_lt_cutoff (P : ParentCollarR2 sign k N) : P.ε < P.η₀ := by
  have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
  have hk : 0 < P.κ := lt_of_lt_of_le (P.lam_profile.2.2.1 _ (lt_add_one _)) (P.lam_profile.2.2.2.2 _)
  linarith [P.cone_fits]

theorem parent_regular (P : ParentCollarR2 sign k N) {q : ℂ × ℂ}
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) :
    0 < regDepth P.lam (-q.1.im) q.2 := by
  apply regDepth_pos P.lam_profile (p := toCollar q)
  rcases hq.2 with h | h
  · exact Or.inl (neg_pos.mpr h)
  · exact Or.inr h

theorem parent_in_regRegion (P : ParentCollarR2 sign k N) {q : ℂ × ℂ}
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) :
    toCollar q ∈ regRegion (ExplicitFiniteGeneratorTubes.radius sign k) (1/16) := by
  refine ⟨?_,?_⟩
  · change |q.2.im| < 1/16
    exact (Complex.abs_im_le_norm q.2).trans_lt (hq.1.2.1.trans_le P.ε_small)
  · rcases hq.2 with h | h
    · exact Or.inl (neg_pos.mpr h)
    · exact Or.inr h

theorem parent_in_junctionBox (P : ParentCollarR2 sign k N) {ρ : ℝ}
    (hρ : ExplicitFiniteGeneratorTubes.radius sign k + P.ε < ρ)
    {q : ℂ × ℂ} (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (j : Bool) (hphase : |q.1.re-jTau j| < P.η₀) :
    q ∈ jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) ρ P.η₀ :=
  ⟨hphase,hq.1.1.trans (parent_width_lt_cutoff P),hq.1.2.1.trans hρ,hq.2⟩

theorem parent_cone_inverse (P : ParentCollarR2 sign k N) (hP : ParentJunctionCertified P) :
    ∀ j q, q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      |q.1.re-jTau j| < P.η₀ →
      ∃ e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
        (e : (ℂ × ℂ) → ℂ × ℂ) = jPolarR2 (sign k) j P.lam P.η₀ ∧ q ∈ e.source ∧
        ContDiffAt ℝ ∞ (e.symm : (ℂ × ℂ) → ℂ × ℂ)
          (jPolarR2 (sign k) j P.lam P.η₀ q) := by
  obtain ⟨ρ,hρ,_,h⟩ := certified_junction_local_inverse P hP
  intro j q hq hphase
  exact h j q (parent_in_junctionBox P hρ hq j hphase) (RevPC.parentPiece_im hq)
end Poincare4D.SBA5.R4
