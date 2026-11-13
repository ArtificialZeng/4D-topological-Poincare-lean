import SBA5R4ParentModels
import Mathlib.Algebra.Field.Periodic
noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.SBA5.R4
open ParentCollarLead ThreeStageSmoothAtlas SmoothStageLead
open GlobalSelfPlumbing (Ambient)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

def normalizeParentPhase (q : Ambient) : Ambient :=
  (⟨q.1.re - (Int.floor q.1.re : ℝ), q.1.im⟩,q.2)

theorem normalizeParentPhase_mem (δ ε : ℝ) (q : Ambient) :
    normalizeParentPhase q ∈ parentPiece δ ε ↔ q ∈ parentPiece δ ε := Iff.rfl

theorem normalizeParentPhase_range (q : Ambient) : (normalizeParentPhase q).1.re ∈ Ico (0 : ℝ) 1 := by
  exact ⟨Int.fract_nonneg q.1.re,Int.fract_lt_one q.1.re⟩

theorem normalizeParentPhase_map (P : ParentCollarR2 sign k N) {q : Ambient}
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) :
    P.G (normalizeParentPhase q) = P.G q := by
  have hi := RevPC.parentPiece_im hq
  have hm (t : ℝ) : ((⟨t,q.1.im⟩ : ℂ),q.2) ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) P.ε :=
    ⟨hq.1,hi⟩
  have hper : Function.Periodic (fun t : ℝ => P.G ((⟨t,q.1.im⟩ : ℂ),q.2)) 1 := by
    intro t
    have he : ((⟨t+1,q.1.im⟩ : ℂ),q.2) = ((⟨t,q.1.im⟩ : ℂ)+1,q.2) := by
      apply Prod.ext
      · apply Complex.ext <;> simp
      · rfl
    change P.G ((⟨t+1,q.1.im⟩ : ℂ),q.2) = P.G ((⟨t,q.1.im⟩ : ℂ),q.2)
    rw [he]
    exact P.periodic ((⟨t,q.1.im⟩ : ℂ),q.2) (hm t)
  simpa only [normalizeParentPhase,mul_one] using hper.sub_int_mul_eq (x := q.1.re) (Int.floor q.1.re)

theorem parent_phase_cases (P : ParentCollarR2 sign k N) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (P.η₀ ≤ t ∧ t ≤ 1/2-P.η₀) ∨ t ∈ Icc (1/2 : ℝ) 1 ∨
      ∃ j : Bool, 0 ≤ jSide j * (t-jTau j) ∧ jSide j * (t-jTau j) < P.η₀ := by
  by_cases hout : (1/2 : ℝ) ≤ t
  · exact Or.inr (Or.inl ⟨hout,ht.2.le⟩)
  by_cases hleft : t < P.η₀
  · right; right
    exact ⟨false,by simpa [jSide,jTau] using ht.1,by simpa [jSide,jTau] using hleft⟩
  by_cases hright : 1/2-P.η₀ < t
  · right; right
    refine ⟨true,?_,?_⟩ <;> simp only [jSide,jTau,ite_true] <;> linarith
  · left
    exact ⟨le_of_not_gt hleft,le_of_not_gt hright⟩

theorem normalized_parent_representatives (P : ParentCollarR2 sign k N) {q : Ambient}
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) :
    ∃ q' : Ambient, q' ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε ∧
      P.G q' = P.G q ∧ q'.1.im = q.1.im ∧ q'.2 = q.2 ∧
      ((P.η₀ ≤ q'.1.re ∧ q'.1.re ≤ 1/2-P.η₀) ∨ q'.1.re ∈ Icc (1/2 : ℝ) 1 ∨
        ∃ j : Bool, 0 ≤ jSide j * (q'.1.re-jTau j) ∧ jSide j * (q'.1.re-jTau j) < P.η₀) := by
  exact ⟨normalizeParentPhase q,(normalizeParentPhase_mem _ _ _).mpr hq,
    normalizeParentPhase_map P hq,rfl,rfl,parent_phase_cases P (normalizeParentPhase_range q)⟩
end Poincare4D.SBA5.R4
