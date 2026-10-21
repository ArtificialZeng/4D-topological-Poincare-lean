import ActualPantsConnectors

/-! Faithful light source port of the ACTUAL round-hole set/circle definitions
and elementary membership proof from reference Seifert/Blocks.lean:52--91.
No formal presentation, surface classification or boundary relation is input.
Original full source SHA256: 0c551187a25fe217d00250c305592ad739d5aa4118c76452672211cf262edd99. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ComplexConjugate
namespace Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants
def planarCenter (k : ℕ) (j : Fin k) : ℝ :=
  if k = 2 then 0 else if j.val = 1 then 3 / 2 else if j.val = 2 then -(3 / 2) else 0

def planarRadius {k : ℕ} (j : Fin k) : ℝ := if j.val = 0 then 3 else 1 / 2

def planarModel (k : ℕ) : Set ℂ :=
  {z | ‖z‖ ≤ 3 ∧ ∀ j : Fin k, j.val ≠ 0 → 1 / 2 ≤ ‖z - planarCenter k j‖}

def planarCircleMap (k : ℕ) (j : Fin k) (t : Circle) : ℂ :=
  planarCenter k j + planarRadius j * (if j.val = 0 then (t : ℂ) else conj (t : ℂ))

theorem planarModel_one : planarModel 1 = closedBall 0 3 := by
  ext z
  simp [planarModel]

theorem norm_planarCircleMap_sub (k : ℕ) (j : Fin k) (t : Circle) :
    ‖planarCircleMap k j t - planarCenter k j‖ = planarRadius j := by
  unfold planarCircleMap planarRadius
  rw [add_sub_cancel_left, norm_mul]
  split_ifs <;> simp

theorem planarCircleMap_mem_planarModel {k : ℕ} (hk : k ≤ 3) (j : Fin k) (t : Circle) :
    planarCircleMap k j t ∈ planarModel k := by
  have hz := norm_planarCircleMap_sub k j t
  refine ⟨?_, fun j' hj' => ?_⟩
  · have h := norm_add_le (planarCenter k j : ℂ) (planarCircleMap k j t - planarCenter k j)
    rw [add_sub_cancel, hz, Complex.norm_real, Real.norm_eq_abs] at h
    refine h.trans ?_
    interval_cases k <;> fin_cases j <;> norm_num [planarCenter, planarRadius]
  · have h := abs_norm_sub_norm_le ((planarCenter k j : ℂ) - planarCenter k j')
      ((planarCenter k j : ℂ) - planarCircleMap k j t)
    rw [sub_sub_sub_cancel_left, norm_sub_rev _ (planarCircleMap k j t), hz,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    refine le_trans ?_ h
    interval_cases k <;> fin_cases j <;> fin_cases j' <;>
      first | exact absurd rfl hj' | norm_num [planarCenter, planarRadius]


/-- The SAME literal compact circular-hole pants as the reference module. -/
abbrev ClosedPants := ↥(planarModel 3)

theorem mem_planarModel_three (z : ℂ) : z∈planarModel 3 ↔
    ‖z‖≤3 ∧ 1/2≤‖z-((3/2 : ℝ) : ℂ)‖ ∧ 1/2≤‖z-((-(3/2) : ℝ) : ℂ)‖ := by
  simp [planarModel,Fin.forall_fin_succ,planarCenter]

/-- Verbatim circle definition from ClosedTerminalFinitePants.lean:342--344. -/
def closedPantsCircle (j : Fin 3) : C(Circle,ClosedPants) :=
  ⟨fun t => ⟨planarCircleMap 3 j t,planarCircleMap_mem_planarModel le_rfl j t⟩,
    (by unfold planarCircleMap; split_ifs <;> fun_prop : Continuous (planarCircleMap 3 j)).subtype_mk _⟩
end Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants
