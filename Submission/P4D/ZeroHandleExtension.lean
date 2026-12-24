import Submission.P4D.Port436
import Submission.P4D.ParameterBaseChange
import Mathlib.Tactic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The genuine zero-handle case in Lashof's p<n reduction (Aarhus1970,
pp312–313). The attaching part is proved empty from the literal D⁰×D⁴ model.
The extension uses actual regular base change, not slice continuity alone. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open LashofHandleContract (RegularFamily Cube front AgreeNear)
open scoped ContinuousMap

namespace LashofZeroHandle

abbrev Side := EuclideanSpace ℝ (Fin 0)
abbrev Free := EuclideanSpace ℝ (Fin 4)
abbrev Space := Side × Free

def expanded : TopologicalSpace.Opens Space :=
  ⟨{x | ‖x.1‖ < 2 ∧ ‖x.2‖ < 2},
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)⟩
def core : Set Space := {x | ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1}
def attaching : Set Space := {x | ‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1}
def outerAttaching : Set Space := {x | 1 < ‖x.1‖ ∧ x ∈ expanded}

theorem finrank_space : Module.finrank ℝ Space = 4 := by simp [Space, Side, Free]

theorem core_subset_expanded : core ⊆ expanded := by
  intro x hx
  exact ⟨hx.1.trans_lt (by norm_num), hx.2.trans_lt (by norm_num)⟩

theorem core_nonempty : core.Nonempty := ⟨0, by simp [core]⟩

theorem attaching_eq_empty : attaching = ∅ := by
  ext x
  simp [attaching, Subsingleton.elim x.1 (0 : Side)]

theorem outerAttaching_eq_empty : outerAttaching = ∅ := by
  ext x
  simp [outerAttaching, Subsingleton.elim x.1 (0 : Side)]

/-- Actual inclusion families give compatible raw input data for every k. -/
theorem inclusion_front_agrees (k : ℕ) :
    AgreeNear attaching (RegularFamily.inclusion (Cube k) expanded).eval
      ((RegularFamily.inclusion (Cube k × unitInterval) expanded).along (front k)) := by
  refine ⟨expanded, ?_, le_rfl, le_rfl, ?_⟩
  · rw [attaching_eq_empty]
    exact empty_subset _
  · intro p x
    rfl

/-- Every original family extends over all parameter times, exactly on the
whole original front and on a common germ of the same prescribed g. -/
theorem exists_cubical_handle_extension {Q : Type*} [TopologicalSpace Q]
    (k : ℕ) (U : TopologicalSpace.Opens Space)
    (_hUE : U ≤ expanded) (_houter : outerAttaching ⊆ U)
    (f : RegularFamily (Cube k) expanded Q)
    (g : RegularFamily (Cube k × unitInterval) U Q)
    (_hfg : AgreeNear attaching f.eval (g.along (front k))) :
    ∃ (N : TopologicalSpace.Opens Space) (_hMN : core ⊆ N)
      (hNE : N ≤ expanded) (F : RegularFamily (Cube k × unitInterval) N Q),
      (∀ (p : Cube k) (x : N), F.eval ((p, 0), x) =
        f.eval (p, ⟨x.val, hNE x.property⟩)) ∧ AgreeNear attaching F.eval g.eval := by
  let F : RegularFamily (Cube k × unitInterval) expanded Q :=
    f.reparam ContinuousMap.fst
  refine ⟨expanded, core_subset_expanded, le_rfl, F, (fun _ _ => rfl), ?_⟩
  refine ⟨⊥, ?_, bot_le, bot_le, ?_⟩
  · rw [attaching_eq_empty]
    exact empty_subset _
  · intro p x
    exact False.elim x.property

end LashofZeroHandle
