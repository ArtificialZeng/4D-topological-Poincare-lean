import IdealTreeAdapterTarget
import IdealStep
import IdealPathDesign

noncomputable section
set_option autoImplicit false
namespace IndependentWitnessReview
open Set
open Poincare4D.IdealAdapter
open Poincare4D.IdealDesign
open Poincare4D.ActualDesignOpenCharts
open Poincare4D.FiniteBranchingPlumbingTower
open Poincare4D.ActualTypeIIHatchMeridian (childA_eq childC_eq)

-- A genuine, nonextinct input tree (not an adapter construction).
def unaryTree (s : Bool) : LevelTree where
  width := fun _ => 1
  width_zero := rfl
  kinkCount := fun _ _ => 1
  sign := fun _ _ _ => s
  children := fun _ =>
    { toFun := fun v => ⟨v, 0⟩
      invFun := fun p => p.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨v, k⟩
        have hk : k = 0 := Fin.eq_zero k
        cases hk
        rfl }

example (s : Bool) (e : List Bool) : (treeDesign (unaryTree s) e).Nonempty := by
  exact ⟨_, ⟨(0 : Fin 1), rfl⟩⟩

example (s : Bool) : vertexPath (unaryTree s) 1 (0 : Fin 1) = [⟨1, 0, s⟩] := rfl
example (s : Bool) : vertexPath (unaryTree s) 2 (0 : Fin 1) = [⟨1, 0, s⟩, ⟨1, 0, s⟩] := rfl

example : IsPathDesign (uniformDesign 1 false 1) := isPathDesign_uniform 1 false (by decide)
example (e : List Bool) : (uniformDesign 1 false 1 e).Nonempty :=
  uniform_nonempty 1 false 1 (by decide) e
example (e : List Bool) : [] ∉ uniformDesign 1 false 1 e := by
  simp [uniformDesign]

-- The support radii are positive and leave a genuine gap, including arbitrary valence.
example (n : ℕ) : 0 < 2 * childC (n := n) ∧
    2 * childC (n := n) < (9 / 4 : ℝ) * childC (n := n) := by
  have h := childC_pos (n := n)
  constructor <;> nlinarith

example {n : ℕ} (k : Fin n) :
    ‖childA k‖ + (9 / 4 : ℝ) * childC (n := n) < 2 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  rw [childA_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity), childC_eq]
  have hc : (9 / 4 : ℝ) * (7 / (16 * ((n : ℝ) + 1))) = (63 / 64 : ℝ) / ((n : ℝ) + 1) := by
    field_simp
    <;> ring
  rw [hc, ← add_div]
  apply (div_lt_iff₀ hn).mpr
  nlinarith

example {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (x : TorusAmbient)
    (hx : x ∈ Poincare4D.BingShrinking.Whitehead.stageT) :
    (idealStep sign k x).2 ∈ childCore k := by
  rw [childCore, Metric.mem_closedBall, dist_eq_norm]
  have h := idealStep_sub_le sign k (mem_closedBall_zero_iff.mp hx.2)
  have hp := childC_pos (n := n)
  nlinarith

-- Definitional equality of partial-chart sources, not their cutoff factorization.
example {n : ℕ} (sign : Fin n → Bool) (k : Fin n) :
    (stepChart sign k).source = (idealStep sign k).source := by
  simp only [stepChart, idealStep, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, univ_inter]

end IndependentWitnessReview
