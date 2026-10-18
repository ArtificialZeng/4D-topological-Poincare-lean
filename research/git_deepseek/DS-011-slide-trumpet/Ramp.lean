import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# DS-011 (proposed): the reparametrisation ramp

A compactly supported order isomorphism of `ℝ`: identity outside `[mm, e]`, strictly increasing, and
sending a prescribed `dd ∈ (mm, e)` to a prescribed `bb ∈ (mm, e)`.  It is the reparametrisation
used by the one-step ray-chart extension to move the already-straight part of the ray into the next
chart.  Also defines the `IsRay` interface.
-/

open Set Metric

noncomputable section

namespace DSTubeModel

abbrev E3 := EuclideanSpace ℝ (Fin 3)

abbrev Model := ℝ × E3

variable {M : Type*} [TopologicalSpace M]

/-- A ray in `M`: a continuous properly embedded half-line. -/
structure IsRay (γ : ℝ → M) : Prop where
  cont : Continuous γ
  closedEmb : Topology.IsClosedEmbedding ((Set.Ici (0:ℝ)).restrict γ)

/-- The piecewise-linear ramp with the breakpoints `mm < dd < e` and the prescribed
`bb = pl mm e dd bb dd`. -/
def pl (mm e dd bb : ℝ) (x : ℝ) : ℝ :=
  if x ≤ mm then x
  else if x ≤ dd then mm + (bb - mm) * (x - mm) / (dd - mm)
  else if x ≤ e then bb + (e - bb) * (x - dd) / (e - dd)
  else x

theorem pl_of_le_mm {mm e dd bb x : ℝ} (h : x ≤ mm) : pl mm e dd bb x = x := by
  simp only [pl, if_pos h]

theorem pl_of_le_e {mm e dd bb x : ℝ} (h : x ≤ e) :
    pl mm e dd bb x = if x ≤ mm then x
      else if x ≤ dd then mm + (bb - mm) * (x - mm) / (dd - mm)
      else bb + (e - bb) * (x - dd) / (e - dd) := by
  simp only [pl, if_pos h]


theorem pl_at_dd {mm e dd bb : ℝ} (hmd : mm < dd) :
    pl mm e dd bb dd = bb := by
  have h1 : ¬ dd ≤ mm := not_le.mpr hmd
  have h2 : dd ≤ dd := le_rfl
  simp only [pl, if_neg h1, if_pos h2]
  field_simp
  ring


theorem pl_of_e_le {mm e dd bb x : ℝ} (hmd : mm < dd) (hde : dd < e) (h : e ≤ x) :
    pl mm e dd bb x = x := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · have h1 : ¬ e ≤ mm := by linarith
    have h2 : ¬ e ≤ dd := by linarith
    simp only [pl, if_neg h1, if_neg h2, if_pos le_rfl]
    field_simp
    ring
  · have h1 : ¬ x ≤ mm := by linarith
    have h2 : ¬ x ≤ dd := by linarith
    have h3 : ¬ x ≤ e := by linarith
    simp only [pl, if_neg h1, if_neg h2, if_neg h3]



theorem continuousOn_pl_Iic {mm e dd bb : ℝ} :
    ContinuousOn (pl mm e dd bb) (Iic mm) := by
  apply ContinuousOn.congr continuousOn_id
  intro x hx
  exact pl_of_le_mm hx

theorem continuousOn_pl_Ici {mm e dd bb : ℝ} (hmd : mm < dd) (hde : dd < e) :
    ContinuousOn (pl mm e dd bb) (Ici e) := by
  apply ContinuousOn.congr continuousOn_id
  intro x hx
  exact pl_of_e_le hmd hde hx


/-- A closed continuous form of the ramp: the three slopes joined with `min`. -/
def plClosed (mm e dd bb : ℝ) (x : ℝ) : ℝ :=
  x + ((bb - mm) / (dd - mm) - 1) * (min x dd - min x mm)
    + ((e - bb) / (e - dd) - 1) * (min x e - min x dd)

theorem pl_eq_plClosed {mm e dd bb : ℝ} (hmd : mm < dd) (hde : dd < e) (x : ℝ) :
    pl mm e dd bb x = plClosed mm e dd bb x := by
  unfold pl plClosed
  by_cases h1 : x ≤ mm
  · rw [min_eq_left h1, min_eq_left (le_trans h1 (le_of_lt hmd)),
      min_eq_left (le_trans h1 (le_trans (le_of_lt hmd) (le_of_lt hde)))]
    simp only [if_pos h1]
    ring
  · push_neg at h1
    by_cases h2 : x ≤ dd
    · rw [min_eq_right (le_of_lt h1), min_eq_left h2,
        min_eq_left (le_trans h2 (le_of_lt hde))]
      simp only [if_neg (not_le.mpr h1), if_pos h2]
      field_simp
      ring
    · push_neg at h2
      by_cases h3 : x ≤ e
      · rw [min_eq_right (le_of_lt h1), min_eq_right (le_of_lt h2), min_eq_left h3]
        simp only [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2), if_pos h3]
        field_simp
        ring
      · push_neg at h3
        rw [min_eq_right (le_of_lt h1), min_eq_right (le_of_lt h2), min_eq_right (le_of_lt h3)]
        simp only [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2), if_neg (not_le.mpr h3)]
        field_simp
        ring

theorem pl_continuous {mm e dd bb : ℝ} (hmd : mm < dd) (hde : dd < e) :
    Continuous (pl mm e dd bb) := by
  have h : pl mm e dd bb = plClosed mm e dd bb :=
    funext (pl_eq_plClosed hmd hde)
  rw [h]
  unfold plClosed
  fun_prop


/-- The ramp is surjective (identity outside, the intermediate value theorem inside). -/
theorem pl_surjective {mm e dd bb : ℝ} (hmd : mm < dd) (hde : dd < e)
    (hmm : mm < bb) (hbb : bb < e) :
    Function.Surjective (pl mm e dd bb) := by
  intro y
  by_cases hy1 : y ≤ mm
  · exact ⟨y, pl_of_le_mm hy1⟩
  · by_cases hy2 : e ≤ y
    · exact ⟨y, pl_of_e_le hmd hde hy2⟩
    · push_neg at hy1 hy2
      have hle1 : pl mm e dd bb mm ≤ y := by
        rw [pl_of_le_mm le_rfl]
        linarith
      have hle2 : y ≤ pl mm e dd bb e := by
        rw [pl_of_e_le hmd hde le_rfl]
        linarith
      have hcont : ContinuousOn (pl mm e dd bb) (Icc mm e) :=
        (pl_continuous hmd hde).continuousOn
      obtain ⟨x, hx, hxy⟩ :=
        intermediate_value_Icc (le_of_lt (lt_trans hmd hde)) hcont ⟨hle1, hle2⟩
      exact ⟨x, hxy⟩


/-- The middle-left linear piece. -/
theorem pl_of_mem_Icc₁ {mm e dd bb x : ℝ} (hmd : mm < dd) (h1 : mm ≤ x) (h2 : x ≤ dd) :
    pl mm e dd bb x = mm + (bb - mm) * (x - mm) / (dd - mm) := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · rw [pl_of_le_mm le_rfl]
    field_simp
    ring
  · have h1' : ¬ x ≤ mm := not_le.mpr hlt
    simp only [pl, if_neg h1', if_pos h2]

/-- The middle-right linear piece. -/
theorem pl_of_mem_Icc₂ {mm e dd bb x : ℝ} (hmd : mm < dd) (hde : dd < e)
    (h1 : dd ≤ x) (h2 : x ≤ e) :
    pl mm e dd bb x = bb + (e - bb) * (x - dd) / (e - dd) := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · -- x = dd: the middle-left formula at dd equals bb
    rw [pl_of_mem_Icc₁ hmd (le_of_lt hmd) le_rfl]
    field_simp
    ring
  · have h1' : ¬ x ≤ mm := by linarith
    have h2' : ¬ x ≤ dd := not_le.mpr hlt
    simp only [pl, if_neg h1', if_neg h2', if_pos h2]

end DSTubeModel
