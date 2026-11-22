import H2KBevelMarks

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff

namespace Poincare4D.H2K
open H2L

/-- Depth coordinates for a transverse side strip, oriented to the two
fresh cap and cut marks. -/
def bevelHeight (b : Bool) (p : ℝ × ℝ) : ℝ :=
  if b then p.2/(p.2-p.1) else p.1/(p.2+p.1)

def bevelHeightSum (b : Bool) (p : ℝ × ℝ) : ℝ :=
  if b then p.2-p.1 else p.2+p.1

theorem bevelHeight_smooth {b : Bool} {p : ℝ × ℝ} (hp : bevelHeightSum b p ≠ 0) :
    ContDiffAt ℝ ∞ (bevelHeight b) p := by
  cases b
  · exact contDiffAt_fst.div (contDiffAt_snd.add contDiffAt_fst) hp
  · exact contDiffAt_snd.div (contDiffAt_snd.sub contDiffAt_fst) hp

theorem bevel_moved_height (b : Bool) {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    let q := Prod.swap (pairedBevel r (1,Prod.swap (bevelLine b r t)))
    bevelHeightSum b q = r ∧ bevelHeight b q = (t:ℝ) := by
  let p := bevelLine b r t
  let q := Prod.swap (pairedBevel r (1,Prod.swap p))
  have h₀ := t.property.1
  have h₁ := t.property.2
  have hgate : rimGate r 0 = 1 := rimGate_plateau hr (by simpa using (show 0 ≤ 4*r by positivity))
  have hq1 : q.1 = p.1 := rfl
  have hq2 : q.2 = max 0 (r-|p.1|) := by
    change 0+(1:ℝ)*bevelRise r p.1*rimGate r 0 = _
    simp [hgate,bevelRise]
  cases b
  · have he : p.1 = r*(t:ℝ) := by change r*((t:ℝ)-0) = _; ring
    have hn : 0 ≤ p.1 := by rw [he]; positivity
    have hpos : 0 ≤ r-p.1 := by rw [he]; nlinarith
    rw [abs_of_nonneg hn,max_eq_right hpos] at hq2
    have hh : q.2+q.1 = r := by linarith
    refine ⟨hh,?_⟩
    change q.1/(q.2+q.1) = _
    rw [hh,hq1,he]
    field_simp
  · have he : p.1 = r*((t:ℝ)-1) := rfl
    have hn : p.1 ≤ 0 := by rw [he]; nlinarith
    have hpos : 0 ≤ r+p.1 := by rw [he]; nlinarith
    rw [abs_of_nonpos hn,sub_neg_eq_add,max_eq_right hpos] at hq2
    have hh : q.2-q.1 = r := by linarith
    refine ⟨hh,?_⟩
    change q.2/(q.2-q.1) = _
    rw [hh,hq2,he]
    field_simp
    ring

end Poincare4D.H2K
