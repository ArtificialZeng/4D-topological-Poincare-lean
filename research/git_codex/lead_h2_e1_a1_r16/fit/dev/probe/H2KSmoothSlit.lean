import H2KProfileLift
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff

namespace Poincare4D.H2K
open H2L

theorem slitValue_pos {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    0 < H2L.slitProfile r x :=
  mul_pos hx (Real.smoothTransition.pos_of_pos (div_pos hx hr))

theorem slitInverse_zero {r : ℝ} (hr : 0 < r) : slitInverse hr 0 = 0 := by
  have h : 0 ≤ slitInverse hr |(0:ℝ)| := slitInverse_abs_nonneg hr 0
  rw [abs_zero] at h
  refine le_antisymm ?_ h
  by_contra! hp
  have hh := (slitInverse_criterion hr (v := 0) le_rfl (-slitInverse hr 0)).1 (by linarith)
  rw [neg_neg] at hh
  exact (not_lt_of_ge hh) (slitValue_pos hr hp)

def slitWidth (r : ℝ) : ℝ := H2L.slitProfile r (r/2)

theorem slitWidth_pos {r : ℝ} (hr : 0 < r) : 0 < slitWidth r :=
  slitValue_pos hr (by positivity)

def smoothFall {r : ℝ} (hr : 0 < r) (f : ℝ) : ℝ :=
  (slitInverse hr |f|) * (1-Real.smoothTransition ((2*|f|-slitWidth r)/slitWidth r))

theorem smoothFall_continuous {r : ℝ} (hr : 0 < r) : Continuous (smoothFall hr) := by
  have hi := ((slitInverse hr).continuous : Continuous (fun x : ℝ => slitInverse hr x))
  unfold smoothFall
  fun_prop

theorem smoothFall_zero {r : ℝ} (hr : 0 < r) : smoothFall hr 0 = 0 := by
  simp [smoothFall,slitInverse_zero hr]

theorem smoothFall_outside {r : ℝ} (hr : 0 < r) {f : ℝ} (hf : slitWidth r ≤ |f|) :
    smoothFall hr f = 0 := by
  have h := (le_div_iff₀ (slitWidth_pos hr)).2 (show 1*slitWidth r ≤ 2*|f|-slitWidth r by linarith)
  simp [smoothFall,Real.smoothTransition.one_of_one_le h]

theorem smoothFall_inside {r : ℝ} (hr : 0 < r) {f : ℝ} (hf : |f| ≤ slitWidth r/2) :
    smoothFall hr f = slitInverse hr |f| := by
  have h := div_nonpos_of_nonpos_of_nonneg (show 2*|f|-slitWidth r ≤ 0 by linarith)
    (slitWidth_pos hr).le
  simp [smoothFall,Real.smoothTransition.zero_of_nonpos h]

theorem smoothFall_bounds {r : ℝ} (hr : 0 < r) (f : ℝ) : smoothFall hr f ∈ Icc (0:ℝ) r := by
  have hw : slitWidth r ≤ r/2 := slitProfile_le (by positivity)
  by_cases hf : slitWidth r ≤ |f|
  · rw [smoothFall_outside hr hf]
    exact ⟨le_rfl,hr.le⟩
  · have h₁ : slitInverse hr |f| ≤ r :=
      slitInverse_le_r hr ((lt_of_not_ge hf).le.trans (hw.trans (by linarith)))
    have h₂ := slitInverse_abs_nonneg hr f
    have hz := Real.smoothTransition.nonneg ((2*|f|-slitWidth r)/slitWidth r)
    have hs := Real.smoothTransition.le_one ((2*|f|-slitWidth r)/slitWidth r)
    exact ⟨mul_nonneg h₂ (sub_nonneg.2 hs), (mul_le_of_le_one_right h₂ (by linarith)).trans h₁⟩

/-- A paired slit uses a single compactly supported shear. The cutoff
operates smoothly in the cap coordinate away from the shared tip. -/
def smoothSlitPush {r : ℝ} (hr : 0 < r) (q : unitInterval × (ℝ × ℝ)) : ℝ × ℝ :=
  (q.2.1-(q.1:ℝ)*smoothFall hr q.2.2*rimGate r q.2.1,q.2.2)

theorem smoothSlitPush_continuous {r : ℝ} (hr : 0 < r) : Continuous (smoothSlitPush hr) := by
  have hc := smoothFall_continuous hr
  unfold smoothSlitPush rimGate
  fun_prop

@[simp] theorem smoothSlitPush_start {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) :
    smoothSlitPush hr (0,p) = p := by simp [smoothSlitPush]

theorem smoothSlitPush_fixed {r : ℝ} (hr : 0 < r) (t : unitInterval) (p : ℝ × ℝ)
    (hp : 8*r ≤ |p.1| ∨ 8*r ≤ |p.2|) : smoothSlitPush hr (t,p) = p := by
  rcases hp with hp | hp
  · simp [smoothSlitPush,rimGate_zero hr hp]
  · have hw₀ : slitWidth r ≤ r/2 := slitProfile_le (by positivity)
    have hw : slitWidth r ≤ 8*r := by linarith
    simp [smoothSlitPush,smoothFall_outside hr (hw.trans hp)]

private theorem rimGate_step_both {r x y : ℝ} (hr : 0 < r) (hxy : x < y) :
    rimGate r y ≤ rimGate r x + (y-x)/(4*r) := by
  let a := (y-x)/(4*r)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have h : 2-|y|/(4*r) ≤ 2-|x|/(4*r)+a := by
    have hab := (abs_sub_abs_le_abs_sub x y).trans_eq (abs_of_neg (sub_neg.2 hxy))
    have hd := div_le_div_of_nonneg_right hab (show 0 ≤ 4*r by positivity)
    rw [sub_div,neg_sub] at hd
    dsimp [a]
    linarith
  change max 0 (min 1 (2-|y|/(4*r))) ≤ max 0 (min 1 (2-|x|/(4*r)))+a
  rw [← max_add_add_right,← min_add_add_right]
  exact max_le_max (by linarith) (min_le_min (by linarith) h)

theorem smoothSlit_fiber_strict {r : ℝ} (hr : 0 < r) (t : unitInterval) (f : ℝ) :
    StrictMono (fun g => (smoothSlitPush hr (t,(g,f))).1) := by
  intro x y hxy
  let a := (t:ℝ)*smoothFall hr f
  have hf := smoothFall_bounds hr f
  have ha : 0 ≤ a := mul_nonneg t.property.1 hf.1
  have hle : a ≤ r := (mul_le_of_le_one_left hf.1 t.property.2).trans hf.2
  have hd : 0 ≤ (y-x)/(4*r) := by positivity
  have hstep := mul_le_mul_of_nonneg_left (rimGate_step_both hr hxy) ha
  have hscale := mul_le_mul_of_nonneg_right hle hd
  have hq : r*((y-x)/(4*r)) = (y-x)/4 := by field_simp
  rw [hq] at hscale
  change x-a*rimGate r x < y-a*rimGate r y
  nlinarith only [hstep,hscale,hxy]

theorem smoothSlitPush_injective {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    Injective (fun p => smoothSlitPush hr (t,p)) := by
  rintro ⟨x,f⟩ ⟨y,g⟩ h
  have he : f = g := congrArg Prod.snd h
  subst g
  exact Prod.ext ((smoothSlit_fiber_strict hr t f).injective (congrArg Prod.fst h)) rfl

def supportedSlitProfile {r : ℝ} (hr : 0 < r) : PlaneProfile r where
  change := ⟨smoothSlitPush hr,smoothSlitPush_continuous hr⟩
  start := smoothSlitPush_start hr
  injective := smoothSlitPush_injective hr
  fixed := smoothSlitPush_fixed hr

/-- At the shared tip this exact monotone fibre condition reads the
two image frontiers as the two smooth flat graphs. -/
theorem smoothSlit_tip_read {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ}
    (hp : |p.2| ≤ slitWidth r/2) :
    -smoothFall hr p.2 ≤ p.1 ↔ H2L.slitProfile r (-p.1) ≤ |p.2| := by
  rw [smoothFall_inside hr hp]
  exact (show -slitInverse hr |p.2| ≤ p.1 ↔ 0 ≤ p.1+slitInverse hr |p.2| by
    constructor <;> intro h <;> linarith).trans (slitInverse_criterion hr (abs_nonneg _) p.1)

end Poincare4D.H2K
