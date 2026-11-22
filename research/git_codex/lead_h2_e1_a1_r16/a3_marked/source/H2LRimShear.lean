import H2LChartMotion

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.H2L

/-- Maximal inward shift of the exposed half-ray. Its plateau agrees
with the linear shear around the rim. -/
def rimRise (r s : ℝ) : ℝ := min r (min (max 0 (-s)) (max 0 (s+2*r)))

/-- Cutoff in the coordinate that the shear itself changes. -/
def rimGate (r s : ℝ) : ℝ := max 0 (min 1 (2-|s|/(4*r)))

private theorem rimGate_step {r x y : ℝ} (hr : 0 < r) (hxy : x < y) :
    rimGate r x ≤ rimGate r y + (y-x)/(4*r) := by
  let d := (y-x)/(4*r)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.2 hxy.le) (by positivity)
  have ha : 2-|x|/(4*r) ≤ 2-|y|/(4*r)+d := by
    have hab := (abs_sub_abs_le_abs_sub y x).trans_eq (abs_of_pos (sub_pos.2 hxy))
    have hdiv := div_le_div_of_nonneg_right hab (show 0 ≤ 4*r by positivity)
    rw [sub_div] at hdiv
    linarith
  unfold rimGate
  change max 0 (min 1 (2-|x|/(4*r))) ≤ max 0 (min 1 (2-|y|/(4*r)))+d
  rw [← max_add_add_right,← min_add_add_right]
  exact max_le_max (by linarith) (min_le_min (by linarith) ha)

theorem rimGate_plateau {r s : ℝ} (hr : 0 < r) (hs : |s| ≤ 4*r) : rimGate r s = 1 := by
  have h : |s|/(4*r) ≤ 1 := (div_le_one (by positivity)).2 hs
  unfold rimGate
  rw [min_eq_left (show (1:ℝ) ≤ 2-|s|/(4*r) by linarith)]
  norm_num

theorem rimGate_zero {r s : ℝ} (hr : 0 < r) (hs : 8*r ≤ |s|) : rimGate r s = 0 := by
  have h : 2 ≤ |s|/(4*r) := (le_div_iff₀ (by positivity)).2 (by linarith)
  unfold rimGate
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

theorem rimRise_nonneg {r : ℝ} (hr : 0 ≤ r) (s : ℝ) : 0 ≤ rimRise r s :=
  le_min hr (le_min (le_max_left _ _) (le_max_left _ _))

theorem rimRise_le (r s : ℝ) : rimRise r s ≤ r := min_le_left _ _

theorem rimRise_pos_coord {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : rimRise r s = 0 := by
  unfold rimRise
  rw [max_eq_left (neg_nonpos.2 hs),min_eq_left (le_max_left _ _),min_eq_right hr]

theorem rimRise_outside {r s : ℝ} (hr : 0 ≤ r) (hs : 2*r ≤ |s|) : rimRise r s = 0 := by
  rcases le_total 0 s with h | h
  · exact rimRise_pos_coord hr h
  · rw [abs_of_nonpos h] at hs
    unfold rimRise
    rw [max_eq_left (show s+2*r ≤ 0 by linarith),min_eq_right (le_max_left _ _),min_eq_right hr]

theorem rimRise_plateau {r s : ℝ} (hr : 0 ≤ r) (hs : -r ≤ s) :
    rimRise r s = max 0 (-s) := by
  rcases le_total 0 s with h | h
  · rw [rimRise_pos_coord hr h,max_eq_left (neg_nonpos.2 h)]
  · have hpos : 0 ≤ s+2*r := by linarith
    unfold rimRise
    rw [max_eq_right (neg_nonneg.2 h),max_eq_right hpos,
      min_eq_left (show -s ≤ s+2*r by linarith),min_eq_right (show -s ≤ r by linarith)]

private theorem rimFiber_strict {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (ha' : a ≤ 2*r) :
    StrictMono (fun s : ℝ => s+a*rimGate r s) := by
  intro x y hxy
  have hcompare := mul_le_mul_of_nonneg_left (rimGate_step hr hxy) ha
  have hm := mul_le_mul_of_nonneg_right ha' (show 0 ≤ (y-x)/(4*r) by positivity)
  have hhalf : 2*r*((y-x)/(4*r)) = (y-x)/2 := by field_simp; ring
  rw [hhalf] at hm
  dsimp
  nlinarith only [hm,hcompare,hxy]

/-- Two compactly supported shears, fixing the already carved slab.
The first raises the raw half-plane and the second turns its exposed
face toward the footprint. -/
def rimVertical (r : ℝ) (z : unitInterval × (ℝ × ℝ)) : ℝ × ℝ :=
  (z.2.1,z.2.2+(z.1:ℝ)*rimRise r z.2.1*rimGate r z.2.2)

def rimHorizontal (r : ℝ) (z : unitInterval × (ℝ × ℝ)) : ℝ × ℝ :=
  (z.2.1+2*(z.1:ℝ)*rimRise r (-z.2.2)*rimGate r z.2.1,z.2.2)

def slabRimPush (r : ℝ) (z : unitInterval × (ℝ × ℝ)) : ℝ × ℝ :=
  rimHorizontal r (z.1,rimVertical r z)

theorem slabRimPush_continuous (r : ℝ) : Continuous (slabRimPush r) := by
  unfold slabRimPush rimHorizontal rimVertical rimRise rimGate
  fun_prop

@[simp] theorem slabRimPush_start (r : ℝ) (p : ℝ × ℝ) : slabRimPush r (0,p) = p := by
  simp [slabRimPush,rimHorizontal,rimVertical]

private theorem rimVertical_injective {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    Injective (fun p => rimVertical r (t,p)) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  have hx : x = x' := congrArg Prod.fst h
  subst x'
  have ha : 0 ≤ (t:ℝ)*rimRise r x := mul_nonneg t.property.1 (rimRise_nonneg hr.le _)
  have ha' : (t:ℝ)*rimRise r x ≤ 2*r := by
    have hle := mul_le_of_le_one_left (rimRise_nonneg hr.le x) t.property.2
    linarith [rimRise_le r x]
  have hy : y = y' := (rimFiber_strict hr ha ha').injective (congrArg Prod.snd h)
  subst y'
  rfl

private theorem rimHorizontal_injective {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    Injective (fun p => rimHorizontal r (t,p)) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  have hy : y = y' := congrArg Prod.snd h
  subst y'
  have ha : 0 ≤ 2*(t:ℝ)*rimRise r (-y) := by
    exact mul_nonneg (mul_nonneg (by norm_num) t.property.1) (rimRise_nonneg hr.le _)
  have ha' : 2*(t:ℝ)*rimRise r (-y) ≤ 2*r := by
    have hle := mul_le_of_le_one_left (rimRise_nonneg hr.le (-y)) t.property.2
    linarith [rimRise_le r (-y)]
  have hx : x = x' := (rimFiber_strict hr ha ha').injective (congrArg Prod.fst h)
  subst x'
  rfl

theorem slabRimPush_injective {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    Injective (fun p => slabRimPush r (t,p)) :=
  (rimHorizontal_injective hr t).comp (rimVertical_injective hr t)

theorem slabRimPush_fixes_slab {r : ℝ} (hr : 0 ≤ r) (t : unitInterval) (p : ℝ × ℝ)
    (hx : 0 ≤ p.1) (hy : p.2 ≤ 0) : slabRimPush r (t,p) = p := by
  have hV : rimVertical r (t,p) = p := by
    apply Prod.ext <;> simp [rimVertical,rimRise_pos_coord hr hx]
  unfold slabRimPush
  rw [hV]
  apply Prod.ext <;> simp [rimHorizontal,rimRise_pos_coord hr (neg_nonneg.2 hy)]

theorem slabRimPush_fixed {r : ℝ} (hr : 0 < r) (t : unitInterval) (p : ℝ × ℝ)
    (hp : 8*r ≤ |p.1| ∨ 8*r ≤ |p.2|) : slabRimPush r (t,p) = p := by
  unfold slabRimPush
  obtain h | h := hp
  · have hV : rimVertical r (t,p) = p := by
      apply Prod.ext <;> simp [rimVertical,rimRise_outside hr.le (show 2*r ≤ |p.1| by linarith)]
    rw [hV]
    apply Prod.ext <;> simp [rimHorizontal,rimGate_zero hr h]
  · have hV : rimVertical r (t,p) = p := by
      apply Prod.ext <;> simp [rimVertical,rimGate_zero hr h]
    rw [hV]
    have hy : 2*r ≤ |-p.2| := by rw [abs_neg]; linarith
    apply Prod.ext <;> simp [rimHorizontal,rimRise_outside hr.le hy]

end Poincare4D.H2L
