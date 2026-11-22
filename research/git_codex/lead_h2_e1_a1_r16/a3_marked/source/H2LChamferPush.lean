import A3RChamfer

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology

namespace Poincare4D.H2L
open H2F

/-- The inward offset of the new face in a line of fixed depth difference. -/
def cornerOffset (ε d : ℝ) : ℝ :=
  (Real.sqrt (chamferRadicand ε d) - |d|)/2

theorem cornerOffset_nonneg (ε d : ℝ) : 0 ≤ cornerOffset ε d := by
  unfold cornerOffset
  linarith [abs_le_chamfer_sqrt ε d]

theorem cornerOffset_le {ε : ℝ} (hε : 0 ≤ ε) (d : ℝ) :
    cornerOffset ε d ≤ ε/2 := by
  unfold cornerOffset
  linarith [chamfer_sqrt_le hε d]

theorem chamfer_eq_min_sub_offset (ε : ℝ) (p : ℝ × ℝ) :
    chamfer ε p = min p.1 p.2 - cornerOffset ε (p.1-p.2) := by
  unfold chamfer cornerOffset
  rcases le_total p.1 p.2 with h | h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.2 h)]
    ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.2 h)]
    ring

theorem cornerOffset_zero {ε d : ℝ} (hε : 0 < ε) (hd : ε ≤ |d|) :
    cornerOffset ε d = 0 := by
  have h := chamfer_eq_min hε (d,0) (by simpa only [sub_zero] using hd)
  rw [chamfer_eq_min_sub_offset,show (d, (0:ℝ)).1 - (d,(0:ℝ)).2 = d by simp] at h
  linarith

theorem cornerOffset_continuous (ε : ℝ) : Continuous (cornerOffset ε) := by
  have hR : Continuous (chamferRadicand ε) :=
    (continuous_id.pow 2).add (continuous_const.mul
      (Real.smoothTransition.continuous.comp
        (continuous_const.sub ((continuous_id.div_const _).pow 2))))
  exact (hR.sqrt.sub continuous_abs).div_const _

private def fiberMotion (t r s : ℝ) : ℝ := s+t*max 0 (r-|s|/2)

private theorem fiberMotion_strict {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (r : ℝ) :
    StrictMono (fiberMotion t r) := by
  intro x y hxy
  have ha : |y| - |x| ≤ y-x := by
    exact (abs_sub_abs_le_abs_sub y x).trans_eq (abs_of_pos (sub_pos.2 hxy))
  have hk : max 0 (r-|x|/2) ≤ max 0 (r-|y|/2) + (y-x)/2 := by
    apply max_le
    · exact add_nonneg (le_max_left _ _) (by linarith)
    · linarith [le_max_right 0 (r-|y|/2)]
  have hkt := mul_le_mul_of_nonneg_left hk h₀
  have hp : 0 < (1-t/2)*(y-x) := mul_pos (by linarith) (sub_pos.2 hxy)
  dsimp [fiberMotion]
  nlinarith only [hkt,hp]

private theorem fiberMotion_nonneg_image {t r : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hr : 0 ≤ r) {y : ℝ} (hy : t*r ≤ y) :
    ∃ s ≥ (0:ℝ), fiberMotion t r s = y := by
  by_cases hsmall : y ≤ 2*r
  · let s := (y-t*r)/(1-t/2)
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.2 hy) (by linarith)
    have hs' : s ≤ 2*r := by
      change (y-t*r)/(1-t/2) ≤ _
      apply (div_le_iff₀ (show 0 < 1-t/2 by linarith)).2
      nlinarith only [hsmall]
    refine ⟨s,hs,?_⟩
    unfold fiberMotion
    rw [abs_of_nonneg hs,max_eq_right (show 0 ≤ r-s/2 by linarith)]
    have hmul : s*(1-t/2) = y-t*r := div_mul_cancel₀ _ (by linarith)
    nlinarith only [hmul]
  · have h : 2*r ≤ y := le_of_lt (lt_of_not_ge hsmall)
    have hy' : 0 ≤ y := le_trans (mul_nonneg ht₀ hr) hy
    refine ⟨y,hy',?_⟩
    unfold fiberMotion
    rw [abs_of_nonneg hy',max_eq_left (show r-y/2 ≤ 0 by linarith),mul_zero,add_zero]

def diagonalDisplacement (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  max 0 (cornerOffset ε (p.1-p.2) - |min p.1 p.2|/2)

/-- A jointly continuous motion that changes the common depth and keeps
the difference. In particular it is suitable for a compact source of
a local slab push, with the same fixed-region condition. -/
def diagonalChamferPush (ε : ℝ) (q : unitInterval × (ℝ × ℝ)) : ℝ × ℝ :=
  (q.2.1 + (q.1 : ℝ)*diagonalDisplacement ε q.2,
   q.2.2 + (q.1 : ℝ)*diagonalDisplacement ε q.2)

theorem diagonalChamferPush_continuous (ε : ℝ) : Continuous (diagonalChamferPush ε) := by
  have d : Continuous (diagonalDisplacement ε) := continuous_const.max
    (((cornerOffset_continuous ε).comp (continuous_fst.sub continuous_snd)).sub
      (((continuous_fst.min continuous_snd).abs).div_const _))
  have c : Continuous (fun q : unitInterval × (ℝ × ℝ) => (q.1 : ℝ)*diagonalDisplacement ε q.2) :=
    (continuous_subtype_val.comp continuous_fst).mul (d.comp continuous_snd)
  exact ((continuous_fst.comp continuous_snd).add c).prodMk
    ((continuous_snd.comp continuous_snd).add c)

@[simp] theorem diagonalChamferPush_start (ε : ℝ) (p : ℝ × ℝ) :
    diagonalChamferPush ε (0,p) = p := by
  apply Prod.ext <;> simp [diagonalChamferPush]

private theorem push_difference (ε : ℝ) (t : unitInterval) (p : ℝ × ℝ) :
    (diagonalChamferPush ε (t,p)).1 - (diagonalChamferPush ε (t,p)).2 = p.1-p.2 := by
  unfold diagonalChamferPush
  ring

private theorem push_min (ε : ℝ) (t : unitInterval) (p : ℝ × ℝ) :
    min (diagonalChamferPush ε (t,p)).1 (diagonalChamferPush ε (t,p)).2 =
      fiberMotion t (cornerOffset ε (p.1-p.2)) (min p.1 p.2) := by
  unfold diagonalChamferPush diagonalDisplacement fiberMotion
  rw [min_add_add_right]

private theorem pair_eq_of_diff_min {p q : ℝ × ℝ} (hd : p.1-p.2 = q.1-q.2)
    (hm : min p.1 p.2 = min q.1 q.2) : p = q := by
  by_cases hp : p.1 ≤ p.2
  · have hq : q.1 ≤ q.2 := by linarith
    rw [min_eq_left hp,min_eq_left hq] at hm
    exact Prod.ext hm (by linarith)
  · have hp' : p.2 ≤ p.1 := by linarith
    have hq : q.2 ≤ q.1 := by linarith
    rw [min_eq_right hp',min_eq_right hq] at hm
    exact Prod.ext (by linarith) hm

theorem diagonalChamferPush_injective (ε : ℝ) (t : unitInterval) :
    Injective (fun p => diagonalChamferPush ε (t,p)) := by
  intro p q h
  have hd : p.1-p.2 = q.1-q.2 := by
    simpa only [push_difference] using congrArg (fun p : ℝ × ℝ => p.1-p.2) h
  have hm : fiberMotion t (cornerOffset ε (p.1-p.2)) (min p.1 p.2) =
      fiberMotion t (cornerOffset ε (q.1-q.2)) (min q.1 q.2) := by
    simpa only [push_min] using congrArg (fun p : ℝ × ℝ => min p.1 p.2) h
  rw [hd] at hm
  exact pair_eq_of_diff_min hd
    ((fiberMotion_strict t.property.1 t.property.2 _).injective hm)

theorem diagonalChamferPush_fixed {ε : ℝ} (hε : 0 < ε) (t : unitInterval) (p : ℝ × ℝ)
    (h : 0 ≤ p.1 ∧ 0 ≤ p.2) (hl : 2*ε ≤ p.1 ∨ 2*ε ≤ p.2) :
    diagonalChamferPush ε (t,p) = p := by
  have hm : 0 ≤ min p.1 p.2 := le_min h.1 h.2
  have hδ : diagonalDisplacement ε p = 0 := by
    unfold diagonalDisplacement
    rw [abs_of_nonneg hm]
    apply max_eq_left
    by_cases hd : ε ≤ |p.1-p.2|
    · rw [cornerOffset_zero hε hd]
      linarith
    · have hd₁ := le_abs_self (p.1-p.2)
      have hd₂ := neg_le_abs (p.1-p.2)
      have hmin : ε ≤ min p.1 p.2 := by
        rcases hl with h₁ | h₂ <;> exact le_min (by linarith) (by linarith)
      linarith [cornerOffset_le hε.le (p.1-p.2)]
  apply Prod.ext <;> simp [diagonalChamferPush,hδ]

theorem diagonalChamferPush_image (ε : ℝ) :
    (fun p => diagonalChamferPush ε (1,p)) '' {p | 0 ≤ p.1 ∧ 0 ≤ p.2} =
      {p | 0 ≤ chamfer ε p} := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    have hp' : 0 ≤ min p.1 p.2 := le_min hp.1 hp.2
    let r := cornerOffset ε (p.1-p.2)
    have hr := cornerOffset_nonneg ε (p.1-p.2)
    have hh := (fiberMotion_strict (show (0:ℝ) ≤ (1:unitInterval) from by norm_num)
      (show ((1:unitInterval):ℝ) ≤ 1 from le_rfl) r).monotone hp'
    change 0 ≤ chamfer ε (diagonalChamferPush ε (1,p))
    rw [chamfer_eq_min_sub_offset,push_difference,push_min]
    have hr' : 0 ≤ r := hr
    have hzr : fiberMotion (1:ℝ) r 0 = r := by unfold fiberMotion; simp [hr']
    exact sub_nonneg.2 (by change fiberMotion (1:ℝ) r 0 ≤ _ at hh; rwa [hzr] at hh)
  · intro hq
    let r := cornerOffset ε (q.1-q.2)
    have hr := cornerOffset_nonneg ε (q.1-q.2)
    have hqr : 1*r ≤ min q.1 q.2 := by
      change 0 ≤ chamfer ε q at hq
      rw [chamfer_eq_min_sub_offset] at hq
      simpa only [one_mul] using sub_nonneg.1 hq
    obtain ⟨s,hs,he⟩ := fiberMotion_nonneg_image zero_le_one le_rfl hr hqr
    let p := (q.1 - min q.1 q.2 + s, q.2 - min q.1 q.2 + s)
    have hp : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
      exact ⟨by dsimp [p]; linarith [min_le_left q.1 q.2],
        by dsimp [p]; linarith [min_le_right q.1 q.2]⟩
    refine ⟨p,hp,pair_eq_of_diff_min ?_ ?_⟩
    · rw [push_difference]
      dsimp [p]; ring
    · have hd : p.1-p.2 = q.1-q.2 := by dsimp [p]; ring
      have hm : min p.1 p.2 = s := by
        rcases le_total q.1 q.2 with h | h
        · rw [min_eq_left (show p.1 ≤ p.2 by dsimp [p]; linarith)]
          dsimp [p]; rw [min_eq_left h]; ring
        · rw [min_eq_right (show p.2 ≤ p.1 by dsimp [p]; linarith)]
          dsimp [p]; rw [min_eq_right h]; ring
      rw [push_min,hd,hm]
      exact he

end Poincare4D.H2L
