import ActualWhiteheadCrossingIsolation

noncomputable section
set_option autoImplicit false
open Set Function Topology Filter Real Metric

namespace Poincare4D.ActualDesignDatum
open BingShrinking.Whitehead

def crossingHookAbscissa (y : ℝ) : ℝ := 15/128+spanCap (4*y)

theorem continuous_crossingHookAbscissa : Continuous crossingHookAbscissa := by
  unfold crossingHookAbscissa spanCap
  fun_prop

theorem crossingHookAbscissa_center {u : ℝ} (hu : u = 1 ∨ u = -1) :
    crossingHookAbscissa (u/8) = annularCrossPhase := by
  unfold crossingHookAbscissa annularCrossPhase spanCap
  rw [show (4*(u/8))^2 = (1/2)^2 by rcases hu with rfl | rfl <;> norm_num]

theorem crossingHookAbscissa_sin {w : ℝ} (hw : w ∈ originalHookRoom) :
    crossingHookAbscissa (Real.sin w/4) = (annularHookChart w).1 := by
  change crossingHookAbscissa (Real.sin w/4) = 15/128+spanD*Real.cos w
  rw [crossingHookAbscissa,show 4*(Real.sin w/4) = Real.sin w by ring,
    spanCap,← Real.cos_eq_sqrt_one_sub_sin_sq hw.1.le hw.2.le]

/-- Straighten the actual hook graph while keeping the other branch horizontal. -/
def crossingStraighten (u : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun q := (q.1-crossingHookAbscissa q.2,q.2-u/8)
  invFun q := (q.1+crossingHookAbscissa (q.2+u/8),q.2+u/8)
  left_inv q := by
    apply Prod.ext
    · change q.1-crossingHookAbscissa q.2+crossingHookAbscissa (q.2-u/8+u/8) = q.1
      rw [sub_add_cancel,sub_add_cancel]
    · exact sub_add_cancel _ _
  right_inv q := by
    apply Prod.ext
    · exact add_sub_cancel_right _ _
    · exact add_sub_cancel_right _ _
  continuous_toFun :=
    (continuous_fst.sub (continuous_crossingHookAbscissa.comp continuous_snd)).prodMk
      (continuous_snd.sub continuous_const)
  continuous_invFun :=
    (continuous_fst.add (continuous_crossingHookAbscissa.comp
      (continuous_snd.add continuous_const))).prodMk (continuous_snd.add continuous_const)

def crossingBaseWrite (u : ℝ) (q : ℝ × ℝ) : Real.Angle × ℝ :=
  annularChartRead ((crossingStraighten u).symm q)

theorem continuous_crossingBaseWrite (u : ℝ) : Continuous (crossingBaseWrite u) :=
  ((Real.Angle.continuous_coe.comp continuous_fst).prodMk continuous_snd).comp
    (crossingStraighten u).symm.continuous

theorem crossingBaseWrite_center {u : ℝ} (hu : u = 1 ∨ u = -1) :
    crossingBaseWrite u (0,0) = annularCrossPoint u := by
  change ((↑(0+crossingHookAbscissa (0+u/8)) : Real.Angle),0+u/8) = (_,u/8)
  simp only [zero_add,crossingHookAbscissa_center hu]

def crossingRealRead (u : ℝ) (p : Real.Angle × ℝ) : ℝ × ℝ :=
  crossingStraighten u (annularReadToReal p)

theorem crossingRealRead_write {u : ℝ} {q : ℝ × ℝ}
    (h : ((crossingStraighten u).symm q).1 ∈ originalStraightRoom) :
    crossingRealRead u (crossingBaseWrite u q) = q := by
  have ha : (((((crossingStraighten u).symm q).1 : ℝ) : Real.Angle)).toReal =
      ((crossingStraighten u).symm q).1 :=
    (Real.Angle.toReal_coe_eq_self_iff).mpr ⟨by linarith [h.1,pi_gt'],by linarith [h.2,pi_gt']⟩
  change crossingStraighten u
    (((((crossingStraighten u).symm q).1 : ℝ) : Real.Angle).toReal,
      ((crossingStraighten u).symm q).2) = q
  rw [ha]
  exact (crossingStraighten u).apply_symm_apply q

theorem crossingStraighten_straight {u : ℝ} (hu : u = 1 ∨ u = -1) (r : ℝ) :
    crossingStraighten u (annularStraightChart u r) = (r-annularCrossPhase,0) := by
  change (r-crossingHookAbscissa (u/8),u/8-u/8) = _
  rw [crossingHookAbscissa_center hu,sub_self]

theorem crossingStraighten_hook (u : ℝ) {w : ℝ} (hw : w ∈ originalHookRoom) :
    crossingStraighten u (annularHookChart w) = (0,Real.sin w/4-u/8) := by
  change ((annularHookChart w).1-crossingHookAbscissa (Real.sin w/4),Real.sin w/4-u/8) = _
  rw [crossingHookAbscissa_sin hw,sub_self]

def crossingClosedSquare (δ : ℝ) : Set (ℝ × ℝ) :=
  Icc (-δ) δ ×ˢ Icc (-δ) δ

def crossingOpenSquare (δ : ℝ) : Set (ℝ × ℝ) :=
  Ioo (-δ) δ ×ˢ Ioo (-δ) δ

theorem crossingOpenSquare_subset_closed (δ : ℝ) :
    crossingOpenSquare δ ⊆ crossingClosedSquare δ :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

/-- Conditions on the entire closed square, including its future cut faces. -/
structure OriginalCrossingRoom (b : Bool) (u δ : ℝ) : Prop where
  positive : 0 < δ
  small : δ < 1/8
  clean : ∀ q ∈ crossingClosedSquare δ, crossingBaseWrite u q ∈ originalCleanCrossingBase b u
  angle : ∀ q ∈ crossingClosedSquare δ, ((crossingStraighten u).symm q).1 ∈ originalStraightRoom
  height : ∀ q ∈ crossingClosedSquare δ, ((crossingStraighten u).symm q).2 ∈ Ioo (-(1/4)) (1/4)

theorem exists_original_crossing_room (b : Bool) {u : ℝ} (hu : u = 1 ∨ u = -1) :
    ∃ δ, OriginalCrossingRoom b u δ := by
  let S : Set (ℝ × ℝ) :=
    crossingBaseWrite u ⁻¹' originalCleanCrossingBase b u ∩
    (fun q => ((crossingStraighten u).symm q).1) ⁻¹' originalStraightRoom ∩
    (fun q => ((crossingStraighten u).symm q).2) ⁻¹' Ioo (-(1/4)) (1/4)
  have hOpen : IsOpen S := ((originalCleanCrossingBase_open b u).preimage
    (continuous_crossingBaseWrite u)).inter
      (isOpen_Ioo.preimage (continuous_fst.comp (crossingStraighten u).symm.continuous))
      |>.inter (isOpen_Ioo.preimage (continuous_snd.comp (crossingStraighten u).symm.continuous))
  have hCenter : (0,0) ∈ S := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · change crossingBaseWrite u (0,0) ∈ originalCleanCrossingBase b u
      rw [crossingBaseWrite_center hu]
      exact annularCrossPoint_mem_cleanBase b hu
    · change 0+crossingHookAbscissa (0+u/8) ∈ originalStraightRoom
      rw [zero_add,zero_add,crossingHookAbscissa_center hu]
      exact annularCrossPhase_mem_open
    · change 0+u/8 ∈ Ioo (-(1/4):ℝ) (1/4)
      rcases hu with rfl | rfl <;> constructor <;> norm_num
  obtain ⟨ρ,hρ,hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hCenter)
  let δ := min (ρ/2) (1/16)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hsmall : δ < 1/8 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hSub : crossingClosedSquare δ ⊆ S := by
    intro q hq
    apply hBall
    have hdρ : δ < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hqx : |q.1| < ρ := (abs_le.mpr hq.1).trans_lt hdρ
    have hqy : |q.2| < ρ := (abs_le.mpr hq.2).trans_lt hdρ
    rw [Metric.mem_ball,Prod.dist_eq]
    simpa only [Real.dist_eq,sub_zero] using max_lt hqx hqy
  exact ⟨δ,hδ,hsmall,fun q hq => (hSub hq).1.1,fun q hq => (hSub hq).1.2,
    fun q hq => (hSub hq).2⟩

end Poincare4D.ActualDesignDatum
