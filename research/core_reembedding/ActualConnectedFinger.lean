import RelativeConnectedFinger
import ConnectedFingerStart
import ActualFingerPair

/-! A relative pair birth on a connected closed disk in the ACTUAL plumbing.
A single uniform scale is derived by compactness.  The maps retain their
literal formulas.  At the initial time they equal the original canonical
core disk on the whole parameter disk, not merely on its boundary.
The actual quotient chart is only used topologically; smoothness and
regularity assertions refer to its explicit ambient coordinate maps. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ActualConnectedFinger
open Set Metric Topology KinkyPlumbing
open scoped ContDiff
open RelativeConnectedFinger (a a_pos)
variable {n : ℕ}

abbrev Disk := closedBall (0 : Plane) 2
abbrev Time := Icc (-a) a

def normalized (t : ℝ) (z : Plane) : Ambient :=
  (ConnectedFingerStart.neighborhood a_pos).symm (RelativeConnectedFinger.map t z)

theorem contDiff_normalized_joint : ContDiff ℝ ∞ (fun p : ℝ × Plane => normalized p.1 p.2) :=
  (ConnectedFingerStart.contDiff_straightening a_pos).comp RelativeConnectedFinger.contDiff_joint

@[simp] theorem normalized_initial (z : Plane) : normalized (-a) z = (z, 0) := by
  rw [normalized, RelativeConnectedFinger.map_initial, ConnectedFingerStart.straightening_initial]

theorem normalized_fixed_outer (t : ℝ) {z : Plane} (hz : 7 / 4 ≤ ‖z‖) :
    normalized t z = (z, 0) := by
  rw [normalized, RelativeConnectedFinger.fixed_of_norm_ge t hz]
  exact normalized_initial z

theorem exists_uniform_scale : ∃ c : ℝ, 0 < c ∧ c < 1 / 1024 ∧
    ∀ (t : Time) (z : Disk), ‖c • normalized t z‖ < 1 / 16 := by
  have hc : Continuous (fun p : Time × Disk => normalized p.1 p.2) :=
    contDiff_normalized_joint.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  obtain ⟨M, hM, hbound⟩ := (isCompact_range hc).isBounded.exists_pos_norm_le
  refine ⟨(1 / 1024) / (M + 1), div_pos (by norm_num) (by linarith), ?_, ?_⟩
  · apply (div_lt_iff₀ (by linarith : 0 < M + 1)).mpr
    nlinarith
  · intro t z
    have hb := hbound (normalized t z) ⟨(t, z), rfl⟩
    have hpos : 0 < (1 / 1024 : ℝ) / (M + 1) := div_pos (by norm_num) (by linarith)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb hpos.le)
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by linarith : 0 < M + 1)).mpr
    change ((1 / 1024 : ℝ) * M) < (1 / 16) * (M + 1)
    nlinarith

def scale : ℝ := exists_uniform_scale.choose

theorem scale_pos : 0 < scale := exists_uniform_scale.choose_spec.1

theorem scale_lt : scale < 1 / 1024 := exists_uniform_scale.choose_spec.2.1

theorem coordinate_bound (t : Time) (z : Disk) : ‖scale • normalized t z‖ < 1 / 16 :=
  exists_uniform_scale.choose_spec.2.2 t z

def coordinateFamily (t : ℝ) (z : Plane) : Ambient := scale • normalized t z

def coordinates (t : Time) (z : Disk) : FiniteNormalGerms.outsideSource n :=
  ⟨coordinateFamily t z, by
    have hb : ‖(coordinateFamily t z).1‖ < 1 / 16 :=
      (norm_fst_le _).trans_lt (coordinate_bound t z)
    exact ⟨ActualFingerPair.small_mem_freeBase ⟨_, mem_ball_zero_iff.mpr hb⟩,
      (norm_snd_le _).trans_lt ((coordinate_bound t z).trans (by norm_num : (1 / 16 : ℝ) < GlobalSelfPlumbing.normalRadius))⟩⟩

def map (sign : Fin n → Bool) (t : Time) (z : Disk) : FiniteKinkPlumbing.Space sign :=
  FiniteNormalGerms.outsideChart sign (coordinates t z)

set_option maxHeartbeats 2000000 in
theorem continuous_joint (sign : Fin n → Bool) : Continuous (fun p : Time × Disk => map sign p.1 p.2) := by
  have h : Continuous (fun p : ℝ × Plane => coordinateFamily p.1 p.2) :=
    (continuous_const : Continuous (fun _ : ℝ × Plane => scale)).smul
      contDiff_normalized_joint.continuous
  have hh : Continuous (fun p : Time × Disk => coordinateFamily p.1 p.2) :=
    h.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  exact (FiniteNormalGerms.isOpenEmbedding_outsideChart sign).continuous.comp
    (hh.subtype_mk (fun p => (coordinates p.1 p.2).2))

def initialTime : Time := ⟨-a, le_rfl, by linarith [a_pos]⟩
def finalTime : Time := ⟨a, by linarith [a_pos], le_rfl⟩

@[simp] theorem coordinateFamily_initial (z : Plane) : coordinateFamily (-a) z = (scale • z, 0) := by
  simp [coordinateFamily]

def sourceParameter (z : Disk) : ActualFingerPair.Source :=
  ⟨scale • (z : Plane), mem_ball_zero_iff.mpr (by
    have h := (norm_fst_le (coordinateFamily (-a) z)).trans_lt (coordinate_bound initialTime z)
    simpa only [coordinateFamily_initial] using h)⟩

/-- The initial connected disk is exactly a piece of the existing core. -/
theorem map_initial_actualCore (sign : Fin n → Bool) (z : Disk) :
    map sign initialTime z = FiniteKinkCore.coreDisk sign
      (ActualFingerPair.sourcePoint (sourceParameter z)) := by
  apply Eq.trans _ (ActualFingerPair.fixed_eq_actualCore sign (sourceParameter z))
  apply congrArg (FiniteNormalGerms.outsideChart sign)
  apply Subtype.ext
  exact coordinateFamily_initial z

/-- A whole annulus, including the entire closed source boundary, is fixed. -/
theorem map_fixed_outer (sign : Fin n → Bool) (t : Time) (z : Disk) (hz : 7 / 4 ≤ ‖(z : Plane)‖) :
    map sign t z = map sign initialTime z := by
  apply congrArg (FiniteNormalGerms.outsideChart sign)
  apply Subtype.ext
  change coordinateFamily t z = coordinateFamily (-a) z
  rw [coordinateFamily_initial]
  change scale • normalized t z = (scale • (z : Plane), 0)
  rw [normalized_fixed_outer t hz]
  simp

theorem map_eq_iff (sign : Fin n → Bool) (t : Time) (z v : Disk) :
    map sign t z = map sign t v ↔ RelativeConnectedFinger.map t z = RelativeConnectedFinger.map t v := by
  change FiniteNormalGerms.outsideChart sign (coordinates t z) =
    FiniteNormalGerms.outsideChart sign (coordinates t v) ↔ _
  rw [(FiniteNormalGerms.isOpenEmbedding_outsideChart sign).injective.eq_iff, Subtype.ext_iff]
  exact ((Homeomorph.smulOfNeZero scale (ne_of_gt scale_pos)).injective.eq_iff).trans
    (ConnectedFingerStart.neighborhood a_pos).symm.injective.eq_iff

theorem isClosedEmbedding_initial (sign : Fin n → Bool) : IsClosedEmbedding (map sign initialTime) := by
  apply ((continuous_joint sign).comp (continuous_const.prodMk continuous_id)).isClosedEmbedding
  intro z v h
  apply Subtype.ext
  exact RelativeConnectedFinger.injective_before (by change -a < 0; linarith [a_pos])
    ((map_eq_iff sign initialTime z v).mp h)

/-- Four distinct source points form exactly two double fibers, while all
other source pairs remain injective; the whole quotient is used. -/
theorem final_fibers (sign : Fin n → Bool) (z v : Disk) :
    map sign finalTime z = map sign finalTime v ↔
      z = v ∨ ((z : Plane).im = (v : Plane).im ∧
        ((z : Plane).im = 1 / 128 ∨ (z : Plane).im = -1 / 128) ∧
        (((z : Plane).re = 1 ∧ (v : Plane).re = -1) ∨
          ((z : Plane).re = -1 ∧ (v : Plane).re = 1))) := by
  rw [map_eq_iff]
  have h := RelativeConnectedFinger.positive_fibers (s := 1 / 128) (by norm_num) (by norm_num)
    (z : Plane) (v : Plane)
  simpa only [finalTime, a, Subtype.coe_inj, neg_div] using h

/-- Literal chart readouts; no global smooth structure is inferred from a C0 chart. -/
theorem chart_read (sign : Fin n → Bool) (t : Time) (z : Disk) :
    ((FiniteNormalGerms.outsideRangeHomeomorph sign).symm
      ⟨map sign t z, ⟨coordinates t z, rfl⟩⟩ : Ambient) = coordinateFamily t z :=
  congrArg Subtype.val ((FiniteNormalGerms.outsideRangeHomeomorph sign).symm_apply_apply
    (coordinates t z))

end Poincare4D.CoreReembedding.ActualConnectedFinger
