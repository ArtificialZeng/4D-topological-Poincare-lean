import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.HandleCollarStraightening

/-! A concrete nonidentity input: the side coordinate genuinely depends on a
spatial coordinate. It belongs to the actual deformation neighborhood. -/

noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyRelativeHandle
open Set Topology Function
open scoped ContinuousMap

private def examplePhase (z : Spatial) : ℝ := (1 / 8) * max (-1) (min 1 (z 0))

private theorem examplePhase_bounds (z : Spatial) :
    -(1 / 8) ≤ examplePhase z ∧ examplePhase z ≤ 1 / 8 := by
  have h0 : (-1 : ℝ) ≤ max (-1) (min 1 (z 0)) := le_max_left _ _
  have h1 : max (-1 : ℝ) (min 1 (z 0)) ≤ 1 :=
    max_le (by norm_num) (min_le_left _ _)
  dsimp [examplePhase]
  constructor <;> linarith

private theorem example_den_pos (b : Side) (z : Spatial) :
    0 < 1 + examplePhase z * (b : ℝ) := by
  have ha := examplePhase_bounds z
  have hb := b.property
  have hprod : |examplePhase z * (b : ℝ)| ≤ 1 / 8 := by
    rw [abs_mul]
    have habs : |examplePhase z| ≤ 1 / 8 := abs_le.mpr ha
    have hbabs : |(b : ℝ)| ≤ 1 := abs_le.mpr hb
    calc
      _ ≤ (1 / 8) * |(b : ℝ)| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ ≤ (1 / 8) * 1 := mul_le_mul_of_nonneg_left hbabs (by norm_num)
      _ = _ := by norm_num
  have hlo := (abs_le.mp hprod).1
  linarith

private def exampleSide (b : Side) (z : Spatial) : Side :=
  ⟨((b : ℝ) + examplePhase z) / (1 + examplePhase z * (b : ℝ)), by
    have ha := examplePhase_bounds z
    have hb0 : -1 ≤ (b : ℝ) := b.property.1
    have hb1 : (b : ℝ) ≤ 1 := b.property.2
    have hd := example_den_pos b z
    constructor
    · apply (le_div_iff₀ hd).mpr
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + (b : ℝ))
        (by linarith : 0 ≤ 1 + examplePhase z)]
    · apply (div_le_iff₀ hd).mpr
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - (b : ℝ))
        (by linarith : 0 ≤ 1 - examplePhase z)]⟩

private theorem exampleSide_endpoint (b : Side) (z : Spatial) :
    |(exampleSide b z : ℝ)| = 1 ↔ |(b : ℝ)| = 1 := by
  have ha := examplePhase_bounds z
  have hd := ne_of_gt (example_den_pos b z)
  have hplus : (exampleSide b z : ℝ) = 1 ↔ (b : ℝ) = 1 := by
    change ((b : ℝ) + examplePhase z) / (1 + examplePhase z * (b : ℝ)) = 1 ↔ _
    rw [div_eq_one_iff_eq hd]
    constructor <;> intro h
    · have hm : ((b : ℝ) - 1) * (1 - examplePhase z) = 0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (by linarith))
    · rw [h]; ring
  have hminus : (exampleSide b z : ℝ) = -1 ↔ (b : ℝ) = -1 := by
    change ((b : ℝ) + examplePhase z) / (1 + examplePhase z * (b : ℝ)) = -1 ↔ _
    rw [div_eq_iff hd]
    constructor <;> intro h
    · have hm : ((b : ℝ) + 1) * (1 + examplePhase z) = 0 := by nlinarith
      exact (eq_neg_iff_add_eq_zero).mpr
        ((mul_eq_zero.mp hm).resolve_right (by linarith))
    · rw [h]; ring
  rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1), abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
  exact or_congr hplus hminus

private theorem exampleSide_fixed (b : Side) (z : Spatial) (hb : |(b : ℝ)| = 1) :
    exampleSide b z = b := by
  apply Subtype.ext
  change ((b : ℝ) + examplePhase z) / (1 + examplePhase z * (b : ℝ)) = (b : ℝ)
  apply (div_eq_iff (ne_of_gt (example_den_pos b z))).mpr
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hb with h | h
  · rw [h]; ring
  · rw [h]; ring

/-- A true coordinate-mixing proper embedding, not an identity-only witness. -/
def mixedSideEmbedding : Emb1 :=
  ⟨⟨fun p => (exampleSide p.1 p.2.1, p.2.1), by
    apply Continuous.prodMk ?_ (continuous_subtype_val.comp continuous_snd)
    apply Continuous.subtype_mk
    have hb : Continuous (fun p : HandleSource => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hz : Continuous (fun p : HandleSource => p.2.1 0) :=
      (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
    have ha : Continuous (fun p : HandleSource => examplePhase p.2.1) :=
      continuous_const.mul (continuous_const.max (continuous_const.min hz))
    exact (hb.add ha).div (continuous_const.add (ha.mul hb))
      (fun p => ne_of_gt (example_den_pos p.1 p.2.1))⟩, by
    refine ⟨?_, ?_, ?_⟩
    · intro p q h
      have hz : p.2 = q.2 := Subtype.ext (congrArg (fun r : HandleSpace => r.2) h)
      have hb := congrArg (fun r : HandleSpace => (r.1 : ℝ)) h
      change ((p.1 : ℝ) + examplePhase p.2.1) / (1 + examplePhase p.2.1 * (p.1 : ℝ)) =
        ((q.1 : ℝ) + examplePhase q.2.1) / (1 + examplePhase q.2.1 * (q.1 : ℝ)) at hb
      rw [hz] at hb
      have hc := (div_eq_div_iff (ne_of_gt (example_den_pos p.1 q.2.1))
        (ne_of_gt (example_den_pos q.1 q.2.1))).mp hb
      have ha := examplePhase_bounds q.2.1
      have hpos : 0 < 1 - examplePhase q.2.1 * examplePhase q.2.1 := by nlinarith
      have hm : ((p.1 : ℝ) - (q.1 : ℝ)) *
          (1 - examplePhase q.2.1 * examplePhase q.2.1) = 0 := by nlinarith [hc]
      apply Prod.ext ?_ hz
      exact Subtype.ext (sub_eq_zero.mp
        ((mul_eq_zero.mp hm).resolve_right (ne_of_gt hpos)))
    · intro p
      exact exampleSide_endpoint p.1 p.2.1
    · intro p hp
      exact Prod.ext (exampleSide_fixed p.1 p.2.1 hp) rfl⟩

theorem mixedSideEmbedding_mem_collarNeighborhood : mixedSideEmbedding ∈ collarNeighborhood := by
  intro p _
  change p.2.1 - p.2.1 ∈ Metric.ball (0 : Spatial) (1 / 4)
  simp

private def examplePoint : HandleSource :=
  (⟨0, by constructor <;> norm_num⟩,
    ⟨fun _ => 1, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)).mpr (fun _ => by norm_num)⟩)

theorem mixedSideEmbedding_ne_inclusion : mixedSideEmbedding ≠ inclusionEmbedding := by
  intro h
  have he := congrArg (fun e : Emb1 => ((e.1 examplePoint).1 : ℝ)) h
  norm_num [mixedSideEmbedding, examplePoint, exampleSide, examplePhase, inclusionEmbedding,
    inclusion] at he

end EdwardsKirbyRelativeHandle
