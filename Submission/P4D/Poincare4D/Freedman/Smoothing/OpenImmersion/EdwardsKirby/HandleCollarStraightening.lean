import Submission.P4D.Port436
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

noncomputable section

/-! The actual first step of Edwards--Kirby Lemma 4.1, k=1,n=3.
The input may mix the side and spatial coordinates. The inner conjugation
uses the width at the actual output spatial point, not the input point. -/

noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyRelativeHandle
open Set Topology Function
open scoped unitInterval ContinuousMap

abbrev Spatial := Fin 3 → ℝ
abbrev Side := Set.Icc (-1 : ℝ) 1
abbrev SpatialCube := Metric.closedBall (0 : Spatial) 4
abbrev HandleSource := Side × SpatialCube
abbrev HandleSpace := Side × Spatial

instance : CompactSpace SpatialCube :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Spatial) 4)

def inclusion : C(HandleSource, HandleSpace) :=
  ⟨fun p => (p.1, p.2.1), continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩

/-- The paper's proper-boundary condition, not compact-preimage properness. -/
abbrev Emb1 := {e : C(HandleSource, HandleSpace) //
  Injective e ∧
  (∀ p, |((e p).1 : ℝ)| = 1 ↔ |(p.1 : ℝ)| = 1) ∧
  (∀ p, |(p.1 : ℝ)| = 1 → e p = inclusion p)}

def inclusionEmbedding : Emb1 := ⟨inclusion, by
  refine ⟨?_, fun _ => Iff.rfl, fun _ _ => rfl⟩
  intro p q hpq
  apply Prod.ext
  · exact congrArg (fun r : HandleSpace => r.1) hpq
  · apply Subtype.ext
    exact congrArg (fun r : HandleSpace => r.2) hpq⟩

/-- Compact domain and the same target topology make every input a closed embedding. -/
theorem isClosedEmbedding_embedding (e : Emb1) : IsClosedEmbedding e.1 :=
  e.1.continuous.isClosedEmbedding e.property.1

def collarWeight (z : Spatial) : ℝ := max 0 (min 1 (7 - 2 * ‖z‖))

theorem collarWeight_bounds (z : Spatial) : 0 ≤ collarWeight z ∧ collarWeight z ≤ 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem collarWeight_eq_one {z : Spatial} (hz : ‖z‖ ≤ 3) : collarWeight z = 1 := by
  simp only [collarWeight]
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem collarWeight_eq_zero {z : Spatial} (hz : 7 / 2 ≤ ‖z‖) : collarWeight z = 0 := by
  simp only [collarWeight]
  exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

@[fun_prop] private theorem continuous_collarWeight : Continuous collarWeight := by
  unfold collarWeight
  fun_prop

def collarWidth (t : unitInterval) (z : Spatial) : ℝ := 1 - (t : ℝ) * collarWeight z / 2

theorem collarWidth_bounds (t : unitInterval) (z : Spatial) :
    1 / 2 ≤ collarWidth t z ∧ collarWidth t z ≤ 1 := by
  have hc := collarWeight_bounds z
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  have hprod0 := mul_nonneg ht0 hc.1
  have hprod1 : (t : ℝ) * collarWeight z ≤ 1 :=
    (mul_le_mul_of_nonneg_right ht1 hc.1).trans (by simpa using hc.2)
  dsimp [collarWidth]
  constructor <;> nlinarith

private theorem collarWidth_pos (t : unitInterval) (z : Spatial) : 0 < collarWidth t z :=
  lt_of_lt_of_le (by norm_num) (collarWidth_bounds t z).1

private theorem continuous_collarWidth : Continuous (fun p : unitInterval × Spatial =>
    collarWidth p.1 p.2) := by
  unfold collarWidth
  fun_prop

private def normalized (t : unitInterval) (p : HandleSource) : HandleSource :=
  (projIcc (-1 : ℝ) 1 (by norm_num) ((p.1 : ℝ) / collarWidth t p.2.1), p.2)

private theorem normalized_val {t : unitInterval} {p : HandleSource}
    (hp : |(p.1 : ℝ)| ≤ collarWidth t p.2.1) :
    ((normalized t p).1 : ℝ) = (p.1 : ℝ) / collarWidth t p.2.1 := by
  have hmem : (p.1 : ℝ) / collarWidth t p.2.1 ∈ Icc (-1 : ℝ) 1 := by
    change -1 ≤ (p.1 : ℝ) / collarWidth t p.2.1 ∧ _
    rw [← abs_le, abs_div, abs_of_pos (collarWidth_pos _ _)]
    exact (div_le_one (collarWidth_pos _ _)).mpr hp
  simp only [normalized, projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hmem]

private theorem continuous_normalized : Continuous (fun p : unitInterval × HandleSource =>
    normalized p.1 p.2) := by
  apply Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
  apply continuous_projIcc.comp
  exact (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).div
    (continuous_collarWidth.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
    (fun p => ne_of_gt (collarWidth_pos _ _))

private def shrink (t : unitInterval) (y : HandleSpace) : HandleSpace :=
  (⟨collarWidth t y.2 * (y.1 : ℝ), by
    have hw := collarWidth_bounds t y.2
    have hy : |(y.1 : ℝ)| ≤ 1 := abs_le.mpr y.1.property
    have hnonneg := abs_nonneg (y.1 : ℝ)
    change -1 ≤ collarWidth t y.2 * (y.1 : ℝ) ∧ _
    rw [← abs_le, abs_mul, abs_of_pos (collarWidth_pos _ _)]
    nlinarith⟩, y.2)

private theorem continuous_shrink : Continuous (fun p : unitInterval × HandleSpace =>
    shrink p.1 p.2) := by
  apply Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
  apply Continuous.subtype_mk
  exact (continuous_collarWidth.comp (continuous_fst.prodMk
    (continuous_snd.comp continuous_snd))).mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))

private theorem injective_shrink (t : unitInterval) : Injective (shrink t) := by
  intro y z h
  have hz : y.2 = z.2 := by
    simpa only [shrink] using congrArg (fun r : HandleSpace => r.2) h
  have hb := congrArg (fun p : HandleSpace => (p.1 : ℝ)) h
  apply Prod.ext ?_ hz
  apply Subtype.ext
  dsimp [shrink] at hb
  rw [hz] at hb
  exact mul_left_cancel₀ (ne_of_gt (collarWidth_pos _ _)) hb

private theorem shrink_normalized {t : unitInterval} {p : HandleSource}
    (hp : |(p.1 : ℝ)| ≤ collarWidth t p.2.1) :
    shrink t (inclusion (normalized t p)) = inclusion p := by
  apply Prod.ext
  · apply Subtype.ext
    change collarWidth t p.2.1 * ((normalized t p).1 : ℝ) = (p.1 : ℝ)
    rw [normalized_val hp]
    field_simp [ne_of_gt (collarWidth_pos t p.2.1)]
  · rfl

private def innerMap (e : Emb1) (t : unitInterval) (p : HandleSource) : HandleSpace :=
  shrink t (e.1 (normalized t p))

private theorem innerMap_eq_inclusion_of_edge (e : Emb1) (t : unitInterval)
    (p : HandleSource) (hp : |(p.1 : ℝ)| = collarWidth t p.2.1) :
    innerMap e t p = inclusion p := by
  have hb : |((normalized t p).1 : ℝ)| = 1 := by
    rw [normalized_val hp.le, abs_div, abs_of_pos (collarWidth_pos _ _), hp]
    exact div_self (ne_of_gt (collarWidth_pos _ _))
  unfold innerMap
  rw [e.property.2.2 _ hb]
  exact shrink_normalized hp.le

/-- Compress the given embedding into the variable inner band; keep the
complementary attaching-side collar pointwise fixed. -/
def collarMap (e : Emb1) (t : unitInterval) (p : HandleSource) : HandleSpace :=
  if |(p.1 : ℝ)| ≤ collarWidth t p.2.1 then innerMap e t p else inclusion p

private theorem continuous_collarEvaluation : Continuous
    (fun p : (Emb1 × unitInterval) × HandleSource => collarMap p.1.1 p.1.2 p.2) := by
  have hn : Continuous (fun p : (Emb1 × unitInterval) × HandleSource =>
      normalized p.1.2 p.2) :=
    continuous_normalized.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have he : Continuous (fun p : (Emb1 × unitInterval) × HandleSource =>
      p.1.1.1 (normalized p.1.2 p.2)) :=
    continuous_eval.comp ((continuous_subtype_val.comp
      (continuous_fst.comp continuous_fst)).prodMk hn)
  have hi : Continuous (fun p : (Emb1 × unitInterval) × HandleSource =>
      innerMap p.1.1 p.1.2 p.2) :=
    continuous_shrink.comp ((continuous_snd.comp continuous_fst).prodMk he)
  exact hi.if_le (inclusion.continuous.comp continuous_snd)
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).abs)
    (continuous_collarWidth.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
    (fun p hp => innerMap_eq_inclusion_of_edge _ _ _ hp)

private theorem injective_collarMap (e : Emb1) (t : unitInterval) :
    Injective (collarMap e t) := by
  intro p q hpq
  have hbound (x : HandleSource) :
      |((innerMap e t x).1 : ℝ)| ≤ collarWidth t (innerMap e t x).2 := by
    have hy : |((e.1 (normalized t x)).1 : ℝ)| ≤ 1 :=
      abs_le.mpr (e.1 (normalized t x)).1.property
    change |collarWidth t _ * _| ≤ collarWidth t _
    rw [abs_mul, abs_of_pos (collarWidth_pos _ _)]
    exact mul_le_of_le_one_right (le_of_lt (collarWidth_pos _ _)) hy
  unfold collarMap at hpq
  split_ifs at hpq with hp hq hq
  · have hn := e.property.1 (injective_shrink t hpq)
    have hz : p.2 = q.2 := by
      simpa only [normalized] using congrArg (fun r : HandleSource => r.2) hn
    have hb := congrArg (fun r : HandleSource => (r.1 : ℝ)) hn
    apply Prod.ext ?_ hz
    apply Subtype.ext
    rw [normalized_val hp, normalized_val hq, hz] at hb
    exact (div_left_inj' (ne_of_gt (collarWidth_pos _ _))).mp hb
  · have h := hbound p
    rw [hpq] at h
    exact False.elim (hq h)
  · have h := hbound q
    rw [← hpq] at h
    exact False.elim (hp h)
  · exact inclusionEmbedding.property.1 hpq

private theorem collarMap_attaching (e : Emb1) (t : unitInterval) (p : HandleSource)
    (hp : |(p.1 : ℝ)| = 1) : collarMap e t p = inclusion p := by
  unfold collarMap
  split_ifs with hi
  · exact innerMap_eq_inclusion_of_edge e t p
      (le_antisymm hi (by rw [hp]; exact (collarWidth_bounds _ _).2))
  · rfl

private theorem collarMap_boundary_iff (e : Emb1) (t : unitInterval) (p : HandleSource) :
    |((collarMap e t p).1 : ℝ)| = 1 ↔ |(p.1 : ℝ)| = 1 := by
  constructor
  · intro h
    unfold collarMap at h
    split_ifs at h with hi
    · have hw := collarWidth_bounds t (e.1 (normalized t p)).2
      have ha : |((e.1 (normalized t p)).1 : ℝ)| ≤ 1 :=
        abs_le.mpr (e.1 (normalized t p)).1.property
      have hz : 0 ≤ |((e.1 (normalized t p)).1 : ℝ)| := abs_nonneg _
      change |collarWidth t _ * _| = 1 at h
      have hraw := h
      rw [abs_mul, abs_of_pos (collarWidth_pos _ _)] at h
      have hb : |((e.1 (normalized t p)).1 : ℝ)| = 1 := by nlinarith
      have hn := (e.property.2.1 _).mp hb
      rw [normalized_val hi, abs_div, abs_of_pos (collarWidth_pos _ _)] at hn
      have hedge : |(p.1 : ℝ)| = collarWidth t p.2.1 :=
        (div_eq_one_iff_eq (ne_of_gt (collarWidth_pos _ _))).mp hn
      have he := innerMap_eq_inclusion_of_edge e t p hedge
      change |((innerMap e t p).1 : ℝ)| = 1 at hraw
      rw [he] at hraw
      exact hraw
    · exact h
  · intro hp
    rw [collarMap_attaching e t p hp]
    exact hp

/-- The whole time-dependent proper embedding, with the original attaching
sides fixed at every time, even when the original map mixes all coordinates. -/
def collarEmbedding (e : Emb1) (t : unitInterval) : Emb1 :=
  ⟨⟨collarMap e t, continuous_collarEvaluation.comp
    ((continuous_const : Continuous (fun _ : HandleSource => (e, t))).prodMk continuous_id)⟩,
    injective_collarMap e t, collarMap_boundary_iff e t, collarMap_attaching e t⟩

/-- Joint compact-open continuity, not merely separate pointwise continuity. -/
def collarDeformation : C(Emb1 × unitInterval, Emb1) :=
  ⟨fun p => collarEmbedding p.1 p.2, by
    let F : C((Emb1 × unitInterval) × HandleSource, HandleSpace) :=
      ⟨fun p => collarMap p.1.1 p.1.2 p.2, continuous_collarEvaluation⟩
    exact F.curry.continuous.subtype_mk _⟩

private theorem normalized_eq_of_width_one (t : unitInterval) (p : HandleSource)
    (hw : collarWidth t p.2.1 = 1) : normalized t p = p := by
  apply Prod.ext
  · apply Subtype.ext
    rw [normalized_val (by rw [hw]; exact abs_le.mpr p.1.property), hw, div_one]
  · rfl

private theorem shrink_eq_of_width_one (t : unitInterval) (y : HandleSpace)
    (hw : collarWidth t y.2 = 1) : shrink t y = y := by
  apply Prod.ext
  · apply Subtype.ext
    change collarWidth t y.2 * (y.1 : ℝ) = (y.1 : ℝ)
    rw [hw, one_mul]
  · rfl

theorem collarEmbedding_zero (e : Emb1) : collarEmbedding e 0 = e := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro p
  have hw (z : Spatial) : collarWidth 0 z = 1 := by simp [collarWidth]
  change collarMap e 0 p = e.1 p
  rw [collarMap, ite_eq_left (by rw [hw]; exact abs_le.mpr p.1.property)]
  unfold innerMap
  rw [normalized_eq_of_width_one _ _ (hw _), shrink_eq_of_width_one _ _ (hw _)]

theorem collarEmbedding_inclusion (t : unitInterval) :
    collarEmbedding inclusionEmbedding t = inclusionEmbedding := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro p
  change collarMap inclusionEmbedding t p = inclusion p
  unfold collarMap
  split_ifs with hp
  · exact shrink_normalized hp
  · rfl

/-- At time one the complete attaching-side collar has been straightened. -/
theorem collarEmbedding_one_collar (e : Emb1) (p : HandleSource)
    (hb : 1 / 2 ≤ |(p.1 : ℝ)|) (hz : ‖p.2.1‖ ≤ 3) :
    (collarEmbedding e 1).1 p = inclusion p := by
  have hw : collarWidth 1 p.2.1 = 1 / 2 := by
    simp [collarWidth, collarWeight_eq_one hz]
    norm_num
  change collarMap e 1 p = inclusion p
  unfold collarMap
  split_ifs with hi
  · exact innerMap_eq_inclusion_of_edge e 1 p (by rw [hw] at hi ⊢; exact le_antisymm hi hb)
  · rfl

private def spatialError : C(Emb1 × HandleSource, Spatial) :=
  ⟨fun p => (p.1.1 p.2).2 - p.2.2.1, by
    have he : Continuous (fun p : Emb1 × HandleSource => p.1.1 p.2) :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact (continuous_snd.comp he).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))⟩

/-- A real compact-open neighborhood in the original proper-embedding space. -/
def collarNeighborhood : TopologicalSpace.Opens Emb1 :=
  ⟨{e | MapsTo (spatialError.curry e) univ (Metric.ball 0 (1 / 4))},
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ Metric.isOpen_ball).preimage
      spatialError.curry.continuous⟩

theorem inclusion_mem_collarNeighborhood : inclusionEmbedding ∈ collarNeighborhood := by
  intro p _
  change p.2.1 - p.2.1 ∈ Metric.ball (0 : Spatial) (1 / 4)
  simp

private theorem spatialError_small (e : collarNeighborhood) (p : HandleSource) :
    ‖(e.1.1 p).2 - p.2.1‖ < 1 / 4 := by
  have h := e.property (mem_univ p)
  rw [Metric.mem_ball, dist_zero_right] at h
  exact h

/-- The entire original transverse boundary is unchanged, not merely its
intersection with the attaching sides. -/
theorem collarEmbedding_transverse_boundary (e : collarNeighborhood) (t : unitInterval)
    (p : HandleSource) (hp : ‖p.2.1‖ = 4) :
    (collarEmbedding e.1 t).1 p = e.1.1 p := by
  have hsmall := spatialError_small e p
  have hn := norm_le_norm_sub_add p.2.1 (e.1.1 p).2
  rw [norm_sub_rev, hp] at hn
  have hwi : collarWidth t p.2.1 = 1 := by
    rw [collarWidth, collarWeight_eq_zero (by rw [hp]; norm_num)]
    simp
  have hwo : collarWidth t (e.1.1 p).2 = 1 := by
    rw [collarWidth, collarWeight_eq_zero (by linarith)]
    simp
  change collarMap e.1 t p = e.1.1 p
  rw [collarMap, ite_eq_left (by rw [hwi]; exact abs_le.mpr p.1.property)]
  unfold innerMap
  rw [normalized_eq_of_width_one _ _ hwi, shrink_eq_of_width_one _ _ hwo]

/-- Full boundary in the ambient four-dimensional product coordinates. -/
def sourceBoundary : Set HandleSource :=
  {p | |(p.1 : ℝ)| = 1 ∨ ‖p.2.1‖ = 4}

theorem collarEmbedding_source_boundary (e : collarNeighborhood) (t : unitInterval) :
    EqOn (collarEmbedding e.1 t).1 e.1.1 sourceBoundary := by
  intro p hp
  rcases hp with hb | hz
  · change collarMap e.1 t p = e.1.1 p
    rw [collarMap_attaching _ _ _ hb, e.1.property.2.2 p hb]
  · exact collarEmbedding_transverse_boundary e t p hz

/-- The neighborhood deformation used before relative periodization in
Edwards--Kirby Lemma 4.1. This is not yet the deformation of the whole handle. -/
def attachingSideCollarDeformation : C(collarNeighborhood × unitInterval, Emb1) :=
  collarDeformation.comp
    ⟨fun p => (p.1.1, p.2),
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩

theorem exists_attaching_side_collar_deformation :
    ∃ (P : TopologicalSpace.Opens Emb1) (hi : inclusionEmbedding ∈ P)
      (Ψ : C(P × unitInterval, Emb1)),
      (∀ e : P, Ψ (e, 0) = e.1) ∧
      (∀ (e : P) (p : HandleSource), 1 / 2 ≤ |(p.1 : ℝ)| → ‖p.2.1‖ ≤ 3 →
        (Ψ (e, 1)).1 p = inclusion p) ∧
      (∀ (e : P) t, EqOn (Ψ (e, t)).1 e.1.1 sourceBoundary) ∧
      (∀ t, Ψ (⟨inclusionEmbedding, hi⟩, t) = inclusionEmbedding) := by
  refine ⟨collarNeighborhood, inclusion_mem_collarNeighborhood,
    attachingSideCollarDeformation, ?_, ?_, ?_, ?_⟩
  · intro e
    exact collarEmbedding_zero e.1
  · intro e p hb hz
    exact collarEmbedding_one_collar e.1 p hb hz
  · intro e t
    exact collarEmbedding_source_boundary e t
  · intro t
    exact collarEmbedding_inclusion t

end EdwardsKirbyRelativeHandle
