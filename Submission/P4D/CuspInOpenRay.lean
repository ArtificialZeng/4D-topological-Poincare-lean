import Submission.P4D.Port436
import Submission.P4D.RadialCuspProducer
import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! CX010: the width is produced from the original open neighborhood. -/
noncomputable section
set_option autoImplicit false
namespace CuspInOpenRay
open Set Metric Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def width (c : ℝ) (V : Set (ℝ × E)) (t : ℝ) : ℝ :=
  min 1 (Metric.infDist (max c t, (0 : E)) Vᶜ / 2)

omit [NormedSpace ℝ E] in
theorem continuous_width (c : ℝ) (V : Set (ℝ × E)) : Continuous (width c V) := by
  exact continuous_const.min
    (((continuous_infDist_pt Vᶜ).comp
      ((continuous_const.max continuous_id).prodMk continuous_const)).div_const 2)

omit [NormedSpace ℝ E] in
theorem width_pos (c : ℝ) (V : Set (ℝ × E)) (hV : IsOpen V)
    (hzero : (0, (0 : E)) ∉ V) (hray : ∀ t, c ≤ t → (t, (0 : E)) ∈ V) :
    ∀ t, 0 < width c V t := by
  intro t
  have hne : Vᶜ.Nonempty := ⟨(0, 0), hzero⟩
  have hx : (max c t, (0 : E)) ∉ Vᶜ := by
    simpa using hray (max c t) (le_max_left c t)
  have hd : 0 < infDist (max c t, (0 : E)) Vᶜ :=
    (hV.isClosed_compl.notMem_iff_infDist_pos hne).mp hx
  exact lt_min (by norm_num) (half_pos hd)

theorem cusp_range_subset (c scale : ℝ) (hscale : 0 < scale)
    (V : Set (ℝ × E)) (hV : IsOpen V) (hzero : (0, (0 : E)) ∉ V)
    (hray : ∀ t, c ≤ t → (t, (0 : E)) ∈ V) :
    range (RadialCuspProducer.cusp c scale (width c V)) ⊆ V := by
  rintro _ ⟨x, rfl⟩
  let y := RadialCuspProducer.cusp c scale (width c V) x
  have hb := RadialCuspProducer.cusp_image_bound c scale hscale
    (width c V) (width_pos c V hV hzero hray) x
  have hw : width c V y.1 ≤ infDist (y.1, (0 : E)) Vᶜ / 2 := by
    change min 1 (infDist (max c y.1, (0 : E)) Vᶜ / 2) ≤ _
    rw [max_eq_right (show c ≤ y.1 from hb.1.le)]
    exact min_le_right _ _
  have hd : dist (y.1, (0 : E)) y < infDist (y.1, (0 : E)) Vᶜ := by
    have hdist : dist (y.1, (0 : E)) y = ‖y.2‖ := by simp [Prod.dist_eq]
    rw [hdist]
    have hn := infDist_nonneg (x := (y.1, (0 : E))) (s := Vᶜ)
    have hlt : ‖y.2‖ < width c V y.1 := hb.2
    linarith
  exact not_not.mp (Metric.notMem_of_dist_lt_infDist hd)

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def G (V : Set (ℝ × E3)) : ℝ × E3 → ℝ × E3 :=
  RadialCuspProducer.cusp (3 / 4) (1 / (4 * Real.exp 1)) (width (3 / 4) V)

theorem G_properties (V : Set (ℝ × E3)) (hV : IsOpen V)
    (hzero : (0, (0 : E3)) ∉ V) (hray : ∀ t, 3 / 4 ≤ t → (t, (0 : E3)) ∈ V) :
    IsOpenEmbedding (G V) ∧
    IsProperMap (fun x : RadialCuspProducer.ClosedHalf E3 => G V x.1) ∧
    range (G V) ⊆ V ∧ G V (1, 0) = (1, 0) := by
  have hs : (0 : ℝ) < 1 / (4 * Real.exp 1) :=
    div_pos (by norm_num) (mul_pos (by norm_num) (Real.exp_pos 1))
  refine ⟨RadialCuspProducer.cusp_openEmbedding _ _ hs _ (continuous_width _ _)
      (width_pos _ _ hV hzero hray),
    RadialCuspProducer.cusp_half_proper _ _ hs _ (continuous_width _ _)
      (width_pos _ _ hV hzero hray),
    cusp_range_subset _ _ hs _ hV hzero hray, ?_⟩
  rw [G, RadialCuspProducer.cusp_center]
  apply Prod.ext
  · dsimp
    field_simp
    norm_num
  · rfl

/-- A concrete nonempty original neighborhood, without fitted width input. -/
theorem positive_halfspace_calibration :
    IsOpenEmbedding (G {x : ℝ × E3 | 0 < x.1}) ∧
    IsProperMap (fun x : RadialCuspProducer.ClosedHalf E3 =>
      G {x : ℝ × E3 | 0 < x.1} x.1) ∧
    range (G {x : ℝ × E3 | 0 < x.1}) ⊆ {x : ℝ × E3 | 0 < x.1} ∧
    G {x : ℝ × E3 | 0 < x.1} (1, 0) = (1, 0) := by
  apply G_properties
  · exact isOpen_lt continuous_const continuous_fst
  · simp
  · intro t ht
    change 0 < t
    linarith

end CuspInOpenRay
