import Poincare4D.Freedman.Casson.FiniteCancellation.TriangularBody

/-! Explicit centered gauge coordinates on the actual triangular body.
The whole marked face has the radial normalization formula, without an
unspecified choice of a body-straightening homeomorphism. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TriangularBodyBall
open Set Metric Topology Bornology
open scoped Pointwise

def centeredBody (r : ℝ) : Set E4 := (-center) +ᵥ body r

theorem convex_centeredBody (r : ℝ) : Convex ℝ (centeredBody r) :=
  (convex_body r).vadd (-center)

theorem isCompact_centeredBody (r : ℝ) : IsCompact (centeredBody r) := by
  rw [centeredBody, ← image_vadd]
  apply (isCompact_body r).image
  change Continuous (fun x : E4 => -center + x)
  fun_prop

theorem centeredBody_mem_nhds {r : ℝ} (hr : 0 < r) : centeredBody r ∈ 𝓝 (0 : E4) := by
  rw [← mem_interior_iff_mem_nhds, centeredBody, interior_vadd]
  simpa only [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_zero] using
    center_mem_interior hr

theorem isVonNBounded_centeredBody (r : ℝ) : IsVonNBounded ℝ (centeredBody r) :=
  NormedSpace.isVonNBounded_of_isBounded ℝ (isCompact_centeredBody r).isBounded

def rescale {r : ℝ} (hr : 0 < r) : E4 ≃ₜ E4 :=
  gaugeRescaleHomeomorph (centeredBody r) (ball (0 : E4) 1)
    (convex_centeredBody r) (centeredBody_mem_nhds hr) (isVonNBounded_centeredBody r)
    (convex_ball (0 : E4) 1) (ball_mem_nhds (0 : E4) zero_lt_one)
    (NormedSpace.isVonNBounded_ball ℝ E4 1)

theorem rescale_image_body {r : ℝ} (hr : 0 < r) :
    rescale hr '' centeredBody r = closedBall (0 : E4) 1 := by
  have h := image_gaugeRescaleHomeomorph_closure
    (convex_centeredBody r) (centeredBody_mem_nhds hr) (isVonNBounded_centeredBody r)
    (convex_ball (0 : E4) 1) (ball_mem_nhds (0 : E4) zero_lt_one)
    (NormedSpace.isVonNBounded_ball ℝ E4 1)
  simpa only [rescale, (isCompact_centeredBody r).isClosed.closure_eq,
    closure_ball (0 : E4) (by norm_num : (1 : ℝ) ≠ 0)] using h

theorem rescale_image_interior {r : ℝ} (hr : 0 < r) :
    rescale hr '' interior (centeredBody r) = ball (0 : E4) 1 := by
  simpa only [rescale, isOpen_ball.interior_eq] using
    image_gaugeRescaleHomeomorph_interior
      (convex_centeredBody r) (centeredBody_mem_nhds hr) (isVonNBounded_centeredBody r)
      (convex_ball (0 : E4) 1) (ball_mem_nhds (0 : E4) zero_lt_one)
      (NormedSpace.isVonNBounded_ball ℝ E4 1)

/-- A specified ambient homeomorphism, centered at the strict interior point. -/
def radialHomeomorph {r : ℝ} (hr : 0 < r) : E4 ≃ₜ E4 :=
  (Homeomorph.addLeft (-center)).trans (rescale hr)

theorem radialHomeomorph_apply {r : ℝ} (hr : 0 < r) (q : E4) :
    radialHomeomorph hr q =
      (gauge (centeredBody r) (q - center) / ‖q - center‖) • (q - center) := by
  change (gauge (centeredBody r) (-center + q) /
    gauge (ball (0 : E4) 1) (-center + q)) • (-center + q) = _
  rw [gauge_ball (by norm_num : (0 : ℝ) ≤ 1), div_one]
  simp only [neg_add_eq_sub]

theorem radialHomeomorph_image_body {r : ℝ} (hr : 0 < r) :
    radialHomeomorph hr '' body r = closedBall (0 : E4) 1 := by
  change (fun q : E4 => rescale hr (-center + q)) '' body r = _
  rw [← image_image]
  simpa only [centeredBody, ← image_vadd, vadd_eq_add] using rescale_image_body hr

theorem radialHomeomorph_image_interior {r : ℝ} (hr : 0 < r) :
    radialHomeomorph hr '' interior (body r) = ball (0 : E4) 1 := by
  change (fun q : E4 => rescale hr (-center + q)) '' interior (body r) = _
  rw [← image_image]
  have hs : (fun q : E4 => -center + q) '' interior (body r) =
      interior (centeredBody r) := by
    rw [centeredBody, interior_vadd, ← image_vadd]
    rfl
  rw [hs]
  exact rescale_image_interior hr

theorem radialHomeomorph_image_frontier {r : ℝ} (hr : 0 < r) :
    radialHomeomorph hr '' frontier (body r) = sphere (0 : E4) 1 := by
  rw [(radialHomeomorph hr).image_frontier, radialHomeomorph_image_body]
  exact frontier_closedBall (0 : E4) (by norm_num : (1 : ℝ) ≠ 0)

/-- Restriction of these same explicit coordinates to the whole closed body. -/
def ballCoordinates {r : ℝ} (hr : 0 < r) : body r ≃ₜ closedBall (0 : E4) 1 :=
  ((radialHomeomorph hr).image (body r)).trans
    (Homeomorph.setCongr (radialHomeomorph_image_body hr))

@[simp] theorem ballCoordinates_value {r : ℝ} (hr : 0 < r) (q : body r) :
    (ballCoordinates hr q : E4) = radialHomeomorph hr q := rfl

theorem gauge_facePoint {r u : ℝ} (hr : 0 < r) {w : ℂ}
    (hu0 : 0 ≤ u) (hu3 : u ≤ 3) (hw : ‖w‖ ≤ r) :
    gauge (centeredBody r) (facePoint u w - center) = 1 := by
  apply (gauge_eq_one_iff_mem_frontier (convex_centeredBody r)
    (centeredBody_mem_nhds hr)).mpr
  have h : -center + facePoint u w ∈
      (Homeomorph.addLeft (-center)) '' frontier (body r) :=
    ⟨_,facePoint_mem_frontier hu0 hu3 hw,rfl⟩
  rw [(Homeomorph.addLeft (-center)).image_frontier] at h
  have hs : (Homeomorph.addLeft (-center)) '' body r = centeredBody r := by
    rw [centeredBody, ← image_vadd]
    rfl
  rw [hs] at h
  simpa only [neg_add_eq_sub] using h

/-- Exact boundary formula for every parameter of the entire marked face. -/
theorem radialHomeomorph_facePoint {r u : ℝ} (hr : 0 < r) {w : ℂ}
    (hu0 : 0 ≤ u) (hu3 : u ≤ 3) (hw : ‖w‖ ≤ r) :
    radialHomeomorph hr (facePoint u w) =
      ‖facePoint u w - center‖⁻¹ • (facePoint u w - center) := by
  rw [radialHomeomorph_apply, gauge_facePoint hr hu0 hu3 hw, one_div]

theorem facePoint_sub_center (u : ℝ) (w : ℂ) :
    facePoint u w - center =
      WithLp.toLp 2 ![(1 / 3 : ℝ),u - 3 / 2,w.re,w.im] := by
  rw [facePoint_value,center_value]
  ext i
  fin_cases i <;> norm_num

theorem radialHomeomorph_facePoint_mem_sphere {r u : ℝ} (hr : 0 < r) {w : ℂ}
    (hu0 : 0 ≤ u) (hu3 : u ≤ 3) (hw : ‖w‖ ≤ r) :
    radialHomeomorph hr (facePoint u w) ∈ sphere (0 : E4) 1 := by
  rw [← radialHomeomorph_image_frontier hr]
  exact mem_image_of_mem _ (facePoint_mem_frontier hu0 hu3 hw)

theorem ballCoordinates_facePoint {r u : ℝ} (hr : 0 < r) {w : ℂ}
    (hu0 : 0 ≤ u) (hu3 : u ≤ 3) (hw : ‖w‖ ≤ r) :
    (ballCoordinates hr ⟨facePoint u w,facePoint_mem_body hu0 hu3 hw⟩ : E4) =
      ‖facePoint u w - center‖⁻¹ • (facePoint u w - center) :=
  radialHomeomorph_facePoint hr hu0 hu3 hw

end Poincare4D.TriangularBodyBall
