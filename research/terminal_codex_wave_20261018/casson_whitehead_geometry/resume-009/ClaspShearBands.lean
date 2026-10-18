import ClaspBandShear

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Poincare4D.ClaspBandShear
open Set Metric Topology
open IndependentSignedClasp ClaspRelativeCut

def flatNormal (b side : Bool) (p : Band side) : ℂ :=
  ⟨1/2+(base (bandParameters side p)).im/8,
    (if b then -1 else 1)*(1/2-(if side then 1 else 0))/6*
      (base (bandParameters side p)).im-(p.2:ℂ).im/8⟩

theorem actual_normal_formula (b : Bool) (p : Torus) :
    tubeNormal b (orientedParameters p)=
      ⟨1/2+(base p).im/8,
        ((if b then -1 else 1)*(base p).re*(base p).im-(p.2:ℂ).im)/8⟩ := by
  apply Complex.ext
  · change 1/2+(base (orientedParameters p)).im/8=_
    rw [ReverseClasp.base_orientedParameters]
  · change (crossingHeight b (base (orientedParameters p)).re
      (base (orientedParameters p)).im+((orientedParameters p).2:ℂ).im)/8=_
    rw [ReverseClasp.base_orientedParameters]
    have hr : ((orientedParameters p).2:ℂ).im=-(p.2:ℂ).im := rfl
    rw [hr]
    cases b <;> simp [crossingHeight,sub_eq_add_neg]

theorem base_product_bound (p : Torus) : |(base p).re*(base p).im|≤511/1000 := by
  have hb := (base_annulus p).2
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((base p).re+(base p).im),
    sq_nonneg ((base p).re-(base p).im)]

theorem actual_normal_bounds (b : Bool) (p : Torus) :
    |(tubeNormal b (orientedParameters p)).re-1/2|≤13/100 ∧
      |(tubeNormal b (orientedParameters p)).im|≤7/100 := by
  rw [actual_normal_formula]
  have hy := abs_le.mp (base_im_bound p)
  have hv := abs_le.mp (disk_im p.2)
  have hxy := abs_le.mp (base_product_bound p)
  constructor
  · rw [abs_le]; constructor <;> dsimp <;> linarith
  · rw [abs_le]; cases b <;> constructor <;> dsimp <;> linarith

theorem flatNormal_bounds (b side : Bool) (p : Band side) :
    |(flatNormal b side p).re-1/2|≤13/100 ∧ |(flatNormal b side p).im|≤9/100 := by
  have hy := abs_le.mp (base_im_bound (bandParameters side p))
  have hv := abs_le.mp (disk_im p.2)
  constructor
  · rw [abs_le]; constructor <;> dsimp [flatNormal] <;> linarith
  · rw [abs_le]; cases b <;> cases side <;> constructor <;> dsimp [flatNormal] <;> linarith

theorem frame_norm_le_of_bounds (z : ℂ)
    (hx : |z.re-1/2|≤13/100) (hy : |z.im|≤9/100) : ‖frame z‖≤1 := by
  have hn : ‖z-1/2‖^2=(z.re-1/2)^2+z.im^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp
    ring
  have hx' := sq_le_sq₀ (abs_nonneg (z.re-1/2)) (by norm_num : (0:ℝ)≤13/100) |>.mpr hx
  have hy' := sq_le_sq₀ (abs_nonneg z.im) (by norm_num : (0:ℝ)≤9/100) |>.mpr hy
  rw [sq_abs] at hx' hy'
  rw [frame_norm]
  nlinarith [norm_nonneg (z-1/2)]

theorem raw_frame_actual (b side : Bool) (p : Band side) :
    raw (slope b (bandTime side p))
      (frame (tubeNormal b (orientedParameters (bandParameters side p))))=
        frame (flatNormal b side p) := by
  have hz := actual_normal_bounds b (bandParameters side p)
  have hr : |(frame (tubeNormal b (orientedParameters (bandParameters side p)))).re|≤1 :=
    (Complex.abs_re_le_norm _).trans (frame_norm_le_of_bounds _ hz.1 (hz.2.trans (by norm_num)))
  change frame (tubeNormal b (orientedParameters (bandParameters side p)))-
    (slope b (bandTime side p)*clip (frame (tubeNormal b (orientedParameters (bandParameters side p)))).re:ℝ)*Complex.I=_
  rw [clip_eq hr,actual_normal_formula]
  cases b <;> cases side <;> apply Complex.ext <;> simp [frame,flatNormal,slope,bandTime,bandParameters] <;> ring

/-- Exact entire-band image under a constructed supported homeomorphism.
The radial and reflected normal coordinates are retained at center and rim. -/
theorem plane_actual_band (b side : Bool) (p : Band side) :
    plane b (bandTime side p) (tubeNormal b (orientedParameters (bandParameters side p)))=
      flatNormal b side p := by
  have hz := actual_normal_bounds b (bandParameters side p)
  have hf := flatNormal_bounds b side p
  rw [plane_apply,(raw (slope b (bandTime side p))).radialCompactification_apply_of_norm_le
    (raw_bound b (bandTime side p))
    (frame_norm_le_of_bounds _ hz.1 (hz.2.trans (by norm_num)))
    (by rw [raw_frame_actual]; exact frame_norm_le_of_bounds _ hf.1 hf.2),raw_frame_actual]
  exact frame.symm_apply_apply _

theorem plane_actual_band_inverse (b side : Bool) (p : Band side) :
    (plane b (bandTime side p)).symm (flatNormal b side p)=
      tubeNormal b (orientedParameters (bandParameters side p)) := by
  rw [←plane_actual_band b side p,Homeomorph.symm_apply_apply]

end Poincare4D.ClaspBandShear
