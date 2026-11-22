import GPLCompressionRoundingBands

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.Thm51Rows34
open R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

variable {X : Type*} [TopologicalSpace X] {τ : C(S1 × S1, X)}

theorem compressionPhase_zero (β : S1) : compressionPhase β 0 = β := by
  apply Subtype.ext
  simp [compressionPhase]

theorem compressionPhase_continuous (β : S1) : Continuous (compressionPhase β) :=
  (continuous_const.mul (continuous_subtype_val.comp
    (Circle.exp.continuous.comp (continuous_const.mul continuous_id)))).subtype_mk _

/-- Geometric admissions for one band size in the original complement.
The chart admits actual annular radial and angular offsets. Its cap
and torus reads are specified only on the portions used in the paste. -/
structure CompressionNormalTube (K : TorusCompression τ) (δ : ℝ) where
  positive : 0 < δ
  small : δ < 1
  chart : OpenPartialHomeomorph (ℂ × ℂ) X
  in_source : ∀ (u : S1) (r α : ℝ), |r| ≤ δ → |α| ≤ δ →
    ((1 + r)⁻¹ • (u : ℂ), (compressionPhase K.phase α : ℂ)) ∈ chart.source
  torus_read : ∀ (u : S1) (α : ℝ), |α| ≤ δ →
    chart ((u : ℂ), (compressionPhase K.phase α : ℂ)) = τ (u, compressionPhase K.phase α)
  cap_read : ∀ z : UnitDisk, (1 : ℝ) / 2 < ‖(z : ℂ)‖ → |‖(z : ℂ)‖⁻¹ - 1| ≤ δ →
    chart ((z : ℂ), (K.phase : ℂ)) = K.cap z

/-- The rim agreement follows from the frozen boundary equation and a
read of the torus at the marked phase. -/
theorem compression_rim_read_of_torus (K : TorusCompression τ)
    (c : OpenPartialHomeomorph (ℂ × ℂ) X) (u : S1)
    (h : c ((u : ℂ), (K.phase : ℂ)) = τ (u, K.phase)) :
    c ((u : ℂ), (K.phase : ℂ)) = K.cap (rim u) :=
  h.trans (K.cap_boundary u).symm

theorem CompressionNormalTube.rim_read {K : TorusCompression τ} {δ : ℝ}
    (A : CompressionNormalTube K δ) (u : S1) :
    A.chart ((u : ℂ), (K.phase : ℂ)) = K.cap (rim u) := by
  have h := A.torus_read u 0 (by simpa using A.positive.le)
  rw [compressionPhase_zero] at h
  exact compression_rim_read_of_torus K A.chart u h

/-- The admitted tube can be read against the torus of the actual
Row3Geometry. The two frozen distinguished-torus equalities transfer
that read to the torus used by the literal compression. -/
def row3CompressionNormalTube {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q)
    (a : PortIndex Q 1) (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1)
    (c : OpenPartialHomeomorph (ℂ × ℂ) (Complement Q))
    (hsource : ∀ (u : S1) (r α : ℝ), |r| ≤ δ → |α| ≤ δ →
      ((1 + r)⁻¹ • (u : ℂ), (compressionPhase (R.compression a.1 a.2).phase α : ℂ)) ∈ c.source)
    (htorus : ∀ (u : S1) (α : ℝ), |α| ≤ δ →
      c ((u : ℂ), (compressionPhase (R.compression a.1 a.2).phase α : ℂ)) =
        E.torus a (u, compressionPhase (R.compression a.1 a.2).phase α))
    (hcap : ∀ z : UnitDisk, (1 : ℝ) / 2 < ‖(z : ℂ)‖ → |‖(z : ℂ)‖⁻¹ - 1| ≤ δ →
      c ((z : ℂ), ((R.compression a.1 a.2).phase : ℂ)) = (R.compression a.1 a.2).cap z) :
    CompressionNormalTube (R.compression a.1 a.2) δ where
  positive := hδ
  small := hsmall
  chart := c
  in_source := hsource
  torus_read := by
    intro u α hα
    exact (htorus u α hα).trans (congrArg
      (fun f : C(S1 × S1, Complement Q) => f (u, compressionPhase (R.compression a.1 a.2).phase α))
      (row3Compression_torus_eq R E a)).symm
  cap_read := hcap

variable {K : TorusCompression τ} {δ : ℝ} (A : CompressionNormalTube K δ)

def roundingCoordinates (b : Bool) (q : unitInterval × compressionBand δ b) : ℂ × ℂ :=
  let s := compressionDepth b q.2
  let v := roundingProfile δ q.1 s
  ((1 + v)⁻¹ • (compressionBandDirection A.small b q.2 : ℂ),
    (compressionPhase K.phase (roundingAngle b s v) : ℂ))

theorem roundingCoordinates_in_source (b : Bool) (q : unitInterval × compressionBand δ b) :
    roundingCoordinates A b q ∈ A.chart.source := by
  have hv := (roundingProfile_abs δ q.1 (compressionDepth b q.2)).trans q.2.property
  exact A.in_source _ _ _ hv (roundingAngle_abs q.2.property hv)

theorem roundingCoordinates_continuous (b : Bool) : Continuous (roundingCoordinates A b) := by
  let s : unitInterval × compressionBand δ b → ℝ := fun q => compressionDepth b q.2
  let v : unitInterval × compressionBand δ b → ℝ := fun q => roundingProfile δ q.1 (s q)
  have hs : Continuous s := (compressionDepth_continuous b).comp
    (continuous_subtype_val.comp continuous_snd)
  have hv : Continuous v := (roundingProfile_continuous δ).comp (continuous_fst.prodMk hs)
  have hr : Continuous (fun q => (1 + v q)⁻¹) := by
    apply (continuous_const.add hv).inv₀
    intro q
    have h := (abs_le.mp ((roundingProfile_abs δ q.1 (s q)).trans q.2.property)).1
    change 1 + v q ≠ 0
    exact ne_of_gt (by change -δ ≤ v q at h; linarith [A.small])
  have hu : Continuous (fun q : unitInterval × compressionBand δ b =>
      (compressionBandDirection A.small b q.2 : ℂ)) :=
    continuous_subtype_val.comp ((compressionBandDirection_continuous A.small b).comp continuous_snd)
  have hα : Continuous (fun q => roundingAngle b (s q) (v q)) :=
    continuous_const.mul ((hs.sub hv).div_const _)
  exact (hr.smul hu).prodMk
    (continuous_subtype_val.comp ((compressionPhase_continuous K.phase).comp hα))

/-- All points of the closed bands have their exact original read at time
zero. The original torus and cap are used on their original pieces. -/
theorem roundingCoordinates_initial (b : Bool) (p : compressionBand δ b) :
    A.chart (roundingCoordinates A b (0, p)) = K.sphere p := by
  let s := compressionDepth b p
  let u := compressionBandDirection A.small b p
  have hsm : |s| ≤ δ := p.property
  change A.chart ((1 + roundingProfile δ 0 s)⁻¹ • (u : ℂ),
    (compressionPhase K.phase (roundingAngle b s (roundingProfile δ 0 s)) : ℂ)) = _
  rw [roundingProfile_initial]
  rcases p.val.property with hside | hcap
  · have hs : s = -2 * compressionHeight b p := compressionDepth_side b p hside
    have hh : 0 ≤ compressionHeight b p := by
      cases b
      · exact unitInterval.nonneg p.val.val.2
      · exact sub_nonneg.mpr (unitInterval.le_one p.val.val.2)
    have hs0 : s ≤ 0 := by linarith
    have hu : u = ⟨(p.val.val.1 : ℂ), mem_sphere_zero_iff_norm.mpr hside⟩ := by
      apply Subtype.ext
      change ‖(p.val.val.1 : ℂ)‖⁻¹ • (p.val.val.1 : ℂ) = (p.val.val.1 : ℂ)
      rw [hside, inv_one, one_smul]
    have ha0 : |roundingAngle b s 0| ≤ δ := roundingAngle_abs hsm (by simpa using A.positive.le)
    rw [max_eq_right hs0, add_zero, inv_one, one_smul, A.torus_read _ _ ha0,
      compressionSphere_side K _ hside, hu]
    have he : compressionPhase K.phase (roundingAngle b s 0) = turn K.phase p.val.val.2 := by
      change compressionPhase K.phase (roundingAngle b s 0) =
        compressionPhase K.phase (p.val.val.2 : ℝ)
      cases b
      · have h : roundingAngle false s 0 = (p.val.val.2 : ℝ) := by
          rw [hs]
          simp [roundingAngle, compressionHeight]
          ring
        rw [h]
      · have h : (p.val.val.2 : ℝ) = 1 + roundingAngle true s 0 := by
          rw [hs]
          simp [roundingAngle, compressionHeight]
          ring
        rw [h, compressionPhase_one_add]
    rw [he]
  · have hρ := compressionBand_radius A.small b p p.property
    have hr : 0 < ‖(p.val.val.1 : ℂ)‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans hρ
    have hr₁ : ‖(p.val.val.1 : ℂ)‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using p.val.val.1.property
    have hs : s = ‖(p.val.val.1 : ℂ)‖⁻¹ - 1 := compressionDepth_cap_band A.small b p p.property hcap
    have hnon : 0 ≤ s := by
      rw [hs]
      exact sub_nonneg.mpr (by simpa only [inv_one] using inv_anti₀ hr hr₁)
    have hc : p.val ∈ TorusCompression.piece false := hcap
    have hrad : (1 + s)⁻¹ • (u : ℂ) = (p.val.val.1 : ℂ) := by
      change (1 + s)⁻¹ • (‖(p.val.val.1 : ℂ)‖⁻¹ • (p.val.val.1 : ℂ)) = _
      have ht : 1 + s = ‖(p.val.val.1 : ℂ)‖⁻¹ := by rw [hs]; ring
      rw [ht, inv_inv, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hangle : roundingAngle b s s = 0 := by simp [roundingAngle]
    have hcapBand : |‖(p.val.val.1 : ℂ)‖⁻¹ - 1| ≤ δ := by rwa [← hs]
    rw [max_eq_left hnon, hrad, hangle, compressionPhase_zero, A.cap_read _ hρ hcapBand,
      compressionSphere_cap K _ hc]

/-- No displacement of the original map at the outer edge of either band. -/
theorem roundingCoordinates_boundary (b : Bool) (t : unitInterval) (p : compressionBand δ b)
    (hp : δ ≤ |compressionDepth b p|) :
    A.chart (roundingCoordinates A b (t, p)) = K.sphere p := by
  have he : roundingCoordinates A b (t, p) = roundingCoordinates A b (0, p) := by
    dsimp only [roundingCoordinates]
    rw [roundingProfile_exterior A.positive hp, roundingProfile_initial]
  rw [he, roundingCoordinates_initial]

theorem roundingCoordinates_rim (b : Bool) (t : unitInterval) (p : compressionBand δ b)
    (hp : compressionDepth b p = 0) :
    A.chart (roundingCoordinates A b (t, p)) = K.sphere p := by
  have he : roundingCoordinates A b (t, p) = roundingCoordinates A b (0, p) := by
    unfold roundingCoordinates
    simp only [hp, roundingProfile_rim]
  rw [he, roundingCoordinates_initial]

end Poincare4D.Thm51Rows34
