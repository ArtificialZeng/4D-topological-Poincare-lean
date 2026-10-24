import ChildBoundaryReadout

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualChildBoundaryPieceCover
open Set Metric Function Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap fVal)
open ManifoldRelativeImmersion (IPlane ICoord JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map)

/-- Smooth clamp into a complex ball, exactly the identity on its half-radius closed ball. -/
def complexBump (c : ℂ) (r : ℝ) (hr : 0 < r) : ContDiffBump c :=
  ⟨r/2, r, by linarith, by linarith⟩

def complexClamp (c : ℂ) (r : ℝ) (hr : 0 < r) (z : ℂ) : ℂ :=
  c + complexBump c r hr z • (z - c)

theorem complexClamp_contDiff (c : ℂ) (r : ℝ) (hr : 0 < r) : ContDiff ℝ ∞ (complexClamp c r hr) :=
  contDiff_const.add ((complexBump c r hr).contDiff.smul (contDiff_id.sub contDiff_const))

theorem complexClamp_mem (c : ℂ) (r : ℝ) (hr : 0 < r) (z : ℂ) : complexClamp c r hr z ∈ ball c r := by
  rw [mem_ball, dist_eq_norm]
  change ‖c + complexBump c r hr z • (z-c) - c‖ < r
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (complexBump c r hr).nonneg]
  by_cases hd : r ≤ dist z c
  · rw [(complexBump c r hr).zero_of_le_dist hd, zero_mul]
    exact hr
  · have hlt : ‖z-c‖ < r := by simpa [dist_eq_norm] using lt_of_not_ge hd
    calc complexBump c r hr z * ‖z-c‖ ≤ 1 * ‖z-c‖ :=
        mul_le_mul_of_nonneg_right (complexBump c r hr).le_one (norm_nonneg _)
      _ < r := by simpa using hlt

theorem complexClamp_eq (c : ℂ) (r : ℝ) (hr : 0 < r) {z : ℂ} (hz : z ∈ closedBall c (r/2)) :
    complexClamp c r hr z = z := by
  have hb : complexBump c r hr z = 1 := (complexBump c r hr).one_of_mem_closedBall hz
  simp [complexClamp, hb]

theorem shift_contDiff (b : Bool) : ContDiff ℝ ∞ (shift b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_id.sub contDiff_const

/-- A true pointwise child chart yields a GLOBAL smooth plane piece on a positive angular/radial rectangle.
The map is extended by a smooth clamp strictly inside the original chart source. -/
theorem local_piece (T : LevelTree) (w : Vertex T 2) (τ₀ : ℝ) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ r : ℝ, 0 < r ∧ r < 1/16 ∧
      ∃ (e : ℂ → ieSet T (T.children 1 w).1) (K : Set ℂ),
        ContMDiff IPlane JFour ∞ e ∧ IsCompact K ∧
        ∀ (τ d : ℝ), |τ - τ₀| < r → d ∈ Icc (0 : ℝ) r →
          ∀ hz : (R T w-d) • eArg τ ∈ closedBall (0 : ℂ) (R T w),
            truncC3Map T w (Sum.inl ⟨(R T w-d) • eArg τ, hz⟩) ∈ e '' K := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨b, i, hc, hread⟩ := chart_at_angle T w τ₀ hτ₀
  let Q : ℂ → ℂ × ℂ := fun z => (shift b z, 0)
  have hQ : ContDiff ℝ ∞ Q := (shift_contDiff b).prodMk contDiff_const
  have ho : IsOpen (Q ⁻¹' fSrc T (T.children 1 w).1 i) :=
    ((ieFamily T (T.children 1 w).1).isOpen_src i).preimage hQ.continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho (τ₀ : ℂ) hc
  let r : ℝ := min (δ/8) (1/64)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hrδ : r ≤ δ/8 := min_le_left _ _
  have hrsmall : r < 1/16 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let g : ℂ → ℂ × ℂ := Q ∘ complexClamp (τ₀ : ℂ) δ hδ
  have hg : ContDiff ℝ ∞ g := hQ.comp (complexClamp_contDiff _ _ _)
  have hmem (z : ℂ) : g z ∈ fSrc T (T.children 1 w).1 i := hball (complexClamp_mem _ _ _ z)
  let φ := lChartDiffeo (ieFamily T (T.children 1 w).1) i
  let e : ℂ → ieSet T (T.children 1 w).1 := φ.toPartialEquiv ∘ g
  have he : ContMDiff IPlane JFour ∞ e := by
    intro z
    have hp : g z ∈ φ.toPartialEquiv.source := by rw [lChartDiffeo_source]; exact hmem z
    exact (φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hp)).comp z hg.contMDiff.contMDiffAt
  refine ⟨r, hr, hrsmall, e, closedBall (τ₀ : ℂ) (δ/2), he, isCompact_closedBall _ _, ?_⟩
  intro τ d hτ hd hz
  let z : ℂ := ⟨τ, d⟩
  have hzK : z ∈ closedBall (τ₀ : ℂ) (δ/2) := by
    rw [mem_closedBall, dist_eq_norm]
    have hn := Complex.norm_le_abs_re_add_abs_im (z-(τ₀ : ℂ))
    have hre : (z-(τ₀ : ℂ)).re = τ-τ₀ := rfl
    have him : (z-(τ₀ : ℂ)).im = d := by simp [z]
    rw [hre, him, abs_of_nonneg hd.1] at hn
    linarith [hd.2]
  refine ⟨z, hzK, ?_⟩
  have hgEq : g z = (shift b z, 0) := by
    dsimp [g, Q]
    rw [complexClamp_eq _ _ _ hzK]
  change φ.toPartialEquiv (g z) = _
  rw [show φ.toPartialEquiv (g z) = fMap T (T.children 1 w).1 i ⟨g z, hmem z⟩ from
    lChartDiffeo_apply _ _ _ (hmem z)]
  have hread' := hread z (hgEq ▸ hmem z) hd.1 (lt_of_le_of_lt hd.2 hrsmall)
  have hv : (⟨g z, hmem z⟩ : fSrc T (T.children 1 w).1 i) = ⟨(shift b z, 0), hgEq ▸ hmem z⟩ := Subtype.ext hgEq
  rw [hv, hread']
  rfl
end Poincare4D.ActualChildBoundaryPieceCover
