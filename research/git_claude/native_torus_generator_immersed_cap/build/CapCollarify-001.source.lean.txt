import ImmersedCapTarget

/-!
# CL-NATIVE-TORUS-GENERATOR-IMMERSED-CAP: the derived cap, collarified

Everything here is internal; no smoothing or immersion of the cap is assumed.

1. **Cap (`exists_cap`).** The null cut loop `u ↦ c(u, β)` in `Y` bounds a continuous disk
   `F : C(closedBall 0 1, Y)` with `F(w) = c(w, β)` on `‖w‖ = 1`
   (`exists_continuous_closedBall_of_nullhomotopic`). `capExt F` extends it by radial retraction.
2. **Radial profile.** Put `η = min ε (1/4) / 4` (`collarEta`), let `μ` (`bump`) be a smooth bump in `[0, 1]`
   equal to `1` on `[1 − 3η, 1 + 3η]` and `0` for `r ≤ 1 − 4η` or `r ≥ 1 + 4η`, and put
   `ρ(r) = 1 + μ(r)(r − 1)` (`radial`). Then `ρ` is smooth, `|ρ − 1| < 4η ≤ ε`, `ρ = r` on the collar
   `|r − 1| ≤ 3η`, and `ρ(1/2) = 1`.
3. **Collared cap (`collarCap`).**
   `δ(z) = F̃(2z)` for `‖z‖ ≤ 1/2`, and `δ(z) = c(ρ(‖z‖) z/‖z‖, β)` otherwise.
   - Seam `‖z‖ = 1/2` (`collarCap_seam`): `F̃(2z) = c(2z, β)`, by the cap boundary law.
   - `δ` is continuous (`continuous_collarCap`).
   - Off `closedBall 0 (1/2)` it is the chart composed with a smooth map, so smooth (`collarCap_smooth`).
   - On the collar `|‖z‖ − 1| ≤ 3η` it is the literal chart line `c(z, β)` (`collarCap_collar`). The chart line
     is immersed because `c` is a local diffeomorphism and `z ↦ (z, β)` has injective derivative
     (`chartLine_injective`, `collarCap_immersion`).
   - Every value lies in `Y` (`collarCap_mem`): cap values by construction, chart values because
     `(ρ(‖z‖) z/‖z‖, β)` lies in `annulus ε`.

Interiority is never assumed for the cap: it follows from `Y`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.NativeImmersedCap

open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open CoreReembedding.WhitneyGeneralPosition (Ambient)

/-! ### The radial profile -/

/-- The collar parameter `η = min ε (1/4) / 4`. -/
def collarEta (ε : ℝ) : ℝ := min ε (1 / 4) / 4

theorem collarEta_pos {ε : ℝ} (hε : 0 < ε) : 0 < collarEta ε := by
  unfold collarEta; positivity

theorem collarEta_le {ε : ℝ} : 4 * collarEta ε ≤ ε ∧ 4 * collarEta ε ≤ 1 / 4 := by
  unfold collarEta
  constructor
  · have := min_le_left ε (1 / 4); linarith
  · have := min_le_right ε (1 / 4); linarith

/-- The bump `μ`: `1` on `[1 − 3η, 1 + 3η]`, `0` outside `(1 − 4η, 1 + 4η)`. -/
def bump (η r : ℝ) : ℝ :=
  Real.smoothTransition ((r - (1 - 4 * η)) / η) * (1 - Real.smoothTransition ((r - (1 + 3 * η)) / η))

/-- The radial profile `ρ(r) = 1 + μ(r)(r − 1)`. -/
def radial (η r : ℝ) : ℝ := 1 + bump η r * (r - 1)

theorem contDiff_radial (η : ℝ) : ContDiff ℝ ∞ (radial η) := by
  unfold radial bump
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  fun_prop

theorem bump_mem (η r : ℝ) : 0 ≤ bump η r ∧ bump η r ≤ 1 := by
  unfold bump
  have a0 := Real.smoothTransition.nonneg ((r - (1 - 4 * η)) / η)
  have a1 := Real.smoothTransition.le_one ((r - (1 - 4 * η)) / η)
  have b0 := Real.smoothTransition.nonneg ((r - (1 + 3 * η)) / η)
  have b1 := Real.smoothTransition.le_one ((r - (1 + 3 * η)) / η)
  constructor
  · nlinarith
  · nlinarith

theorem bump_eq_one {η r : ℝ} (hη : 0 < η) (hr : |r - 1| ≤ 3 * η) : bump η r = 1 := by
  rw [abs_le] at hr
  unfold bump
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos]
  · ring
  · apply div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  · rw [le_div_iff₀ hη]; linarith

theorem bump_eq_zero_low {η r : ℝ} (hη : 0 < η) (hr : r ≤ 1 - 4 * η) : bump η r = 0 := by
  unfold bump
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), zero_mul]

theorem bump_ne_zero_bounds {η r : ℝ} (hη : 0 < η) (h : bump η r ≠ 0) : |r - 1| < 4 * η := by
  rw [abs_lt]
  constructor
  · by_contra hc
    exact h (bump_eq_zero_low hη (by linarith))
  · by_contra hc
    apply h
    have h2 : Real.smoothTransition ((r - (1 + 3 * η)) / η) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hη]; linarith)
    unfold bump
    rw [h2, sub_self, mul_zero]

theorem radial_eq_self {η r : ℝ} (hη : 0 < η) (hr : |r - 1| ≤ 3 * η) : radial η r = r := by
  rw [radial, bump_eq_one hη hr]; ring

theorem radial_near {η r : ℝ} (hη : 0 < η) : |radial η r - 1| < 4 * η := by
  rw [radial, add_sub_cancel_left]
  by_cases h : bump η r = 0
  · rw [h, zero_mul, abs_zero]; linarith
  · have h1 := bump_ne_zero_bounds hη h
    obtain ⟨b0, b1⟩ := bump_mem η r
    rw [abs_mul, abs_of_nonneg b0]
    calc bump η r * |r - 1| ≤ 1 * |r - 1| := by gcongr
      _ < 4 * η := by rw [one_mul]; exact h1

theorem radial_half {η : ℝ} (hη : 0 < η) (h : 4 * η ≤ 1 / 4) : radial η (1 / 2) = 1 := by
  rw [radial, bump_eq_zero_low hη (by linarith)]; ring

/-! ### The cap and its total extension -/

variable {X : Type} [TopologicalSpace X]

/-- The unit sphere of `ℂ` as `Circle`. -/
def sphereToCircle : C(sphere (0 : ℂ) 1, Circle) := ⟨fun z => ⟨(z : ℂ), z.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem capScale_pos (w : ℂ) : 0 < max 1 ‖w‖ := lt_of_lt_of_le one_pos (le_max_left _ _)

theorem capScale_mem (w : ℂ) : (max 1 ‖w‖)⁻¹ • w ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (capScale_pos w).le,
    inv_mul_le_iff₀ (capScale_pos w), mul_one]
  exact le_max_right _ _

/-- The total extension of the cap: radial retraction onto the closed unit disk, then `F`. -/
def capExt {Y : Opens X} (F : C(closedBall (0 : ℂ) 1, Y)) (w : ℂ) : X :=
  (F ⟨(max 1 ‖w‖)⁻¹ • w, capScale_mem w⟩ : X)

theorem continuous_capExt {Y : Opens X} (F : C(closedBall (0 : ℂ) 1, Y)) : Continuous (capExt F) :=
  continuous_subtype_val.comp (F.continuous.comp
    ((((continuous_const.max continuous_norm).inv₀ fun w => (capScale_pos w).ne').smul continuous_id).subtype_mk _))

theorem capExt_mem {Y : Opens X} (F : C(closedBall (0 : ℂ) 1, Y)) (w : ℂ) : capExt F w ∈ Y := (F _).2

theorem capExt_eq {Y : Opens X} (F : C(closedBall (0 : ℂ) 1, Y)) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    capExt F w = F ⟨w, mem_closedBall_zero_iff.mpr hw⟩ := by
  have e : (max 1 ‖w‖)⁻¹ • w = w := by rw [max_eq_left hw, inv_one, one_smul]
  simp only [capExt, e]

variable [ChartedSpace (EuclideanHalfSpace 4) X]

/-- **The derived cap.** A null cut generator bounds a continuous disk in `Y` with the cut loop as boundary. -/
theorem exists_cap (Y : Opens X) (c : PartialDiffeomorph ICoord JFour Ambient X ∞) {ε : ℝ} (hε : 0 < ε)
    (hsrc : annulus ε ⊆ c.source) (himg : ∀ p ∈ annulus ε, c.toPartialEquiv p ∈ Y) (β : Circle)
    (hnull : (cutLoop Y c hε hsrc himg β).Nullhomotopic) :
    ∃ F : C(closedBall (0 : ℂ) 1, Y), ∀ (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1), ‖w‖ = 1 →
      (F ⟨w, hw⟩ : X) = c.toPartialEquiv (w, (β : ℂ)) := by
  obtain ⟨F, hF⟩ :=
    DifferentialGeometry.Topology.exists_continuous_closedBall_of_nullhomotopic (hnull.comp_left sphereToCircle)
  refine ⟨F, fun w hw h1 => ?_⟩
  have h := congrArg (fun g => (g ⟨w, mem_sphere_zero_iff_norm.mpr h1⟩ : X)) hF
  exact h

/-! ### The radial scaling and the collared cap -/

/-- `z ↦ ρ(|z|) z/|z|`. -/
def radialScale (η : ℝ) (z : ℂ) : ℂ := (radial η ‖z‖ / ‖z‖) • z

theorem contDiffAt_radialScale (η : ℝ) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (radialScale η) z := by
  unfold radialScale
  exact (((contDiff_radial η).contDiffAt.comp z (contDiffAt_norm ℝ hz)).div (contDiffAt_norm ℝ hz)
    (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id

theorem norm_radialScale {η : ℝ} (hη : 0 < η) (hη4 : 4 * η ≤ 1 / 4) {z : ℂ} (hz : z ≠ 0) :
    ‖radialScale η z‖ = radial η ‖z‖ := by
  have hr := norm_pos_iff.mpr hz
  have h1 := radial_near (r := ‖z‖) hη
  rw [abs_lt] at h1
  have ha : 0 < radial η ‖z‖ := by linarith
  rw [radialScale, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ha hr), div_mul_cancel₀ _ hr.ne']

theorem radialScale_mem_annulus {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ≠ 0) (β : Circle) :
    (radialScale (collarEta ε) z, (β : ℂ)) ∈ annulus ε := by
  have hη := collarEta_pos hε
  obtain ⟨h1, h2⟩ := collarEta_le (ε := ε)
  refine ⟨?_, by simp [Circle.norm_coe, hε]⟩
  rw [norm_radialScale hη h2 hz]
  have := radial_near (r := ‖z‖) hη
  linarith

theorem radialScale_eq_self {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : |‖z‖ - 1| ≤ 3 * η) (h0 : z ≠ 0) :
    radialScale η z = z := by
  rw [radialScale, radial_eq_self hη hz, div_self (norm_ne_zero_iff.mpr h0), one_smul]

/-- **The collared cap `δ`.** The cap `F`, rescaled into the disk of radius `1/2`, and the literal chart
annulus `c(ρ(|z|) z/|z|, β)` outside it. -/
def collarCap {Y : Opens X} (F : C(closedBall (0 : ℂ) 1, Y)) (c : PartialDiffeomorph ICoord JFour Ambient X ∞)
    (η : ℝ) (β : Circle) (z : ℂ) : X :=
  if ‖z‖ ≤ 1 / 2 then capExt F ((2 : ℝ) • z) else c.toPartialEquiv (radialScale η z, (β : ℂ))

section collar

variable {Y : Opens X} (F : C(closedBall (0 : ℂ) 1, Y)) (c : PartialDiffeomorph ICoord JFour Ambient X ∞)
  {ε : ℝ} (hε : 0 < ε) (hsrc : annulus ε ⊆ c.source) (himg : ∀ p ∈ annulus ε, c.toPartialEquiv p ∈ Y)
  (β : Circle)

include hε hsrc in
theorem continuousOn_chartPart :
    ContinuousOn (fun z => c.toPartialEquiv (radialScale (collarEta ε) z, (β : ℂ))) {z | 1 / 2 ≤ ‖z‖} := by
  have hne : ∀ z ∈ {z : ℂ | 1 / 2 ≤ ‖z‖}, z ≠ 0 := fun z hz h0 => by
    have hz' : 1 / 2 ≤ ‖z‖ := hz
    rw [h0, norm_zero] at hz'; linarith
  refine c.contMDiffOn.continuousOn.comp (fun z hz => ?_) (fun z hz => hsrc (radialScale_mem_annulus hε (hne z hz) β))
  exact (((contDiffAt_radialScale _ (hne z hz)).continuousAt).prodMk continuousAt_const).continuousWithinAt

include hε in
theorem collarCap_seam (hF : ∀ (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1), ‖w‖ = 1 →
      (F ⟨w, hw⟩ : X) = c.toPartialEquiv (w, (β : ℂ)))
    (z : ℂ) (hz : ‖z‖ = 1 / 2) :
    capExt F ((2 : ℝ) • z) = c.toPartialEquiv (radialScale (collarEta ε) z, (β : ℂ)) := by
  have hη := collarEta_pos hε
  obtain ⟨_, h2⟩ := collarEta_le (ε := ε)
  have h2z : ‖(2 : ℝ) • z‖ = 1 := by rw [norm_smul, hz]; norm_num
  rw [capExt_eq F h2z.le, hF _ _ h2z]
  congr 2
  rw [radialScale, hz, radial_half hη h2]
  norm_num

include hε hsrc in
theorem continuous_collarCap (hF : ∀ (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1), ‖w‖ = 1 →
      (F ⟨w, hw⟩ : X) = c.toPartialEquiv (w, (β : ℂ))) :
    Continuous (collarCap F c (collarEta ε) β) := by
  have hs : Continuous fun z : ℂ => (2 : ℝ) • z := continuous_const_smul (2 : ℝ)
  have hc1 : Continuous (capExt F) := continuous_capExt F
  have hc2 : Continuous fun z : ℂ => capExt F ((2 : ℝ) • z) := hc1.comp hs
  have h1 : ContinuousOn (fun z : ℂ => capExt F ((2 : ℝ) • z)) {z | ‖z‖ ≤ 1 / 2} := hc2.continuousOn
  have h2 := continuousOn_chartPart c hε hsrc β
  have h3 : ∀ z : ℂ, ‖z‖ = 1 / 2 →
      capExt F ((2 : ℝ) • z) = c.toPartialEquiv (radialScale (collarEta ε) z, (β : ℂ)) :=
    fun z hz => collarCap_seam F c hε β hF z hz
  exact continuous_if_le (f := fun z : ℂ => ‖z‖) (g := fun _ => (1 / 2 : ℝ)) continuous_norm continuous_const
    h1 h2 h3

theorem collarCap_eventually (η : ℝ) {z : ℂ} (hz : 1 / 2 < ‖z‖) :
    collarCap F c η β =ᶠ[𝓝 z] fun w => c.toPartialEquiv (radialScale η w, (β : ℂ)) := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
  exact ite_eq_right (not_le.mpr hw)

include hε hsrc in
theorem collarCap_smooth {z : ℂ} (hz : 1 / 2 < ‖z‖) :
    ContMDiffAt IPlane JFour ∞ (collarCap F c (collarEta ε) β) z := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz; linarith
  have hmem := hsrc (radialScale_mem_annulus hε h0 β)
  have hφ : ContMDiffAt IPlane ICoord ∞ (fun w : ℂ => ((radialScale (collarEta ε) w, (β : ℂ)) : Ambient)) z :=
    ((contDiffAt_radialScale _ h0).prodMk contDiffAt_const).contMDiffAt
  have hc : ContMDiffAt ICoord JFour ∞ c.toPartialEquiv ((radialScale (collarEta ε) z, (β : ℂ)) : Ambient) :=
    (c.contMDiffOn _ hmem).contMDiffAt (c.open_source.mem_nhds hmem)
  exact (hc.comp z hφ).congr_of_eventuallyEq (collarCap_eventually F c β _ hz)

/-- The literal chart line `w ↦ c(w, β)` is an immersion wherever it lies in the chart source. -/
theorem chartLine_injective {z : ℂ} (hz : ((z, (β : ℂ)) : Ambient) ∈ c.source) :
    Injective (mfderiv IPlane JFour (fun w : ℂ => c.toPartialEquiv (w, (β : ℂ))) z) := by
  have hι : ContMDiffAt IPlane ICoord ∞ (fun w : ℂ => ((w, (β : ℂ)) : Ambient)) z :=
    (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have hc : ContMDiffAt ICoord JFour ∞ c.toPartialEquiv ((z, (β : ℂ)) : Ambient) :=
    (c.contMDiffOn _ hz).contMDiffAt (c.open_source.mem_nhds hz)
  have hcomp := mfderiv_comp z (hc.mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp))
  have hinv := (PartialDiffeomorph.isLocalDiffeomorphAt ICoord JFour ∞ c hz).isInvertible_mfderiv (by simp)
  obtain ⟨e, he⟩ := hinv
  have hd : mfderiv IPlane ICoord (fun w : ℂ => ((w, (β : ℂ)) : Ambient)) z =
      (ContinuousLinearMap.id ℝ ℂ).prod 0 := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id z).prodMk (hasFDerivAt_const _ z)).fderiv
  change Injective (mfderiv IPlane JFour (c.toPartialEquiv ∘ fun w : ℂ => ((w, (β : ℂ)) : Ambient)) z)
  rw [hcomp, ContinuousLinearMap.coe_comp, hd]
  refine Injective.comp ?_ ?_
  · change Injective (mfderiv ICoord JFour c ((z, (β : ℂ)) : Ambient))
    rw [← he]
    exact e.injective
  · intro a b h
    have := congrArg Prod.fst h
    exact this

end collar

section collar2

variable {Y : Opens X} (F : C(closedBall (0 : ℂ) 1, Y)) (c : PartialDiffeomorph ICoord JFour Ambient X ∞)
  {ε : ℝ} (hε : 0 < ε) (hsrc : annulus ε ⊆ c.source) (himg : ∀ p ∈ annulus ε, c.toPartialEquiv p ∈ Y)
  (β : Circle)

/-- On the collar `|‖z‖ − 1| ≤ 3η` the collared cap is the literal chart line `c(z, β)`. -/
theorem collarCap_collar {z : ℂ} (hz : |‖z‖ - 1| ≤ 3 * collarEta ε) (hε : 0 < ε) :
    collarCap F c (collarEta ε) β z = c.toPartialEquiv (z, (β : ℂ)) := by
  have hη := collarEta_pos hε
  obtain ⟨_, h2⟩ := collarEta_le (ε := ε)
  have hz' := hz
  rw [abs_le] at hz'
  have hz2 : ¬ ‖z‖ ≤ 1 / 2 := by intro h; linarith
  have h0 : z ≠ 0 := fun h => hz2 (by rw [h, norm_zero]; norm_num)
  change (if ‖z‖ ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_right hz2, radialScale_eq_self hη hz h0]

include hε himg in
theorem collarCap_mem (z : ℂ) : collarCap F c (collarEta ε) β z ∈ Y := by
  by_cases h : ‖z‖ ≤ 1 / 2
  · change (if ‖z‖ ≤ 1 / 2 then _ else _) ∈ Y
    rw [ite_eq_left_iff.mpr (fun h' => absurd h h')]
    exact capExt_mem F _
  · have h0 : z ≠ 0 := fun h' => h (by rw [h', norm_zero]; norm_num)
    change (if ‖z‖ ≤ 1 / 2 then _ else _) ∈ Y
    rw [ite_eq_right h]
    exact himg _ (radialScale_mem_annulus hε h0 β)

include hε hsrc in
theorem collarCap_immersion {z : ℂ} (hz : |‖z‖ - 1| < 3 * collarEta ε) :
    Injective (mfderiv IPlane JFour (collarCap F c (collarEta ε) β) z) := by
  obtain ⟨h1, _⟩ := collarEta_le (ε := ε)
  have hη := collarEta_pos hε
  have hV : IsOpen {w : ℂ | |‖w‖ - 1| < 3 * collarEta ε} :=
    isOpen_lt ((continuous_norm.sub continuous_const).abs) continuous_const
  have hev : collarCap F c (collarEta ε) β =ᶠ[𝓝 z] fun w => c.toPartialEquiv (w, (β : ℂ)) := by
    filter_upwards [hV.mem_nhds hz] with w hw
    exact collarCap_collar F c β (show |‖w‖ - 1| < 3 * collarEta ε from hw).le hε
  have hmem : ((z, (β : ℂ)) : Ambient) ∈ c.source :=
    hsrc ⟨by linarith, by simp [Circle.norm_coe, hε]⟩
  rw [hev.mfderiv_eq, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
  exact (ContinuousLinearEquiv.injective _).comp (chartLine_injective c β hmem)

end collar2

end Poincare4D.NativeImmersedCap
