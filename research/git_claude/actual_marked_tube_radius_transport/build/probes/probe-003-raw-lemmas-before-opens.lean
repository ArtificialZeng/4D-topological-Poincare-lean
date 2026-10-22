import RadiusTarget
import Straightening
import DifferentialGeometry.Analysis.Calculus.Inverse.VectorParameterizedInverse

/-!
# CL-ACTUAL-MARKED-TUBE-RADIUS-TRANSPORT (N4d.4a): proofs

1. **Radial profile.** Let `ν = e/κ`, `σ = Real.smoothTransition`, and
   - `w(u) = 1 − σ((u − κ²)/(Rr² − κ²))`;
   - `μ(t, u) = 1 − σ(t)(1 − ν) w(u)`;
   - `h(t, z) = μ(t, ‖z‖²) • z`.

   Then `ν ≤ μ ≤ 1`, `μ(t, ·)` is monotone, `μ = ν` at `t = 1` on `u ≤ κ²`, `μ = 1` for `u ≥ Rr²`, and `μ(0, ·) = 1`.
2. **Bijectivity.** The radial profile `s ↦ μ(t, s²) s` is strictly increasing and equals `s` for `s ≥ Rr`. This gives
   injectivity directly and surjectivity by the intermediate value theorem.
3. **Vertical derivative.** `D_z h(t, z) = μ • id + c'.smulRight z`, where `c' z ≥ 0` because `μ(t, ·)` is monotone.
   So it is injective, hence invertible in finite dimension.
4. **Jointly smooth inverse.** DG `exists_contDiffOn_vector_inverse_of_bijective` (compiled in the N4d.3 view) gives
   the inverse, which assembles the genuine diffeomorphism family `Φ`.
5. **Native lift.** The product family `(n, y) ↦ (Φ t n, y)` on `NormalSphereProduct r` is supported in the compact
   closed `Rr`-tube. It is extended through the chart `T⁻¹` by DG `exists_isotopy_extension_of_isCompact`.
6. **Raw consumer.** The SAME N3/N4a witnesses, the N4d.1 mark derivations, and `κ₂ < r₂` from the crossing's
   `Ratios`/`big`/`boundI`. Each tube is transported by its own call of the native producer.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMarkedTubeRadiusTransport
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  normalBallOpen)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-! ## The radial profile -/

section Profile
variable (e κ Rr : ℝ)

/-- The radial weight `w(u) = 1 − σ((u − κ²)/(Rr² − κ²))`. -/
def radialWeight (u : ℝ) : ℝ := 1 - Real.smoothTransition ((u - κ^2) / (Rr^2 - κ^2))

/-- The radial factor `μ(t, u) = 1 − σ(t)(1 − e/κ) w(u)`. -/
def radialFactor (t u : ℝ) : ℝ := 1 - Real.smoothTransition t * (1 - e / κ) * radialWeight κ Rr u

/-- The radial map `h(t, z) = μ(t, ‖z‖²) • z`. -/
def radialMap (q : ℝ × E2) : E2 := radialFactor e κ Rr q.1 (‖q.2‖ ^ 2) • q.2

variable {e κ Rr}

theorem radialWeight_mem (u : ℝ) : 0 ≤ radialWeight κ Rr u ∧ radialWeight κ Rr u ≤ 1 := by
  unfold radialWeight
  constructor
  · linarith [Real.smoothTransition.le_one ((u - κ^2) / (Rr^2 - κ^2))]
  · linarith [Real.smoothTransition.nonneg ((u - κ^2) / (Rr^2 - κ^2))]

theorem radialWeight_antitone (hκR : κ^2 < Rr^2) : Antitone (radialWeight κ Rr) := by
  intro u u' huu
  unfold radialWeight
  have hd : 0 < Rr^2 - κ^2 := by linarith
  have := Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right huu (κ^2)) hd.le)
  linarith

theorem radialWeight_inner (hκR : κ^2 < Rr^2) {u : ℝ} (hu : u ≤ κ^2) : radialWeight κ Rr u = 1 := by
  unfold radialWeight
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]

theorem radialWeight_outer (hκR : κ^2 < Rr^2) {u : ℝ} (hu : Rr^2 ≤ u) : radialWeight κ Rr u = 0 := by
  unfold radialWeight
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith)), sub_self]

theorem radialFactor_mem (he : 0 < e) (heκ : e < κ) (t u : ℝ) :
    e / κ ≤ radialFactor e κ Rr t u ∧ radialFactor e κ Rr t u ≤ 1 := by
  unfold radialFactor
  have hκ : 0 < κ := he.trans heκ
  have hν : e / κ < 1 := (div_lt_one hκ).mpr heκ
  have hτ0 := Real.smoothTransition.nonneg t
  have hτ1 := Real.smoothTransition.le_one t
  obtain ⟨hw0, hw1⟩ := radialWeight_mem (κ := κ) (Rr := Rr) u
  have h1 : 0 ≤ Real.smoothTransition t * (1 - e / κ) * radialWeight κ Rr u := by
    apply mul_nonneg (mul_nonneg hτ0 (by linarith)) hw0
  have h2 : Real.smoothTransition t * (1 - e / κ) * radialWeight κ Rr u ≤ 1 - e / κ := by
    have : Real.smoothTransition t * radialWeight κ Rr u ≤ 1 := by nlinarith
    nlinarith
  constructor <;> linarith

theorem radialFactor_pos (he : 0 < e) (heκ : e < κ) (t u : ℝ) : 0 < radialFactor e κ Rr t u :=
  lt_of_lt_of_le (div_pos he (he.trans heκ)) (radialFactor_mem he heκ t u).1

theorem radialFactor_monotone (he : 0 < e) (heκ : e < κ) (hκR : κ^2 < Rr^2) (t : ℝ) :
    Monotone (radialFactor e κ Rr t) := by
  intro u u' huu
  unfold radialFactor
  have hκ : 0 < κ := he.trans heκ
  have hν : e / κ < 1 := (div_lt_one hκ).mpr heκ
  have hc : 0 ≤ Real.smoothTransition t * (1 - e / κ) := mul_nonneg (Real.smoothTransition.nonneg t) (by linarith)
  have := radialWeight_antitone hκR huu
  nlinarith

theorem radialFactor_time_zero (u : ℝ) : radialFactor e κ Rr 0 u = 1 := by
  unfold radialFactor; rw [Real.smoothTransition.zero]; ring

theorem radialFactor_one_inner (hκR : κ^2 < Rr^2) {u : ℝ} (hu : u ≤ κ^2) : radialFactor e κ Rr 1 u = e / κ := by
  unfold radialFactor; rw [Real.smoothTransition.one, radialWeight_inner hκR hu]; ring

theorem radialFactor_outer (hκR : κ^2 < Rr^2) (t : ℝ) {u : ℝ} (hu : Rr^2 ≤ u) : radialFactor e κ Rr t u = 1 := by
  unfold radialFactor; rw [radialWeight_outer hκR hu]; ring

theorem contDiff_radialFactor : ContDiff ℝ ∞ (fun q : ℝ × ℝ => radialFactor e κ Rr q.1 q.2) := by
  unfold radialFactor radialWeight
  apply contDiff_const.sub
  apply ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).mul
  apply contDiff_const.sub
  apply Real.smoothTransition.contDiff.comp
  exact (contDiff_snd.sub contDiff_const).div_const _

theorem contDiff_radialMap : ContDiff ℝ ∞ (radialMap e κ Rr) := by
  unfold radialMap
  exact (contDiff_radialFactor.comp (contDiff_fst.prodMk ((contDiff_norm_sq ℝ).comp contDiff_snd))).smul
    contDiff_snd
end Profile

/-! ## The radial diffeomorphism family -/

section Radial
variable {e κ Rr : ℝ}

theorem norm_radialMap (he : 0 < e) (heκ : e < κ) (t : ℝ) (z : E2) :
    ‖radialMap e κ Rr (t, z)‖ = radialFactor e κ Rr t (‖z‖ ^ 2) * ‖z‖ := by
  show ‖radialFactor e κ Rr t (‖z‖ ^ 2) • z‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (radialFactor_pos he heκ _ _)]

theorem radialProfile_strictMonoOn (he : 0 < e) (heκ : e < κ) (hκR : κ < Rr) (t : ℝ) :
    StrictMonoOn (fun s : ℝ => radialFactor e κ Rr t (s ^ 2) * s) (Ici 0) := by
  intro s hs s' hs' hss
  have hκ : 0 < κ := he.trans heκ
  have hκ2 : κ ^ 2 < Rr ^ 2 := by nlinarith
  have hs0 : (0 : ℝ) ≤ s := hs
  have hm := radialFactor_monotone he heκ hκ2 t (show s ^ 2 ≤ s' ^ 2 by nlinarith)
  have hp := radialFactor_pos (Rr := Rr) he heκ t (s' ^ 2)
  show radialFactor e κ Rr t (s ^ 2) * s < radialFactor e κ Rr t (s' ^ 2) * s'
  calc radialFactor e κ Rr t (s ^ 2) * s ≤ radialFactor e κ Rr t (s' ^ 2) * s :=
        mul_le_mul_of_nonneg_right hm hs0
    _ < radialFactor e κ Rr t (s' ^ 2) * s' := mul_lt_mul_of_pos_left hss hp

theorem radialMap_injective (he : 0 < e) (heκ : e < κ) (hκR : κ < Rr) (t : ℝ) :
    Injective (fun z : E2 => radialMap e κ Rr (t, z)) := by
  intro z z' hzz
  have hzz' : radialMap e κ Rr (t, z) = radialMap e κ Rr (t, z') := hzz
  have hn : radialFactor e κ Rr t (‖z‖ ^ 2) * ‖z‖ = radialFactor e κ Rr t (‖z'‖ ^ 2) * ‖z'‖ := by
    rw [← norm_radialMap he heκ, ← norm_radialMap he heκ, hzz']
  have hnorm : ‖z‖ = ‖z'‖ :=
    (radialProfile_strictMonoOn he heκ hκR t).injOn (mem_Ici.mpr (norm_nonneg z)) (mem_Ici.mpr (norm_nonneg z')) hn
  have h2 : radialFactor e κ Rr t (‖z‖ ^ 2) • z = radialFactor e κ Rr t (‖z‖ ^ 2) • z' := by
    have h3 : radialFactor e κ Rr t (‖z‖ ^ 2) • z = radialFactor e κ Rr t (‖z'‖ ^ 2) • z' := hzz'
    rw [h3, hnorm]
  exact smul_right_injective E2 (radialFactor_pos he heκ t _).ne' h2

theorem radialMap_surjective (he : 0 < e) (heκ : e < κ) (hκR : κ < Rr) (t : ℝ) :
    Surjective (fun z : E2 => radialMap e κ Rr (t, z)) := by
  intro y
  by_cases hy : y = 0
  · refine ⟨0, ?_⟩
    show radialFactor e κ Rr t (‖(0 : E2)‖ ^ 2) • (0 : E2) = y
    rw [smul_zero, hy]
  have hκ : 0 < κ := he.trans heκ
  have hκ2 : κ ^ 2 < Rr ^ 2 := by nlinarith
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set S := max Rr ‖y‖ with hSdef
  have hS : Rr ≤ S := le_max_left _ _
  have hS0 : (0 : ℝ) ≤ S := (hκ.trans hκR).le.trans hS
  have hpc : Continuous (fun s : ℝ => radialFactor e κ Rr t (s ^ 2) * s) :=
    (contDiff_radialFactor.continuous.comp (continuous_const.prodMk (continuous_pow 2))).mul continuous_id
  have hf0 : (fun s : ℝ => radialFactor e κ Rr t (s ^ 2) * s) 0 = 0 := by simp
  have hfS : (fun s : ℝ => radialFactor e κ Rr t (s ^ 2) * s) S = S := by
    show radialFactor e κ Rr t (S ^ 2) * S = S
    rw [radialFactor_outer hκ2 t (by nlinarith), one_mul]
  have hmem : ‖y‖ ∈ Icc ((fun s : ℝ => radialFactor e κ Rr t (s ^ 2) * s) 0)
      ((fun s : ℝ => radialFactor e κ Rr t (s ^ 2) * s) S) := by
    rw [hf0, hfS]; exact ⟨norm_nonneg y, le_max_right _ _⟩
  obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc hS0 hpc.continuousOn hmem
  have hsv' : radialFactor e κ Rr t (s ^ 2) * s = ‖y‖ := hsv
  refine ⟨(s / ‖y‖) • y, ?_⟩
  show radialFactor e κ Rr t (‖(s / ‖y‖) • y‖ ^ 2) • ((s / ‖y‖) • y) = y
  have hnorm : ‖(s / ‖y‖) • y‖ = s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs.1 hyn.le), div_mul_cancel₀ _ hyn.ne']
  rw [hnorm, smul_smul]
  have h1 : radialFactor e κ Rr t (s ^ 2) * (s / ‖y‖) = 1 := by
    rw [← mul_div_assoc, hsv', div_self hyn.ne']
  rw [h1, one_smul]

theorem radialMap_vertical (he : 0 < e) (heκ : e < κ) (hκR : κ < Rr) (t : ℝ) (x : E2) :
    ∃ A : E2 ≃L[ℝ] E2, ∀ w, fderiv ℝ (radialMap e κ Rr) (t, x) (0, w) = A w := by
  have hκ : 0 < κ := he.trans heκ
  have hκ2 : κ ^ 2 < Rr ^ 2 := by nlinarith
  set c : E2 → ℝ := fun z => radialFactor e κ Rr t (‖z‖ ^ 2) with hcdef
  have hcd : ContDiff ℝ ∞ c := contDiff_radialFactor.comp (contDiff_const.prodMk (contDiff_norm_sq ℝ))
  have hcD : HasFDerivAt c (fderiv ℝ c x) x := (hcd.differentiable (by simp) x).hasFDerivAt
  set L : E2 →L[ℝ] E2 := c x • ContinuousLinearMap.id ℝ E2 + (fderiv ℝ c x).smulRight x with hL
  have hpart : HasFDerivAt (fun z => radialMap e κ Rr (t, z)) L x := hcD.smul (hasFDerivAt_id x)
  have hh : HasFDerivAt (radialMap e κ Rr) (fderiv ℝ (radialMap e κ Rr) (t, x)) (t, x) :=
    (contDiff_radialMap.differentiable (by simp) (t, x)).hasFDerivAt
  have hcomp := hh.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have heq : (fderiv ℝ (radialMap e κ Rr) (t, x)).comp
      ((0 : E2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E2)) = L := hcomp.unique hpart
  -- the radial derivative of `c` is nonnegative: `μ(t, ·)` is monotone
  have hc'x : 0 ≤ fderiv ℝ c x x := by
    have h1 : HasDerivAt (fun ε : ℝ => x + ε • x) x 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const x).const_add x
    have hg : HasDerivAt (fun ε : ℝ => c (x + ε • x)) (fderiv ℝ c x x) 0 := by
      have h2 := (hcd.differentiable (by simp) (x + (0:ℝ) • x)).hasFDerivAt.comp_hasDerivAt (0:ℝ) h1
      have h3 : x + (0:ℝ) • x = x := by simp
      rw [h3] at h2
      exact h2
    rw [hasDerivAt_iff_tendsto_slope_zero] at hg
    have hg' := hg.mono_left (nhdsWithin_mono _ (fun ε (hε : ε ∈ Ioi (0:ℝ)) => ne_of_gt hε))
    apply ge_of_tendsto hg'
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hmono : c (x + (0:ℝ) • x) ≤ c (x + (0 + ε) • x) := by
      show radialFactor e κ Rr t (‖x + (0:ℝ) • x‖ ^ 2) ≤ radialFactor e κ Rr t (‖x + (0 + ε) • x‖ ^ 2)
      apply radialFactor_monotone he heκ hκ2 t
      have e1 : ‖x + (0:ℝ) • x‖ = ‖x‖ := by simp
      have e2 : ‖x + (0 + ε) • x‖ = (1 + ε) * ‖x‖ := by
        rw [zero_add, show x + ε • x = (1 + ε) • x by rw [add_smul, one_smul], norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith : (0:ℝ) < 1 + ε)]
      rw [e1, e2]
      have hx0 := norm_nonneg x
      exact pow_le_pow_left₀ hx0 (by nlinarith) 2
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hε.le) (sub_nonneg.mpr (by simpa using hmono))
  have hLapp : ∀ w, L w = c x • w + (fderiv ℝ c x w) • x := fun w => by
    simp only [hL, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply]
  have hcx : 0 < c x := radialFactor_pos he heκ t _
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun v hv => ?_
    rw [hLapp] at hv
    by_cases hx : x = 0
    · subst hx
      rw [smul_zero, add_zero] at hv
      exact (smul_eq_zero.mp hv).resolve_left hcx.ne'
    · have hvx : v = (-(fderiv ℝ c x v) / c x) • x := by
        have h1 : c x • v = -(fderiv ℝ c x v) • x := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hv
        rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hcx.ne', one_smul]
      set l := -(fderiv ℝ c x v) / c x with hldef
      have hLx : L x = (c x + fderiv ℝ c x x) • x := by rw [hLapp, add_smul]
      have h0 : L v = (l * (c x + fderiv ℝ c x x)) • x := by
        rw [hvx, map_smul, hLx, smul_smul]
      have h0' : (l * (c x + fderiv ℝ c x x)) • x = 0 := by rw [← h0, hLapp]; exact hv
      have hl : l * (c x + fderiv ℝ c x x) = 0 := (smul_eq_zero.mp h0').resolve_right hx
      have hl' : l = 0 := (mul_eq_zero.mp hl).resolve_right (by linarith)
      rw [hvx, hl', zero_smul]
  have hsurj : Surjective L := LinearMap.injective_iff_surjective.mp hinj
  refine ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj),
    fun w => ?_⟩
  show _ = L w
  rw [← heq]
  rfl

/-- The genuine C∞ radial diffeomorphism family `Φ t z = μ(t, ‖z‖²) • z`, with jointly C∞ inverse. -/
theorem exists_radialFamily (he : 0 < e) (heκ : e < κ) (hκR : κ < Rr) :
    ∃ Φ : ℝ → (E2 ≃ₘ⟮𝓘(ℝ,E2), 𝓘(ℝ,E2)⟯ E2),
      ContDiff ℝ ∞ (fun q : ℝ × E2 => Φ q.1 q.2) ∧ ContDiff ℝ ∞ (fun q : ℝ × E2 => (Φ q.1).symm q.2) ∧
      ∀ t z, Φ t z = radialMap e κ Rr (t, z) := by
  obtain ⟨R, hR, hleft, hright⟩ := DifferentialGeometry.Analysis.exists_contDiffOn_vector_inverse_of_bijective
    isOpen_univ (contDiff_radialMap.contDiffOn)
    (fun t _ => ⟨radialMap_injective he heκ hκR t, radialMap_surjective he heκ hκR t⟩)
    (fun t _ x => radialMap_vertical he heκ hκR t x)
  have hR' : ContDiff ℝ ∞ R := contDiffOn_univ.mp (by simpa only [univ_prod_univ] using hR)
  let Φ (t : ℝ) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) E2 E2 ∞ :=
    { toEquiv :=
        { toFun := fun x => radialMap e κ Rr (t, x)
          invFun := fun y => R (t, y)
          left_inv := hleft t (mem_univ t)
          right_inv := hright t (mem_univ t) }
      contMDiff_toFun := (contDiff_radialMap.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hR'.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  exact ⟨Φ, contDiff_radialMap, hR', fun _ _ => rfl⟩
end Radial

/-! ## N4d.4a (Euclidean) -/

theorem radialTransportTarget_holds : radialTransportTarget := by
  intro e κ r he heκ hκr
  have hκ : 0 < κ := he.trans heκ
  set Rr := (κ + r) / 2 with hRrdef
  have hκR : κ < Rr := by linarith
  have hRr : Rr < r := by linarith
  have hκ2 : κ ^ 2 < Rr ^ 2 := by nlinarith
  obtain ⟨Φ, hΦs, hΦis, hΦf⟩ := exists_radialFamily (Rr := Rr) he heκ hκR
  have hν : 0 < e / κ := div_pos he hκ
  have hscale : ∀ (t : ℝ) (z : E2), ∃ l : ℝ, e / κ ≤ l ∧ l ≤ 1 ∧ Φ t z = l • z := fun t z =>
    ⟨radialFactor e κ Rr t (‖z‖ ^ 2), (radialFactor_mem he heκ t _).1, (radialFactor_mem he heκ t _).2, hΦf t z⟩
  have hout : ∀ (t : ℝ) (z : E2), Rr ≤ ‖z‖ → Φ t z = z := by
    intro t z hz
    rw [hΦf]
    show radialFactor e κ Rr t (‖z‖ ^ 2) • z = z
    rw [radialFactor_outer hκ2 t (pow_le_pow_left₀ (hκ.trans hκR).le hz 2), one_smul]
  have hsymm_of : ∀ (t : ℝ) (z : E2), Φ t z = z → (Φ t).symm z = z := fun t z h => by
    calc (Φ t).symm z = (Φ t).symm (Φ t z) := by rw [h]
      _ = z := (Φ t).symm_apply_apply z
  have hinvscale : ∀ (t : ℝ) (z : E2), ∃ l : ℝ, 1 ≤ l ∧ l ≤ κ / e ∧ (Φ t).symm z = l • z := by
    intro t z
    obtain ⟨l, hl1, hl2, hlz⟩ := hscale t ((Φ t).symm z)
    rw [Diffeomorph.apply_symm_apply] at hlz
    have hl0 : 0 < l := hν.trans_le hl1
    refine ⟨l⁻¹, (one_le_inv₀ hl0).mpr hl2, ?_, ?_⟩
    · have := inv_anti₀ hν hl1
      rwa [inv_div] at this
    · calc (Φ t).symm z = l⁻¹ • (l • (Φ t).symm z) := by rw [smul_smul, inv_mul_cancel₀ hl0.ne', one_smul]
        _ = l⁻¹ • z := by rw [← hlz]
  have hball : ∀ (t : ℝ) (z : E2), ‖z‖ < r ↔ ‖Φ t z‖ < r := by
    intro t z
    constructor
    · intro hz
      obtain ⟨l, hl1, hl2, hlz⟩ := hscale t z
      rw [hlz, norm_smul, Real.norm_eq_abs, abs_of_pos (hν.trans_le hl1)]
      calc l * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hl2 (norm_nonneg z)
        _ < r := by rw [one_mul]; exact hz
    · intro hz
      by_contra hzr
      have hzr' := not_lt.mp hzr
      rw [hout t z (hRr.le.trans hzr')] at hz
      exact hzr hz
  have hend : ∀ z : E2, ‖z‖ ≤ κ → Φ 1 z = (e / κ) • z := by
    intro z hz
    rw [hΦf]
    show radialFactor e κ Rr 1 (‖z‖ ^ 2) • z = _
    rw [radialFactor_one_inner hκ2 (pow_le_pow_left₀ (norm_nonneg z) hz 2)]
  have hendinv : ∀ w : E2, ‖w‖ ≤ e → (Φ 1).symm w = (κ / e) • w := by
    intro w hw
    have hn : ‖(κ / e) • w‖ ≤ κ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hκ he)]
      calc κ / e * ‖w‖ ≤ κ / e * e := mul_le_mul_of_nonneg_left hw (div_pos hκ he).le
        _ = κ := div_mul_cancel₀ κ he.ne'
    have h1 : Φ 1 ((κ / e) • w) = w := by
      rw [hend _ hn, smul_smul, div_mul_div_cancel₀ hκ.ne', div_self he.ne', one_smul]
    calc (Φ 1).symm w = (Φ 1).symm (Φ 1 ((κ / e) • w)) := by rw [h1]
      _ = (κ / e) • w := (Φ 1).symm_apply_apply _
  refine ⟨Rr, Φ, hκR, hRr, hΦs, hΦis, ?_, ?_, fun t z hz => ⟨hout t z hz, hsymm_of t z (hout t z hz)⟩,
    hscale, hinvscale, hball, hend, hendinv, ?_⟩
  · refine Diffeomorph.ext fun z => ?_
    rw [hΦf]
    show radialFactor e κ Rr 0 (‖z‖ ^ 2) • z = z
    rw [radialFactor_time_zero, one_smul]
  · intro t; rw [hΦf]; exact smul_zero _
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [hend z hz, norm_smul, Real.norm_eq_abs, abs_of_pos hν]
      calc e / κ * ‖z‖ ≤ e / κ * κ := mul_le_mul_of_nonneg_left hz hν.le
        _ = e := div_mul_cancel₀ e hκ.ne'
    · intro hy
      rw [mem_closedBall_zero_iff] at hy
      refine ⟨(Φ 1).symm y, ?_, (Φ 1).apply_symm_apply y⟩
      rw [mem_closedBall_zero_iff, hendinv y hy, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hκ he)]
      calc κ / e * ‖y‖ ≤ κ / e * e := mul_le_mul_of_nonneg_left hy (div_pos hκ he).le
        _ = κ := div_mul_cancel₀ κ he.ne'

/-! ## The native lift through a genuine normal sphere tube -/

section Lift
variable {r : ℝ} (Φ : ℝ → (E2 ≃ₘ⟮𝓘(ℝ,E2), 𝓘(ℝ,E2)⟯ E2)) (hball : ∀ (t : ℝ) (z : E2), ‖z‖ < r ↔ ‖Φ t z‖ < r)

theorem symm_ball (hball : ∀ (t : ℝ) (z : E2), ‖z‖ < r ↔ ‖Φ t z‖ < r) (t : ℝ) (z : E2) :
    ‖z‖ < r ↔ ‖(Φ t).symm z‖ < r := by
  rw [hball t ((Φ t).symm z), Diffeomorph.apply_symm_apply]

/-- `n ↦ Φ t n` on the open normal ball. -/
def ballMap (t : ℝ) (n : NormalBall r) : NormalBall r := ⟨Φ t n.val, (hball t n.val).mp n.property⟩

/-- `n ↦ (Φ t)⁻¹ n` on the open normal ball. -/
def ballMapInv (t : ℝ) (n : NormalBall r) : NormalBall r :=
  ⟨(Φ t).symm n.val, (symm_ball Φ hball t n.val).mp n.property⟩

theorem contMDiff_into_ball {M : Type*} [TopologicalSpace M] {EM HM : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M]
    (f : M → NormalBall r) (hf : ContMDiff IM 𝓘(ℝ,E2) ∞ (fun x => (f x).val)) :
    ContMDiff IM 𝓘(ℝ,E2) ∞ f :=
  fun x => (ContMDiffWithinAt.subtypeVal_comp_iff (normalBallOpen r) f univ x).mp (hf x)

theorem contMDiff_ballMap_joint (hΦs : ContDiff ℝ ∞ (fun q : ℝ × E2 => Φ q.1 q.2)) :
    ContMDiff (𝓘(ℝ,ℝ).prod NormalProductModel) 𝓘(ℝ,E2) ∞
      (fun z : ℝ × NormalSphereProduct r => ballMap Φ hball z.1 z.2.1) := by
  apply contMDiff_into_ball
  have hbr : ContMDiff (𝓘(ℝ,ℝ).prod NormalProductModel) 𝓘(ℝ, ℝ × E2) ∞
      (fun z : ℝ × NormalSphereProduct r => (z.1, z.2.1.val)) :=
    contMDiff_fst.prodMk_space ((ActualSmoothMorseNormalProducts.normalBall_val_smooth r).comp
      (contMDiff_fst.comp contMDiff_snd))
  exact hΦs.contMDiff.comp hbr

theorem contMDiff_ballMapInv_joint (hΦis : ContDiff ℝ ∞ (fun q : ℝ × E2 => (Φ q.1).symm q.2)) :
    ContMDiff (𝓘(ℝ,ℝ).prod NormalProductModel) 𝓘(ℝ,E2) ∞
      (fun z : ℝ × NormalSphereProduct r => ballMapInv Φ hball z.1 z.2.1) := by
  apply contMDiff_into_ball
  have hbr : ContMDiff (𝓘(ℝ,ℝ).prod NormalProductModel) 𝓘(ℝ, ℝ × E2) ∞
      (fun z : ℝ × NormalSphereProduct r => (z.1, z.2.1.val)) :=
    contMDiff_fst.prodMk_space ((ActualSmoothMorseNormalProducts.normalBall_val_smooth r).comp
      (contMDiff_fst.comp contMDiff_snd))
  exact hΦis.contMDiff.comp hbr

variable (hΦs : ContDiff ℝ ∞ (fun q : ℝ × E2 => Φ q.1 q.2))
  (hΦis : ContDiff ℝ ∞ (fun q : ℝ × E2 => (Φ q.1).symm q.2))

/-- The product family `(n, y) ↦ (Φ t n, y)` of the tube domain: it acts in the normal factor only. -/
def tubeFamily (t : ℝ) :
    NormalSphereProduct r ≃ₘ⟮NormalProductModel, NormalProductModel⟯ NormalSphereProduct r where
  toFun w := (ballMap Φ hball t w.1, w.2)
  invFun w := (ballMapInv Φ hball t w.1, w.2)
  left_inv _ := Prod.ext (Subtype.ext ((Φ t).symm_apply_apply _)) rfl
  right_inv _ := Prod.ext (Subtype.ext ((Φ t).apply_symm_apply _)) rfl
  contMDiff_toFun :=
    (((contMDiff_ballMap_joint Φ hball hΦs).comp (contMDiff_const.prodMk contMDiff_id)).prodMk contMDiff_snd)
  contMDiff_invFun :=
    (((contMDiff_ballMapInv_joint Φ hball hΦis).comp (contMDiff_const.prodMk contMDiff_id)).prodMk contMDiff_snd)

theorem tubeFamily_apply (t : ℝ) (w : NormalSphereProduct r) :
    tubeFamily Φ hball hΦs hΦis t w = (ballMap Φ hball t w.1, w.2) := rfl

theorem tubeFamily_symm_apply (t : ℝ) (w : NormalSphereProduct r) :
    (tubeFamily Φ hball hΦs hΦis t).symm w = (ballMapInv Φ hball t w.1, w.2) := rfl
end Lift

/-! ## N4d.4a (native) -/

open ActualSupportedMeridianStraightening (sub_symm_apply mem_of_sub_target diffeo_symm_eq_of)

theorem nativeRadiusTransportTarget_holds : nativeRadiusTransportTarget := by
  intro X _ _ _ _ r O T e κ he heκ hκr
  obtain ⟨Rr, Φ, hlaws⟩ := radialTransportTarget_holds e κ r he heκ hκr
  obtain ⟨hκR, hRr, hΦs, hΦis, hΦ0, hΦzero, hΦout, hscale, hinvscale, hball, hend, hendinv, himg⟩ := id hlaws
  have hκ : 0 < κ := he.trans heκ
  have hr : 0 < r := hκ.trans hκr
  have h0 : ‖(0 : E2)‖ < r := by rw [norm_zero]; exact hr
  let y₁ : CellBoundary 3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hO : Nonempty O := ⟨T (⟨0, h0⟩, y₁)⟩
  let D := tubeFamily Φ hball hΦs hΦis
  let c := (DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := 𝓡∂ 4) O hO).symm.trans
    T.symm.toPartialDiffeomorph
  have hctgt : ∀ w : NormalSphereProduct r, w ∈ c.target := fun _ => ⟨mem_univ _, mem_univ _⟩
  have hcsrc : ∀ x : X, x ∈ c.source ↔ x ∈ O := by
    intro x
    constructor
    · rintro ⟨h1, -⟩; exact mem_of_sub_target (I := 𝓡∂ 4) O hO x h1
    · intro hx
      exact ⟨(DifferentialGeometry.Topology.PartialDiffeomorph.subtypeVal (I := 𝓡∂ 4) O hO).map_source
        (x := ⟨x, hx⟩) (mem_univ _), mem_univ _⟩
  -- the compact closed `Rr`-normal tube of the domain
  set Kn : Set (NormalSphereProduct r) := {w | ‖w.1.val‖ ≤ Rr} with hKndef
  have hKn : IsCompact Kn := by
    have hb : IsCompact {n : NormalBall r | ‖n.val‖ ≤ Rr} := by
      rw [Subtype.isCompact_iff]
      have he' : Subtype.val '' {n : NormalBall r | ‖n.val‖ ≤ Rr} = Metric.closedBall (0 : E2) Rr := by
        ext z
        constructor
        · rintro ⟨n, hn, rfl⟩; exact mem_closedBall_zero_iff.mpr hn
        · intro hz
          have hz' := mem_closedBall_zero_iff.mp hz
          exact ⟨⟨z, lt_of_le_of_lt hz' hRr⟩, hz', rfl⟩
      rw [he']; exact isCompact_closedBall _ _
    have hprodK : Kn = {n : NormalBall r | ‖n.val‖ ≤ Rr} ×ˢ (univ : Set (CellBoundary 3)) := by
      ext w; simp [hKndef]
    rw [hprodK]; exact hb.prod isCompact_univ
  have hfix : ∀ (p : ℝ) (w : NormalSphereProduct r), w ∉ Kn → D p w = w := by
    intro p w hw
    have hw' : Rr ≤ ‖w.1.val‖ := (not_le.mp hw).le
    exact Prod.ext (Subtype.ext (hΦout p _ hw').1) rfl
  have hD : ContMDiff (𝓘(ℝ,ℝ).prod NormalProductModel) NormalProductModel ∞
      (fun z : ℝ × NormalSphereProduct r => D z.1 z.2) :=
    (contMDiff_ballMap_joint Φ hball hΦs).prodMk (contMDiff_snd.comp contMDiff_snd)
  have hDi : ContMDiff (𝓘(ℝ,ℝ).prod NormalProductModel) NormalProductModel ∞
      (fun z : ℝ × NormalSphereProduct r => (D z.1).symm z.2) :=
    (contMDiff_ballMapInv_joint Φ hball hΦis).prodMk (contMDiff_snd.comp contMDiff_snd)
  obtain ⟨Ψ, hΨs, hΨis, hΨsrc, hconj1, hconj2, hrefl, hKc, hKsub, hKfix⟩ :=
    PartialDiffeomorph.exists_isotopy_extension_of_isCompact c D hD hDi hKn (fun w _ => hctgt w) hfix
  have hD0 : D 0 = Diffeomorph.refl NormalProductModel (NormalSphereProduct r) ∞ := by
    refine Diffeomorph.ext fun w => Prod.ext (Subtype.ext ?_) rfl
    show Φ 0 w.1.val = w.1.val
    rw [hΦ0]; rfl
  -- the exact native formula at all times
  have hform : ∀ (t : ℝ) (w : NormalSphereProduct r), Ψ t (T w).val = (T (D t w)).val :=
    fun t w => hconj1 t w (hctgt w)
  have hforminv : ∀ (t : ℝ) (w : NormalSphereProduct r), (Ψ t).symm (T w).val = (T ((D t).symm w)).val := by
    intro t w
    apply diffeo_symm_eq_of
    rw [hform, Diffeomorph.apply_symm_apply]
  have hTsurj : ∀ (x : X) (hx : x ∈ O), (T (T.symm ⟨x, hx⟩)).val = x := fun x hx =>
    congrArg Subtype.val (T.apply_symm_apply ⟨x, hx⟩)
  have hTsymm : ∀ w : NormalSphereProduct r, T.symm ⟨(T w).val, (T w).property⟩ = w := fun w =>
    T.symm_apply_apply w
  refine ⟨Rr, Φ, Ψ, c.symm '' Kn, hlaws, hrefl 0 hD0, hΨs, hΨis, hKc, ?_, ?_, hKfix, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨w, -, rfl⟩; exact (T w).property
  · intro x
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  · intro t w
    exact ⟨(hball t w.1.val).mp w.1.property, hform t w⟩
  · intro t w
    exact ⟨(symm_ball Φ hball t w.1.val).mp w.1.property, hforminv t w⟩
  · intro t x hx
    have h1 := hform t (T.symm ⟨x, hx⟩)
    rw [hTsurj x hx] at h1
    have hmem : Ψ t x ∈ O := by rw [h1]; exact (T _).property
    refine ⟨hmem, ?_⟩
    have he : (⟨Ψ t x, hmem⟩ : O) = T (D t (T.symm ⟨x, hx⟩)) := Subtype.ext h1
    rw [he, Diffeomorph.symm_apply_apply]
    rfl
  · intro t x hx
    have h1 := hforminv t (T.symm ⟨x, hx⟩)
    rw [hTsurj x hx] at h1
    have hmem : (Ψ t).symm x ∈ O := by rw [h1]; exact (T _).property
    refine ⟨hmem, ?_⟩
    have he : (⟨(Ψ t).symm x, hmem⟩ : O) = T ((D t).symm (T.symm ⟨x, hx⟩)) := Subtype.ext h1
    rw [he, Diffeomorph.symm_apply_apply]
    rfl
  · intro t y h0'
    have hD0y : D t (⟨0, h0'⟩, y) = (⟨0, h0'⟩, y) := Prod.ext (Subtype.ext (hΦzero t)) rfl
    have h1 : Ψ t (T (⟨0, h0'⟩, y)).val = (T (⟨0, h0'⟩, y)).val := by rw [hform, hD0y]
    exact ⟨h1, diffeo_symm_eq_of (Ψ t) h1⟩
  · intro z hz y hzκ
    have hn : ‖(e / κ) • z‖ < r := by rw [← hend z hzκ]; exact (hball 1 z).mp hz
    have hD1 : D 1 (⟨z, hz⟩, y) = (⟨(e / κ) • z, hn⟩, y) := Prod.ext (Subtype.ext (hend z hzκ)) rfl
    have h1 : Ψ 1 (T (⟨z, hz⟩, y)).val = (T (⟨(e / κ) • z, hn⟩, y)).val := by rw [hform, hD1]
    exact ⟨hn, h1, diffeo_symm_eq_of (Ψ 1) h1⟩
  · intro w hw y hwe
    have hn : ‖(κ / e) • w‖ < r := by rw [← hendinv w hwe]; exact (symm_ball Φ hball 1 w).mp hw
    have hD1 : (D 1).symm (⟨w, hw⟩, y) = (⟨(κ / e) • w, hn⟩, y) := Prod.ext (Subtype.ext (hendinv w hwe)) rfl
    exact ⟨hn, by rw [hforminv, hD1]⟩
  · ext x
    constructor
    · rintro ⟨x', ⟨w, hwκ, rfl⟩, rfl⟩
      have hn : ‖(e / κ) • w.1.val‖ < r := by rw [← hend _ hwκ]; exact (hball 1 _).mp w.1.property
      have hD1 : D 1 w = (⟨(e / κ) • w.1.val, hn⟩, w.2) := Prod.ext (Subtype.ext (hend _ hwκ)) rfl
      refine ⟨(⟨(e / κ) • w.1.val, hn⟩, w.2), ?_, by rw [hform, hD1]⟩
      show ‖(e / κ) • w.1.val‖ ≤ e
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos he hκ)]
      calc e / κ * ‖w.1.val‖ ≤ e / κ * κ := mul_le_mul_of_nonneg_left hwκ (div_pos he hκ).le
        _ = e := div_mul_cancel₀ e hκ.ne'
    · rintro ⟨w, hwe, rfl⟩
      have hn : ‖(κ / e) • w.1.val‖ < r := by
        rw [← hendinv _ hwe]; exact (symm_ball Φ hball 1 _).mp w.1.property
      have hD1 : (D 1).symm w = (⟨(κ / e) • w.1.val, hn⟩, w.2) := Prod.ext (Subtype.ext (hendinv _ hwe)) rfl
      refine ⟨(T (⟨(κ / e) • w.1.val, hn⟩, w.2)).val, ⟨(⟨(κ / e) • w.1.val, hn⟩, w.2), ?_, rfl⟩, ?_⟩
      · show ‖(κ / e) • w.1.val‖ ≤ κ
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hκ he)]
        calc κ / e * ‖w.1.val‖ ≤ κ / e * e := mul_le_mul_of_nonneg_left hwe (div_pos hκ he).le
          _ = κ := div_mul_cancel₀ κ he.ne'
      · rw [← hD1, hform, Diffeomorph.apply_symm_apply]


section RawLemmas
open ActualTubeCorrection ActualMorseLevelSpheres ActualRegularMiddleLevelSmooth
open Poincare4D.ActualSmoothMorseNormalProducts (actualIndexTwoBeltTubeDiffeomorph)
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}

/-- Transport of an index-two chart along `k = 2`: the handle radius is unchanged. -/
theorem toIndexTwo_handleRadius' {k : ℕ} {hk : k ≤ 5} {c' c : ℝ}
    (D : MorseChart 5 k hk c' fiveModel g) (hk2 : k = 2) (hc : c' = c) :
    handleRadius (toIndexTwo D hk2 hc) = handleRadius D := by
  subst hk2; subst hc; rfl

/-- Transport of an index-two chart along `k = 2`: the chart is unchanged. -/
theorem toIndexTwo_χ' {k : ℕ} {hk : k ≤ 5} {c' c : ℝ}
    (D : MorseChart 5 k hk c' fiveModel g) (hk2 : k = 2) (hc : c' = c) :
    (toIndexTwo D hk2 hc).χ = D.χ := by
  subst hk2; subst hc; rfl

variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.isManifold_capped
variable {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

/-- `κ₂ = √(3b₂/4) < r₂`, from the crossing's OWN rounding data (`Ratios`, `big`, `boundI`). -/
theorem kappa_two_lt_handleRadius (F : JointFamily U g f₀ f₁ u v N) {c₂ η₂ : ℝ} (C₂ : CommonCrossing F c₂ η₂)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2) :
    Real.sqrt (3*C₂.scales.b/4) < handleRadius (indexTwoChart F p₂ hk2) := by
  have hq := (C₂.scales.qI p₂).big
  have hR := (C₂.scales.boundI p₂).1
  obtain ⟨he, hr, -, -, -⟩ := C₂.scales.ratiosI p₂
  have h01 := (C₂.scales.qI p₂).R₀_R₁
  have h12 := (C₂.scales.qI p₂).R₁_R₂
  have hR0 := (C₂.scales.qI p₂).R₀_nonneg
  have hδ := (C₂.scales.qI p₂).δ_pos
  have hb := C₂.scales.positive
  rw [he, hr, div_pow, Real.sq_sqrt hb.le] at hq
  have hrad : handleRadius (indexTwoChart F p₂ hk2) = handleRadius (F.interior.D p₂.val) := by
    show handleRadius (toIndexTwo (F.interior.D p₂.val) hk2 p₂.property) = _
    exact toIndexTwo_handleRadius' (F.interior.D p₂.val) hk2 p₂.property
  rw [hrad, Real.sqrt_lt' (by linarith)]
  nlinarith

/-- Every point of the actual belt tube is physically interior: it avoids both ends. -/
theorem beltTube_avoids_ends (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N) {c₂ : ℝ}
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2) {lo hi : ℝ}
    (R₃ : RegularBand U g lo hi) (hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo hi)
    (w : NormalSphereProduct (handleRadius (indexTwoChart F p₂ hk2))) :
    letI := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
    (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
        (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs) w).val.val ∉
        range (ProperCobordism.bottom (U:Set P)) ∧
      (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
        (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs) w).val.val ∉
        range (ProperCobordism.top (U:Set P)) := by
  let _ := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
  have hmem := ActualMorseLevelSpheres.beltModelPoint_mem_source (indexTwoChart F p₂ hk2) w
  have hχ := toIndexTwo_χ' (F.interior.D p₂.val) hk2 p₂.property
  have hmem' : ActualMorseLevelSpheres.beltModelPoint ActualSmoothMorseNormalProducts.two_le_five
      (handleRadius (indexTwoChart F p₂ hk2)) w.1.val w.2 ∈ (F.interior.D p₂.val).χ.source := by
    have : (indexTwoChart F p₂ hk2).χ = (F.interior.D p₂.val).χ := hχ
    rw [this] at hmem; exact hmem
  have hI := F.interior.interior p₂.val _ ((F.interior.D p₂.val).χ.map_source hmem')
  have hv : (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
        (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs) w).val.val =
      (F.interior.D p₂.val).χ (ActualMorseLevelSpheres.beltModelPoint ActualSmoothMorseNormalProducts.two_le_five
        (handleRadius (indexTwoChart F p₂ hk2)) w.1.val w.2) := by
    show (indexTwoChart F p₂ hk2).χ _ = _
    rw [show (indexTwoChart F p₂ hk2).χ = (F.interior.D p₂.val).χ from hχ]
  rw [hv]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    have hb := ActualGlobalBoundaryRegularity.bottom_isBoundaryPoint (U := U) x
    rw [hx] at hb
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hI hb
  · rintro ⟨x, hx⟩
    have hb := ActualGlobalBoundaryRegularity.top_isBoundaryPoint (U := U) x
    rw [hx] at hb
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hI hb
end RawLemmas

/-! ## N4d.4a raw consumer on the SAME original N3/N4a witnesses -/

section Raw
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualRegularMiddleLevelSmooth ActualCommonLevelPair RelativeMarkedTrace
open ActualTubeCorrection FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing
open ActualIndexThreeIncomingMarking ActualTwoCriticalComposition FramedSphereTransport ActualMeridianLocalNormalForm
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open Poincare4D.ActualSmoothMorseNormalProducts (beltTubeOpen actualIndexTwoBeltTubeDiffeomorph
  actualIndexTwoBeltTubeDiffeomorph_apply_val)
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **N4d.4a PROVED (raw consumer).** -/
theorem radiusTransportRawTarget_holds :
    radiusTransportRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, _, C₃, _, _, _, _, _, _, H₂, lo₃, hi₃, R₃, B₃, ε₃, L, _, Θ₂, Θ₃, _, _, hsl, _, _, _, _, _, _, _,
    _, hε₃, hlo₃, hshi₃, _, _, _, _, _, _, _, _, _, _, _, hmark1, hΘ3f, _, hmark2, _⟩ :=
    twoCriticalMarkedCompositionTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  have hδ₃ := C₃.scales.cut_eq
  have hsl' : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃ - C₃.scales.cut.δ := by
    rw [hδ₃]; exact hsl
  have hτ : c₃ - C₃.scales.cut.δ ∈ Icc lo₃ hi₃ := ⟨by linarith, hshi₃.le⟩
  have hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo₃ hi₃ := ⟨by linarith, by linarith⟩
  have hχ := toIndexThree_χ (F.interior.D p₃.val) hk3 p₃.property
  have hRad := toIndexThree_handleRadius (F.interior.D p₃.val) hk3 p₃.property
  have hHt := toIndexThree_handleHeight (F.interior.D p₃.val) hk3 p₃.property
  have hR0 := beltNormalRadius_pos (F.interior.D p₃.val)
  have hsle := (C₃.scales.cut.d (.inl p₃)).s_le
  have hspos := (C₃.scales.cut.d (.inl p₃)).s_pos
  have hκ : handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s <
      9/8 * handleRadius (indexThreeChart F p₃ hk3) := by
    show _ < 9/8 * handleRadius (toIndexThree (F.interior.D p₃.val) hk3 p₃.property)
    rw [hRad]; nlinarith
  have hδpos : 0 < C₃.scales.cut.δ := C₃.scales.cut.δ_pos
  have hδE : C₃.scales.cut.δ < handleHeight (indexThreeChart F p₃ hk3) / 2 := by
    have h1 := (C₃.scales.cut.d (.inl p₃)).δ_small
    rw [C₃.scales.cut.δ_eq (.inl p₃), C₃.scales.cut.E_eq (.inl p₃)] at h1
    show _ < handleHeight (toIndexThree (F.interior.D p₃.val) hk3 p₃.property) / 2
    rw [hHt]; exact h1
  have hint : ∀ y ∈ (indexThreeChart F p₃ hk3).χ.source,
      nativeModel.IsInteriorPoint ((indexThreeChart F p₃ hk3).χ y) := by
    intro y hy
    have hy' : y ∈ (F.interior.D p₃.val).χ.source := by
      have : (indexThreeChart F p₃ hk3).χ = (F.interior.D p₃.val).χ := hχ
      rw [this] at hy; exact hy
    have : (indexThreeChart F p₃ hk3).χ y = (F.interior.D p₃.val).χ y := by
      show (toIndexThree (F.interior.D p₃.val) hk3 p₃.property).χ y = _
      rw [hχ]
    rw [this]
    exact F.interior.interior p₃.val _ ((F.interior.D p₃.val).χ.map_source hy')
  -- the SAME generic N4a producer: the SAME `Ts`
  obtain ⟨-, Oτ, Tτ, Os, Ts, hTf, -, -, -, hTsmap, hTsflow, hTsinv, -, hTint, hTends⟩ :=
    cutLevelTubeTarget_holds A₀.smooth (indexThreeChart F p₃ hk3) C₃.scales.cut.δ hδpos hδE hint R₃ B₃ hτ _ hs
  let _ := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) :=
    actualFullLevel_isManifold U g A₀.smooth _ (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs)
      (bandTopRegular R₃ _ hs)
  have hflow : ∀ z : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)), (Ts z).val.val =
      B₃.dynamics.flow ((F.interior.D p₃.val).χ (attachingModelPoint ActualSmoothMorseNormalProducts.three_le_five
        (Real.sqrt (2*C₃.scales.cut.δ)) z.1.val z.2))
        (c₃ - C₃.scales.cut.δ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) := by
    intro z
    rw [hTsflow z]
    show B₃.dynamics.flow ((toIndexThree (F.interior.D p₃.val) hk3 p₃.property).χ _) _ = _
    rw [hχ]
  -- the FULL N3 incoming marking, every closed original parameter
  have hlower : ∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)),
      C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet := by
    intro m z hz
    obtain ⟨-, hgv, -⟩ := hmark2 (Θ₃.symm (m, ⟨z, hz⟩))
    show g (C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩) ≤ c₃ - C₃.scales.cut.δ
    rw [hgv, hδ₃]
    exact le_rfl
  have hread : ∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
        (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
      (hzr : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
      (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
      (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨z, hzr⟩, m)).val.val := by
    intro m z hz hzr h
    obtain ⟨hpt, -, hrest⟩ := hmark2 (Θ₃.symm (m, ⟨z, hz⟩))
    rw [Homeomorph.apply_symm_apply] at hpt
    obtain ⟨-, hH, -, -⟩ := hrest h
    rw [hH, hflow, hpt]
    congr 2
    simp only [attachingModelPoint]
    rw [Real.sq_sqrt (by positivity), hδ₃, show 2 * (C₃.scales.b / 4) = C₃.scales.b / 2 by ring, add_comm]
  -- the N1 outgoing marking of the SAME belt tube
  have hbeltΘ : ∀ (n : E2) (y : CellBoundary 3)
      (hκ₂ : n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
      (hn : ‖n‖ < handleRadius (indexTwoChart F p₂ hk2)),
      (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨n, hκ₂⟩, y)).val⟩)).val =
        (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
          (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
          (⟨n, hn⟩, y)).val.val := by
    intro n y hκ₂ hn
    have h := (hmark1 (Θ₂.symm (⟨n, hκ₂⟩, y)) (⟨n, hn⟩, y) (by rw [Homeomorph.apply_symm_apply])
      (by rw [Homeomorph.apply_symm_apply])).1
    rw [h]
    exact congrArg Subtype.val (actualIndexTwoBeltTubeDiffeomorph_apply_val U g A₀.smooth (indexTwoChart F p₂ hk2)
      (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs) (⟨n, hn⟩, y)).symm
  have hOsends : ∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), y ∈ Os →
      y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P)) := by
    intro y hy
    have hyz : (Ts (Ts.symm ⟨y, hy⟩)).val = y := congrArg Subtype.val (Ts.apply_symm_apply ⟨y, hy⟩)
    obtain ⟨-, hb, ht⟩ := hTint (Ts.symm ⟨y, hy⟩)
    obtain ⟨heb, het⟩ := hTends (Ts.symm ⟨y, hy⟩)
    rw [← hyz]
    exact ⟨fun h => hb (heb.mp h), fun h => ht (het.mp h)⟩
  have hκ₃0 : 0 < handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s := mul_pos hR0 hspos
  have hκ₂r := kappa_two_lt_handleRadius F C₂ p₂ hk2
  have hκ₂0 : 0 < Real.sqrt (3*C₂.scales.b/4) := Real.sqrt_pos.2 (by have := C₂.scales.positive; positivity)
  have hbeltends : ∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
      y ∈ beltTubeOpen U g (indexTwoChart F p₂ hk2) →
      y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P)) := by
    intro y hy
    have hyz := congrArg Subtype.val ((actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
      (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)).apply_symm_apply ⟨y, hy⟩)
    have h := beltTube_avoids_ends A₀ F p₂ hk2 R₃ hs ((actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth
      (indexTwoChart F p₂ hk2) (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs)
      (bandTopRegular R₃ _ hs)).symm ⟨y, hy⟩)
    rw [hyz] at h
    exact h
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, hflow, hκ₃0, hκ, hκ₂0, hκ₂r, hlower, hread,
    hbeltΘ, hOsends, hbeltends, ?_, ?_⟩
  · -- (A) the ATTACHING tube, by its own call of the native producer
    intro e he heκ
    obtain ⟨Rr, Φ, Ψ₃, K₃, hrad, hnat⟩ := nativeRadiusTransportTarget_holds Os Ts e _ he heκ hκ
    obtain ⟨_, _, _, _, hKO, _, hKfix, _, _, _, _, _, hend, hendinv, _⟩ := id hnat
    refine ⟨Rr, Φ, Ψ₃, K₃, hrad, hnat, ?_, ?_, ?_⟩
    · intro t x hx
      apply hKfix
      intro hxK
      have he' := hOsends x (hKO hxK)
      rcases hx with h | h
      · exact he'.1 h
      · exact he'.2 h
    · intro m z hz h
      have hzr : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3) :=
        lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hκ
      have hrd := hread m z hz hzr h
      have hlev : g (H₂ (L.symm ⟨_, h⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 := by
        rw [hrd]; exact (Ts (⟨z, hzr⟩, m)).val.property
      obtain ⟨h', he1, -⟩ := hend z hzr m (mem_closedBall_zero_iff.mp hz)
      refine ⟨hlev, h', ?_⟩
      have hlift : (⟨(H₂ (L.symm ⟨_, h⟩)).val, hlev⟩ :
          FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) = (Ts (⟨z, hzr⟩, m)).val :=
        Subtype.ext hrd
      rw [hlift, he1]
    · intro m w hwr hwe
      obtain ⟨h', he1⟩ := hendinv w hwr m hwe
      have hz : ((handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) / e) • w ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
            (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hκ₃0 he)]
        calc (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) / e * ‖w‖ ≤
            (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) / e * e :=
              mul_le_mul_of_nonneg_left hwe (div_pos hκ₃0 he).le
          _ = handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s := div_mul_cancel₀ _ he.ne'
      have hlow := hlower m _ hz
      have hrd := hread m _ hz h' hlow
      have hlev : g (H₂ (L.symm ⟨_, hlow⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 := by
        rw [hrd]; exact (Ts (⟨_, h'⟩, m)).val.property
      refine ⟨hz, hlow, hlev, ?_⟩
      rw [he1]
      exact (Subtype.ext hrd).symm
  · -- (B) the BELT tube, by its own call of the native producer
    intro e he heκ
    obtain ⟨Rr, Φ, Ψ₂, K₂, hrad, hnat⟩ := nativeRadiusTransportTarget_holds (beltTubeOpen U g (indexTwoChart F p₂ hk2))
      (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
        (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) e _ he heκ hκ₂r
    obtain ⟨_, _, _, _, hKO, _, hKfix, _, _, _, _, _, hend, hendinv, _⟩ := id hnat
    refine ⟨Rr, Φ, Ψ₂, K₂, hrad, hnat, ?_, ?_, ?_⟩
    · intro t x hx
      apply hKfix
      intro hxK
      have he' := hbeltends x (hKO hxK)
      rcases hx with h | h
      · exact he'.1 h
      · exact he'.2 h
    · intro n y hκ'
      have hn : ‖n‖ < handleRadius (indexTwoChart F p₂ hk2) := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hκ') hκ₂r
      have hb := hbeltΘ n y hκ' hn
      have hlev : g (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨n, hκ'⟩, y)).val⟩)).val =
          c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 := by
        rw [hb]; exact (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
          (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs) (⟨n, hn⟩, y)).val.property
      obtain ⟨h', he1, -⟩ := hend n hn y (mem_closedBall_zero_iff.mp hκ')
      refine ⟨hlev, h', ?_⟩
      have hlift : (⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨n, hκ'⟩, y)).val⟩)).val, hlev⟩ :
          FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) =
          (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs) (⟨n, hn⟩, y)).val :=
        Subtype.ext hb
      rw [hlift, he1]
    · intro w y hwr hwe
      obtain ⟨h', he1⟩ := hendinv w hwr y hwe
      have hκ' : (Real.sqrt (3*C₂.scales.b/4) / e) • w ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hκ₂0 he)]
        calc Real.sqrt (3*C₂.scales.b/4) / e * ‖w‖ ≤ Real.sqrt (3*C₂.scales.b/4) / e * e :=
              mul_le_mul_of_nonneg_left hwe (div_pos hκ₂0 he).le
          _ = Real.sqrt (3*C₂.scales.b/4) := div_mul_cancel₀ _ he.ne'
      have hb := hbeltΘ _ y hκ' h'
      have hlev : g (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
          (Θ₂.symm (⟨(Real.sqrt (3*C₂.scales.b/4) / e) • w, hκ'⟩, y)).val⟩)).val =
          c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 := by
        rw [hb]; exact (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
          (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs) (⟨_, h'⟩, y)).val.property
      refine ⟨hκ', hlev, ?_⟩
      rw [he1]
      exact (Subtype.ext hb).symm
end Raw

end Poincare4D.ActualMarkedTubeRadiusTransport

#print axioms Poincare4D.ActualMarkedTubeRadiusTransport.radialTransportTarget_holds
#print axioms Poincare4D.ActualMarkedTubeRadiusTransport.nativeRadiusTransportTarget_holds
#print axioms Poincare4D.ActualMarkedTubeRadiusTransport.radiusTransportRawTarget_holds
