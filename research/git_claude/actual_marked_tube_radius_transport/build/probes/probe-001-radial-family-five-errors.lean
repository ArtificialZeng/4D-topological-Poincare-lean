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
      simpa using h2
    rw [hasDerivAt_iff_tendsto_slope_zero] at hg
    have hg' := hg.mono_left (nhdsWithin_mono _ (fun ε (hε : ε ∈ Ioi (0:ℝ)) => ne_of_gt hε))
    apply ge_of_tendsto hg'
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hmono : c (x + (0:ℝ) • x) ≤ c (x + (0 + ε) • x) := by
      show radialFactor e κ Rr t (‖x + (0:ℝ) • x‖ ^ 2) ≤ radialFactor e κ Rr t (‖x + (0 + ε) • x‖ ^ 2)
      apply radialFactor_monotone he heκ hκ2 t
      have e1 : x + (0:ℝ) • x = (1:ℝ) • x := by simp
      have e2 : x + (0 + ε) • x = (1 + ε) • x := by rw [zero_add, add_smul, one_smul]
      rw [e1, e2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos one_pos,
        abs_of_pos (by linarith : (0:ℝ) < 1 + ε)]
      have := norm_nonneg x
      nlinarith
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hε.le) (sub_nonneg.mpr (by simpa using hmono))
  have hLapp : ∀ w, L w = c x • w + (fderiv ℝ c x w) • x := fun w => by
    simp only [hL, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply]
  have hcx : 0 < c x := radialFactor_pos he heκ t _
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun v hv => ?_
    rw [hLapp] at hv
    by_cases hx : x = 0
    · rw [hx, smul_zero, add_zero] at hv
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
      rw [hvx, ← hldef, hl', zero_smul]
  have hsurj : Surjective L := LinearMap.injective_iff_surjective.mp hinj
  refine ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj),
    fun w => ?_⟩
  rw [ContinuousLinearEquiv.coe_ofBijective, ← heq]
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

end Poincare4D.ActualMarkedTubeRadiusTransport
