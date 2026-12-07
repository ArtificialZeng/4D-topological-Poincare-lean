import Poincare4DModern.Outer.BKKPR20_ActiveEndToEndBridgeV2_5D
import Poincare4DModern.Outer.BKKPR20_Step3_ExactFrozenReduction5D

/-!
# W2-A10 Independent Attack on `BKKPR20Step3Obligation5D_preparedNecks` and V2 Consumer

Machine-checked obstructions showing that the adopted Decision 6 Step 3 obligation
`BKKPR20Step3Obligation5D_preparedNecks` STILL forces an empty excess index `IsEmpty χ`
(hence unintended geometric cancellation, equivalent to the retired frozen obligation),
and that the adopted V2 consumer `cappedCylinder_product_of_active_BKKPR20_preparedNecks_pipeline_v2_5d`
consequently uses `hDET : TwoScaleGenuineSmoothCInfDETStatement` **vacuously**.

Key findings proved independently here:
1. **North-`L` cap-seam clash** (`DoubleTubedAnnularNeckData.false_of_regular_L_seam_A10`):
   At `t = 7/8`, `cap_L_north` imposes radial derivative `-56/15` while `agree_north_bot`
   imposes `-4`, contradicting `L_bij` (using `v = 0` only).
2. **North-`G` cap-seam clash** (`DoubleTubedAnnularNeckData.false_of_regular_G_seam_A10`):
   At `z_G = -1/2`, `cap_gPos` imposes radial derivative `2/3` while `agree_north_top`
   imposes `2`, contradicting `G_bij` (using `v = 0` only). Thus even fixing `L`'s cap
   leaves `DoubleTubedAnnularNeckData` unsatisfiable for any regular partner sphere `G`!
3. **Full obligation collapse**:
   `step3_preparedNecks_iff_controlled_geometry_empty_A10` and
   `step3_preparedNecks_iff_frozen_A10` establish
   `BKKPR20Step3Obligation5D_preparedNecks ↔ Step3ControlledGeometryObligation5D IsEmpty ↔ BKKPR20Step3Obligation5D`.
4. **Vacuous DET usage in the consumer**:
   `cappedCylinder_product_of_preparedNecks_without_DET_A10` derives the exact product
   conclusion `Nonempty (CappedCylinder U ≃ₜ P × unitInterval)` from
   `(hStep1B, hStep2, hStep3)` alone, completely dropping `hDET`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Final

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped ContinuousMap ContDiff Manifold BigOperators RealInnerProductSpace

section SeamGeometryHelpers

private def a10Meridian (t : ℝ) : Euc 3 :=
  WithLp.toLp 2 ![Real.sqrt (1 - t ^ 2), 0, t]

private lemma a10Meridian_mem {t : ℝ} (h : -1 ≤ t ∧ t ≤ 1) :
    a10Meridian t ∈ SphereS2 := by
  have hp : 0 ≤ 1 - t ^ 2 := by
    nlinarith [h.1, h.2, mul_nonneg (show 0 ≤ 1 - t by linarith) (show 0 ≤ 1 + t by linarith)]
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [a10Meridian, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  rw [Real.sq_sqrt hp, show 1 - t ^ 2 + t ^ 2 = (1 : ℝ) by ring, Real.sqrt_one]

private def a10E0 : Euc4 := Core.mkEuc4 1 0 0 0
private def a10E3 : Euc4 := Core.mkEuc4 0 0 0 1

private def a10Ray (s r : ℝ) : Euc4 := r • a10E0 + s • a10E3

private lemma a10Ray_eq (s r : ℝ) : a10Ray s r = Core.mkEuc4 r 0 0 s := by
  ext i
  fin_cases i <;> simp [a10Ray, a10E0, a10E3, PiLp.add_apply, PiLp.smul_apply]

private lemma a10Ray_deriv (s r : ℝ) : HasDerivAt (a10Ray s) a10E0 r := by
  unfold a10Ray
  simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const a10E0).add_const (s • a10E3)

end SeamGeometryHelpers

/-! ## Part 1 — North-`L` Cap-Seam Obstruction (`-56/15 ≠ -4`) -/

section NorthLSeam

private def lSeamT : ℝ := 7 / 8
private def lSeamA : ℝ := Real.sqrt (15 / 64)
private def lCoordB (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2) / (1 + t)
private def lRadCap (t : ℝ) : ℝ := Real.sqrt (1 - t ^ 2) / lSeamA
private def lRadNeck (t : ℝ) : ℝ := neckR (t - 1)

private lemma lSeamA_pos : 0 < lSeamA := Real.sqrt_pos.mpr (by norm_num)
private lemma lSeamA_sq : lSeamA ^ 2 = 15 / 64 := Real.sq_sqrt (by norm_num)

private lemma lRadCap_at : lRadCap lSeamT = 1 := by
  unfold lRadCap lSeamT
  rw [show 1 - (7 / 8 : ℝ) ^ 2 = 15 / 64 by norm_num]
  exact div_self lSeamA_pos.ne'

private lemma lRadNeck_at : lRadNeck lSeamT = 1 := by
  norm_num [lRadNeck, lSeamT, neckR]

private lemma lSqrt_deriv :
    HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (-lSeamT / lSeamA) lSeamT := by
  have hpos : 0 < 1 - lSeamT ^ 2 := by norm_num [lSeamT]
  have h := (Real.hasDerivAt_sqrt hpos.ne').comp lSeamT
    ((hasDerivAt_const lSeamT (1 : ℝ)).sub ((hasDerivAt_id lSeamT).pow 2))
  convert h using 1
  · rfl
  · rw [show 1 - lSeamT ^ 2 = 15 / 64 by norm_num [lSeamT]]
    change -lSeamT / lSeamA = 1 / (2 * lSeamA) * (0 - (2 : ℝ) * lSeamT ^ (2 - 1) * 1)
    norm_num [lSeamT]
    field_simp [lSeamA_pos.ne']
    ring

private lemma lRadCap_deriv : HasDerivAt lRadCap (-56 / 15) lSeamT := by
  have h := lSqrt_deriv.div_const lSeamA
  have he : -lSeamT / lSeamA / lSeamA = (-56 / 15 : ℝ) := by
    rw [div_div, ← pow_two, lSeamA_sq]
    norm_num [lSeamT]
  rwa [he] at h

private lemma lRadNeck_deriv : HasDerivAt lRadNeck (-4) lSeamT := by
  have h := (hasDerivAt_const lSeamT (3 / 4 : ℝ)).add
    (((hasDerivAt_id lSeamT).sub_const 1).pow 2 |>.const_mul 16)
  convert h using 1
  · rfl
  · norm_num [lSeamT]

private def lCoordBD : ℝ := ((-lSeamT / lSeamA) * (1 + lSeamT) - lSeamA) / (1 + lSeamT) ^ 2

private lemma lCoordB_deriv : HasDerivAt lCoordB lCoordBD lSeamT := by
  have h := lSqrt_deriv.div ((hasDerivAt_id lSeamT).const_add 1)
    (by norm_num [lSeamT] : 1 + id lSeamT ≠ 0)
  convert h using 1
  · rfl
  · rw [show 1 - lSeamT ^ 2 = 15 / 64 by norm_num [lSeamT]]
    simp [lCoordBD, lSeamA]

private lemma lCoordBD_ne : lCoordBD ≠ 0 := by
  have h1 : -lSeamT / lSeamA < 0 := div_neg_of_neg_of_pos (by norm_num [lSeamT]) lSeamA_pos
  have h2 : 0 < 1 + lSeamT := by norm_num [lSeamT]
  have h3 : (-lSeamT / lSeamA) * (1 + lSeamT) < 0 := mul_neg_of_neg_of_pos h1 h2
  exact (div_neg_of_neg_of_pos (sub_neg_of_lt (h3.trans lSeamA_pos)) (pow_pos h2 2)).ne

private def lCoord (t : ℝ) : Euc4 := lCoordB t • a10E0

private lemma lCoord_eq (t : ℝ) :
    lCoord t = euc2ProdToEuc4 (mkEuc2 (lCoordB t) 0, (0 : Euc 2)) := by
  ext i
  fin_cases i <;> simp [lCoord, a10E0, PiLp.smul_apply, euc2ProdToEuc4]

private lemma lCoord_at_meridian (t : ℝ) (ht : 0 ≤ t) (hsph : a10Meridian t ∈ SphereS2) :
    lCoord t = euc2ProdToEuc4 (sphereLocalCoord4D ⟨a10Meridian t, hsph⟩, (0 : Euc 2)) := by
  rw [lCoord_eq]
  congr 1
  apply Prod.ext
  · simp only [sphereLocalCoord4D]
    rw [ite_eq_left (show 0 ≤ (a10Meridian t) 2 from ht)]
    ext i
    fin_cases i
    · rfl
    · change 0 = 0 / (1 + t); simp
  · rfl

private lemma lCap_match {t : ℝ} (ht : lSeamT ≤ t) (ht' : t < 1) :
    ∃ w : ClosedD2, w.1 = mkEuc2 (lRadCap t) 0 ∧ northCapDiskL w.1 = a10Meridian t := by
  have ht0 : 0 ≤ t := by linarith [show lSeamT = 7 / 8 by rfl]
  have hp : 0 ≤ 1 - t ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - t by linarith) (show 0 ≤ 1 + t by linarith)]
  have hs := Real.sq_sqrt hp
  have hr0 : 0 ≤ lRadCap t := div_nonneg (Real.sqrt_nonneg _) lSeamA_pos.le
  have hr1 : lRadCap t ≤ 1 := by
    apply (div_le_iff₀ lSeamA_pos).2
    rw [one_mul]
    have he : 1 - t ^ 2 ≤ 15 / 64 := by
      have hts : 7 / 8 ≤ t := ht
      nlinarith [mul_nonneg (sub_nonneg.mpr hts) (show 0 ≤ t + 7 / 8 by linarith)]
    exact Real.sqrt_le_sqrt he
  let w : ClosedD2 := ⟨mkEuc2 (lRadCap t) 0, by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg hr0, hr1]⟩
  refine ⟨w, rfl, ?_⟩
  have hrs : lSeamA * lRadCap t = Real.sqrt (1 - t ^ 2) := by
    unfold lRadCap; field_simp [lSeamA_pos.ne']
  ext i
  fin_cases i
  · change lSeamA * lRadCap t = _; exact hrs
  · change lSeamA * 0 = 0; ring
  · change Real.sqrt (1 - (15 / 64) * (lRadCap t ^ 2 + 0 ^ 2)) = t
    have hr2 : (15 / 64) * lRadCap t ^ 2 = 1 - t ^ 2 := by
      rw [← lSeamA_sq, ← mul_pow, hrs, hs]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, hr2,
      show 1 - (1 - t ^ 2) = t ^ 2 by ring, Real.sqrt_sq ht0]

private lemma lBelt_match {t : ℝ} (ht : 3 / 4 < t) (ht' : t < lSeamT) :
    ∃ p : SphereS2, p.1 2 = t / 2 ∧ doubleBeltMid p.1 = a10Meridian t ∧
      ∀ ε : ℝ, neckModelMapZ (1 / 2) ε (p.1, 0) = a10Ray 1 (lRadNeck t) := by
  have ht'' : t < 7 / 8 := ht'
  let p : SphereS2 := ⟨a10Meridian (t / 2), a10Meridian_mem ⟨by linarith, by linarith⟩⟩
  have hp0 : p.1 0 = Real.sqrt (1 - (t / 2) ^ 2) := rfl
  have hp1 : p.1 1 = 0 := rfl
  have hp2 : p.1 2 = t / 2 := rfl
  have hpos : 0 < p.1 0 := by
    rw [hp0]; exact Real.sqrt_pos.mpr
      (by nlinarith [mul_pos (show 0 < 1 - t / 2 by linarith) (show 0 < 1 + t / 2 by linarith)])
  have hρ : Real.sqrt (p.1 0 ^ 2 + p.1 1 ^ 2) = p.1 0 := by
    rw [hp1]; simp [Real.sqrt_sq_eq_abs, abs_of_pos hpos]
  have hb : |p.1 2| < 7 / 16 := by
    rw [hp2, abs_of_pos (show 0 < t / 2 by linarith)]; linarith
  have hs := doubleBeltScale_sq (by simpa [hp2] using hb)
  have hs1 : p.1 0 ^ 2 = 1 - (t / 2) ^ 2 := by
    have hnn : 0 ≤ 1 - (t / 2) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - t / 2 by linarith) (show 0 ≤ 1 + t / 2 by linarith)]
    rw [hp0, Real.sq_sqrt hnn]
  have hprod : doubleBeltScale (t / 2) * p.1 0 = Real.sqrt (1 - t ^ 2) := by
    have hc : (doubleBeltScale (t / 2) * p.1 0) ^ 2 = 1 - t ^ 2 := by
      rw [mul_pow, hs1, hs]; ring
    rw [← hc, Real.sqrt_sq (mul_nonneg (doubleBeltScale_pos (by simpa [hp2] using hb)).le hpos.le)]
  refine ⟨p, hp2, ?_, ?_⟩
  · ext i
    fin_cases i
    · change doubleBeltScale (p.1 2) * p.1 0 = _; rw [hp2]; exact hprod
    · change doubleBeltScale (p.1 2) * p.1 1 = 0; rw [hp1, mul_zero]
    · change 2 * p.1 2 = t; rw [hp2]; ring
  · intro ε
    have hz : 2 * (p.1 2 - 1 / 2) = t - 1 := by rw [hp2]; ring
    have hh : neckH (t - 1) = 1 := neckH_of_le (by linarith)
    unfold neckModelMapZ
    dsimp only [Prod.fst, Prod.snd]
    rw [hz, hh, hρ, hp1, div_self hpos.ne', a10Ray_eq]
    ext i
    fin_cases i <;> simp [lRadNeck, Core.mkEuc4, PiLp.zero_apply]

/-- North-`L` cap-seam obstruction (`-56/15 ≠ -4`): no `DoubleTubedAnnularNeckData` exists
when `L` has bijective framing differential at latitude `7/8`, normal `0`. -/
theorem DoubleTubedAnnularNeckData.false_of_regular_L_seam_A10
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀}
    {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (hL_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (L.framing (x, v)) ∘ annularSphereLocalFramedMap4D L x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) :
    False := by
  let θ : SphereS2 := ⟨a10Meridian lSeamT, a10Meridian_mem (by norm_num [lSeamT])⟩
  let e := chartAt Euc4 (L.core θ)
  let F := e ∘ annularSphereLocalFramedMap4D L θ
  let Q := F ∘ lCoord
  let P := e ∘ N.ψ₁ ∘ a10Ray 1
  have hθpos : 0 ≤ θ.1 2 := by change 0 ≤ lSeamT; norm_num [lSeamT]
  have hQmatch (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      annularSphereLocalFramedMap4D L θ (lCoord t) = L.extMap (a10Meridian t, 0) := by
    let m : SphereS2 := ⟨a10Meridian t, a10Meridian_mem ⟨by linarith, ht'⟩⟩
    rw [lCoord_at_meridian t ht m.2]
    change L.extMap (sphereLocalParam4D θ
      (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D m, 0))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D m, 0))).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have heq : sphereLocalParam4D θ = sphereLocalParam4D m := by
      funext u; unfold sphereLocalParam4D
      rw [ite_eq_left hθpos, ite_eq_left (show 0 ≤ m.1 2 from ht)]
    rw [heq, sphereLocalParam4D_apply_coord]
  have hcap (t : ℝ) (ht : lSeamT ≤ t) (ht' : t < 1) : Q t = P (lRadCap t) := by
    obtain ⟨w, hw, hwcap⟩ := lCap_match ht ht'
    have hq := hQmatch t (by linarith [show lSeamT = 7 / 8 by rfl]) ht'.le
    have hzero : L.extMap (a10Meridian t, 0) =
        L.core ⟨northCapDiskL w.1, northCapDiskL_mem_sphere w⟩ := by
      rw [← hwcap]
      exact L.extMap_eq ⟨northCapDiskL w.1, northCapDiskL_mem_sphere w⟩
        ⟨0, mem_closedBall_self zero_le_one⟩
    change e (annularSphereLocalFramedMap4D L θ (lCoord t)) = e (N.ψ₁ (a10Ray 1 (lRadCap t)))
    rw [hq, hzero, ← N.cap_L_north w, a10Ray_eq, hw]
    rfl
  have hnorth (t : ℝ) (ht : 3 / 4 < t) (ht' : t < lSeamT) : Q t = P (lRadNeck t) := by
    obtain ⟨p, hp2, hp, hneck⟩ := lBelt_match ht ht'
    have hn := N.agree_north_bot (p.1, (0 : Euc 2)) p.2
      (by change 5 / 16 < p.1 2; rw [hp2]; linarith)
      (by change p.1 2 < 7 / 16; rw [hp2]; linarith [show lSeamT = 7 / 8 by rfl])
    change L.extMap (doubleBeltMid p.1, 0) = N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (p.1, 0)) at hn
    rw [hp, hneck] at hn
    change e (annularSphereLocalFramedMap4D L θ (lCoord t)) = e (N.ψ₁ (a10Ray 1 (lRadNeck t)))
    rw [hQmatch t (by linarith) (by linarith [show lSeamT = 7 / 8 by rfl]), hn]
  have hseam : Q lSeamT = P 1 := by
    rw [← lRadCap_at]; exact hcap lSeamT le_rfl (by norm_num [lSeamT])
  have harg : lCoord lSeamT = euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2)) :=
    lCoord_at_meridian lSeamT hθpos θ.2
  have hL_at : Function.Bijective (fderiv ℝ F (lCoord lSeamT)) := by
    rw [harg]; exact hL_bij θ ⟨0, mem_closedBall_self zero_le_one⟩
  have hFd : DifferentiableAt ℝ F (lCoord lSeamT) := by
    rw [harg]
    exact (contDiffAt_chart_annularLocalFramedMap4D L θ).differentiableAt (by simp)
  have hQd : HasDerivAt Q (fderiv ℝ F (lCoord lSeamT) (lCoordBD • a10E0)) lSeamT :=
    hFd.hasFDerivAt.comp_hasDerivAt lSeamT (lCoordB_deriv.smul_const a10E0)
  have hQne : fderiv ℝ F (lCoord lSeamT) (lCoordBD • a10E0) ≠ 0 := by
    intro h
    have h0 := hL_at.injective (by simpa using h : fderiv ℝ F (lCoord lSeamT) (lCoordBD • a10E0) =
      fderiv ℝ F (lCoord lSeamT) 0)
    have hcoord0 := congrArg (fun x : Euc4 => x 0) h0
    exact lCoordBD_ne (by simpa [a10E0, PiLp.smul_apply] using hcoord0)
  have hψval : N.ψ₁ (a10Ray 1 1) = L.core θ := by
    obtain ⟨w, hw, hwcap⟩ := lCap_match (t := lSeamT) le_rfl (by norm_num [lSeamT])
    have hwarg : a10Ray 1 1 = WithLp.toLp 2 ![w.1 0, w.1 1, 0, 1] := by
      rw [a10Ray_eq, hw, lRadCap_at]; rfl
    rw [hwarg, N.cap_L_north w]
    congr 1; exact Subtype.ext hwcap
  have hψcd : DifferentiableAt ℝ (e ∘ N.ψ₁) (a10Ray 1 1) := by
    have hmd := N.contMDiff_ψ₁.contMDiffAt (x := a10Ray 1 1)
    have hech : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (N.ψ₁ (a10Ray 1 1)) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := L.core θ)).contMDiffAt
        (e.open_source.mem_nhds (by rw [hψval]; exact mem_chart_source Euc4 (L.core θ)))
    exact (contMDiffAt_iff_contDiffAt.mp (hech.comp _ hmd)).differentiableAt (by simp)
  have hPd : HasDerivAt P (fderiv ℝ (e ∘ N.ψ₁) (a10Ray 1 1) a10E0) 1 :=
    hψcd.hasFDerivAt.comp_hasDerivAt 1 (a10Ray_deriv 1 1)
  let p' := fderiv ℝ (e ∘ N.ψ₁) (a10Ray 1 1) a10E0
  have hPC : HasDerivAt (P ∘ lRadCap) ((-56 / 15 : ℝ) • p') lSeamT :=
    hPd.scomp_of_eq lSeamT lRadCap_deriv lRadCap_at.symm
  have hPN : HasDerivAt (P ∘ lRadNeck) ((-4 : ℝ) • p') lSeamT :=
    hPd.scomp_of_eq lSeamT lRadNeck_deriv lRadNeck_at.symm
  have hEqC : Q =ᶠ[𝓝[Set.Ici lSeamT] lSeamT] (P ∘ lRadCap) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show lSeamT < 1 by norm_num [lSeamT]))] with t ht ht'
    exact hcap t ht ht'
  have hEqN : Q =ᶠ[𝓝[Set.Iic lSeamT] lSeamT] (P ∘ lRadNeck) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show 3 / 4 < lSeamT by norm_num [lSeamT]))] with t ht ht'
    rcases lt_or_eq_of_le (show t ≤ lSeamT from ht) with hlt | rfl
    · exact hnorth t ht' hlt
    · simpa [Function.comp_def, lRadNeck_at] using hseam
  have hC := (hPC.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hEqC
    (mem_Ici.mpr le_rfl)).derivWithin (uniqueDiffWithinAt_Ici lSeamT)
  have hN := (hPN.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hEqN
    (mem_Iic.mpr le_rfl)).derivWithin (uniqueDiffWithinAt_Iic lSeamT)
  rw [hQd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici lSeamT)] at hC
  rw [hQd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic lSeamT)] at hN
  have hp0 : p' = 0 := by
    have hsub : ((-56 / 15 : ℝ) - (-4)) • p' = 0 := by rw [sub_smul, hC.symm.trans hN, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)
  exact hQne (by rw [hC, hp0, smul_zero])

end NorthLSeam

/-! ## Part 2 — Brand-New North-`G` Cap-Seam Obstruction (`2/3 ≠ 2`) -/

section NorthGSeam

private def gSeamZ : ℝ := -1 / 2
private def gSeamA : ℝ := Real.sqrt (3 / 4)
private def gCoordB (z : ℝ) : ℝ := Real.sqrt (1 - z ^ 2) / (1 - z)
private def gRadCap (z : ℝ) : ℝ := Real.sqrt (1 - z ^ 2) / gSeamA
private def gRadNeck (z : ℝ) : ℝ := 3 / 4 + 4 * (z + 3 / 4) ^ 2

private lemma gSeamA_pos : 0 < gSeamA := Real.sqrt_pos.mpr (by norm_num)
private lemma gSeamA_sq : gSeamA ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)

private lemma gRadCap_at : gRadCap gSeamZ = 1 := by
  unfold gRadCap gSeamZ
  rw [show 1 - (-1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num]
  exact div_self gSeamA_pos.ne'

private lemma gRadNeck_at : gRadNeck gSeamZ = 1 := by
  norm_num [gRadNeck, gSeamZ]

private lemma gSqrt_deriv :
    HasDerivAt (fun z : ℝ => Real.sqrt (1 - z ^ 2)) (-gSeamZ / gSeamA) gSeamZ := by
  have hpos : 0 < 1 - gSeamZ ^ 2 := by norm_num [gSeamZ]
  have h := (Real.hasDerivAt_sqrt hpos.ne').comp gSeamZ
    ((hasDerivAt_const gSeamZ (1 : ℝ)).sub ((hasDerivAt_id gSeamZ).pow 2))
  convert h using 1
  · rfl
  · rw [show 1 - gSeamZ ^ 2 = 3 / 4 by norm_num [gSeamZ]]
    change -gSeamZ / gSeamA = 1 / (2 * gSeamA) * (0 - (2 : ℝ) * gSeamZ ^ (2 - 1) * 1)
    norm_num [gSeamZ]
    field_simp [gSeamA_pos.ne']

private lemma gRadCap_deriv : HasDerivAt gRadCap (2 / 3) gSeamZ := by
  have h := gSqrt_deriv.div_const gSeamA
  have he : -gSeamZ / gSeamA / gSeamA = (2 / 3 : ℝ) := by
    rw [div_div, ← pow_two, gSeamA_sq]
    norm_num [gSeamZ]
  rwa [he] at h

private lemma gRadNeck_deriv : HasDerivAt gRadNeck 2 gSeamZ := by
  have h := (hasDerivAt_const gSeamZ (3 / 4 : ℝ)).add
    (((hasDerivAt_id gSeamZ).add_const (3 / 4 : ℝ)).pow 2 |>.const_mul 4)
  convert h using 1
  · rfl
  · norm_num [gSeamZ]

private def gCoordBD : ℝ := ((-gSeamZ / gSeamA) * (1 - gSeamZ) + gSeamA) / (1 - gSeamZ) ^ 2

private lemma gCoordB_deriv : HasDerivAt gCoordB gCoordBD gSeamZ := by
  have h1m : HasDerivAt (fun z : ℝ => 1 - z) (-1) gSeamZ :=
    (hasDerivAt_id gSeamZ).const_sub (1 : ℝ)
  have h := gSqrt_deriv.div h1m (by norm_num [gSeamZ] : 1 - gSeamZ ≠ 0)
  convert h using 1
  · rfl
  · rw [show 1 - gSeamZ ^ 2 = 3 / 4 by norm_num [gSeamZ]]
    simp [gCoordBD, gSeamA]

private lemma gCoordBD_ne : gCoordBD ≠ 0 := by
  have h1 : 0 < -gSeamZ / gSeamA := div_pos (by norm_num [gSeamZ]) gSeamA_pos
  have h2 : 0 < 1 - gSeamZ := by norm_num [gSeamZ]
  have h3 : 0 < (-gSeamZ / gSeamA) * (1 - gSeamZ) + gSeamA :=
    add_pos (mul_pos h1 h2) gSeamA_pos
  exact (div_pos h3 (pow_pos h2 2)).ne'

private def gCoord (z : ℝ) : Euc4 := gCoordB z • a10E0

private lemma gCoord_eq (z : ℝ) :
    gCoord z = euc2ProdToEuc4 (mkEuc2 (gCoordB z) 0, (0 : Euc 2)) := by
  ext i
  fin_cases i <;> simp [gCoord, a10E0, PiLp.smul_apply, euc2ProdToEuc4]

private lemma gCoord_at_meridian (z : ℝ) (hz : z < 0) (hsph : a10Meridian z ∈ SphereS2) :
    gCoord z = euc2ProdToEuc4 (sphereLocalCoord4D ⟨a10Meridian z, hsph⟩, (0 : Euc 2)) := by
  rw [gCoord_eq]
  congr 1
  apply Prod.ext
  · simp only [sphereLocalCoord4D]
    rw [ite_eq_right (not_le.mpr (show (a10Meridian z) 2 < 0 from hz))]
    ext i
    fin_cases i
    · rfl
    · change 0 = -(0 / (1 - z)); simp
  · rfl

private lemma gCap_match {z : ℝ} (hz : -1 < z) (hz' : z ≤ gSeamZ) :
    ∃ w : ClosedD2, w.1 = mkEuc2 (gRadCap z) 0 ∧ southCapDisk w.1 = a10Meridian z := by
  have hzneg : z ≤ 0 := by linarith [show gSeamZ = -1 / 2 by rfl]
  have hp : 0 ≤ 1 - z ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - z by linarith) (show 0 ≤ 1 + z by linarith)]
  have hs := Real.sq_sqrt hp
  have hr0 : 0 ≤ gRadCap z := div_nonneg (Real.sqrt_nonneg _) gSeamA_pos.le
  have hr1 : gRadCap z ≤ 1 := by
    apply (div_le_iff₀ gSeamA_pos).2
    rw [one_mul]
    have he : 1 - z ^ 2 ≤ 3 / 4 := by
      have hzs : z ≤ -1 / 2 := hz'
      nlinarith [mul_nonneg (show 0 ≤ -1 / 2 - z by linarith) (show 0 ≤ 1 / 2 - z by linarith)]
    exact Real.sqrt_le_sqrt he
  let w : ClosedD2 := ⟨mkEuc2 (gRadCap z) 0, by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg hr0, hr1]⟩
  refine ⟨w, rfl, ?_⟩
  have hrs : gSeamA * gRadCap z = Real.sqrt (1 - z ^ 2) := by
    unfold gRadCap; field_simp [gSeamA_pos.ne']
  ext i
  fin_cases i
  · change gSeamA * gRadCap z = _; exact hrs
  · change gSeamA * 0 = 0; ring
  · change -Real.sqrt (1 - (3 / 4) * (gRadCap z ^ 2 + 0 ^ 2)) = z
    have hr2 : (3 / 4) * gRadCap z ^ 2 = 1 - z ^ 2 := by
      rw [← gSeamA_sq, ← mul_pow, hrs, hs]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, hr2,
      show 1 - (1 - z ^ 2) = (-z) ^ 2 by ring, Real.sqrt_sq (neg_nonneg.mpr hzneg), neg_neg]

private lemma gNorth_match {z : ℝ} (hz : gSeamZ < z) (hz' : z < 0) :
    ∃ p : SphereS2, 9 / 16 < p.1 2 ∧ p.1 2 < 11 / 16 ∧ doubleCapNorth p.1 = a10Meridian z ∧
      ∀ ε : ℝ, neckModelMapZ (1 / 2) ε (p.1, 0) = a10Ray (-1) (gRadNeck z) := by
  have hzlo : -1 / 2 < z := hz
  let s : ℝ := (z + 11 / 4) / 4
  have hs_lo : 9 / 16 < s := by dsimp [s]; linarith
  have hs_hi : s < 11 / 16 := by dsimp [s]; linarith
  let p : SphereS2 := ⟨a10Meridian s, a10Meridian_mem ⟨by linarith, by linarith⟩⟩
  have hp0 : p.1 0 = Real.sqrt (1 - s ^ 2) := rfl
  have hp1 : p.1 1 = 0 := rfl
  have hp2 : p.1 2 = s := rfl
  have hpos : 0 < p.1 0 := by
    rw [hp0]; exact Real.sqrt_pos.mpr
      (by nlinarith [mul_pos (show 0 < 1 - s by linarith) (show 0 < 1 + s by linarith)])
  have hρ : Real.sqrt (p.1 0 ^ 2 + p.1 1 ^ 2) = p.1 0 := by
    rw [hp1]; simp [Real.sqrt_sq_eq_abs, abs_of_pos hpos]
  have hlat : doubleCapLatNorth s = z := by
    rw [doubleCapLatNorth_of_le hs_hi.le]; dsimp [s]; ring
  have hsc_sq := doubleCapScaleNorth_sq hs_lo (by linarith : s ≤ 1)
  have hp0_sq : p.1 0 ^ 2 = 1 - s ^ 2 := by
    have hnn : 0 ≤ 1 - s ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - s by linarith) (show 0 ≤ 1 + s by linarith)]
    rw [hp0, Real.sq_sqrt hnn]
  have hprod : doubleCapScaleNorth s * p.1 0 = Real.sqrt (1 - z ^ 2) := by
    have hc : (doubleCapScaleNorth s * p.1 0) ^ 2 = 1 - z ^ 2 := by
      rw [mul_pow, hp0_sq, hsc_sq, hlat]
    rw [← hc, Real.sqrt_sq (mul_nonneg (doubleCapScaleNorth_pos hs_lo).le hpos.le)]
  refine ⟨p, hs_lo, hs_hi, ?_, ?_⟩
  · ext i
    fin_cases i
    · change doubleCapScaleNorth (p.1 2) * p.1 0 = _; rw [hp2]; exact hprod
    · change doubleCapScaleNorth (p.1 2) * p.1 1 = 0; rw [hp1, mul_zero]
    · change doubleCapLatNorth (p.1 2) = z; rw [hp2, hlat]
  · intro ε
    have hloc : 2 * (p.1 2 - 1 / 2) = (z + 3 / 4) / 2 := by rw [hp2]; dsimp [s]; ring
    have hh : neckH ((z + 3 / 4) / 2) = -1 := neckH_of_ge (by linarith)
    have hR : neckR ((z + 3 / 4) / 2) = gRadNeck z := by unfold neckR gRadNeck; ring
    unfold neckModelMapZ
    dsimp only [Prod.fst, Prod.snd]
    rw [hloc, hh, hR, hρ, hp1, div_self hpos.ne', a10Ray_eq]
    ext i
    fin_cases i <;> simp [Core.mkEuc4, PiLp.zero_apply]

/-- **North-`G` cap-seam obstruction (`2/3 ≠ 2`)**: no `DoubleTubedAnnularNeckData` exists
whenever the partner sphere `G` has bijective framing differential (even without assuming `L_bij`!). -/
theorem DoubleTubedAnnularNeckData.false_of_regular_G_seam_A10
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀}
    {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ annularSphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) :
    False := by
  let gPos := G.shiftFrame v₁ r₀ hr₀ hb₁
  have hgPos_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (gPos.framing (x, v)) ∘ annularSphereLocalFramedMap4D gPos x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) :=
    fun x v => G.shiftFrame_bijective_fderiv hG_bij v₁ r₀ hr₀ hb₁ x v
  let θ : SphereS2 := ⟨a10Meridian gSeamZ, a10Meridian_mem (by norm_num [gSeamZ])⟩
  let e := chartAt Euc4 (gPos.core θ)
  let F := e ∘ annularSphereLocalFramedMap4D gPos θ
  let Q := F ∘ gCoord
  let P := e ∘ N.ψ₁ ∘ a10Ray (-1)
  have hθneg : θ.1 2 < 0 := by change gSeamZ < 0; norm_num [gSeamZ]
  have hQmatch (z : ℝ) (hz1 : -1 ≤ z) (hz2 : z < 0) :
      annularSphereLocalFramedMap4D gPos θ (gCoord z) = gPos.extMap (a10Meridian z, 0) := by
    let m : SphereS2 := ⟨a10Meridian z, a10Meridian_mem ⟨hz1, by linarith⟩⟩
    rw [gCoord_at_meridian z hz2 m.2]
    change gPos.extMap (sphereLocalParam4D θ
      (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D m, 0))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D m, 0))).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have heq : sphereLocalParam4D θ = sphereLocalParam4D m := by
      funext u; unfold sphereLocalParam4D
      rw [ite_eq_right (not_le.mpr hθneg), ite_eq_right (not_le.mpr (show m.1 2 < 0 from hz2))]
    rw [heq, sphereLocalParam4D_apply_coord]
  have hcap (z : ℝ) (hz1 : -1 < z) (hz2 : z ≤ gSeamZ) : Q z = P (gRadCap z) := by
    obtain ⟨w, hw, hwcap⟩ := gCap_match hz1 hz2
    have hq := hQmatch z hz1.le (by linarith [show gSeamZ = -1 / 2 by rfl])
    have hzero : gPos.extMap (a10Meridian z, 0) =
        gPos.core ⟨southCapDisk w.1, southCapDisk_mem_sphere w⟩ := by
      rw [← hwcap]
      exact gPos.extMap_eq ⟨southCapDisk w.1, southCapDisk_mem_sphere w⟩
        ⟨0, mem_closedBall_self zero_le_one⟩
    change e (annularSphereLocalFramedMap4D gPos θ (gCoord z)) = e (N.ψ₁ (a10Ray (-1) (gRadCap z)))
    rw [hq, hzero, ← N.cap_gPos w, a10Ray_eq, hw]
    rfl
  have hnorth (z : ℝ) (hz1 : gSeamZ < z) (hz2 : z < 0) : Q z = P (gRadNeck z) := by
    obtain ⟨p, hp_lo, hp_hi, hp, hneck⟩ := gNorth_match hz1 hz2
    have hn := N.agree_north_top (p.1, (0 : Euc 2)) p.2 hp_lo hp_hi
    change gPos.extMap (doubleCapNorth p.1, 0) = N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (p.1, 0)) at hn
    rw [hp, hneck] at hn
    change e (annularSphereLocalFramedMap4D gPos θ (gCoord z)) = e (N.ψ₁ (a10Ray (-1) (gRadNeck z)))
    rw [hQmatch z (by linarith [show gSeamZ = -1 / 2 by rfl]) hz2, hn]
  have hseam : Q gSeamZ = P 1 := by
    rw [← gRadCap_at]; exact hcap gSeamZ (by norm_num [gSeamZ]) le_rfl
  have harg : gCoord gSeamZ = euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2)) :=
    gCoord_at_meridian gSeamZ hθneg θ.2
  have hG_at : Function.Bijective (fderiv ℝ F (gCoord gSeamZ)) := by
    rw [harg]; exact hgPos_bij θ ⟨0, mem_closedBall_self zero_le_one⟩
  have hFd : DifferentiableAt ℝ F (gCoord gSeamZ) := by
    rw [harg]
    exact (contDiffAt_chart_annularLocalFramedMap4D gPos θ).differentiableAt (by simp)
  have hQd : HasDerivAt Q (fderiv ℝ F (gCoord gSeamZ) (gCoordBD • a10E0)) gSeamZ :=
    hFd.hasFDerivAt.comp_hasDerivAt gSeamZ (gCoordB_deriv.smul_const a10E0)
  have hQne : fderiv ℝ F (gCoord gSeamZ) (gCoordBD • a10E0) ≠ 0 := by
    intro h
    have h0 := hG_at.injective (by simpa using h : fderiv ℝ F (gCoord gSeamZ) (gCoordBD • a10E0) =
      fderiv ℝ F (gCoord gSeamZ) 0)
    have hcoord0 := congrArg (fun x : Euc4 => x 0) h0
    exact gCoordBD_ne (by simpa [a10E0, PiLp.smul_apply] using hcoord0)
  have hψval : N.ψ₁ (a10Ray (-1) 1) = gPos.core θ := by
    obtain ⟨w, hw, hwcap⟩ := gCap_match (z := gSeamZ) (by norm_num [gSeamZ]) le_rfl
    have hwarg : a10Ray (-1) 1 = WithLp.toLp 2 ![w.1 0, w.1 1, 0, -1] := by
      rw [a10Ray_eq, hw, gRadCap_at]; rfl
    rw [hwarg, N.cap_gPos w]
    congr 1; exact Subtype.ext hwcap
  have hψcd : DifferentiableAt ℝ (e ∘ N.ψ₁) (a10Ray (-1) 1) := by
    have hmd := N.contMDiff_ψ₁.contMDiffAt (x := a10Ray (-1) 1)
    have hech : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (N.ψ₁ (a10Ray (-1) 1)) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := gPos.core θ)).contMDiffAt
        (e.open_source.mem_nhds (by rw [hψval]; exact mem_chart_source Euc4 (gPos.core θ)))
    exact (contMDiffAt_iff_contDiffAt.mp (hech.comp _ hmd)).differentiableAt (by simp)
  have hPd : HasDerivAt P (fderiv ℝ (e ∘ N.ψ₁) (a10Ray (-1) 1) a10E0) 1 :=
    hψcd.hasFDerivAt.comp_hasDerivAt 1 (a10Ray_deriv (-1) 1)
  let p' := fderiv ℝ (e ∘ N.ψ₁) (a10Ray (-1) 1) a10E0
  have hPC : HasDerivAt (P ∘ gRadCap) ((2 / 3 : ℝ) • p') gSeamZ :=
    hPd.scomp_of_eq gSeamZ gRadCap_deriv gRadCap_at.symm
  have hPN : HasDerivAt (P ∘ gRadNeck) ((2 : ℝ) • p') gSeamZ :=
    hPd.scomp_of_eq gSeamZ gRadNeck_deriv gRadNeck_at.symm
  have hEqC : Q =ᶠ[𝓝[Set.Iic gSeamZ] gSeamZ] (P ∘ gRadCap) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show -1 < gSeamZ by norm_num [gSeamZ]))] with z hz hz'
    exact hcap z hz' hz
  have hEqN : Q =ᶠ[𝓝[Set.Ici gSeamZ] gSeamZ] (P ∘ gRadNeck) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show gSeamZ < 0 by norm_num [gSeamZ]))] with z hz hz'
    rcases lt_or_eq_of_le (show gSeamZ ≤ z from hz) with hlt | rfl
    · exact hnorth z hlt hz'
    · simpa [Function.comp_def, gRadNeck_at] using hseam
  have hC := (hPC.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hEqC
    (mem_Iic.mpr le_rfl)).derivWithin (uniqueDiffWithinAt_Iic gSeamZ)
  have hN := (hPN.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hEqN
    (mem_Ici.mpr le_rfl)).derivWithin (uniqueDiffWithinAt_Ici gSeamZ)
  rw [hQd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic gSeamZ)] at hC
  rw [hQd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici gSeamZ)] at hN
  have hp0 : p' = 0 := by
    have hsub : ((2 / 3 : ℝ) - 2) • p' = 0 := by rw [sub_smul, hC.symm.trans hN, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)
  exact hQne (by rw [hC, hp0, smul_zero])

end NorthGSeam

/-! ## Part 3 — Collapse of `BKKPR20Step3Obligation5D_preparedNecks` & Vacuous DET Usage -/

section ObligationCollapseAndVacuousDET

/-- Any `DoubleTubedCliffordNeckFamily` forces `IsEmpty χ` via `G_bij` alone (no `L_bij` needed). -/
theorem DoubleTubedCliffordNeckFamily.isEmpty_excess_of_G_A10
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M} {pairX : χ → ι₁} {pairY : χ → ι₂}
    {orient : SmoothOrientation4D M}
    {C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY}
    {discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k)}
    {L : χ → AnnularCInfFramedSphere M ∅}
    (F : DoubleTubedCliffordNeckFamily orient C discCInf L) :
    IsEmpty χ :=
  ⟨fun k => DoubleTubedAnnularNeckData.false_of_regular_G_seam_A10 (F.N k) (F.G_bij k)⟩

/-- Every `Step3PreparedNeckWitness5D` forces `IsEmpty χ`. -/
theorem Step3PreparedNeckWitness5D.isEmpty_excess_A10
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M} {pairX : χ → ι₁} {pairY : χ → ι₂}
    {orient : SmoothOrientation4D M}
    {C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY}
    {S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ}
    (W : Step3PreparedNeckWitness5D orient C S_big) :
    IsEmpty χ :=
  DoubleTubedCliffordNeckFamily.isEmpty_excess_of_G_A10 W.F

/-- The adopted `BKKPR20Step3Obligation5D_preparedNecks` is logically equivalent to
`Step3ControlledGeometryObligation5D IsEmpty` (unintended geometric cancellation). -/
theorem step3_preparedNecks_iff_controlled_geometry_empty_A10 :
    BKKPR20Step3Obligation5D_preparedNecks ↔ Step3ControlledGeometryObligation5D IsEmpty := by
  classical
  constructor
  · intro hStep3 P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
    let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    dsimp only
    intro orient A
    obtain ⟨A', hA'⟩ := hStep3 S pkg hδ L₀ htrack orient A
    refine ⟨A', ?_⟩
    intro θ_S θ_T p hpS hpT hdiag
    obtain ⟨χ, pairX, pairY, hχ⟩ := hA' θ_S θ_T p hpS hpT hdiag
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨W₀⟩⟩ :=
      hχ (ControlRadius.const 1 (by norm_num))
    refine ⟨χ, pairX, pairY, Step3PreparedNeckWitness5D.isEmpty_excess_A10 W₀, ?_⟩
    intro δ_det
    obtain ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin, _⟩ := hχ δ_det
    exact ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin⟩
  · intro hGeom P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
    let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    dsimp only
    intro orient A
    obtain ⟨A', hA'⟩ := hGeom S pkg hδ L₀ htrack orient A
    refine ⟨A', ?_⟩
    intro θ_S θ_T p hpS hpT hdiag
    obtain ⟨χ, pairX, pairY, hEmpty, hχ⟩ := hA' θ_S θ_T p hpS hpT hdiag
    let : IsEmpty χ := hEmpty
    refine ⟨χ, pairX, pairY, ?_⟩
    intro δ_det
    obtain ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin⟩ := hχ δ_det
    obtain ⟨I⟩ := exists_preparedNeckInput_4d hr orient C hφ S_sys hs hc S_big hbs hbc hfill hSpin
    exact ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin,
      ⟨⟨I, emptyDoubleTubedCliffordNeckFamily5D orient C I.discCInf I.L⟩⟩⟩

/-- Exact equivalence with the retired frozen Step 3 obligation. -/
theorem step3_preparedNecks_iff_frozen_A10 :
    BKKPR20Step3Obligation5D_preparedNecks ↔ BKKPR20Step3Obligation5D :=
  step3_preparedNecks_iff_controlled_geometry_empty_A10.trans
    step3_frozen_iff_controlled_geometry_empty.symm

/-- **Vacuous DET usage proof**: the exact bottom-preserving capped-cylinder product
conclusion of `exists_cappedCylinder_product_preserving_bottom_preparedNecks_v2` follows
from `(hStep1B, hStep2, hStep3)` ALONE, **without `hDET : TwoScaleGenuineSmoothCInfDETStatement`**! -/
theorem exists_cappedCylinder_product_preserving_bottom_preparedNecks_without_DET_A10
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P}
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_preparedNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    ∃ e : CappedCylinder U ≃ₜ P × unitInterval, ∀ x : P, e (cappedBottom U x) = (x, 0) := by
  classical
  let δ : ControlRadius := ControlRadius.const (1 / 8) (by norm_num)
  obtain ⟨S, ⟨pkg⟩, hL₀_track, hPaths⟩ := hStep1B hU D eU L₀ hL₀_proper δ
  let M_mid := BKKPR20MiddleLevel5D S
  let : ChartedSpace Euc4 M_mid :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  obtain ⟨orientP, _⟩ := exists_locallyConst_smoothOrientation_of_contractible (m := 4) (M := P)
  let orient0 : SmoothOrientation 4 M_mid :=
    inducedRegularLevelOrientation_4d_general (smoothOrientation_of_product_interval U orientP)
      S.F_self_smooth_int S.regular_level_five_halves
  let orient : SmoothOrientation4D M_mid :=
    ⟨orient0.chartSign, orient0.chartSign_eq_pm_one, orient0.chartSign_compat,
      orient0.chartSign_locallyConstant⟩
  obtain ⟨A⟩ := hStep2 S pkg hPaths (fun _ => le_rfl) L₀ hL₀_track orient
  obtain ⟨A', buildA'⟩ := hStep3 S pkg (fun _ => le_rfl) L₀ hL₀_track orient A
  obtain ⟨θ_S, θ_T, p, _, _, _, _, _, _, _, _, _, hp_S, hp_T, hdiag, _⟩ :=
    extract_excess_pairs_of_kronecker_delta_4d orient A'.belt A'.att A'.hbelt_inj A'.hatt_inj
      A'.perm A'.hfin A'.htrans A'.hkronecker
  let T := mkLocalC1TransversePairData_of_annularSpheres A'.R A'.belt A'.att
    A'.cS A'.hcS_pos A'.hcS_le A'.cT A'.hcT_pos A'.hcT_le A'.hloTube_eq A'.hhiTube_eq A'.perm p θ_S θ_T hp_S hp_T
    (fun i => by
      simpa only [show (A'.belt i).framing (θ_S i, ⟨0, mem_closedBall_self zero_le_one⟩) = p i from hp_S i]
        using A'.hbelt_bij i (θ_S i) ⟨0, mem_closedBall_self zero_le_one⟩)
    (fun i => by
      simpa only [show (A'.att (A'.perm i)).framing (θ_T i, ⟨0, mem_closedBall_self zero_le_one⟩) = p i from hp_T i]
        using A'.hatt_bij (A'.perm i) (θ_T i) ⟨0, mem_closedBall_self zero_le_one⟩)
    (fun i => isManifoldTransverseAt_of_manifoldTransverseSign4D_ne_zero orient
      (by rw [hdiag i]; norm_num))
  obtain ⟨χ, pairX, pairY, buildStep3⟩ := buildA' θ_S θ_T p hp_S hp_T hdiag
  obtain ⟨_, _, _, C, _, _, _, _, _, _, _, _, _, ⟨W⟩⟩ :=
    buildStep3 (ControlRadius.const 1 (by norm_num))
  have hEmpty : IsEmpty χ := Step3PreparedNeckWitness5D.isEmpty_excess_A10 W
  have hBelt_eq : ∀ i, Set.range (A'.belt i).core =
      Set.range (fun θ : unitSphere 3 => A'.R.loTube i (⟨0, by simp⟩, θ)) := fun i => by
    ext m
    have hcore (θ : SphereS2) :
        A'.R.loTube i (⟨0, by simp⟩, (θ : unitSphere 3)) = (A'.belt i).core θ := by
      rw [A'.hloTube_eq i ⟨0, by simp⟩ (θ : unitSphere 3)]
      simp only [smul_zero]; rfl
    exact ⟨fun ⟨θ, hθ⟩ => ⟨(θ : unitSphere 3), (hcore θ).trans hθ⟩,
      fun ⟨θ, hθ⟩ => ⟨(θ : SphereS2), (hcore θ).symm.trans hθ⟩⟩
  have hAtt_eq : ∀ j, Set.range (A'.att j).core =
      Set.range (fun θ : unitSphere 3 => A'.R.hiTube j (θ, ⟨0, by simp⟩)) := fun j => by
    ext m
    have hcore (θ : SphereS2) :
        A'.R.hiTube j ((θ : unitSphere 3), ⟨0, by simp⟩) = (A'.att j).core θ := by
      rw [A'.hhiTube_eq j (θ : unitSphere 3) ⟨0, by simp⟩]
      simp only [smul_zero]; rfl
    exact ⟨fun ⟨θ, hθ⟩ => ⟨(θ : unitSphere 3), (hcore θ).trans hθ⟩,
      fun ⟨θ, hθ⟩ => ⟨(θ : SphereS2), (hcore θ).symm.trans hθ⟩⟩
  have hGeom : ∀ i j,
      ((GlobalIsotopy.refl M_mid).homeo 1 ''
        Set.range (fun θ : unitSphere 3 => A'.R.hiTube j (θ, ⟨0, by simp⟩))) ∩
        Set.range (fun θ : unitSphere 3 => A'.R.loTube i (⟨0, by simp⟩, θ)) =
      if T.perm i = j then {T.p i} else ∅ := fun i j => by
    simp only [GlobalIsotopy.refl, Homeomorph.refl_apply, Set.image_id]
    rw [← hAtt_eq j, ← hBelt_eq i]
    change Set.range (A'.att j).core ∩ Set.range (A'.belt i).core =
      if A'.perm i = j then {p i} else ∅
    ext m
    constructor
    · intro hm
      by_cases hcond : A'.perm i = j ∧ m = p i
      · rw [ite_eq_left hcond.1]; exact hcond.2
      · obtain ⟨k, _⟩ := C.excess_cover i j m hm hcond
        exact hEmpty.elim k
    · intro hm
      split_ifs at hm with hEq
      · rw [mem_singleton_iff] at hm
        subst hEq; subst hm
        exact ⟨⟨θ_T i, hp_T i⟩, ⟨θ_S i, hp_S i⟩⟩
      · exact hm.elim
  obtain ⟨e, he⟩ := product_of_regular23_and_openFix_geomTransverse_5d A'.R T
    Set.univ isOpen_univ (subset_univ _) (GlobalIsotopy.refl M_mid) (fun _ _ _ => rfl) hGeom
  exact ⟨e, fun m => A'.bot_eq m ▸ he m⟩

/-- Direct corollary: `cappedCylinder_product_of_active_BKKPR20_preparedNecks_pipeline_v2_5d`
requires no `hDET` argument at all. -/
theorem cappedCylinder_product_of_preparedNecks_without_DET_A10
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P}
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_preparedNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval) := by
  obtain ⟨e, _⟩ := exists_cappedCylinder_product_preserving_bottom_preparedNecks_without_DET_A10
    hStep1B hStep2 hStep3 hU D eU L₀ hL₀_proper
  exact ⟨e⟩

#print axioms DoubleTubedAnnularNeckData.false_of_regular_L_seam_A10
#print axioms DoubleTubedAnnularNeckData.false_of_regular_G_seam_A10
#print axioms DoubleTubedCliffordNeckFamily.isEmpty_excess_of_G_A10
#print axioms Step3PreparedNeckWitness5D.isEmpty_excess_A10
#print axioms step3_preparedNecks_iff_controlled_geometry_empty_A10
#print axioms step3_preparedNecks_iff_frozen_A10
#print axioms exists_cappedCylinder_product_preserving_bottom_preparedNecks_without_DET_A10
#print axioms cappedCylinder_product_of_preparedNecks_without_DET_A10

end ObligationCollapseAndVacuousDET

end Poincare4DModern.Final
