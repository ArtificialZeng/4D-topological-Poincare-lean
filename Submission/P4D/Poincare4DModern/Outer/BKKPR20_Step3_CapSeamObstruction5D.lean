import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PreparedNeckWitness5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# The north-cap seam obstruction in the original annular neck contract

The two radial parametrizations imposed by the north cap and north-bottom
overlap of `DoubleTubedAnnularNeckData` have different first derivatives
at their seam. Thus they cannot be glued by a smooth ambient map when
the Clifford sphere has nonsingular framed derivative. The contradiction
uses only the central sphere (normal vector zero).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace

private def seamMeridian (t : ℝ) : Euc 3 :=
  WithLp.toLp 2 ![Real.sqrt (1 - t ^ 2), 0, t]

private lemma seamMeridian_mem {t : ℝ} (h : -1 ≤ t ∧ t ≤ 1) :
    seamMeridian t ∈ SphereS2 := by
  have hp : 0 ≤ 1 - t ^ 2 := by nlinarith [h.1, h.2, mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ 1+t by linarith)]
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [seamMeridian, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  rw [Real.sq_sqrt hp, show 1-t^2+t^2 = (1:ℝ) by ring, Real.sqrt_one]

private def seamS : ℝ := 7 / 8
private def seamA : ℝ := Real.sqrt (15 / 64)
private def seamB (t : ℝ) : ℝ := Real.sqrt (1-t^2)/(1+t)
private def seamRC (t : ℝ) : ℝ := Real.sqrt (1-t^2)/seamA
private def seamRN (t : ℝ) : ℝ := neckR (t-1)

private lemma seamA_pos : 0 < seamA :=
  Real.sqrt_pos.mpr (by norm_num)
private lemma seamA_sq : seamA ^ 2 = 15 / 64 :=
  Real.sq_sqrt (by norm_num)
private lemma seamRC_at : seamRC seamS = 1 := by
  unfold seamRC seamS
  rw [show 1-(7/8:ℝ)^2 = 15/64 by norm_num]
  exact div_self seamA_pos.ne'
private lemma seamRN_at : seamRN seamS = 1 := by norm_num [seamRN, seamS, neckR]

private lemma seamSqrt_deriv :
    HasDerivAt (fun t : ℝ => Real.sqrt (1-t^2)) (-seamS / seamA) seamS := by
  have hpos : 0 < 1 - seamS^2 := by norm_num [seamS]
  have h := (Real.hasDerivAt_sqrt hpos.ne').comp seamS
    ((hasDerivAt_const seamS (1:ℝ)).sub ((hasDerivAt_id seamS).pow 2))
  convert h using 1
  · rfl
  · rw [show 1 - seamS^2 = 15/64 by norm_num [seamS]]
    change -seamS / seamA = 1 / (2 * seamA) * (0 - (2:ℝ) * seamS^(2-1) * 1)
    norm_num [seamS]
    <;> field_simp [seamA_pos.ne'] <;> ring

private lemma seamRC_deriv : HasDerivAt seamRC (-56/15) seamS := by
  have h := seamSqrt_deriv.div_const seamA
  have he : -seamS / seamA / seamA = (-56/15:ℝ) := by
    rw [div_div, ← pow_two, seamA_sq]
    norm_num [seamS]
  rw [he] at h
  exact h

private lemma seamRN_deriv : HasDerivAt seamRN (-4) seamS := by
  have h := (hasDerivAt_const seamS (3/4:ℝ)).add
    (((hasDerivAt_id seamS).sub_const 1).pow 2 |>.const_mul 16)
  convert h using 1
  · rfl
  · norm_num [seamS]

private def seamBD : ℝ := ((-seamS / seamA) * (1+seamS)-seamA)/(1+seamS)^2

private lemma seamB_deriv : HasDerivAt seamB seamBD seamS := by
  have h := seamSqrt_deriv.div ((hasDerivAt_id seamS).const_add 1)
    (by norm_num [seamS] : 1 + id seamS ≠ 0)
  convert h using 1
  · rfl
  · rw [show 1 - seamS^2 = 15/64 by norm_num [seamS]]
    simp [seamBD, seamA]

private lemma seamBD_ne : seamBD ≠ 0 := by
  have h₁ : -seamS / seamA < 0 := div_neg_of_neg_of_pos
    (by norm_num [seamS]) seamA_pos
  have h₂ : 0 < 1+seamS := by norm_num [seamS]
  have h₃ : (-seamS / seamA) * (1+seamS) < 0 := mul_neg_of_neg_of_pos h₁ h₂
  exact (div_neg_of_neg_of_pos (sub_neg_of_lt (h₃.trans seamA_pos))
    (pow_pos h₂ 2)).ne

private def seamE : Euc4 := Core.mkEuc4 1 0 0 0
private def seamF : Euc4 := Core.mkEuc4 0 0 0 1
private def seamCoord (t : ℝ) : Euc4 := seamB t • seamE
private def seamRay (r : ℝ) : Euc4 := r • seamE + seamF

private lemma seamRay_eq (r : ℝ) : seamRay r = Core.mkEuc4 r 0 0 1 := by
  ext i
  fin_cases i <;> simp [seamRay, seamE, seamF, PiLp.add_apply, PiLp.smul_apply]

private lemma seamCoord_eq (t : ℝ) :
    seamCoord t = euc2ProdToEuc4 (mkEuc2 (seamB t) 0, (0:Euc 2)) := by
  ext i
  fin_cases i <;> simp [seamCoord, seamE, PiLp.smul_apply, euc2ProdToEuc4]

private lemma seamCoord_at_meridian (t : ℝ) (ht : 0 ≤ t) (hsph : seamMeridian t ∈ SphereS2) :
    seamCoord t = euc2ProdToEuc4 (sphereLocalCoord4D ⟨seamMeridian t, hsph⟩, (0:Euc 2)) := by
  rw [seamCoord_eq]
  congr 1
  apply Prod.ext
  · simp only [sphereLocalCoord4D]
    have hpos : 0 ≤ (seamMeridian t) 2 := ht
    rw [if_pos hpos]
    ext i
    fin_cases i
    · rfl
    · change 0 = 0 / (1+t)
      simp
  · rfl

private lemma seamCoord_deriv : HasDerivAt seamCoord (seamBD • seamE) seamS :=
  seamB_deriv.smul_const seamE

private lemma seamCoord_deriv_ne : seamBD • seamE ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : Euc4 => x 0) h
  exact seamBD_ne (by simpa [seamE, PiLp.smul_apply] using h0)

private lemma seamRay_deriv (r : ℝ) : HasDerivAt seamRay seamE r := by
  unfold seamRay
  simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const seamE).add_const seamF

private lemma seamCap_match {t : ℝ} (ht : seamS ≤ t) (ht' : t < 1) :
    ∃ w : ClosedD2, w.1 = mkEuc2 (seamRC t) 0 ∧ northCapDiskL w.1 = seamMeridian t := by
  have ht0 : 0 ≤ t := by linarith [show seamS = 7/8 by rfl]
  have hp : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg (show 0≤1-t by linarith) (show 0≤1+t by linarith)]
  have hs := Real.sq_sqrt hp
  have hr₀ : 0 ≤ seamRC t := div_nonneg (Real.sqrt_nonneg _) seamA_pos.le
  have hr₁ : seamRC t ≤ 1 := by
    apply (div_le_iff₀ seamA_pos).2
    rw [one_mul]
    have he : 1-t^2 ≤ 15/64 := by
      have hts : 7/8 ≤ t := ht
      nlinarith [mul_nonneg (sub_nonneg.mpr hts) (show 0≤t+7/8 by linarith)]
    exact Real.sqrt_le_sqrt he
  let w : ClosedD2 := ⟨mkEuc2 (seamRC t) 0, by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg hr₀, hr₁]⟩
  refine ⟨w, rfl, ?_⟩
  have hrₛ : seamA * seamRC t = Real.sqrt (1-t^2) := by
    unfold seamRC
    field_simp [seamA_pos.ne']
  ext i
  fin_cases i
  · change seamA * seamRC t = _
    exact hrₛ
  · change seamA * 0 = 0
    ring
  · change Real.sqrt (1 - (15/64) * (seamRC t ^ 2 + 0 ^ 2)) = t
    have hr₂ : (15/64) * seamRC t ^ 2 = 1-t^2 := by
      rw [← seamA_sq, ← mul_pow, hrₛ, hs]
    rw [show (0:ℝ)^2 = 0 by norm_num, add_zero, hr₂,
      show 1-(1-t^2)=t^2 by ring, Real.sqrt_sq ht0]

private lemma seamBelt_match {t : ℝ} (ht : 3/4 < t) (ht' : t < seamS) :
    ∃ p : SphereS2, p.1 2 = t/2 ∧ doubleBeltMid p.1 = seamMeridian t ∧
      ∀ ε : ℝ, neckModelMapZ (1/2) ε (p.1, 0) = seamRay (seamRN t) := by
  have ht'' : t < 7/8 := ht'
  have ht2 : -1 ≤ t/2 ∧ t/2 ≤ 1 := ⟨by linarith, by linarith⟩
  let p : SphereS2 := ⟨seamMeridian (t/2), seamMeridian_mem ht2⟩
  have hp0 : p.1 0 = Real.sqrt (1-(t/2)^2) := rfl
  have hp1 : p.1 1 = 0 := rfl
  have hp2 : p.1 2 = t/2 := rfl
  have hpos : 0 < p.1 0 := by
    rw [hp0]
    apply Real.sqrt_pos.mpr
    nlinarith [mul_pos (show 0<1-t/2 by linarith) (show 0<1+t/2 by linarith)]
  have hρ : Real.sqrt (p.1 0 ^ 2 + p.1 1 ^ 2) = p.1 0 := by
    rw [hp1]
    simp [Real.sqrt_sq_eq_abs, abs_of_pos hpos]
  have hb : |p.1 2| < 7/16 := by
    rw [hp2, abs_of_pos (show 0<t/2 by linarith)]
    linarith
  have hs : doubleBeltScale (t/2) ^ 2 * (1-(t/2)^2) = 1-(2*(t/2))^2 :=
    doubleBeltScale_sq (by simpa [hp2] using hb)
  have hs₀ : 0 ≤ doubleBeltScale (t/2) := Real.sqrt_nonneg _
  have hs₁ : p.1 0 ^ 2 = 1-(t/2)^2 := by
    rw [hp0, Real.sq_sqrt (by nlinarith [mul_nonneg (show 0≤1-t/2 by linarith) (show 0≤1+t/2 by linarith)])]
  have hprod : doubleBeltScale (t/2) * p.1 0 = Real.sqrt (1-t^2) := by
    have hc : (doubleBeltScale (t/2) * p.1 0)^2 = 1-t^2 := by
      rw [mul_pow, hs₁, hs]
      ring
    rw [← hc, Real.sqrt_sq (mul_nonneg hs₀ hpos.le)]
  refine ⟨p, hp2, ?_, ?_⟩
  · ext i
    fin_cases i
    · change doubleBeltScale (p.1 2) * p.1 0 = _
      rw [hp2]
      exact hprod
    · change doubleBeltScale (p.1 2) * p.1 1 = 0
      rw [hp1, mul_zero]
    · change 2 * p.1 2 = t
      rw [hp2]
      ring
  · intro ε
    have hz : 2*(p.1 2-1/2) = t-1 := by rw [hp2]; ring
    have hh : neckH (t-1) = 1 := neckH_of_le (by linarith)
    unfold neckModelMapZ
    dsimp only [Prod.fst, Prod.snd]
    rw [hz, hh, hρ, hp1, div_self hpos.ne', seamRay_eq]
    ext i
    fin_cases i <;> simp [seamRN, Core.mkEuc4, PiLp.zero_apply]

/-- A regular Clifford sphere cannot admit even a single original double-tubed
annular neck: the old contract's central cap and overlap force unequal radial
derivatives at the common seam. -/
theorem DoubleTubedAnnularNeckData.false_of_regular_L_cap_seam
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀}
    {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (hL_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (L.framing (x, v)) ∘ annularSphereLocalFramedMap4D L x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) :
    False := by
  let θ : SphereS2 := ⟨seamMeridian seamS, seamMeridian_mem (by norm_num [seamS])⟩
  let e := chartAt Euc4 (L.core θ)
  let F := e ∘ annularSphereLocalFramedMap4D L θ
  let Q := F ∘ seamCoord
  let P := e ∘ N.ψ₁ ∘ seamRay
  have hθpos : 0 ≤ θ.1 2 := by change 0 ≤ seamS; norm_num [seamS]
  have hQmatch (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      annularSphereLocalFramedMap4D L θ (seamCoord t) = L.extMap (seamMeridian t, 0) := by
    let m : SphereS2 := ⟨seamMeridian t, seamMeridian_mem ⟨by linarith, ht'⟩⟩
    rw [seamCoord_at_meridian t ht m.2]
    change L.extMap (sphereLocalParam4D θ
      (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D m, 0))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D m, 0))).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hmp : 0 ≤ m.1 2 := ht
    have heq : sphereLocalParam4D θ = sphereLocalParam4D m := by
      funext u
      unfold sphereLocalParam4D
      rw [if_pos hθpos, if_pos hmp]
    rw [heq, sphereLocalParam4D_apply_coord]
  have hcap (t : ℝ) (ht : seamS ≤ t) (ht' : t < 1) :
      Q t = P (seamRC t) := by
    obtain ⟨w, hw, hwcap⟩ := seamCap_match ht ht'
    have hq := hQmatch t (by linarith [show seamS = 7/8 by rfl]) ht'.le
    have hzero : L.extMap (seamMeridian t, 0) =
        L.core ⟨northCapDiskL w.1, northCapDiskL_mem_sphere w⟩ := by
      rw [← hwcap]
      exact L.extMap_eq ⟨northCapDiskL w.1, northCapDiskL_mem_sphere w⟩ ⟨0, mem_closedBall_self zero_le_one⟩
    change e (annularSphereLocalFramedMap4D L θ (seamCoord t)) = e (N.ψ₁ (seamRay (seamRC t)))
    rw [hq, hzero, ← N.cap_L_north w, seamRay_eq, hw]
    rfl
  have hnorth (t : ℝ) (ht : 3/4 < t) (ht' : t < seamS) : Q t = P (seamRN t) := by
    obtain ⟨p, hp2, hp, hneck⟩ := seamBelt_match ht ht'
    have hn := N.agree_north_bot (p.1, (0:Euc 2)) p.2
      (by change 5/16 < p.1 2; rw [hp2]; linarith)
      (by change p.1 2 < 7/16; rw [hp2]; linarith [show seamS = 7/8 by rfl])
    change L.extMap (doubleBeltMid p.1, 0) = N.ψ₁ (neckModelMapZ (1/2) N.ε₁ (p.1, 0)) at hn
    rw [hp, hneck] at hn
    change e (annularSphereLocalFramedMap4D L θ (seamCoord t)) = e (N.ψ₁ (seamRay (seamRN t)))
    rw [hQmatch t (by linarith) (by linarith [show seamS = 7/8 by rfl]), hn]
  have hseam : Q seamS = P 1 := by
    rw [← seamRC_at]
    exact hcap seamS le_rfl (by norm_num [seamS])
  have harg : seamCoord seamS = euc2ProdToEuc4 (sphereLocalCoord4D θ, (0:Euc 2)) :=
    seamCoord_at_meridian seamS hθpos θ.2
  have hL_at : Function.Bijective (fderiv ℝ F (seamCoord seamS)) := by
    rw [harg]
    exact hL_bij θ ⟨0, mem_closedBall_self zero_le_one⟩
  have hFd : DifferentiableAt ℝ F (seamCoord seamS) := by
    rw [harg]
    exact (contDiffAt_chart_annularLocalFramedMap4D L θ).differentiableAt (by simp)
  have hQd := hFd.hasFDerivAt.comp_hasDerivAt seamS seamCoord_deriv
  have hQne : fderiv ℝ F (seamCoord seamS) (seamBD • seamE) ≠ 0 := by
    intro h
    apply seamCoord_deriv_ne
    apply hL_at.injective
    simpa using h
  have hψval : N.ψ₁ (seamRay 1) = L.core θ := by
    obtain ⟨w, hw, hwcap⟩ := seamCap_match (t := seamS) le_rfl (by norm_num [seamS])
    have hw' := N.cap_L_north w
    have hwarg : seamRay 1 = WithLp.toLp 2 ![w.1 0, w.1 1, 0, 1] := by
      rw [seamRay_eq, hw, seamRC_at]
      rfl
    rw [hwarg, hw']
    congr 1
    exact Subtype.ext hwcap
  have hψcd : DifferentiableAt ℝ (e ∘ N.ψ₁) (seamRay 1) := by
    have hmd := N.contMDiff_ψ₁.contMDiffAt (x := seamRay 1)
    have hech : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (N.ψ₁ (seamRay 1)) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := L.core θ)).contMDiffAt
        (e.open_source.mem_nhds (by rw [hψval]; exact mem_chart_source Euc4 (L.core θ)))
    exact (contMDiffAt_iff_contDiffAt.mp (hech.comp _ hmd)).differentiableAt (by simp)
  have hPd : HasDerivAt P (fderiv ℝ (e ∘ N.ψ₁) (seamRay 1) seamE) 1 :=
    hψcd.hasFDerivAt.comp_hasDerivAt 1 (seamRay_deriv 1)
  let p' := fderiv ℝ (e ∘ N.ψ₁) (seamRay 1) seamE
  let q' := fderiv ℝ F (seamCoord seamS) (seamBD • seamE)
  have hQ' : HasDerivAt Q q' seamS := hQd
  have hPC : HasDerivAt (P ∘ seamRC) ((-56/15:ℝ) • p') seamS :=
    hPd.scomp_of_eq seamS seamRC_deriv seamRC_at.symm
  have hPN : HasDerivAt (P ∘ seamRN) ((-4:ℝ) • p') seamS :=
    hPd.scomp_of_eq seamS seamRN_deriv seamRN_at.symm
  have hEqC : Q =ᶠ[𝓝[Set.Ici seamS] seamS] (P ∘ seamRC) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show seamS < 1 by norm_num [seamS]))] with t ht ht'
    exact hcap t ht ht'
  have hEqN : Q =ᶠ[𝓝[Set.Iic seamS] seamS] (P ∘ seamRN) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show 3/4 < seamS by norm_num [seamS]))] with t ht ht'
    rcases lt_or_eq_of_le (show t ≤ seamS from ht) with hlt | he
    · exact hnorth t ht' hlt
    · subst t
      simpa [Function.comp_def, seamRN_at] using hseam
  have hQcap := hPC.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hEqC
    (mem_Ici.mpr le_rfl)
  have hQneck := hPN.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hEqN
    (mem_Iic.mpr le_rfl)
  have hC := hQcap.derivWithin (uniqueDiffWithinAt_Ici seamS)
  have hN := hQneck.derivWithin (uniqueDiffWithinAt_Iic seamS)
  rw [hQ'.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici seamS)] at hC
  rw [hQ'.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic seamS)] at hN
  have hp0 : p' = 0 := by
    have heq : (-56/15:ℝ) • p' = (-4:ℝ) • p' := hC.symm.trans hN
    have hsub : ((-56/15:ℝ)-(-4)) • p' = 0 := by
      rw [sub_smul, heq, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)
  apply hQne
  change q' = 0
  rw [hC, hp0, smul_zero]

#print axioms DoubleTubedAnnularNeckData.false_of_regular_L_cap_seam

/-- The prepared witness cannot exist for a nonempty excess family. -/
theorem Step3PreparedNeckWitness5D.isEmpty_excess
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
    (W : Step3PreparedNeckWitness5D orient C S_big) : IsEmpty χ :=
  ⟨fun k => (W.F.N k).false_of_regular_L_cap_seam (W.I.L_bij k)⟩

#print axioms Step3PreparedNeckWitness5D.isEmpty_excess

end Poincare4DModern.Outer
