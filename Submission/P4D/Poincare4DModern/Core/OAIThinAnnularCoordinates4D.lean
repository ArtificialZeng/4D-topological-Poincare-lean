import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAITowerWhitneyBridge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SymContract4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Explicit radial compression of the inward half of an annulus and
normal-fiber thinning, fixed on the far outward collar. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Topology Metric
open Poincare4DModern.DiffTop

/-- Radius change, affine of slope 2ρ below the seam, and identity above it. -/
def oaiCollarRadius (ρ t : ℝ) : ℝ :=
  t + (1 - 2 * ρ) * max (1/2 - t) 0

def oaiCollarRadiusInv (ρ t : ℝ) : ℝ :=
  t + (1 - (2 * ρ)⁻¹) * max (1/2 - t) 0

lemma oaiCollarRadius_leHalf {ρ t : ℝ} (ht : t ≤ 1/2) :
    oaiCollarRadius ρ t = 1/2 + (2 * ρ) * (t - 1/2) := by
  unfold oaiCollarRadius
  rw [max_eq_left (by linarith : 0 ≤ 1/2 - t)]
  ring

lemma oaiCollarRadius_geHalf {ρ t : ℝ} (ht : 1/2 ≤ t) :
    oaiCollarRadius ρ t = t := by
  unfold oaiCollarRadius
  rw [max_eq_right (by linarith : 1/2 - t ≤ 0),mul_zero,add_zero]

lemma oaiCollarRadiusInv_leHalf {ρ t : ℝ} (ht : t ≤ 1/2) :
    oaiCollarRadiusInv ρ t = 1/2 + (2 * ρ)⁻¹ * (t - 1/2) := by
  unfold oaiCollarRadiusInv
  rw [max_eq_left (by linarith : 0 ≤ 1/2 - t)]
  ring

lemma oaiCollarRadiusInv_geHalf {ρ t : ℝ} (ht : 1/2 ≤ t) :
    oaiCollarRadiusInv ρ t = t := by
  unfold oaiCollarRadiusInv
  rw [max_eq_right (by linarith : 1/2 - t ≤ 0),mul_zero,add_zero]

lemma oaiCollarRadius_leftInverse {ρ : ℝ} (hρ : 0 < ρ) :
    LeftInverse (oaiCollarRadiusInv ρ) (oaiCollarRadius ρ) := by
  intro t
  by_cases ht : t ≤ 1/2
  · have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*ρ by positivity) (sub_nonpos.mpr ht)
    rw [oaiCollarRadius_leHalf ht, oaiCollarRadiusInv_leHalf (by linarith)]
    field_simp
    <;> ring
  · have hh : 1/2 ≤ t := le_of_not_ge ht
    rw [oaiCollarRadius_geHalf hh,oaiCollarRadiusInv_geHalf hh]

lemma oaiCollarRadius_rightInverse {ρ : ℝ} (hρ : 0 < ρ) :
    RightInverse (oaiCollarRadiusInv ρ) (oaiCollarRadius ρ) := by
  intro t
  by_cases ht : t ≤ 1/2
  · have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (2*ρ)⁻¹ by positivity) (sub_nonpos.mpr ht)
    rw [oaiCollarRadiusInv_leHalf ht, oaiCollarRadius_leHalf (by linarith)]
    field_simp
    <;> ring
  · have hh : 1/2 ≤ t := le_of_not_ge ht
    rw [oaiCollarRadiusInv_geHalf hh,oaiCollarRadius_geHalf hh]

lemma oaiCollarRadius_strictMono {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMono (oaiCollarRadius ρ) := by
  intro s t h
  by_cases hs : s ≤ 1/2 <;> by_cases ht : t ≤ 1/2
  · rw [oaiCollarRadius_leHalf hs,oaiCollarRadius_leHalf ht]
    have := mul_lt_mul_of_pos_left h (show 0 < 2*ρ by positivity)
    linarith
  · rw [oaiCollarRadius_leHalf hs,oaiCollarRadius_geHalf (le_of_not_ge ht)]
    have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*ρ by positivity) (sub_nonpos.mpr hs)
    linarith [not_le.mp ht]
  · exact False.elim ((not_le.mp hs).not_ge (h.le.trans ht))
  · rw [oaiCollarRadius_geHalf (le_of_not_ge hs),oaiCollarRadius_geHalf (le_of_not_ge ht)]
    exact h

lemma oaiCollarRadius_quarter (ρ : ℝ) : oaiCollarRadius ρ (1/4) = (1-ρ)/2 := by
  rw [oaiCollarRadius_leHalf (by norm_num)]; ring

lemma oaiCollarRadius_half (ρ : ℝ) : oaiCollarRadius ρ (1/2) = 1/2 :=
  oaiCollarRadius_geHalf le_rfl

lemma oaiCollarRadius_one (ρ : ℝ) : oaiCollarRadius ρ 1 = 1 :=
  oaiCollarRadius_geHalf (by norm_num)

lemma continuous_oaiCollarRadius (ρ : ℝ) : Continuous (oaiCollarRadius ρ) := by
  unfold oaiCollarRadius; fun_prop

lemma continuous_oaiCollarRadiusInv (ρ : ℝ) : Continuous (oaiCollarRadiusInv ρ) := by
  unfold oaiCollarRadiusInv; fun_prop

/-- Normal scale from the project’s already verified smooth transition:
ρ/R on the inner half, 1 beyond radius 3/4. -/
def oaiCollarNormal (ρ R t : ℝ) : ℝ := thinNormalScale (ρ / R) (1/2) t

lemma oaiCollarNormal_bounds {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hρR : ρ ≤ R)
    (t : ℝ) : 0 < oaiCollarNormal ρ R t ∧ oaiCollarNormal ρ R t ≤ 1 := by
  have hh := thinNormalScale_bounds (r₀ := (1/2 : ℝ))
    (div_le_one (by positivity : 0 < R) |>.mpr hρR) t
  exact ⟨(div_pos hρ hR).trans_le hh.1,hh.2⟩

lemma oaiCollarNormal_leHalf {ρ R t : ℝ} (ht : t ≤ 1/2) :
    oaiCollarNormal ρ R t = ρ/R := thinNormalScale_eq_rho (by norm_num) ht

lemma oaiCollarNormal_geThreeQuarter {ρ R t : ℝ} (ht : 3/4 ≤ t) :
    oaiCollarNormal ρ R t = 1 := thinNormalScale_eq_one (by norm_num) (by linarith)

lemma continuous_oaiCollarNormal (ρ R : ℝ) : Continuous (oaiCollarNormal ρ R) :=
  (contDiff_thinNormalScale _ _).continuous

abbrev oaiCollarInterior : Set outerCollarAnnulus :=
  {p | (1/4 : ℝ) < ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧
    ‖(p.1.2 : Euc2)‖ < 1}

/-- The reparametrization on the closed annulus. -/
def oaiCollarCompress (ρ R : ℝ) (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) (p : outerCollarAnnulus) : outerCollarAnnulus := by
  let t := ‖(p.1.1 : Euc2)‖
  have ht₀ : (1/4 : ℝ) ≤ t := p.2
  have ht₁ : t ≤ 1 := norm_le_one_of_closedD2 p.1.1
  have htp : 0 < t := by linarith
  have hft₀ : (1/4 : ℝ) ≤ oaiCollarRadius ρ t := by
    have hm := (oaiCollarRadius_strictMono hρ).monotone ht₀
    rw [oaiCollarRadius_quarter] at hm
    linarith
  have hft₁ : oaiCollarRadius ρ t ≤ 1 := by
    have hm := (oaiCollarRadius_strictMono hρ).monotone ht₁
    simpa [oaiCollarRadius_one] using hm
  have hsc : 0 < oaiCollarRadius ρ t / t := div_pos (by linarith) htp
  have hu : ‖(oaiCollarRadius ρ t / t) • p.1.1.1‖ = oaiCollarRadius ρ t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hsc]
    exact div_mul_cancel₀ _ htp.ne'
  have hv := oaiCollarNormal_bounds hρ hR hρR t
  exact ⟨(⟨(oaiCollarRadius ρ t / t) • p.1.1.1,mem_closedBall_zero_iff.mpr (by rw [hu]; exact hft₁)⟩,
    ⟨oaiCollarNormal ρ R t • p.1.2.1, by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hv.1]
      exact (mul_le_mul_of_nonneg_left (norm_le_one_of_closedD2 p.1.2) hv.1.le).trans (by simpa using hv.2)⟩),
    by change (1/4 : ℝ) ≤ _; rw [hu]; exact hft₀⟩

lemma oaiCollarCompress_norm {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) (p : outerCollarAnnulus) :
    ‖((oaiCollarCompress ρ R hρ hρhalf hR hρR p).1.1 : Euc2)‖ =
      oaiCollarRadius ρ ‖(p.1.1 : Euc2)‖ := by
  change ‖(oaiCollarRadius ρ ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • p.1.1.1‖ = _
  have ht : (1/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ := p.2
  have hft := (oaiCollarRadius_strictMono hρ).monotone ht
  rw [oaiCollarRadius_quarter] at hft
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by linarith) (by linarith))]
  exact div_mul_cancel₀ _ (by linarith)

lemma oaiCollarCompress_normalNorm {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) (p : outerCollarAnnulus) :
    ‖((oaiCollarCompress ρ R hρ hρhalf hR hρR p).1.2 : Euc2)‖ =
      oaiCollarNormal ρ R ‖(p.1.1 : Euc2)‖ * ‖(p.1.2 : Euc2)‖ := by
  change ‖oaiCollarNormal ρ R ‖(p.1.1 : Euc2)‖ • p.1.2.1‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (oaiCollarNormal_bounds hρ hR hρR _).1]

lemma oaiCollarCompress_embedding {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) :
    IsEmbedding (oaiCollarCompress ρ R hρ hρhalf hR hρR) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1/4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  apply Topology.IsClosedEmbedding.isEmbedding
  apply Continuous.isClosedEmbedding
  · apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      let u : outerCollarAnnulus → Euc2 := fun p => p.1.1.1
      have hu : Continuous u := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      change Continuous (fun p => (oaiCollarRadius ρ ‖u p‖ / ‖u p‖) • u p)
      exact (((continuous_oaiCollarRadius ρ).comp hu.norm).div hu.norm
        (fun p => by have hp : (1/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ := p.2; linarith)).smul hu
    · apply Continuous.subtype_mk
      let u : outerCollarAnnulus → Euc2 := fun p => p.1.1.1
      let v : outerCollarAnnulus → Euc2 := fun p => p.1.2.1
      have hu : Continuous u := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hv : Continuous v := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      exact ((continuous_oaiCollarNormal ρ R).comp hu.norm).smul hv
  · intro p q heq
    have hnorm := congrArg (fun a : outerCollarAnnulus => ‖(a.1.1 : Euc2)‖) heq
    rw [oaiCollarCompress_norm,oaiCollarCompress_norm] at hnorm
    have ht := (oaiCollarRadius_strictMono hρ).injective hnorm
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      have h := congrArg (fun a : outerCollarAnnulus => a.1.1.1) heq
      change (oaiCollarRadius ρ ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • p.1.1.1 =
        (oaiCollarRadius ρ ‖(q.1.1 : Euc2)‖ / ‖(q.1.1 : Euc2)‖) • q.1.1.1 at h
      rw [← ht] at h
      have hp : (1/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ := p.2
      have hft := (oaiCollarRadius_strictMono hρ).monotone hp
      rw [oaiCollarRadius_quarter] at hft
      exact smul_right_injective _ (ne_of_gt (div_pos (by linarith) (by linarith))) h
    · apply Subtype.ext
      have h := congrArg (fun a : outerCollarAnnulus => a.1.2.1) heq
      change oaiCollarNormal ρ R ‖(p.1.1 : Euc2)‖ • p.1.2.1 =
        oaiCollarNormal ρ R ‖(q.1.1 : Euc2)‖ • q.1.2.1 at h
      rw [← ht] at h
      exact smul_right_injective _ (oaiCollarNormal_bounds hρ hR hρR _).1.ne' h

/-- Characterize the image of the open annular interior by strict
inequalities in the original coordinates. -/
theorem oaiCollarCompress_image_interior {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) :
    oaiCollarCompress ρ R hρ hρhalf hR hρR '' oaiCollarInterior =
      {q : outerCollarAnnulus |
        1/4 < oaiCollarRadiusInv ρ ‖(q.1.1 : Euc2)‖ ∧
        oaiCollarRadiusInv ρ ‖(q.1.1 : Euc2)‖ < 1 ∧
        ‖(q.1.2 : Euc2)‖ < oaiCollarNormal ρ R (oaiCollarRadiusInv ρ ‖(q.1.1 : Euc2)‖)} := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    change _ ∧ _ ∧ _
    rw [oaiCollarCompress_norm,oaiCollarRadius_leftInverse hρ ‖(p.1.1 : Euc2)‖,
      oaiCollarCompress_normalNorm]
    exact ⟨hp.1,hp.2.1,(mul_lt_mul_of_pos_left hp.2.2
      (oaiCollarNormal_bounds hρ hR hρR _).1).trans_eq (mul_one _)⟩
  · intro hq
    let s := ‖(q.1.1 : Euc2)‖
    let t := oaiCollarRadiusInv ρ s
    have hq' : 1/4 < t ∧ t < 1 ∧ ‖(q.1.2 : Euc2)‖ < oaiCollarNormal ρ R t := hq
    have hs : 0 < s := by have h : (1/4 : ℝ) ≤ s := q.2; linarith
    have ht : 0 < t := by linarith [hq'.1]
    have hn := (oaiCollarNormal_bounds hρ hR hρR t).1
    have hu : ‖(t/s) • q.1.1.1‖ = t := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos ht hs)]
      exact div_mul_cancel₀ t hs.ne'
    have hv : ‖(oaiCollarNormal ρ R t)⁻¹ • q.1.2.1‖ < 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_lt_iff₀ hn,mul_one]
      exact hq'.2.2
    let p : outerCollarAnnulus :=
      ⟨(⟨(t/s) • q.1.1.1,mem_closedBall_zero_iff.mpr (by rw [hu]; exact hq'.2.1.le)⟩,
         ⟨(oaiCollarNormal ρ R t)⁻¹ • q.1.2.1,mem_closedBall_zero_iff.mpr hv.le⟩),
        by change (1/4 : ℝ) ≤ ‖(t/s) • q.1.1.1‖; rw [hu]; exact hq'.1.le⟩
    have hpu : ‖(p.1.1 : Euc2)‖ = t := hu
    have hpv : ‖(p.1.2 : Euc2)‖ < 1 := hv
    refine ⟨p,⟨by rw [hpu]; exact hq'.1,by rw [hpu]; exact hq'.2.1,hpv⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (oaiCollarRadius ρ ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • p.1.1.1 = q.1.1.1
      rw [hpu]
      have hst : oaiCollarRadius ρ t = s := oaiCollarRadius_rightInverse hρ s
      rw [hst]
      change (s/t) • ((t/s) • q.1.1.1) = q.1.1.1
      rw [smul_smul]
      have hm : s/t * (t/s) = 1 := by field_simp
      rw [hm,one_smul]
    · apply Subtype.ext
      change oaiCollarNormal ρ R ‖(p.1.1 : Euc2)‖ • p.1.2.1 = q.1.2.1
      rw [hpu]
      exact smul_inv_smul₀ hn.ne' _

lemma oaiCollarCompress_image_interior_open {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) :
    IsOpen (oaiCollarCompress ρ R hρ hρhalf hR hρR '' oaiCollarInterior) := by
  rw [oaiCollarCompress_image_interior hρ hρhalf hR hρR]
  have hu : Continuous (fun (q : outerCollarAnnulus) => ‖(q.1.1 : Euc2)‖) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm
  have hv : Continuous (fun (q : outerCollarAnnulus) => ‖(q.1.2 : Euc2)‖) :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm
  have hi := (continuous_oaiCollarRadiusInv ρ).comp hu
  exact (isOpen_lt continuous_const hi).inter ((isOpen_lt hi continuous_const).inter
    (isOpen_lt hv ((continuous_oaiCollarNormal ρ R).comp hi)))

lemma oaiCollarCompress_interior_subset {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) :
    oaiCollarCompress ρ R hρ hρhalf hR hρR '' oaiCollarInterior ⊆ oaiCollarInterior := by
  rintro _ ⟨p,hp,rfl⟩
  change (1/4 : ℝ) < ‖((oaiCollarCompress ρ R hρ hρhalf hR hρR p).1.1 : Euc2)‖ ∧ _ ∧ _
  rw [oaiCollarCompress_norm,oaiCollarCompress_normalNorm]
  have hlo := oaiCollarRadius_strictMono hρ hp.1
  rw [oaiCollarRadius_quarter] at hlo
  have hhi := oaiCollarRadius_strictMono hρ hp.2.1
  rw [oaiCollarRadius_one] at hhi
  have hn := oaiCollarNormal_bounds hρ hR hρR ‖(p.1.1 : Euc2)‖
  refine ⟨by linarith,hhi,?_⟩
  calc oaiCollarNormal ρ R ‖(p.1.1 : Euc2)‖ * ‖(p.1.2 : Euc2)‖
    _ < oaiCollarNormal ρ R ‖(p.1.1 : Euc2)‖ * 1 := mul_lt_mul_of_pos_left hp.2.2 hn.1
    _ ≤ 1 := by simpa using hn.2

lemma oaiCollarCompress_fixed_far {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) (p : outerCollarAnnulus)
    (hp : (3/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖) :
    oaiCollarCompress ρ R hρ hρhalf hR hρR p = p := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change (oaiCollarRadius ρ ‖(p.1.1 : Euc2)‖ / ‖(p.1.1 : Euc2)‖) • p.1.1.1 = p.1.1.1
    rw [oaiCollarRadius_geHalf (by linarith),div_self (by linarith),one_smul]
  · apply Subtype.ext
    change oaiCollarNormal ρ R ‖(p.1.1 : Euc2)‖ • p.1.2.1 = p.1.2.1
    rw [oaiCollarNormal_geThreeQuarter hp,one_smul]

lemma oaiCollarCompress_outer {ρ R : ℝ} (hρ : 0 < ρ) (hρhalf : ρ ≤ 1/2)
    (hR : 0 < R) (hρR : ρ ≤ R) :
    MapsTo (oaiCollarCompress ρ R hρ hρhalf hR hρR) outerCollarOuterHalf outerCollarOuterHalf := by
  intro p hp
  change (1/2 : ℝ) < ‖((oaiCollarCompress ρ R hρ hρhalf hR hρR p).1.1 : Euc2)‖
  rw [oaiCollarCompress_norm,oaiCollarRadius_geHalf (le_of_lt (show (1/2 : ℝ) < ‖(p.1.1 : Euc2)‖ from hp))]
  exact hp

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.oaiCollarCompress_embedding
#print axioms Poincare4DModern.Core.oaiCollarCompress_image_interior

