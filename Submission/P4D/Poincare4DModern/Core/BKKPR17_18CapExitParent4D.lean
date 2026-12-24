import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIBasisFramedTransport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18CapArcCorePushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual regular cap extension past its attaching circle enters
the interior of the parent torus. We compare its germ with the
explicit native framed transport; the transverse radial derivative
cannot vanish, because the transition fixes the whole tangent
hyperplane of the seam. The known disjoint inward half determines
the sign. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace Topology

/-- Shrink only the base coordinates; radius one in cap coordinates is
radius 3/4 in the full framed torus transport chart. -/
def capExitModel4D (side : Bool) : Euc4 → Euc4 :=
  basisFramedTransport4D side ∘ affDisc4D 0 (3/4)

def capExitModelDom : Set Euc4 :=
  (affDisc4D 0 (3/4)) ⁻¹' basisFramedTransportDom

lemma capExitModelDom_open : IsOpen capExitModelDom :=
  basisFramedTransportDom_open.preimage (contDiff_affDisc4D 0 (3/4)).continuous

private lemma capExit_aff_fst_norm (z : Euc4) :
    ‖(euc4ToEuc2Prod (affDisc4D 0 (3/4) z)).1‖ =
      (3/4 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
  rw [affDisc4D,euc4ToEuc2Prod_euc2ProdToEuc4,zero_add,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 3/4)]

private lemma capExit_aff_snd (z : Euc4) :
    (euc4ToEuc2Prod (affDisc4D 0 (3/4) z)).2 = (euc4ToEuc2Prod z).2 := by
  rw [affDisc4D,euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma capExit_aff_T (z : Euc4) :
    basisFramedT (affDisc4D 0 (3/4) z) =
      4 - 3 * ‖(euc4ToEuc2Prod z).1‖ := by
  rw [basisFramedT,capExit_aff_fst_norm]
  ring

/-- The short outward collar lies in the regular domain of the model
chart. -/
theorem capExitModelDom_of_band {z : Euc4}
    (hlo : 1 ≤ ‖(euc4ToEuc2Prod z).1‖)
    (hhi : ‖(euc4ToEuc2Prod z).1‖ ≤ 5/4)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    z ∈ capExitModelDom := by
  change affDisc4D 0 (3/4) z ∈ basisFramedTransportDom
  unfold basisFramedTransportDom
  rw [mem_ofPred_eq, capExit_aff_fst_norm, capExit_aff_T, capExit_aff_snd]
  refine ⟨by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)).trans hv).trans_lt (by norm_num)
  · exact ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans hv).trans_lt (by norm_num)

theorem capExitModel4D_contDiffOn (side : Bool) :
    ContDiffOn ℝ ∞ (capExitModel4D side) capExitModelDom :=
  (basisFramedTransport4D_contDiffOn side).comp (contDiff_affDisc4D 0 (3/4)).contDiffOn
    (fun _ hz => hz)

theorem capExitModel4D_injOn (side : Bool) :
    InjOn (capExitModel4D side) capExitModelDom := by
  intro x hx y hy h
  have he := basisFramedTransport4D_injOn side hx hy h
  exact (show LeftInverse (affDisc4DInv 0 (3/4)) (affDisc4D 0 (3/4)) from
    affDisc4D_leftInv 0 (by norm_num)).injective he

theorem capExitModel4D_bijective_fderiv (side : Bool) {z : Euc4} (hz : z ∈ capExitModelDom) :
    Function.Bijective (fderiv ℝ (capExitModel4D side) z) := by
  change Function.Bijective (fderiv ℝ (basisFramedTransport4D side ∘ affDisc4D 0 (3/4)) z)
  rw [fderiv_comp z
    ((basisFramedTransport4D_contDiffAt side hz).differentiableAt (by simp))
    ((contDiff_affDisc4D 0 (3/4)).differentiable (by simp) z)]
  exact (basisFramedTransport4D_bijective_fderiv side hz).comp
    (affDisc4D_bijective_fderiv 0 (by norm_num) z)

theorem capExitModel4D_mem_torus (side : Bool) {z : Euc4}
    (hlo : 1 ≤ ‖(euc4ToEuc2Prod z).1‖)
    (hhi : ‖(euc4ToEuc2Prod z).1‖ ≤ 5/4)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    capExitModel4D side z ∈ modelPuncturedTorus4D := by
  apply basisFramedTransport4D_mem_torus side (capExitModelDom_of_band hlo hhi hv)
  rw [capExit_aff_T]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma basisFramedV_norm_lt_one_exit (side : Bool) {z : Euc4}
    (hz : z ∈ basisFramedTransportDom) (ht : |basisFramedT z| < 1) :
    ‖basisFramedV side z‖ < 1 := by
  let t := basisFramedT z
  let w := (euc4ToEuc2Prod z).2 1
  have ht2 : t ^ 2 < 1 := by
    rw [← sq_abs t]
    nlinarith [abs_nonneg t, show |t| < 1 from ht]
  have hcos : 0 < Real.cos (w/8) := basisNormalRect_cos_pos hz.2.2.2
  have hmul := mul_lt_mul_of_pos_right ht2
    (sq_pos_of_ne_zero hcos.ne')
  have hsq := basisNormalRect_norm_sq t w
  rw [basisFramedV,norm_smul,Real.norm_eq_abs,basisFramedSign_abs,one_mul]
  change ‖basisNormalRect t w‖ < 1
  nlinarith [Real.cos_sq_add_sin_sq (w/8), norm_nonneg (basisNormalRect t w)]

private theorem basisFramedTransport4D_mem_torusInt_exit (side : Bool) {z : Euc4}
    (hz : z ∈ basisFramedTransportDom) (ht : |basisFramedT z| < 1) :
    basisFramedTransport4D side z ∈ modelPuncturedTorus4DInt := by
  have hθ : ‖basisFramedTheta side z‖ = 1 := by
    cases side
    · exact basisFramedDirection_norm hz
    · exact basisFramedCrossAngle_norm z
  have hφ : ‖basisFramedPhi side z‖ = 1 := by
    cases side
    · exact basisFramedCrossAngle_norm z
    · exact basisFramedDirection_norm hz
  have hp : 1 ≤ ‖basisFramedCrossAngle z - torusBaseE0‖ := by
    have h := PiLp.norm_apply_le (basisFramedCrossAngle z - torusBaseE0) (0 : Fin 2)
    rw [Real.norm_eq_abs] at h
    have hcoord : (basisFramedCrossAngle z - torusBaseE0) 0 < -1 := by
      simp [torusBaseE0]; linarith [basisFramedCrossAngle_coord0_lt_zero hz]
    exact (show 1 ≤ |(basisFramedCrossAngle z - torusBaseE0) 0| from by
      rw [abs_of_neg (by linarith : (basisFramedCrossAngle z - torusBaseE0) 0 < 0)]
      linarith).trans h
  have hdist : (1/16 : ℝ) < ‖basisFramedTheta side z - torusBaseE0‖ ^ 2 +
      ‖basisFramedPhi side z - torusBaseE0‖ ^ 2 := by
    cases side
    · change _ < ‖basisFramedDirection z - torusBaseE0‖ ^ 2 +
        ‖basisFramedCrossAngle z - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖basisFramedDirection z - torusBaseE0‖]
    · change _ < ‖basisFramedCrossAngle z - torusBaseE0‖ ^ 2 +
        ‖basisFramedDirection z - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖basisFramedDirection z - torusBaseE0‖]
  have hv := basisFramedV_norm_lt_one_exit side hz ht
  exact ⟨((⟨basisFramedTheta side z,mem_sphere_zero_iff_norm.mpr hθ⟩,
      ⟨basisFramedPhi side z,mem_sphere_zero_iff_norm.mpr hφ⟩),
    ⟨basisFramedV side z,mem_closedBall_zero_iff.mpr hv.le⟩),
      ⟨hdist,mem_ball_zero_iff.mpr hv⟩,rfl⟩

theorem capExitModel4D_mem_torusInt (side : Bool) {z : Euc4}
    (hlo : 1 < ‖(euc4ToEuc2Prod z).1‖)
    (hhi : ‖(euc4ToEuc2Prod z).1‖ ≤ 5/4)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    capExitModel4D side z ∈ modelPuncturedTorus4DInt := by
  apply basisFramedTransport4D_mem_torusInt_exit side (capExitModelDom_of_band hlo.le hhi hv)
  rw [capExit_aff_T]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Exact model on the entire framed attaching region. -/
theorem capExitModel4D_seam (side : Bool) (p : attachingRegion) :
    capExitModel4D side (handleToEuc4 p.1) =
      if side then torusBasisBMap p else torusBasisAMap p := by
  have hEq : affDisc4D 0 (3/4) (handleToEuc4 p.1) = basisFramedTransportEndpoint p := by
    simp [affDisc4D, euc4ToEuc2Prod_handleToEuc4,basisFramedTransportEndpoint]
  change basisFramedTransport4D side (affDisc4D 0 (3/4) (handleToEuc4 p.1)) = _
  rw [hEq]
  cases side
  · exact basisFramedTransport_A_at_offset p
  · exact basisFramedTransport_B_at_offset p

/-! ## Sign of the actual smooth relative transition -/

private lemma capExit_normSq_deriv (T : Euc4 → Euc4) (z w : Euc4)
    (hu : ‖(euc4ToEuc2Prod z).1‖ = 1) (hT : T z = z)
    (hcd : ContDiffAt ℝ ∞ T z) :
    HasDerivAt (fun t : ℝ => ‖(euc4ToEuc2Prod (T (z+t•w))).1‖ ^ 2)
      (2 * inner ℝ (fderiv ℝ T z w) (collarRadUnit z)) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => z+t•w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have hfd : HasFDerivAt T (fderiv ℝ T z) (z + (0 : ℝ) • w) := by
    rw [zero_smul,add_zero]
    exact (hcd.differentiableAt (by simp)).hasFDerivAt
  have hTγ : HasDerivAt (fun t : ℝ => T (z+t•w)) (fderiv ℝ T z w) 0 :=
    hfd.comp_hasDerivAt 0 hγ
  have h1d := euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hTγ
  have h2d := h1d.inner ℝ h1d
  have hEqf : (fun t : ℝ =>
      inner ℝ ((euc4FstCLM ∘ fun s : ℝ => T (z+s•w)) t)
        ((euc4FstCLM ∘ fun s : ℝ => T (z+s•w)) t)) =
      (fun t : ℝ => ‖(euc4ToEuc2Prod (T (z+t•w))).1‖ ^ 2) :=
    funext fun _ => real_inner_self_eq_norm_sq _
  rw [hEqf] at h2d
  refine h2d.congr_deriv ?_
  simp only [Function.comp_apply,zero_smul,add_zero,hT,
    euc4FstCLM, ContinuousLinearMap.coe_mk',LinearMap.coe_mk,AddHom.coe_mk]
  have hin := inner_collarRadUnit z (fderiv ℝ T z w)
  simp only [hu,inv_one,one_smul] at hin
  have hcomm : inner ℝ (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod (fderiv ℝ T z w)).1 =
      inner ℝ (euc4ToEuc2Prod (fderiv ℝ T z w)).1 (euc4ToEuc2Prod z).1 :=
    real_inner_comm _ _
  linarith only [hin,hcomm]

private lemma capExit_eventually_gt_of_pos_deriv {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hd : 0 < d) (h0 : f 0 = 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 < f t := by
  have hmem := hf.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hd)
  filter_upwards [hmem,self_mem_nhdsWithin] with t ht ht0
  have hgt : 0 < t⁻¹ * (f t - 1) := by simpa [smul_eq_mul,h0] using ht
  have hpos : 0 < f t - 1 := by
    have h := mul_pos (show 0 < t from ht0) hgt
    rwa [← mul_assoc,mul_inv_cancel₀ (ne_of_gt ht0),one_mul] at h
  linarith

/-- A differentiable relative transition fixing a full framed seam and
having injective derivative cannot fold its transverse direction.
If its inward half is on the lower radial side, its outward half is
on the upper radial side. -/
theorem capExit_relative_radial_positive
    {U : Set Euc4} {T : Euc4 → Euc4} {ρ : ℝ}
    (hU : IsOpen U) (hρ : 0 < ρ)
    (hK : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} ⊆ U)
    (hcd : ContDiffOn ℝ ∞ T U)
    (hT : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ ρ → T z = z)
    {z : Euc4} (hz : ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ)
    (hinj : Injective (fderiv ℝ T z))
    (hin : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖(euc4ToEuc2Prod (T (z-t•collarRadUnit z))).1‖ < 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      1 < ‖(euc4ToEuc2Prod (T (z+t•collarRadUnit z))).1‖ := by
  let er := collarRadUnit z
  let v := fderiv ℝ T z er
  let d := inner ℝ v er
  have her : ‖er‖ = 1 :=
    norm_collarRadUnit (norm_ne_zero_iff.mp (by rw [hz.1]; norm_num))
  have hdne : d ≠ 0 := by
    intro hn
    have hvperp : inner ℝ v (collarRadUnit z) = 0 := hn
    have hfix : fderiv ℝ T z v = v :=
      fderiv_eq_id_on_tangent_of_eq_id_on_S1xD2 hU hρ hK hcd hT hz hvperp
    have he : v = er := hinj (hfix.trans rfl)
    have hcontr : (1:ℝ) = 0 := by
      calc (1:ℝ) = ‖er‖^2 := by rw [her]; ring
        _ = inner ℝ er er := (real_inner_self_eq_norm_sq _).symm
        _ = inner ℝ v er := by rw [he]
        _ = 0 := hn
    exact one_ne_zero hcontr
  have hcdz := hcd.contDiffAt (hU.mem_nhds (hK hz))
  have hTz := hT z hz.1 hz.2
  have hpos : 0 < d := by
    by_contra hn
    have hneg : d < 0 := lt_of_le_of_ne (le_of_not_gt hn) hdne
    have hf : HasDerivAt (fun t : ℝ => ‖(euc4ToEuc2Prod (T (z-t•er))).1‖ ^ 2) (-2*d) 0 := by
      have h := capExit_normSq_deriv T z (-er) hz.1 hTz hcdz
      simpa only [smul_neg,← sub_eq_add_neg,map_neg,inner_neg_left,mul_neg,neg_mul,d,v,er] using h
    have hf0 : (fun t : ℝ => ‖(euc4ToEuc2Prod (T (z-t•er))).1‖ ^ 2) 0 = 1 := by
      simp [hTz,hz.1]
    have hev := capExit_eventually_gt_of_pos_deriv hf (by linarith : 0 < -2*d) hf0
    obtain ⟨t,ht1,ht2⟩ := (hev.and hin).exists
    have hnon := norm_nonneg ((euc4ToEuc2Prod (T (z-t•er))).1)
    nlinarith
  have hf : HasDerivAt (fun t : ℝ => ‖(euc4ToEuc2Prod (T (z+t•er))).1‖ ^ 2) (2*d) 0 :=
    capExit_normSq_deriv T z er hz.1 hTz hcdz
  have hf0 : (fun t : ℝ => ‖(euc4ToEuc2Prod (T (z+t•er))).1‖ ^ 2) 0 = 1 := by
    simp [hTz,hz.1]
  filter_upwards [capExit_eventually_gt_of_pos_deriv hf (by positivity) hf0] with t ht
  have hnon := norm_nonneg ((euc4ToEuc2Prod (T (z+t•er))).1)
  nlinarith

/-! ## The actual cap and parent torus -/

private lemma capExit_seamCompact (ρ : ℝ) :
    IsCompact {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} := by
  have he :
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ} =
      euc2ProdToEuc4 '' (sphere (0 : Euc2) 1 ×ˢ closedBall (0 : Euc2) ρ) := by
    ext z
    constructor
    · intro hz
      exact ⟨euc4ToEuc2Prod z,⟨mem_sphere_zero_iff_norm.mpr hz.1,mem_closedBall_zero_iff.mpr hz.2⟩,
        euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    · rintro ⟨p,⟨hu,hv⟩,rfl⟩
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 p)).1‖ = 1 ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 p)).2‖ ≤ ρ
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨mem_sphere_zero_iff_norm.mp hu,mem_closedBall_zero_iff.mp hv⟩
  rw [he]
  exact ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).image contDiff_euc2ProdToEuc4.continuous

section Ambient

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

set_option maxHeartbeats 1000000 in
/-- At every boundary parameter, the radial extension of the actual
cap enters the interior of the same parent torus. Both native factors
are treated; no assertion that the cap germ is the chosen model chart
is made. -/
theorem SmoothCap4D.eventually_exit_into_parent
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {b_cap : FramedDiskBoundary M K} (D : SmoothCap4D b_cap)
    (hboundary : ∀ p : attachingRegion, b_cap.map p =
      S.torusMap j (if side then torusBasisBMap p else torusBasisAMap p))
    (hdisj : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (θ : BoundaryS1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), D.zeroSheetPush ((1+t)•θ.1) ∈ S.toThickened.intSet := by
  let Kseam : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1/2}
  let F_out : Euc4 → M := S.torusMap j ∘ capExitModel4D side
  let F_in : Euc4 → M := D.disc.extMap
  let Uout : Set Euc4 := capExitModelDom ∩
    (capExitModel4D side) ⁻¹' S.torusOpenDom j
  have hUout : IsOpen Uout :=
    (capExitModel4D_contDiffOn side).continuousOn.isOpen_inter_preimage capExitModelDom_open
      (S.isOpen_torusOpenDom j)
  have hSeamModel (z : Euc4) (hz : z ∈ Kseam) : capExitModel4D side z ∈ modelPuncturedTorus4D :=
    capExitModel4D_mem_torus side hz.1.ge (by rw [hz.1]; norm_num) (hz.2.trans (by norm_num))
  have hSeamU : Kseam ⊆ Uout := fun z hz =>
    ⟨capExitModelDom_of_band hz.1.ge (by rw [hz.1]; norm_num)
      (hz.2.trans (by norm_num)), S.torus_subset_dom j (hSeamModel z hz)⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F_out Uout :=
    (S.contMDiffOn_torusMap j).comp
      ((capExitModel4D_contDiffOn side).contMDiffOn.mono inter_subset_left) (fun _ hz => hz.2)
  have hFout_bij : ∀ z ∈ Uout, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := by
    intro z hz
    let c := chartAt Euc4 (S.torusMap j (capExitModel4D side z))
    have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c
        (S.torusMap j (capExitModel4D side z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hTcd : ContDiffAt ℝ ∞ (c ∘ S.torusMap j) (capExitModel4D side z) :=
      contMDiffAt_iff_contDiffAt.mp (hc.comp _ ((S.contMDiffOn_torusMap j).contMDiffAt
        ((S.isOpen_torusOpenDom j).mem_nhds hz.2)))
    have hMcd := (capExitModel4D_contDiffOn side).contDiffAt (capExitModelDom_open.mem_nhds hz.1)
    change Function.Bijective (fderiv ℝ ((c ∘ S.torusMap j) ∘ capExitModel4D side) z)
    rw [fderiv_comp z (hTcd.differentiableAt (by simp)) (hMcd.differentiableAt (by simp))]
    exact (S.bij_fderiv_torusMap j _ hz.2).comp (capExitModel4D_bijective_fderiv side hz.1)
  have hFout_inj : InjOn F_out Kseam := fun z hz w hw h =>
    capExitModel4D_injOn side (hSeamU hz).1 (hSeamU hw).1
      (S.injOn_torus j (hSeamModel z hz) (hSeamModel w hw) h)
  have hAgree (z : Euc4) (hz : z ∈ Kseam) : F_in z = F_out z := by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1,
      mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr (hz.2.trans (by norm_num))⟩),
        mem_sphere_zero_iff_norm.mpr hz.1⟩
    have hp : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hp]
    change D.disc.extMap (handleToEuc4 p.1) = S.torusMap j
      (capExitModel4D side (handleToEuc4 p.1))
    rw [D.disc.extMap_eq p.1,D.disc.agrees_boundary p,hboundary p,capExitModel4D_seam]
  obtain ⟨W,inv,hWo,hKW,hWU,hWinj,hWi,hi_cd,hi_left,hi_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUout (capExit_seamCompact (1/2)) hSeamU
      hFout_cd hFout_bij hFout_inj
  let U : Set Euc4 := F_in ⁻¹' (F_out '' W)
  have hU : IsOpen U := hWi.preimage D.disc.contMDiff_extMap.continuous
  have hKU : Kseam ⊆ U := fun z hz => ⟨z,hKW hz,(hAgree z hz).symm⟩
  let T : Euc4 → Euc4 := inv ∘ F_in
  have hTcd : ContDiffOn ℝ ∞ T U :=
    contMDiffOn_iff_contDiffOn.mp
      (hi_cd.comp D.disc.contMDiff_extMap.contMDiffOn (fun _ hz => hz))
  have hTid (z : Euc4) (hz : z ∈ Kseam) : T z = z := by
    change inv (F_in z) = z
    rw [hAgree z hz,hi_left z (hKW hz)]
  have hT_out (z : Euc4) (hz : z ∈ U) : F_out (T z) = F_in z :=
    hi_right (F_in z) hz

  let p0 : StandardHandle := (boundaryS1ToD2 θ,⟨0,mem_closedBall_self zero_le_one⟩)
  let z0 := handleToEuc4 p0
  have hpair0 : euc4ToEuc2Prod z0 = (θ.1,0) :=
    euc4ToEuc2Prod_handleToEuc4 p0
  have hz0 : z0 ∈ Kseam := by
    change ‖(euc4ToEuc2Prod z0).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z0).2‖ ≤ 1/2
    rw [hpair0,norm_eq_one_of_boundaryS1 θ]
    simp
  have hTz0 := hTid z0 hz0
  -- The cap is regular at the actual seam point.  The identity
  -- F_out ∘ T = F_in implies injectivity of the transition derivative.
  let c := chartAt Euc4 (F_in z0)
  have hcsrc : F_in z0 ∈ c.source := mem_chart_source Euc4 _
  have hc_cd : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (F_in z0) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hcsrc
  have hOut_at : ContDiffAt ℝ ∞ (c ∘ F_out) (T z0) := by
    have hEq : F_out (T z0) = F_in z0 := hT_out z0 (hKU hz0)
    have hTZ : T z0 ∈ Uout := by rw [hTz0]; exact hSeamU hz0
    have hc' : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (F_out (T z0)) :=
      hEq.symm ▸ hc_cd
    exact contMDiffAt_iff_contDiffAt.mp
      (hc'.comp _ (hFout_cd.contMDiffAt (hUout.mem_nhds hTZ)))
  have hComp : (c ∘ F_out) ∘ T =ᶠ[𝓝 z0] c ∘ F_in := by
    filter_upwards [hU.mem_nhds (hKU hz0)] with z hz
    exact congrArg c (hT_out z hz)
  have hfd : fderiv ℝ (c ∘ F_in) z0 =
      (fderiv ℝ (c ∘ F_out) (T z0)).comp (fderiv ℝ T z0) := by
    rw [← hComp.fderiv_eq, fderiv_comp z0 (hOut_at.differentiableAt (by simp))
      ((hTcd.contDiffAt (hU.mem_nhds (hKU hz0))).differentiableAt (by simp))]
  have hinj : Injective (fderiv ℝ T z0) := by
    intro u v he
    have hD : Injective (fderiv ℝ (c ∘ F_in) z0) := (D.bij_fderiv p0).1
    apply hD
    rw [hfd]
    exact congrArg (fderiv ℝ (c ∘ F_out) (T z0)) he

  let er := collarRadUnit z0
  have her : er = z0 := by
    change collarRadUnit z0 = z0
    unfold collarRadUnit
    rw [hpair0]
    change euc2ProdToEuc4 (‖(θ : Euc2)‖⁻¹ • θ.1,0) = z0
    rw [norm_eq_one_of_boundaryS1 θ,inv_one,one_smul]
    simpa only [hpair0] using euc2ProdToEuc4_euc4ToEuc2Prod z0
  have hz0_eq : z0 = euc2ProdToEuc4 (θ.1,0) := by
    rw [← hpair0,euc2ProdToEuc4_euc4ToEuc2Prod]
  have hγplus (t : ℝ) : z0+t•er = euc2ProdToEuc4 ((1+t)•θ.1,0) := by
    rw [her,hz0_eq]
    change euc2ProdToEuc4CLM (θ.1,0) + t•euc2ProdToEuc4CLM (θ.1,0) =
      euc2ProdToEuc4CLM ((1+t)•θ.1,0)
    rw [← map_smul,← map_add]
    congr 1
    apply Prod.ext
    · simp [add_smul]
    · simp
  have hγminus (t : ℝ) : z0-t•er = euc2ProdToEuc4 ((1-t)•θ.1,0) := by
    rw [her,hz0_eq]
    change euc2ProdToEuc4CLM (θ.1,0) - t•euc2ProdToEuc4CLM (θ.1,0) =
      euc2ProdToEuc4CLM ((1-t)•θ.1,0)
    rw [← map_smul,← map_sub]
    congr 1
    apply Prod.ext
    · simp [sub_smul]
    · simp

  let O : Set Euc4 := {q | ‖(euc4ToEuc2Prod q).1‖ < 5/4 ∧
    ‖(euc4ToEuc2Prod q).2‖ < 1}
  have hO : IsOpen O :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hzO : T z0 ∈ O := by
    rw [hTz0]
    change ‖(euc4ToEuc2Prod z0).1‖ < 5/4 ∧ ‖(euc4ToEuc2Prod z0).2‖ < 1
    rw [hpair0,norm_eq_one_of_boundaryS1 θ]
    norm_num
  have hTcont := (hTcd.contDiffAt (hU.mem_nhds (hKU hz0))).continuousAt
  have huEv : ∀ᶠ q in 𝓝 z0, q ∈ U := hU.mem_nhds (hKU hz0)
  have hoEv : ∀ᶠ q in 𝓝 z0, T q ∈ O := hTcont.preimage_mem_nhds (hO.mem_nhds hzO)
  have hNear : ∀ᶠ q in 𝓝 z0, q ∈ U ∧ T q ∈ O := huEv.and hoEv
  have hmNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), z0-t•er ∈ U ∧ T (z0-t•er) ∈ O := by
    have hc : ContinuousAt (fun t : ℝ => z0-t•er) 0 := by fun_prop
    have hTend : Tendsto (fun t : ℝ => z0-t•er) (𝓝 0) (𝓝 z0) := by
      simpa only [ContinuousAt,zero_smul,sub_zero] using hc
    have hv : ∀ᶠ t in 𝓝 (0:ℝ), z0-t•er ∈ U ∧ T (z0-t•er) ∈ O := hTend.eventually hNear
    exact hv.filter_mono nhdsWithin_le_nhds
  have hpNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), z0+t•er ∈ U ∧ T (z0+t•er) ∈ O := by
    have hc : ContinuousAt (fun t : ℝ => z0+t•er) 0 := by fun_prop
    have hTend : Tendsto (fun t : ℝ => z0+t•er) (𝓝 0) (𝓝 z0) := by
      simpa only [ContinuousAt,zero_smul,add_zero] using hc
    have hv : ∀ᶠ t in 𝓝 (0:ℝ), z0+t•er ∈ U ∧ T (z0+t•er) ∈ O := hTend.eventually hNear
    exact hv.filter_mono nhdsWithin_le_nhds

  have hIn : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(euc4ToEuc2Prod (T (z0-t•er))).1‖ < 1 := by
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1/2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
    filter_upwards [hmNear,self_mem_nhdsWithin,hsmall] with t ht ht0 ht1
    by_contra hn
    let q := T (z0-t•er)
    have hq : q ∈ O := ht.2
    have hModel := capExitModel4D_mem_torus side
      (le_of_not_gt hn) hq.1.le hq.2.le
    have hParent : F_out q ∈ S.toThickened.thickening := by
      rw [S.thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨j,capExitModel4D side q,hModel,rfl⟩)
    have hnorm : ‖(1-t)•θ.1‖ < 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1-t),
        norm_eq_one_of_boundaryS1 θ,mul_one]
      linarith [show 0 < t from ht0]
    let p : StandardHandle := (⟨(1-t)•θ.1,mem_closedBall_zero_iff.mpr hnorm.le⟩,
      ⟨0,mem_closedBall_self zero_le_one⟩)
    have hcap : F_in (z0-t•er) ∈ D.disc.framing ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
      refine ⟨p,mem_ball_zero_iff.mpr hnorm,?_⟩
      rw [← D.disc.extMap_eq p]
      exact congrArg F_in (hγminus t).symm
    have he : F_out q = F_in (z0-t•er) := hT_out _ ht.1
    exact Set.disjoint_left.mp hdisj hcap (he ▸ hParent)

  have hPos := capExit_relative_radial_positive hU (by norm_num : (0:ℝ) < 1/2)
    hKU hTcd (fun z hu hv => hTid z ⟨hu,hv⟩) hz0 hinj hIn
  filter_upwards [hPos,hpNear] with t hrad ht
  let q := T (z0+t•er)
  have hq : q ∈ O := ht.2
  have hModel := capExitModel4D_mem_torusInt side hrad hq.1.le hq.2.le
  have hInt : F_out q ∈ S.toThickened.intSet := by
    rw [S.intSet_eq]
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,capExitModel4D side q,hModel,rfl⟩))
  have he : F_out q = F_in (z0+t•er) := hT_out _ ht.1
  rw [he,hγplus t] at hInt
  exact hInt

theorem SmoothCap4D.eventually_exit_into_parentA
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (D : SmoothCap4D (S.toThickened.basisA j))
    (hdisj : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (θ : BoundaryS1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), D.zeroSheetPush ((1+t)•θ.1) ∈ S.toThickened.intSet :=
  SmoothCap4D.eventually_exit_into_parent S j false D (S.basisA_eq j) hdisj θ

theorem SmoothCap4D.eventually_exit_into_parentB
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (D : SmoothCap4D (S.toThickened.basisB j))
    (hdisj : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (θ : BoundaryS1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), D.zeroSheetPush ((1+t)•θ.1) ∈ S.toThickened.intSet :=
  SmoothCap4D.eventually_exit_into_parent S j true D (S.basisB_eq j) hdisj θ

end Ambient

#print axioms capExit_relative_radial_positive
#print axioms SmoothCap4D.eventually_exit_into_parentA
#print axioms SmoothCap4D.eventually_exit_into_parentB

end Poincare4DModern.Core
