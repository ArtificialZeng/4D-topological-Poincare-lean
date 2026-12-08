/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_07B3A_GL2AndLinearTransverse4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_03B_CloseHP1A_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_77_CountablePrestageDonors4D

/-!
# Frontier #3 Stage-4 `Sub2.5` (Cluster A) — Module 07B3B:
# Nonlinear Taylor Splice, Full 4-Step Pole-to-Transverse-Donor Bridge & Pre-Stage-1 Tight Angular Reserve
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_07B3B_TaylorSpliceAndPoleToDonor4D`)

Closes the nonlinear transverse donor-pole bridge cleanly with ZERO ODEs and ZERO ambient shear:
1. **`s24cBlockInv4D` & `s24c_schur_det_ne_zero`**: explicit 2×2 block-Schur linear inverse of
   `T = fderiv ℝ Ψ 0`, proving automatically that `K = C_u - M_u ∘ L⁻¹ ∘ C_v` is invertible whenever
   `T` is bijective and `s24cDet2D L ≠ 0`.
2. **`s24c_nonlinear_taylor_splice4D`** (`Step 4`): convex-ball MVT splice
   `F(u, w) = Ψ 0 + T(c_0 • u, δ_w • w) + τ(2(‖u‖ - 1)) • R(c_0 • u, δ_w • w)`
   connecting `S24C_07B3A` Step 3's linearized rim (`‖u‖ = 1`) directly onto EXACT nonlinear
   `Ψ(((3/2) * c_0) • σ, δ_w • w)` (`‖u‖ = 3/2`) with `c_0`-uniform injectivity & bijective `fderiv`
   even for arbitrarily thin `0 < δ_w ≤ c_0`!
3. **`s24c_euc_pole_to_transverse_donor_annulus`**: joins Steps 1–4 via `cdx25B2_join_annuli` into ONE
   single `Cdx25B2RegularAnnulus Euc4` connecting a flat vertical meridian cylinder
   `(z_pole + ρ_pole • w, R_hi • σ)` (`‖u‖ = 1`) directly onto exact `Ψ(c_target • s24cReflYCLM flipV σ,
   δ_w • s24cReflYCLM flipW w)` (`‖u‖ = 3/2`) — and its reflection-precomposed companion
   `s24c_euc_pole_to_transverse_donor_annulus_unflippedDonor` — completely inside
   `Metric.ball (euc2ProdToEuc4 (z_pole, 0)) R_bound ∩ {y | R_floor < ‖(euc4ToEuc2Prod y).2‖}`!
4. **`s24c_tightAngularReserveShell` & `s24c_tightAngularReserveUnion_admissible` &
   `s24c_exists_monotone_S1_and_sep_avoiding_tightAngularReserve`**: generalizes
   `cdxUltra25B_angularReserveUnion` to ANY arbitrary positive per-label threshold `m : Qv.Q.S.κ → ℝ`
   (`∀ l, 0 < m l`), proved closed, Whitney-clear, and collar-clear, plugging directly into compiled
   `Sub24Prot_03B.sub24Prot_exists_monotone_S1_and_sep_avoiding` with zero Stage-1 circularity!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: 2×2 Block-Schur Inverse & Nonlinear Taylor Splice (`Step 4`) -/

section TaylorSplice

/-- Inclusion of the first `Euc 2` factor into `Euc4`: `u ↦ (u, 0)`. -/
def s24cIncl1CLM : Euc 2 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))

/-- Inclusion of the second `Euc 2` factor into `Euc4`: `w ↦ (0, w)`. -/
def s24cIncl2CLM : Euc 2 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))

lemma s24cIncl1CLM_apply (u : Euc 2) : s24cIncl1CLM u = euc2ProdToEuc4 (u, 0) := rfl
lemma s24cIncl2CLM_apply (w : Euc 2) : s24cIncl2CLM w = euc2ProdToEuc4 (0, w) := rfl

lemma s24c_euc4_decomp_incl (p : Euc4) :
    p = s24cIncl1CLM (euc4ToEuc2Prod p).1 + s24cIncl2CLM (euc4ToEuc2Prod p).2 := by
  rw [s24cIncl1CLM_apply, s24cIncl2CLM_apply]
  apply euc4ToEuc2Prod.injective
  ext i <;> fin_cases i <;>
    simp [euc4ToEuc2Prod, euc2ProdToEuc4]

/-- Exact 2×2 block decomposition of any `T : Euc4 →L[ℝ] Euc4`. -/
lemma s24c_clm4_block_decomp (T : Euc4 →L[ℝ] Euc4) (u w : Euc 2) :
    T (euc2ProdToEuc4 (u, w)) =
      euc2ProdToEuc4
        (euc4FstCLM (T (s24cIncl1CLM u)) + euc4FstCLM (T (s24cIncl2CLM w)),
         euc4SndCLM (T (s24cIncl1CLM u)) + euc4SndCLM (T (s24cIncl2CLM w))) := by
  have hsplit : euc2ProdToEuc4 (u, w) = s24cIncl1CLM u + s24cIncl2CLM w := by
    simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using s24c_euc4_decomp_incl (euc2ProdToEuc4 (u, w))
  rw [hsplit, map_add]
  apply euc4ToEuc2Prod.injective
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  exact Prod.ext (by change euc4FstCLM _ = _; rw [map_add]) (by change euc4SndCLM _ = _; rw [map_add])

/-- Explicit 4D block-Schur inverse operator for `T(u, w) = (M_u u + C_u w, L u + C_v w)`
with `K = C_u - M_u ∘ L⁻¹ ∘ C_v`. -/
def s24cBlockInv4D (M_u L C_v K : Euc 2 →L[ℝ] Euc 2) : Euc4 →L[ℝ] Euc4 :=
  let Linv := s24cInv2D L
  let Kinv := s24cInv2D K
  let wComp : Euc4 →L[ℝ] Euc 2 := Kinv.comp (euc4FstCLM - M_u.comp (Linv.comp euc4SndCLM))
  let uComp : Euc4 →L[ℝ] Euc 2 := Linv.comp (euc4SndCLM - C_v.comp wComp)
  euc2ProdToEuc4CLM.comp (uComp.prod wComp)

lemma s24cBlockInv4D_fst (M_u L C_v K : Euc 2 →L[ℝ] Euc 2) (y : Euc4) :
    (euc4ToEuc2Prod (s24cBlockInv4D M_u L C_v K y)).1 =
      s24cInv2D L ((euc4ToEuc2Prod y).2 -
        C_v (s24cInv2D K ((euc4ToEuc2Prod y).1 - M_u (s24cInv2D L (euc4ToEuc2Prod y).2)))) := by
  simp [s24cBlockInv4D, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4]

/-- Automatic Schur-complement invertibility: if `T : Euc4 →L[ℝ] Euc4` is bijective and its
`(2,1)` block `L` has `s24cDet2D L ≠ 0`, then `K = C_u - M_u ∘ L⁻¹ ∘ C_v` has `s24cDet2D K ≠ 0`. -/
lemma s24c_schur_det_ne_zero {T : Euc4 →L[ℝ] Euc4} (hT : Function.Bijective T)
    (hL : s24cDet2D (euc4SndCLM.comp (T.comp s24cIncl1CLM)) ≠ 0) :
    let M_u := euc4FstCLM.comp (T.comp s24cIncl1CLM)
    let C_u := euc4FstCLM.comp (T.comp s24cIncl2CLM)
    let L := euc4SndCLM.comp (T.comp s24cIncl1CLM)
    let C_v := euc4SndCLM.comp (T.comp s24cIncl2CLM)
    s24cDet2D (C_u - M_u.comp ((s24cInv2D L).comp C_v)) ≠ 0 := by
  intro M_u C_u L C_v
  apply s24cDet2D_ne_zero_of_bijective
  have hinj : Function.Injective (C_u - M_u.comp ((s24cInv2D L).comp C_v)) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    let u : Euc 2 := -(s24cInv2D L (C_v w))
    have hT0 : T (euc2ProdToEuc4 (u, w)) = 0 := by
      rw [s24c_clm4_block_decomp T u w]
      have h1 : M_u u + C_u w = 0 := by
        dsimp only [u]
        rw [map_neg]
        have hkw : C_u w - M_u (s24cInv2D L (C_v w)) = 0 := hw
        abel_nf at hkw ⊢
        exact hkw
      have h2 : L u + C_v w = 0 := by
        dsimp only [u]
        rw [map_neg, s24cInv2D_rightInv hL, neg_add_cancel]
      change euc2ProdToEuc4 (M_u u + C_u w, L u + C_v w) = 0
      rw [h1, h2]
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have hzero : euc2ProdToEuc4 (u, w) = 0 := hT.1 (hT0.trans (map_zero T).symm)
    have h2 := congrArg (fun p : Euc4 => (euc4ToEuc2Prod p).2) hzero
    simpa [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod] using h2
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma s24cBlockInv4D_leftInv {T : Euc4 →L[ℝ] Euc4}
    (hL : s24cDet2D (euc4SndCLM.comp (T.comp s24cIncl1CLM)) ≠ 0)
    (hK : s24cDet2D (euc4FstCLM.comp (T.comp s24cIncl2CLM) -
      (euc4FstCLM.comp (T.comp s24cIncl1CLM)).comp
        ((s24cInv2D (euc4SndCLM.comp (T.comp s24cIncl1CLM))).comp
          (euc4SndCLM.comp (T.comp s24cIncl2CLM)))) ≠ 0)
    (p : Euc4) :
    let M_u := euc4FstCLM.comp (T.comp s24cIncl1CLM)
    let C_u := euc4FstCLM.comp (T.comp s24cIncl2CLM)
    let L := euc4SndCLM.comp (T.comp s24cIncl1CLM)
    let C_v := euc4SndCLM.comp (T.comp s24cIncl2CLM)
    let K := C_u - M_u.comp ((s24cInv2D L).comp C_v)
    s24cBlockInv4D M_u L C_v K (T p) = p := by
  intro M_u C_u L C_v K
  set u := (euc4ToEuc2Prod p).1
  set w := (euc4ToEuc2Prod p).2
  have hp : p = euc2ProdToEuc4 (u, w) := (euc2ProdToEuc4_euc4ToEuc2Prod p).symm
  rw [hp, s24c_clm4_block_decomp T u w]
  have h1 : euc4FstCLM (euc2ProdToEuc4 (M_u u + C_u w, L u + C_v w)) = M_u u + C_u w := by
    simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have h2 : euc4SndCLM (euc2ProdToEuc4 (M_u u + C_u w, L u + C_v w)) = L u + C_v w := by
    simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hw_rec : s24cInv2D K (M_u u + C_u w - M_u (s24cInv2D L (L u + C_v w))) = w := by
    rw [map_add, s24cInv2D_leftInv hL, map_add]
    have hsub : M_u u + C_u w - (M_u u + M_u (s24cInv2D L (C_v w))) = K w := by
      change M_u u + C_u w - (M_u u + M_u (s24cInv2D L (C_v w))) = C_u w - M_u (s24cInv2D L (C_v w))
      abel
    rw [hsub, s24cInv2D_leftInv hK]
  have hu_rec : s24cInv2D L (L u + C_v w - C_v w) = u := by
    rw [add_sub_cancel_right, s24cInv2D_leftInv hL]
  unfold s24cBlockInv4D
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.sub_apply, euc2ProdToEuc4CLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk]
  change euc2ProdToEuc4
    (s24cInv2D L (euc4SndCLM (euc2ProdToEuc4 (M_u u + C_u w, L u + C_v w)) -
      C_v (s24cInv2D K (euc4FstCLM (euc2ProdToEuc4 (M_u u + C_u w, L u + C_v w)) -
        M_u (s24cInv2D L (euc4SndCLM (euc2ProdToEuc4 (M_u u + C_u w, L u + C_v w))))))),
     s24cInv2D K (euc4FstCLM (euc2ProdToEuc4 (M_u u + C_u w, L u + C_v w)) -
      M_u (s24cInv2D L (euc4SndCLM (euc2ProdToEuc4 (M_u u + C_u w, L u + C_v w)))))) =
    euc2ProdToEuc4 (u, w)
  rw [h1, h2, hw_rec, hu_rec]

private lemma s24c_euc4_norm_sq_prod (u w : Euc 2) :
    ‖euc2ProdToEuc4 (u, w)‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  ring

private lemma s24c_euc4_fst_norm_le (p : Euc4) : ‖(euc4ToEuc2Prod p).1‖ ≤ ‖p‖ := by
  have hsq : ‖p‖ ^ 2 = ‖(euc4ToEuc2Prod p).1‖ ^ 2 + ‖(euc4ToEuc2Prod p).2‖ ^ 2 := by
    have h := s24c_euc4_norm_sq_prod (euc4ToEuc2Prod p).1 (euc4ToEuc2Prod p).2
    rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h
  nlinarith [norm_nonneg p, norm_nonneg (euc4ToEuc2Prod p).1, sq_nonneg ‖(euc4ToEuc2Prod p).2‖]

private lemma s24c_euc4_snd_norm_le (p : Euc4) : ‖(euc4ToEuc2Prod p).2‖ ≤ ‖p‖ := by
  have hsq : ‖p‖ ^ 2 = ‖(euc4ToEuc2Prod p).1‖ ^ 2 + ‖(euc4ToEuc2Prod p).2‖ ^ 2 := by
    have h := s24c_euc4_norm_sq_prod (euc4ToEuc2Prod p).1 (euc4ToEuc2Prod p).2
    rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h
  nlinarith [norm_nonneg p, norm_nonneg (euc4ToEuc2Prod p).2, sq_nonneg ‖(euc4ToEuc2Prod p).1‖]

private lemma s24c_euc4_norm_le_add (u w : Euc 2) : ‖euc2ProdToEuc4 (u, w)‖ ≤ ‖u‖ + ‖w‖ := by
  have hsq := s24c_euc4_norm_sq_prod u w
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, w)), norm_nonneg u, norm_nonneg w]

private def s24cSpliceOpen : Set Euc4 :=
  {p : Euc4 | (19 / 20 : ℝ) < ‖(euc4ToEuc2Prod p).1‖ ∧
    ‖(euc4ToEuc2Prod p).1‖ < 31 / 20 ∧ ‖(euc4ToEuc2Prod p).2‖ < 3 / 2}

private lemma s24cSpliceOpen_isOpen : IsOpen s24cSpliceOpen :=
  (isOpen_lt continuous_const (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm).inter
    ((isOpen_lt (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const).inter
      (isOpen_lt (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const))

private lemma s24cSpliceOpen_sub : cdx25B_annulus ⊆ s24cSpliceOpen :=
  fun _ hp => ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2]⟩

private lemma s24c_smoothTransition_deriv_bound :
    ∃ M_τ : ℝ, 0 < M_τ ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_τ := by
  have hcont : Continuous (fun t : ℝ => |deriv Real.smoothTransition t|) :=
    ((Real.smoothTransition.contDiff (n := ∞)).continuous_deriv (by simp)).abs
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hcont.continuousOn
  refine ⟨|deriv Real.smoothTransition t₀| + 1, by positivity, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · linarith [ht₀ ht]
  · have hz : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.mp ht with hlt | hgt
      · push Not at hlt
        have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
          Filter.Eventually.mono ((isOpen_lt continuous_id continuous_const).mem_nhds hlt)
            fun x hx => Real.smoothTransition.zero_of_nonpos hx.le
        rw [hev.deriv_eq, deriv_const]
      · push Not at hgt
        have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
          Filter.Eventually.mono ((isOpen_lt continuous_const continuous_id).mem_nhds hgt)
            fun x hx => Real.smoothTransition.one_of_one_le hx.le
        rw [hev.deriv_eq, deriv_const]
    rw [hz, abs_zero]; positivity

private lemma s24c_fderiv_norm_euc2_le_one {u : Euc 2} (hu : u ≠ 0) :
    ‖fderiv ℝ (norm : Euc 2 → ℝ) u‖ ≤ 1 := by
  have hnorm_fd : DifferentiableAt ℝ (norm : Euc 2 → ℝ) u :=
    (contDiffAt_id.norm ℝ hu).differentiableAt (by simp)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have hhas := hnorm_fd.hasFDerivAt
  have hlim : Filter.Tendsto (fun t : ℝ => ‖(t⁻¹ : ℝ) • (‖u + t • v‖ - ‖u‖)‖)
      (nhdsWithin 0 (Ioi 0)) (𝓝 ‖fderiv ℝ (norm : Euc 2 → ℝ) u v‖) := by
    have hcurve : HasDerivAt (fun t : ℝ => ‖u + t • v‖) (fderiv ℝ (norm : Euc 2 → ℝ) u v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
      simpa using hhas.comp_hasDerivAt 0 h1
    have hs := (hasDerivAt_iff_tendsto_slope.mp hcurve).mono_left
      (nhdsWithin_mono 0 (fun t (ht : 0 < t) => ht.ne'))
    simpa [slope_def_module, zero_smul, add_zero, sub_zero] using hs.norm
  have hle_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      ‖(t⁻¹ : ℝ) • (‖u + t • v‖ - ‖u‖)‖ ≤ 1 * ‖v‖ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), Real.norm_eq_abs, one_mul]
    have htri : |‖u + t • v‖ - ‖u‖| ≤ ‖t • v‖ := by
      simpa [add_sub_cancel_left] using abs_norm_sub_norm_le (u + t • v) u
    rw [norm_smul, Real.norm_of_nonneg ht.le] at htri
    calc t⁻¹ * |‖u + t • v‖ - ‖u‖| ≤ t⁻¹ * (t * ‖v‖) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr ht.le)
      _ = ‖v‖ := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  exact le_of_tendsto hlim hle_ev

/-- **Step 4 (`s24c_nonlinear_taylor_splice4D`)**:
Smooth regular embedded annulus in `Euc4` splicing the linearized transverse donor rim
`Ψ 0 + T(c_0 • σ, δ_w • w)` (`‖u‖ = 1`) directly onto EXACT nonlinear
`Ψ(((3 / 2) * c_0) • σ, δ_w • w)` (`‖u‖ = 3 / 2`) for ALL small `c_0 > 0` and ALL
`0 < δ_w ≤ c_0` (uniformly in `δ_w / c_0`!), carrying all 4 exact invariants needed to join
seamlessly onto `S24C_07B3A` Steps 1–3 via `cdx25B2_join_annuli`! -/
theorem s24c_nonlinear_taylor_splice4D
    (z_pole : Euc 2) {Ψ : Euc4 → Euc4} {R₀ R_bound : ℝ}
    (hR₀ : 0 < R₀) (hRbd : 0 < R_bound)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ (Metric.ball 0 R₀))
    (hΨ0 : Ψ 0 = euc2ProdToEuc4 (z_pole, 0))
    (hT_bij : Function.Bijective (fderiv ℝ Ψ 0))
    (hL : s24cDet2D (euc4SndCLM.comp ((fderiv ℝ Ψ 0).comp s24cIncl1CLM)) ≠ 0) :
    let T := fderiv ℝ Ψ 0
    let M_u := euc4FstCLM.comp (T.comp s24cIncl1CLM)
    let C_u := euc4FstCLM.comp (T.comp s24cIncl2CLM)
    let L := euc4SndCLM.comp (T.comp s24cIncl1CLM)
    let C_v := euc4SndCLM.comp (T.comp s24cIncl2CLM)
    let K := C_u - M_u.comp ((s24cInv2D L).comp C_v)
    let Tinv := s24cBlockInv4D M_u L C_v K
    ∃ (l_min c_max : ℝ), 0 < l_min ∧ 0 < c_max ∧
      (∀ σ : Euc 2, ‖σ‖ = 1 → l_min ≤ ‖L σ‖) ∧
      ∀ {c_0 δ_w : ℝ}, 0 < c_0 → c_0 ≤ c_max →
        0 < δ_w → δ_w ≤ min c_0 (min (c_0 * l_min / (8 * (‖C_v‖ + 1)))
          (c_0 / (8 * (‖s24cInv2D L‖ * ‖C_v‖ + 1)))) →
        ∃ A : Cdx25B2RegularAnnulus Euc4,
          (∀ q : attachingRegion,
            A.F (handleToEuc4 q.1) =
              euc2ProdToEuc4 (z_pole + M_u (c_0 • q.1.1.1) + C_u (δ_w • q.1.2.1),
                L (c_0 • q.1.1.1) + C_v (δ_w • q.1.2.1))) ∧
          (∀ q : attachingRegion,
            A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              Ψ (euc2ProdToEuc4 (((3 / 2 : ℝ) * c_0) • q.1.1.1, δ_w • q.1.2.1))) ∧
          (∀ z ∈ cdx25B_annulus,
            (5 / 8 : ℝ) * c_0 * l_min ≤ ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧
            (3 / 4 : ℝ) * c_0 ≤ ‖s24cInv2D L (euc4ToEuc2Prod (A.F z)).2‖ ∧
            c_0 ≤ ‖(euc4ToEuc2Prod (Tinv (A.F z - Ψ 0))).1‖ ∧
            ‖A.F z - Ψ 0‖ < R_bound) := by
  intro T M_u C_u L C_v K Tinv
  have hK : s24cDet2D K ≠ 0 := s24c_schur_det_ne_zero hT_bij hL
  have hTinv_left : ∀ p : Euc4, Tinv (T p) = p := s24cBlockInv4D_leftInv hL hK
  -- Lower bound `c_T > 0` for `T` and `l_min > 0` for `L` on `S¹`:
  let c_T : ℝ := (‖Tinv‖ + 1)⁻¹
  have hcT0 : 0 < c_T := by dsimp only [c_T]; positivity
  have hT_coerc : ∀ p : Euc4, c_T * ‖p‖ ≤ ‖T p‖ := fun p => by
    have h1 : ‖p‖ ≤ (‖Tinv‖ + 1) * ‖T p‖ := by
      calc ‖p‖ = ‖Tinv (T p)‖ := by rw [hTinv_left p]
        _ ≤ ‖Tinv‖ * ‖T p‖ := Tinv.le_opNorm _
        _ ≤ (‖Tinv‖ + 1) * ‖T p‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    calc c_T * ‖p‖ ≤ c_T * ((‖Tinv‖ + 1) * ‖T p‖) := mul_le_mul_of_nonneg_left h1 hcT0.le
      _ = ‖T p‖ := by dsimp only [c_T]; rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hS1_cpt : IsCompact (Metric.sphere (0 : Euc 2) 1) := isCompact_sphere 0 1
  have hS1_ne : (Metric.sphere (0 : Euc 2) 1).Nonempty := ⟨s24cE0, by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖s24cE0‖ ^ 2 = 1 := by rw [s24c_euc2_norm_sq']; simp [s24cE0]
    nlinarith [norm_nonneg s24cE0]⟩
  obtain ⟨σ₀, hσ₀, hσ₀_min⟩ := hS1_cpt.exists_isMinOn hS1_ne L.continuous.norm.continuousOn
  set l_min := ‖L σ₀‖
  have hlmin0 : 0 < l_min := by
    have hne : L σ₀ ≠ 0 := by
      intro h0
      have hrec := s24cInv2D_leftInv hL σ₀
      rw [h0, map_zero] at hrec
      have hn := mem_sphere_zero_iff_norm.mp hσ₀
      rw [← hrec, norm_zero] at hn; norm_num at hn
    exact norm_pos_iff.mpr hne
  have hL_ge : ∀ σ : Euc 2, ‖σ‖ = 1 → l_min ≤ ‖L σ‖ := fun σ hσ =>
    hσ₀_min (mem_sphere_zero_iff_norm.mpr hσ)
  obtain ⟨M_τ, hMτ0, hMτ_bd⟩ := s24c_smoothTransition_deriv_bound
  let ε : ℝ := min 1 (min (c_T / (8 * (8 * M_τ + 1)))
    (min (l_min / 16) (1 / (32 * (‖s24cInv2D L‖ + 1) * (M_τ + 1)))))
  have hε0 : 0 < ε := lt_min one_pos (lt_min (div_pos hcT0 (by positivity))
    (lt_min (by positivity) (div_pos one_pos (by positivity))))
  -- Continuity of `fderiv ℝ Ψ` at `0` yields `r_ε ∈ (0, R₀)` where `‖fderiv ℝ R p‖ ≤ ε`:
  have hfd_cont : ContinuousAt (fderiv ℝ Ψ) 0 :=
    (hΨ_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₀))
  obtain ⟨r_raw, hrraw0, hrraw⟩ := Metric.continuousAt_iff.mp hfd_cont ε hε0
  let r_ε : ℝ := min R₀ r_raw
  have hrε0 : 0 < r_ε := lt_min hR₀ hrraw0
  let R : Euc4 → Euc4 := fun x => Ψ x - Ψ 0 - T x
  have hR0 : R 0 = 0 := by dsimp only [R]; rw [sub_self, map_zero, sub_zero]
  have hR_cd : ContDiffOn ℝ ∞ R (Metric.ball 0 r_ε) :=
    ((hΨ_cd.mono (Metric.ball_subset_ball (min_le_left _ _))).sub contDiffOn_const).sub T.contDiff.contDiffOn
  have hR_diff : ∀ x ∈ Metric.ball (0 : Euc4) r_ε, DifferentiableAt ℝ R x := fun x hx =>
    (hR_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hR_fderiv_eq : ∀ x ∈ Metric.ball (0 : Euc4) r_ε, fderiv ℝ R x = fderiv ℝ Ψ x - T := fun x hx => by
    have hΨ_da : DifferentiableAt ℝ Ψ x :=
      ((hΨ_cd.mono (Metric.ball_subset_ball (min_le_left _ _))).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun y => Ψ y - Ψ 0) (fderiv ℝ Ψ x) x := by
      simpa using hΨ_da.hasFDerivAt.sub (hasFDerivAt_const (Ψ 0) x)
    exact (h1.sub T.hasFDerivAt).fderiv
  have hR_fderiv_le : ∀ x ∈ Metric.ball (0 : Euc4) r_ε, ‖fderiv ℝ R x‖ ≤ ε := fun x hx => by
    rw [hR_fderiv_eq x hx]
    have hx_raw : dist x 0 < r_raw := (Metric.mem_ball.mp hx).trans_le (min_le_right _ _)
    have hlt := hrraw hx_raw
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hR_lip : ∀ x₁ ∈ Metric.ball (0 : Euc4) r_ε, ∀ x₂ ∈ Metric.ball (0 : Euc4) r_ε,
      ‖R x₁ - R x₂‖ ≤ ε * ‖x₁ - x₂‖ := fun x₁ hx₁ x₂ hx₂ =>
    (convex_ball (0 : Euc4) r_ε).norm_image_sub_le_of_norm_fderiv_le hR_diff hR_fderiv_le hx₂ hx₁
  have hR_norm_le : ∀ x ∈ Metric.ball (0 : Euc4) r_ε, ‖R x‖ ≤ ε * ‖x‖ := fun x hx => by
    have h := hR_lip x hx 0 (Metric.mem_ball_self hrε0)
    simpa [hR0] using h
  let c_max : ℝ := min (r_ε / 4) (R_bound / (8 * (‖T‖ + 1)))
  have hcmax0 : 0 < c_max := lt_min (by positivity) (div_pos hRbd (by positivity))
  refine ⟨l_min, c_max, hlmin0, hcmax0, hL_ge, fun {c_0 δ_w} hc0 hc0_le hδw0 hδw_le => ?_⟩
  have hδw_le_c0 : δ_w ≤ c_0 := hδw_le.trans (min_le_left _ _)
  let D : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((c_0 • euc4FstCLM).prod (δ_w • euc4SndCLM))
  have hD_apply : ∀ p : Euc4, D p = euc2ProdToEuc4 (c_0 • (euc4ToEuc2Prod p).1, δ_w • (euc4ToEuc2Prod p).2) :=
    fun _ => rfl
  have hD_norm_le : ∀ p ∈ s24cSpliceOpen, ‖D p‖ ≤ 4 * c_0 ∧ D p ∈ Metric.ball (0 : Euc4) r_ε := fun p hmem => by
    have hle : ‖D p‖ ≤ (31 / 20 : ℝ) * c_0 + (3 / 2 : ℝ) * δ_w := by
      rw [hD_apply]
      calc ‖euc2ProdToEuc4 (c_0 • (euc4ToEuc2Prod p).1, δ_w • (euc4ToEuc2Prod p).2)‖
          ≤ ‖c_0 • (euc4ToEuc2Prod p).1‖ + ‖δ_w • (euc4ToEuc2Prod p).2‖ := s24c_euc4_norm_le_add _ _
        _ = c_0 * ‖(euc4ToEuc2Prod p).1‖ + δ_w * ‖(euc4ToEuc2Prod p).2‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hc0.le, Real.norm_of_nonneg hδw0.le]
        _ ≤ c_0 * (31 / 20) + δ_w * (3 / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hmem.2.1.le hc0.le)
              (mul_le_mul_of_nonneg_left hmem.2.2.le hδw0.le)
        _ = (31 / 20) * c_0 + (3 / 2) * δ_w := by ring
    have h4 : ‖D p‖ < 4 * c_0 := by nlinarith [hle, hδw_le_c0, hc0]
    have hrε : 4 * c_0 ≤ r_ε := by linarith [hc0_le.trans (min_le_left _ _)]
    exact ⟨h4.le, Metric.mem_ball_zero_iff.mpr (lt_of_lt_of_le h4 hrε)⟩
  have hD_fst_le : ∀ p : Euc4, c_0 * ‖(euc4ToEuc2Prod p).1‖ ≤ ‖D p‖ := fun p => by
    have h1 := s24c_euc4_fst_norm_le (D p)
    rw [hD_apply, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hc0.le] at h1
    exact h1
  have hD_inj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h1 := congrArg (fun x : Euc4 => (euc4ToEuc2Prod x).1) hp
    have h2 := congrArg (fun x : Euc4 => (euc4ToEuc2Prod x).2) hp
    simp only [hD_apply, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    have h1' : c_0 • (euc4ToEuc2Prod p).1 = 0 := h1.trans (by ext i; fin_cases i <;> rfl)
    have h2' : δ_w • (euc4ToEuc2Prod p).2 = 0 := h2.trans (by ext i; fin_cases i <;> rfl)
    exact euc4ToEuc2Prod.injective (Prod.ext (smul_right_injective (Euc 2) hc0.ne' (h1'.trans (smul_zero _).symm))
      (smul_right_injective (Euc 2) hδw0.ne' (h2'.trans (smul_zero _).symm)))
  let sOf : Euc4 → ℝ := fun p => 2 * (‖(euc4ToEuc2Prod p).1‖ - 1)
  let τOf : Euc4 → ℝ := fun p => Real.smoothTransition (sOf p)
  let F : Euc4 → Euc4 := fun p => Ψ 0 + T (D p) + τOf p • R (D p)
  have hε_small : (8 * M_τ + 1) * ε ≤ c_T / 2 := by
    have h1 : ε ≤ c_T / (8 * (8 * M_τ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have hden : 0 < 8 * (8 * M_τ + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h1 hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at hmul
    nlinarith [hcT0, hMτ0]
  -- 1. `ContDiffOn ℝ ∞ F s24cSpliceOpen`:
  have hF_cd : ContDiffOn ℝ ∞ F s24cSpliceOpen := by
    intro p hmem
    apply ContDiffAt.contDiffWithinAt
    have hune : (euc4ToEuc2Prod p).1 ≠ 0 := norm_pos_iff.mp (by linarith [hmem.1])
    have hu_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) p :=
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
    have hs_cd : ContDiffAt ℝ ∞ sOf p := contDiffAt_const.mul ((hu_cd.norm ℝ hune).sub contDiffAt_const)
    have hτ_cd : ContDiffAt ℝ ∞ τOf p := Real.smoothTransition.contDiff.contDiffAt.comp p hs_cd
    have hRD_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => R (D q)) p :=
      (hR_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hD_norm_le p hmem).2)).comp p D.contDiff.contDiffAt
    exact (contDiffAt_const.add (T.comp D).contDiff.contDiffAt).add (hτ_cd.smul hRD_cd)
  -- 2. Global injectivity on `s24cSpliceOpen` (hence `cdx25B_annulus`):
  have hInj : Set.InjOn F cdx25B_annulus := fun p₁ hp₁ p₂ hp₂ hEq => by
    have hm₁ := s24cSpliceOpen_sub hp₁
    have hm₂ := s24cSpliceOpen_sub hp₂
    have hdiff_eq : T (D (p₁ - p₂)) = -(τOf p₁ • R (D p₁) - τOf p₂ • R (D p₂)) := by
      have hsub : F p₁ - F p₂ = 0 := sub_eq_zero.mpr hEq
      have hlin : F p₁ - F p₂ = T (D (p₁ - p₂)) + (τOf p₁ • R (D p₁) - τOf p₂ • R (D p₂)) := by
        dsimp only [F]; rw [map_sub, map_sub]; abel
      rw [hlin] at hsub
      exact eq_neg_of_add_eq_zero_left hsub
    have hτ_lip : |τOf p₁ - τOf p₂| ≤ 2 * M_τ * ‖(euc4ToEuc2Prod (p₁ - p₂)).1‖ := by
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := Real.smoothTransition) (C := M_τ)
        (fun x _ => (Real.smoothTransition.contDiff (n := ∞)).differentiable (by simp) x)
        (fun x _ => by simpa [Real.norm_eq_abs] using hMτ_bd x)
        convex_univ (mem_univ (sOf p₂)) (mem_univ (sOf p₁))
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      have hsdiff : |sOf p₁ - sOf p₂| ≤ 2 * ‖(euc4ToEuc2Prod (p₁ - p₂)).1‖ := by
        dsimp only [sOf]
        rw [show 2 * (‖(euc4ToEuc2Prod p₁).1‖ - 1) - 2 * (‖(euc4ToEuc2Prod p₂).1‖ - 1) =
          2 * (‖(euc4ToEuc2Prod p₁).1‖ - ‖(euc4ToEuc2Prod p₂).1‖) by ring, abs_mul, abs_of_pos two_pos]
        have htri : |‖(euc4ToEuc2Prod p₁).1‖ - ‖(euc4ToEuc2Prod p₂).1‖| ≤ ‖(euc4ToEuc2Prod (p₁ - p₂)).1‖ := by
          have hsub : (euc4ToEuc2Prod (p₁ - p₂)).1 = (euc4ToEuc2Prod p₁).1 - (euc4ToEuc2Prod p₂).1 := by
            change euc4FstCLM (p₁ - p₂) = euc4FstCLM p₁ - euc4FstCLM p₂; exact map_sub _ _ _
          rw [hsub]; exact abs_norm_sub_norm_le _ _
        linarith
      calc |τOf p₁ - τOf p₂| ≤ M_τ * |sOf p₁ - sOf p₂| := hmv
        _ ≤ M_τ * (2 * ‖(euc4ToEuc2Prod (p₁ - p₂)).1‖) := mul_le_mul_of_nonneg_left hsdiff hMτ0.le
        _ = 2 * M_τ * ‖(euc4ToEuc2Prod (p₁ - p₂)).1‖ := by ring
    have hG_bd : ‖τOf p₁ • R (D p₁) - τOf p₂ • R (D p₂)‖ ≤ (8 * M_τ + 1) * ε * ‖D (p₁ - p₂)‖ := by
      have hsplit : τOf p₁ • R (D p₁) - τOf p₂ • R (D p₂) =
          (τOf p₁ - τOf p₂) • R (D p₁) + τOf p₂ • (R (D p₁) - R (D p₂)) := by module
      rw [hsplit]
      have h1 : ‖(τOf p₁ - τOf p₂) • R (D p₁)‖ ≤ 8 * M_τ * ε * ‖D (p₁ - p₂)‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hR1 : ‖R (D p₁)‖ ≤ 4 * ε * c_0 := by
          calc ‖R (D p₁)‖ ≤ ε * ‖D p₁‖ := hR_norm_le _ (hD_norm_le p₁ hm₁).2
            _ ≤ ε * (4 * c_0) := mul_le_mul_of_nonneg_left (hD_norm_le p₁ hm₁).1 hε0.le
            _ = 4 * ε * c_0 := by ring
        calc |τOf p₁ - τOf p₂| * ‖R (D p₁)‖
            ≤ (2 * M_τ * ‖(euc4ToEuc2Prod (p₁ - p₂)).1‖) * (4 * ε * c_0) :=
              mul_le_mul hτ_lip hR1 (norm_nonneg _) (by positivity)
          _ = (8 * M_τ * ε) * (c_0 * ‖(euc4ToEuc2Prod (p₁ - p₂)).1‖) := by ring
          _ ≤ (8 * M_τ * ε) * ‖D (p₁ - p₂)‖ :=
              mul_le_mul_of_nonneg_left (hD_fst_le (p₁ - p₂)) (by positivity)
          _ = 8 * M_τ * ε * ‖D (p₁ - p₂)‖ := by ring
      have h2 : ‖τOf p₂ • (R (D p₁) - R (D p₂))‖ ≤ ε * ‖D (p₁ - p₂)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        have hRdiff : ‖R (D p₁) - R (D p₂)‖ ≤ ε * ‖D (p₁ - p₂)‖ := by
          rw [map_sub]; exact hR_lip _ (hD_norm_le p₁ hm₁).2 _ (hD_norm_le p₂ hm₂).2
        calc τOf p₂ * ‖R (D p₁) - R (D p₂)‖ ≤ 1 * (ε * ‖D (p₁ - p₂)‖) :=
              mul_le_mul (Real.smoothTransition.le_one _) hRdiff (norm_nonneg _) zero_le_one
          _ = ε * ‖D (p₁ - p₂)‖ := one_mul _
      calc ‖(τOf p₁ - τOf p₂) • R (D p₁) + τOf p₂ • (R (D p₁) - R (D p₂))‖
          ≤ ‖(τOf p₁ - τOf p₂) • R (D p₁)‖ + ‖τOf p₂ • (R (D p₁) - R (D p₂))‖ := norm_add_le _ _
        _ ≤ 8 * M_τ * ε * ‖D (p₁ - p₂)‖ + ε * ‖D (p₁ - p₂)‖ := add_le_add h1 h2
        _ = (8 * M_τ + 1) * ε * ‖D (p₁ - p₂)‖ := by ring
    have hnorm_eq : ‖T (D (p₁ - p₂))‖ = ‖τOf p₁ • R (D p₁) - τOf p₂ • R (D p₂)‖ := by
      rw [hdiff_eq, norm_neg]
    have hD0 : ‖D (p₁ - p₂)‖ = 0 := by
      have hlo := hT_coerc (D (p₁ - p₂))
      nlinarith [hlo, hnorm_eq, hG_bd, hε_small, hcT0, norm_nonneg (D (p₁ - p₂))]
    exact sub_eq_zero.mp (hD_inj ((norm_eq_zero.mp hD0).trans (map_zero D).symm))
  -- 3. Bijective `fderiv ℝ F p` on `s24cSpliceOpen`:
  have hBij : ∀ p ∈ s24cSpliceOpen, Function.Bijective (fderiv ℝ F p) := fun p hmem => by
    have hinj_fd : Function.Injective (fderiv ℝ F p) := by
      rw [injective_iff_map_eq_zero]
      intro d hd
      have hune : (euc4ToEuc2Prod p).1 ≠ 0 := norm_pos_iff.mp (by linarith [hmem.1])
      have hu_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) p :=
        (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
      have hunorm_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) p := hu_cd.norm ℝ hune
      have hs_cd : ContDiffAt ℝ ∞ sOf p := contDiffAt_const.mul (hunorm_cd.sub contDiffAt_const)
      have hτ_cd : ContDiffAt ℝ ∞ τOf p := Real.smoothTransition.contDiff.contDiffAt.comp p hs_cd
      have hfd_F : fderiv ℝ F p d =
          T (D d) + (fderiv ℝ τOf p d) • R (D p) + τOf p • (fderiv ℝ R (D p) (D d)) := by
        have hlin : HasFDerivAt (fun q : Euc4 => Ψ 0 + T (D q)) (T.comp D) p := by
          simpa using (hasFDerivAt_const (Ψ 0) p).add (T.comp D).hasFDerivAt
        have hRD_has : HasFDerivAt (fun q => R (D q)) ((fderiv ℝ R (D p)).comp D) p :=
          (hR_diff (D p) (hD_norm_le p hmem).2).hasFDerivAt.comp p D.hasFDerivAt
        have hsm_has := (hτ_cd.differentiableAt (by simp)).hasFDerivAt.smul hRD_has
        have htot := (hlin.add hsm_has).fderiv
        have hev := congrArg (fun L' : Euc4 →L[ℝ] Euc4 => L' d) htot
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply] at hev
        rw [hev]; abel
      have hfd_τ_bd : |fderiv ℝ τOf p d| ≤ 2 * M_τ * ‖(euc4ToEuc2Prod d).1‖ := by
        have hs_fd : HasFDerivAt sOf ((2 : ℝ) • fderiv ℝ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) p) p := by
          have hsub := (hunorm_cd.differentiableAt (by simp)).hasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) p)
          simpa using hsub.const_mul (2 : ℝ)
        have hτ_fd := ((Real.smoothTransition.contDiff (n := ∞)).differentiable (by simp) (sOf p)).hasDerivAt.comp_hasFDerivAt p hs_fd
        have hval := congrArg (fun L' : Euc4 →L[ℝ] ℝ => L' d) hτ_fd.fderiv
        have hnorm_comp : fderiv ℝ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) p d =
            fderiv ℝ (norm : Euc 2 → ℝ) (euc4ToEuc2Prod p).1 (euc4ToEuc2Prod d).1 := by
          change fderiv ℝ (norm ∘ euc4FstCLM) p d = _
          rw [fderiv_comp p ((contDiffAt_id.norm ℝ hune).differentiableAt (by simp)) euc4FstCLM.differentiableAt,
            ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]; rfl
        have hnorm_bd : |fderiv ℝ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) p d| ≤ ‖(euc4ToEuc2Prod d).1‖ := by
          rw [hnorm_comp, ← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (s24c_fderiv_norm_euc2_le_one hune))
        rw [hval]
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        calc |deriv Real.smoothTransition (sOf p)| * (2 * |fderiv ℝ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) p d|)
            ≤ M_τ * (2 * ‖(euc4ToEuc2Prod d).1‖) :=
              mul_le_mul (hMτ_bd _) (mul_le_mul_of_nonneg_left hnorm_bd two_pos.le) (by positivity) hMτ0.le
          _ = 2 * M_τ * ‖(euc4ToEuc2Prod d).1‖ := by ring
      have hterm1 : ‖(fderiv ℝ τOf p d) • R (D p)‖ ≤ 8 * M_τ * ε * ‖D d‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hRp : ‖R (D p)‖ ≤ 4 * ε * c_0 := by
          calc ‖R (D p)‖ ≤ ε * ‖D p‖ := hR_norm_le _ (hD_norm_le p hmem).2
            _ ≤ ε * (4 * c_0) := mul_le_mul_of_nonneg_left (hD_norm_le p hmem).1 hε0.le
            _ = 4 * ε * c_0 := by ring
        calc |fderiv ℝ τOf p d| * ‖R (D p)‖
            ≤ (2 * M_τ * ‖(euc4ToEuc2Prod d).1‖) * (4 * ε * c_0) :=
              mul_le_mul hfd_τ_bd hRp (norm_nonneg _) (by positivity)
          _ = (8 * M_τ * ε) * (c_0 * ‖(euc4ToEuc2Prod d).1‖) := by ring
          _ ≤ (8 * M_τ * ε) * ‖D d‖ := mul_le_mul_of_nonneg_left (hD_fst_le d) (by positivity)
          _ = 8 * M_τ * ε * ‖D d‖ := by ring
      have hterm2 : ‖τOf p • (fderiv ℝ R (D p) (D d))‖ ≤ ε * ‖D d‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        have h1 : ‖fderiv ℝ R (D p) (D d)‖ ≤ ε * ‖D d‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hR_fderiv_le _ (hD_norm_le p hmem).2) (norm_nonneg _))
        calc τOf p * ‖fderiv ℝ R (D p) (D d)‖ ≤ 1 * (ε * ‖D d‖) :=
              mul_le_mul (Real.smoothTransition.le_one _) h1 (norm_nonneg _) zero_le_one
          _ = ε * ‖D d‖ := one_mul _
      have hT_eq : T (D d) = -((fderiv ℝ τOf p d) • R (D p) + τOf p • (fderiv ℝ R (D p) (D d))) := by
        rw [hd] at hfd_F
        exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hfd_F.symm)
      have hTd_le : ‖T (D d)‖ ≤ (8 * M_τ + 1) * ε * ‖D d‖ := by
        rw [hT_eq, norm_neg]
        calc _ ≤ ‖(fderiv ℝ τOf p d) • R (D p)‖ + ‖τOf p • (fderiv ℝ R (D p) (D d))‖ := norm_add_le _ _
          _ ≤ 8 * M_τ * ε * ‖D d‖ + ε * ‖D d‖ := add_le_add hterm1 hterm2
          _ = (8 * M_τ + 1) * ε * ‖D d‖ := by ring
      have hD0 : ‖D d‖ = 0 := by nlinarith [hT_coerc (D d), hTd_le, hε_small, hcT0, norm_nonneg (D d)]
      exact hD_inj ((norm_eq_zero.mp hD0).trans (map_zero D).symm)
    exact ⟨hinj_fd, LinearMap.injective_iff_surjective.mp hinj_fd⟩
  refine ⟨{
    U := s24cSpliceOpen
    F := F
    hU := s24cSpliceOpen_isOpen
    hSub := s24cSpliceOpen_sub
    hcd := contMDiffOn_iff_contDiffOn.mpr hF_cd
    hbij := fun p hp => by simpa [chartAt, Function.comp_def] using hBij p hp
    hinj := hInj }, ?_, ?_, ?_⟩
  · intro q
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hτ0 : τOf (handleToEuc4 q.1) = 0 := by
      dsimp only [τOf, sOf, handleToEuc4]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq1, sub_self, mul_zero]
      exact Real.smoothTransition.zero_of_nonpos le_rfl
    dsimp only [F]
    rw [hτ0, zero_smul, add_zero, hΨ0, hD_apply]
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [s24c_clm4_block_decomp T]
    apply euc4ToEuc2Prod.injective
    ext i <;> fin_cases i <;>
      simp [euc4ToEuc2Prod, euc2ProdToEuc4, M_u, C_u, L, C_v, euc4FstCLM, euc4SndCLM] <;> ring
  · intro q
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hτ1 : τOf (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = 1 := by
      dsimp only [τOf, sOf]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num), hq1]
      exact Real.smoothTransition.one_of_one_le (by norm_num)
    dsimp only [F]
    rw [hτ1, one_smul]
    have hsum : ∀ x : Euc4, Ψ 0 + T x + R x = Ψ x := fun x => by dsimp only [R]; abel
    rw [hsum, hD_apply, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_comm c_0 (3 / 2 : ℝ)]
  · intro z hz
    have hmem := s24cSpliceOpen_sub hz
    have hupos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    set σ : Euc 2 := ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1
    have hσ1 : ‖σ‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne']
    have hRz : ‖R (D z)‖ ≤ 4 * ε * c_0 := by
      calc ‖R (D z)‖ ≤ ε * ‖D z‖ := hR_norm_le _ (hD_norm_le z hmem).2
        _ ≤ ε * (4 * c_0) := mul_le_mul_of_nonneg_left (hD_norm_le z hmem).1 hε0.le
        _ = 4 * ε * c_0 := by ring
    have hFz_sub : F z - Ψ 0 = T (D z) + τOf z • R (D z) := by dsimp only [F]; abel
    have hFz_snd : (euc4ToEuc2Prod (F z)).2 =
        L (c_0 • (euc4ToEuc2Prod z).1) + C_v (δ_w • (euc4ToEuc2Prod z).2) +
          τOf z • (euc4ToEuc2Prod (R (D z))).2 := by
      have h1 : (euc4ToEuc2Prod (F z)).2 = (euc4ToEuc2Prod (F z - Ψ 0)).2 := by
        change euc4SndCLM (F z) = euc4SndCLM (F z - Ψ 0)
        rw [map_sub, hΨ0]
        simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, hFz_sub]
      change euc4SndCLM (T (D z) + τOf z • R (D z)) = _
      rw [map_add, map_smul, hD_apply, s24c_clm4_block_decomp T]
      simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, L, C_v]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `(5/8) * c_0 * l_min ≤ ‖(F z).2‖`
      have hLu : c_0 * l_min ≤ ‖L (c_0 • (euc4ToEuc2Prod z).1)‖ := by
        have hu_eq : c_0 • (euc4ToEuc2Prod z).1 = (c_0 * ‖(euc4ToEuc2Prod z).1‖) • σ := by
          dsimp only [σ]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hupos.ne', mul_one]
        rw [hu_eq, map_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hc0.le hupos.le)]
        calc c_0 * l_min = (c_0 * 1) * l_min := by ring
          _ ≤ (c_0 * ‖(euc4ToEuc2Prod z).1‖) * ‖L σ‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hz.1 hc0.le) (hL_ge σ hσ1) hlmin0.le (by positivity)
      have hCv : ‖C_v (δ_w • (euc4ToEuc2Prod z).2)‖ ≤ (1 / 8 : ℝ) * c_0 * l_min := by
        have hδ1 : δ_w ≤ c_0 * l_min / (8 * (‖C_v‖ + 1)) :=
          (hδw_le.trans (min_le_right _ _)).trans (min_le_left _ _)
        have hden : 0 < 8 * (‖C_v‖ + 1) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hδ1 hden.le
        rw [div_mul_cancel₀ _ hden.ne'] at hmul
        rw [map_smul, norm_smul, Real.norm_of_nonneg hδw0.le]
        have hcw : ‖C_v (euc4ToEuc2Prod z).2‖ ≤ ‖C_v‖ + 1 := by
          have := (C_v.le_opNorm (euc4ToEuc2Prod z).2).trans (mul_le_of_le_one_right (norm_nonneg _) hz.2.2)
          linarith
        have := mul_le_mul_of_nonneg_left hcw hδw0.le
        linarith
      have hR2 : ‖τOf z • (euc4ToEuc2Prod (R (D z))).2‖ ≤ (1 / 4 : ℝ) * c_0 * l_min := by
        rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        have hεl : ε ≤ l_min / 16 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
        calc τOf z * ‖(euc4ToEuc2Prod (R (D z))).2‖ ≤ 1 * ‖R (D z)‖ :=
              mul_le_mul (Real.smoothTransition.le_one _) (s24c_euc4_snd_norm_le _) (norm_nonneg _) zero_le_one
          _ ≤ 4 * ε * c_0 := by rw [one_mul]; exact hRz
          _ ≤ 4 * (l_min / 16) * c_0 := by nlinarith [hεl, hc0]
          _ = (1 / 4 : ℝ) * c_0 * l_min := by ring
      rw [hFz_snd]
      have htri := norm_sub_norm_le (L (c_0 • (euc4ToEuc2Prod z).1))
        (-(C_v (δ_w • (euc4ToEuc2Prod z).2) + τOf z • (euc4ToEuc2Prod (R (D z))).2))
      rw [sub_neg_eq_add, norm_neg, ← add_assoc] at htri
      have hsum := norm_add_le (C_v (δ_w • (euc4ToEuc2Prod z).2)) (τOf z • (euc4ToEuc2Prod (R (D z))).2)
      linarith
    · -- `(3/4) * c_0 ≤ ‖L⁻¹ (F z).2‖`
      rw [hFz_snd, map_add, map_add, map_smul, s24cInv2D_leftInv hL]
      have hcu : c_0 ≤ ‖c_0 • (euc4ToEuc2Prod z).1‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc0.le]; nlinarith [hz.1, hc0]
      have hLCv : ‖s24cInv2D L (C_v (δ_w • (euc4ToEuc2Prod z).2))‖ ≤ (1 / 8 : ℝ) * c_0 := by
        have hδ2 : δ_w ≤ c_0 / (8 * (‖s24cInv2D L‖ * ‖C_v‖ + 1)) :=
          (hδw_le.trans (min_le_right _ _)).trans (min_le_right _ _)
        have hden : 0 < 8 * (‖s24cInv2D L‖ * ‖C_v‖ + 1) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hδ2 hden.le
        rw [div_mul_cancel₀ _ hden.ne'] at hmul
        rw [map_smul, map_smul, norm_smul, Real.norm_of_nonneg hδw0.le]
        have hbd : ‖s24cInv2D L (C_v (euc4ToEuc2Prod z).2)‖ ≤ ‖s24cInv2D L‖ * ‖C_v‖ + 1 := by
          have h1 := ((s24cInv2D L).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((C_v.le_opNorm _).trans
              (mul_le_of_le_one_right (norm_nonneg _) hz.2.2)) (norm_nonneg _))
          linarith
        have := mul_le_mul_of_nonneg_left hbd hδw0.le
        linarith
      have hLR : ‖τOf z • s24cInv2D L (euc4ToEuc2Prod (R (D z))).2‖ ≤ (1 / 8 : ℝ) * c_0 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        have hε2 : ε ≤ 1 / (32 * (‖s24cInv2D L‖ + 1) * (M_τ + 1)) :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
        have hden : 0 < 32 * (‖s24cInv2D L‖ + 1) * (M_τ + 1) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hε2 hden.le
        rw [div_mul_cancel₀ _ hden.ne'] at hmul
        have hεL : 4 * ε * ‖s24cInv2D L‖ ≤ 1 / 8 := by nlinarith [hmul, hε0, hMτ0, norm_nonneg (s24cInv2D L)]
        calc τOf z * ‖s24cInv2D L (euc4ToEuc2Prod (R (D z))).2‖
            ≤ 1 * (‖s24cInv2D L‖ * ‖R (D z)‖) :=
              mul_le_mul (Real.smoothTransition.le_one _)
                (((s24cInv2D L).le_opNorm _).trans (mul_le_mul_of_nonneg_left (s24c_euc4_snd_norm_le _) (norm_nonneg _)))
                (norm_nonneg _) zero_le_one
          _ ≤ ‖s24cInv2D L‖ * (4 * ε * c_0) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hRz (norm_nonneg _)
          _ = (4 * ε * ‖s24cInv2D L‖) * c_0 := by ring
          _ ≤ (1 / 8 : ℝ) * c_0 := mul_le_mul_of_nonneg_right hεL hc0.le
      have htri := norm_sub_norm_le (c_0 • (euc4ToEuc2Prod z).1)
        (-(s24cInv2D L (C_v (δ_w • (euc4ToEuc2Prod z).2)) + τOf z • s24cInv2D L (euc4ToEuc2Prod (R (D z))).2))
      rw [sub_neg_eq_add, norm_neg, ← add_assoc] at htri
      have hsum := norm_add_le (s24cInv2D L (C_v (δ_w • (euc4ToEuc2Prod z).2)))
        (τOf z • s24cInv2D L (euc4ToEuc2Prod (R (D z))).2)
      linarith
    · -- `c_0 ≤ ‖(Tinv (F z - Ψ 0)).1‖`
      rw [hFz_sub, map_add, map_smul, hTinv_left (D z)]
      change c_0 ≤ ‖euc4FstCLM (D z + τOf z • Tinv (R (D z)))‖
      rw [map_add, map_smul, hD_apply]
      have hfst : euc4FstCLM (euc2ProdToEuc4 (c_0 • (euc4ToEuc2Prod z).1, δ_w • (euc4ToEuc2Prod z).2)) =
          c_0 • (euc4ToEuc2Prod z).1 := by simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hfst]
      have hs0 : 0 ≤ sOf z := by dsimp only [sOf]; linarith [hz.1]
      have hcu_eq : ‖c_0 • (euc4ToEuc2Prod z).1‖ = c_0 + (c_0 / 2) * sOf z := by
        rw [norm_smul, Real.norm_of_nonneg hc0.le]; dsimp only [sOf]; ring
      have hτ_le_s : τOf z ≤ M_τ * sOf z := by
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
          (f := Real.smoothTransition) (C := M_τ)
          (fun x _ => (Real.smoothTransition.contDiff (n := ∞)).differentiable (by simp) x)
          (fun x _ => by simpa [Real.norm_eq_abs] using hMτ_bd x)
          convex_univ (mem_univ (0 : ℝ)) (mem_univ (sOf z))
        rw [Real.smoothTransition.zero_of_nonpos le_rfl, sub_zero, sub_zero,
          Real.norm_of_nonneg (Real.smoothTransition.nonneg _), Real.norm_of_nonneg hs0] at hmv
        exact hmv
      have hcoeff : 4 * M_τ * ‖Tinv‖ * ε ≤ 1 / 2 := by
        have h1 : 8 * M_τ * ε ≤ c_T / 2 := by nlinarith [hε_small, hε0]
        have h2 : ‖Tinv‖ * c_T ≤ 1 := by
          dsimp only [c_T]
          have hpos : 0 < ‖Tinv‖ + 1 := by positivity
          calc ‖Tinv‖ * (‖Tinv‖ + 1)⁻¹ ≤ (‖Tinv‖ + 1) * (‖Tinv‖ + 1)⁻¹ :=
                mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
            _ = 1 := mul_inv_cancel₀ hpos.ne'
        nlinarith [h1, h2, norm_nonneg Tinv, hcT0]
      have hrem : ‖τOf z • euc4FstCLM (Tinv (R (D z)))‖ ≤ (c_0 / 2) * sOf z := by
        rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        have hTR : ‖euc4FstCLM (Tinv (R (D z)))‖ ≤ ‖Tinv‖ * (4 * ε * c_0) := by
          calc ‖euc4FstCLM (Tinv (R (D z)))‖ ≤ ‖Tinv (R (D z))‖ := s24c_euc4_fst_norm_le _
            _ ≤ ‖Tinv‖ * ‖R (D z)‖ := Tinv.le_opNorm _
            _ ≤ ‖Tinv‖ * (4 * ε * c_0) := mul_le_mul_of_nonneg_left hRz (norm_nonneg _)
        calc τOf z * ‖euc4FstCLM (Tinv (R (D z)))‖
            ≤ (M_τ * sOf z) * (‖Tinv‖ * (4 * ε * c_0)) :=
              mul_le_mul hτ_le_s hTR (norm_nonneg _) (by positivity)
          _ = (4 * M_τ * ‖Tinv‖ * ε) * c_0 * sOf z := by ring
          _ ≤ (1 / 2 : ℝ) * c_0 * sOf z :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hc0.le) hs0
          _ = (c_0 / 2) * sOf z := by ring
      have htri := norm_sub_norm_le (c_0 • (euc4ToEuc2Prod z).1) (-(τOf z • euc4FstCLM (Tinv (R (D z)))))
      rw [sub_neg_eq_add, norm_neg, hcu_eq] at htri
      linarith
    · -- `‖F z - Ψ 0‖ < R_bound`
      rw [hFz_sub]
      have h1 : ‖T (D z)‖ ≤ ‖T‖ * (4 * c_0) :=
        (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hD_norm_le z hmem).1 (norm_nonneg _))
      have h2 : ‖τOf z • R (D z)‖ ≤ 4 * c_0 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        have hε1 : ε ≤ 1 := min_le_left _ _
        calc τOf z * ‖R (D z)‖ ≤ 1 * (4 * ε * c_0) :=
              mul_le_mul (Real.smoothTransition.le_one _) hRz (norm_nonneg _) zero_le_one
          _ ≤ 4 * c_0 := by nlinarith [hε1, hc0]
      have hcb : c_0 ≤ R_bound / (8 * (‖T‖ + 1)) := hc0_le.trans (min_le_right _ _)
      have hden : 0 < 8 * (‖T‖ + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hcb hden.le
      rw [div_mul_cancel₀ _ hden.ne'] at hmul
      have htri := norm_add_le (T (D z)) (τOf z • R (D z))
      linarith

end TaylorSplice

/-! ## Section 2: Full 4-Step Zero-ODE Euclidean Pole-to-Transverse-Donor Bridge -/

section FullPoleToDonorBridge

/-- Precompose any `Cdx25B2RegularAnnulus Euc4` with the isometric 2-bit reflection involution
`(u, w) ↦ (s24cReflYCLM flipV u, s24cReflYCLM flipW w)`. -/
def s24c_precomp_refl_annulus (A : Cdx25B2RegularAnnulus Euc4) (flipV flipW : Bool) :
    Cdx25B2RegularAnnulus Euc4 := by
  let Refl : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp
      (((s24cReflYCLM flipV).comp euc4FstCLM).prod ((s24cReflYCLM flipW).comp euc4SndCLM))
  have hRefl_invol : ∀ z : Euc4, Refl (Refl z) = z := fun z => by
    dsimp only [Refl]
    apply euc4ToEuc2Prod.injective
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      euc2ProdToEuc4CLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, s24cReflYCLM_invol]
  have hRefl_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ Refl z) := fun z => by
    rw [Refl.fderiv]
    refine ⟨fun x y h => by rw [← hRefl_invol x, h, hRefl_invol y],
      fun y => ⟨Refl y, hRefl_invol y⟩⟩
  have hRefl_mem : ∀ z ∈ cdx25B_annulus, Refl z ∈ cdx25B_annulus := fun z hz => by
    have h1 : ‖(euc4ToEuc2Prod (Refl z)).1‖ = ‖(euc4ToEuc2Prod z).1‖ := by
      change ‖s24cReflYCLM flipV (euc4ToEuc2Prod z).1‖ = _; exact s24cReflYCLM_norm _ _
    have h2 : ‖(euc4ToEuc2Prod (Refl z)).2‖ = ‖(euc4ToEuc2Prod z).2‖ := by
      change ‖s24cReflYCLM flipW (euc4ToEuc2Prod z).2‖ = _; exact s24cReflYCLM_norm _ _
    exact ⟨h1.symm ▸ hz.1, h1.symm ▸ hz.2.1, h2.symm ▸ hz.2.2⟩
  have hPre := cdx25B2_precomp_regular isOpen_univ A.hU A.hcd A.hbij
    Refl.contDiff.contDiffOn (fun z _ => hRefl_bij z)
  exact {
    U := Set.univ ∩ Refl ⁻¹' A.U
    F := A.F ∘ Refl
    hU := hPre.1
    hSub := fun z hz => ⟨trivial, A.hSub (hRefl_mem z hz)⟩
    hcd := hPre.2.1
    hbij := hPre.2.2
    hinj := fun z₁ hz₁ z₂ hz₂ hEq => by
      have h := A.hinj (hRefl_mem z₁ hz₁) (hRefl_mem z₂ hz₂) hEq
      rw [← hRefl_invol z₁, h, hRefl_invol z₂] }

/-- **Full 4-Step Zero-ODE Pole-to-Transverse-Donor Bridge (`s24c_euc_pole_to_transverse_donor_annulus`)**:
For ANY smooth transverse chart `Ψ : Euc4 → Euc4` at `Ψ 0 = (z_pole, 0)` with bijective `fderiv ℝ Ψ 0`
and invertible transverse `(2, 1)` block `L`:
Produces explicit orientation signs `flipV, flipW : Bool` and radius ceiling `c_max > 0`, `l_min > 0`
such that for ANY `c_0 ∈ (0, c_max]` and ANY flat vertical meridian cylinder parameters
`0 < R_floor < R_hi < (5 / 11) * c_0 * min l_min (1 / (2 * (‖L⁻¹‖ + 1)))` and small `ρ_pole, δ_w`,
there exists ONE joined `Cdx25B2RegularAnnulus Euc4` connecting
- `‖u‖ = 1`: `(z_pole + ρ_pole • w, R_hi • σ)` (ZERO reflections on the inner cylinder!)
- `‖u‖ = 3/2`: `Ψ (euc2ProdToEuc4 (((3 / 2) * c_0) • s24cReflYCLM flipV σ, δ_w • s24cReflYCLM flipW w))`
completely inside `Metric.ball (euc2ProdToEuc4 (z_pole, 0)) R_bound ∩ {y | R_floor < ‖(euc4ToEuc2Prod y).2‖}`! -/
theorem s24c_euc_pole_to_transverse_donor_annulus
    (z_pole : Euc 2) {Ψ : Euc4 → Euc4} {R₀ R_bound : ℝ}
    (hR₀ : 0 < R₀) (hRbd : 0 < R_bound)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ (Metric.ball 0 R₀))
    (hΨ0 : Ψ 0 = euc2ProdToEuc4 (z_pole, 0))
    (hT_bij : Function.Bijective (fderiv ℝ Ψ 0))
    (hL : s24cDet2D (euc4SndCLM.comp ((fderiv ℝ Ψ 0).comp s24cIncl1CLM)) ≠ 0) :
    ∃ (flipV flipW : Bool) (c_max R_cap_scale : ℝ),
      0 < c_max ∧ 0 < R_cap_scale ∧
      ∀ {c_0 : ℝ}, 0 < c_0 → c_0 ≤ c_max →
        ∃ (δ_max : ℝ), 0 < δ_max ∧
        ∀ {R_floor R_hi ρ_pole δ_w : ℝ},
          0 < R_floor → R_floor < R_hi → R_hi < c_0 * R_cap_scale →
          0 < ρ_pole → 0 < δ_w → δ_w ≤ δ_max → ρ_pole ≤ δ_max →
          (1 / 10 : ℝ) * |δ_w - ρ_pole| < min ρ_pole δ_w →
          ∃ A : Cdx25B2RegularAnnulus Euc4,
            (∀ q : attachingRegion,
              A.F (handleToEuc4 q.1) = euc2ProdToEuc4 (z_pole + ρ_pole • q.1.2.1, R_hi • q.1.1.1)) ∧
            (∀ q : attachingRegion,
              A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                Ψ (euc2ProdToEuc4 (((3 / 2 : ℝ) * c_0) • s24cReflYCLM flipV q.1.1.1,
                  δ_w • s24cReflYCLM flipW q.1.2.1))) ∧
            (∀ z ∈ cdx25B_annulus,
              R_floor < ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧
              A.F z ∈ Metric.ball (euc2ProdToEuc4 (z_pole, 0)) R_bound) := by
  let T₀ := fderiv ℝ Ψ 0
  let M_u₀ := euc4FstCLM.comp (T₀.comp s24cIncl1CLM)
  let C_u₀ := euc4FstCLM.comp (T₀.comp s24cIncl2CLM)
  let L₀ := euc4SndCLM.comp (T₀.comp s24cIncl1CLM)
  let C_v₀ := euc4SndCLM.comp (T₀.comp s24cIncl2CLM)
  let K₀ := C_u₀ - M_u₀.comp ((s24cInv2D L₀).comp C_v₀)
  have hK₀ : s24cDet2D K₀ ≠ 0 := s24c_schur_det_ne_zero hT_bij hL
  have hL₀_bij : Function.Bijective L₀ :=
    ⟨fun x y h => by rw [← s24cInv2D_leftInv hL x, h, s24cInv2D_leftInv hL y],
     fun y => ⟨s24cInv2D L₀ y, s24cInv2D_rightInv hL y⟩⟩
  have hK₀_bij : Function.Bijective K₀ :=
    ⟨fun x y h => by rw [← s24cInv2D_leftInv hK₀ x, h, s24cInv2D_leftInv hK₀ y],
     fun y => ⟨s24cInv2D K₀ y, s24cInv2D_rightInv hK₀ y⟩⟩
  obtain ⟨flipV, hL_pos⟩ := s24c_gl2_sign_and_pos hL₀_bij
  obtain ⟨flipW, hK_pos⟩ := s24c_gl2_sign_and_pos hK₀_bij
  -- Precompose `Ψ` with the isometric reflection `Refl(u, w) = (s24cReflYCLM flipV u, s24cReflYCLM flipW w)`:
  let Refl : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp
      (((s24cReflYCLM flipV).comp euc4FstCLM).prod ((s24cReflYCLM flipW).comp euc4SndCLM))
  have hRefl_norm : ∀ p : Euc4, ‖Refl p‖ = ‖p‖ := fun p => by
    have hsq : ‖Refl p‖ ^ 2 = ‖p‖ ^ 2 := by
      have h1 : ‖Refl p‖ ^ 2 = ‖s24cReflYCLM flipV (euc4ToEuc2Prod p).1‖ ^ 2 +
          ‖s24cReflYCLM flipW (euc4ToEuc2Prod p).2‖ ^ 2 := s24c_euc4_norm_sq_prod _ _
      have h2 : ‖p‖ ^ 2 = ‖(euc4ToEuc2Prod p).1‖ ^ 2 + ‖(euc4ToEuc2Prod p).2‖ ^ 2 := by
        have h := s24c_euc4_norm_sq_prod (euc4ToEuc2Prod p).1 (euc4ToEuc2Prod p).2
        rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h
      rw [h1, h2, s24cReflYCLM_norm, s24cReflYCLM_norm]
    nlinarith [norm_nonneg (Refl p), norm_nonneg p]
  have hRefl_invol : ∀ p : Euc4, Refl (Refl p) = p := fun p => by
    dsimp only [Refl]
    apply euc4ToEuc2Prod.injective
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      euc2ProdToEuc4CLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, s24cReflYCLM_invol]
  let Ψ' : Euc4 → Euc4 := Ψ ∘ Refl
  have hΨ'_cd : ContDiffOn ℝ ∞ Ψ' (Metric.ball 0 R₀) :=
    hΨ_cd.comp Refl.contDiff.contDiffOn fun p hp => by
      simpa [Metric.mem_ball_zero_iff, hRefl_norm] using hp
  have hΨ'0 : Ψ' 0 = euc2ProdToEuc4 (z_pole, 0) := by
    change Ψ (Refl 0) = _; rw [map_zero]; exact hΨ0
  have hT'_eq : fderiv ℝ Ψ' 0 = T₀.comp Refl := by
    have hΨ_da : DifferentiableAt ℝ Ψ 0 :=
      (hΨ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₀))).differentiableAt (by simp)
    change fderiv ℝ (Ψ ∘ Refl) 0 = _
    rw [fderiv_comp 0 (by simpa [map_zero] using hΨ_da) Refl.differentiableAt, map_zero, Refl.fderiv]
  have hT'_bij : Function.Bijective (fderiv ℝ Ψ' 0) := by
    rw [hT'_eq]
    exact hT_bij.comp ⟨fun x y h => by rw [← hRefl_invol x, h, hRefl_invol y],
      fun y => ⟨Refl y, hRefl_invol y⟩⟩
  let T := fderiv ℝ Ψ' 0
  let M_u := euc4FstCLM.comp (T.comp s24cIncl1CLM)
  let C_u := euc4FstCLM.comp (T.comp s24cIncl2CLM)
  let L := euc4SndCLM.comp (T.comp s24cIncl1CLM)
  let C_v := euc4SndCLM.comp (T.comp s24cIncl2CLM)
  let K := C_u - M_u.comp ((s24cInv2D L).comp C_v)
  have hL_eq : L = L₀.comp (s24cReflYCLM flipV) := by
    ext u i
    change (euc4SndCLM (fderiv ℝ Ψ' 0 (s24cIncl1CLM u))) i = _
    rw [hT'_eq]
    have hR1 : Refl (s24cIncl1CLM u) = s24cIncl1CLM (s24cReflYCLM flipV u) := by
      dsimp only [Refl, s24cIncl1CLM]
      simp [euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    simp [L₀, hR1]
  have hK_eq : K = K₀.comp (s24cReflYCLM flipW) := by
    have hMu : M_u = M_u₀.comp (s24cReflYCLM flipV) := by
      ext u i; change (euc4FstCLM (fderiv ℝ Ψ' 0 (s24cIncl1CLM u))) i = _; rw [hT'_eq]
      have hR1 : Refl (s24cIncl1CLM u) = s24cIncl1CLM (s24cReflYCLM flipV u) := by
        dsimp only [Refl, s24cIncl1CLM]
        simp [euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      simp [M_u₀, hR1]
    have hCu : C_u = C_u₀.comp (s24cReflYCLM flipW) := by
      ext w i; change (euc4FstCLM (fderiv ℝ Ψ' 0 (s24cIncl2CLM w))) i = _; rw [hT'_eq]
      have hR2 : Refl (s24cIncl2CLM w) = s24cIncl2CLM (s24cReflYCLM flipW w) := by
        dsimp only [Refl, s24cIncl2CLM]
        simp [euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      simp [C_u₀, hR2]
    have hCv : C_v = C_v₀.comp (s24cReflYCLM flipW) := by
      ext w i; change (euc4SndCLM (fderiv ℝ Ψ' 0 (s24cIncl2CLM w))) i = _; rw [hT'_eq]
      have hR2 : Refl (s24cIncl2CLM w) = s24cIncl2CLM (s24cReflYCLM flipW w) := by
        dsimp only [Refl, s24cIncl2CLM]
        simp [euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      simp [C_v₀, hR2]
    have hLdet_pos : 0 < s24cDet2D L := by rw [hL_eq]; exact hL_pos
    have hLinv_eq : ∀ v : Euc 2, s24cReflYCLM flipV (s24cInv2D L v) = s24cInv2D L₀ v := fun v => by
      have hL0v : L₀ (s24cReflYCLM flipV (s24cInv2D L v)) = v := by
        have := s24cInv2D_rightInv hLdet_pos.ne' v
        rwa [hL_eq, ContinuousLinearMap.comp_apply] at this
      have := congrArg (s24cInv2D L₀) hL0v
      rwa [s24cInv2D_leftInv hL] at this
    ext w i
    dsimp only [K, K₀]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, hMu, hCu, hCv]
    rw [hLinv_eq]
  have hL_det_pos : 0 < s24cDet2D L := hL_eq ▸ hL_pos
  have hK_det_pos : 0 < s24cDet2D K := hK_eq ▸ hK_pos
  -- Step 4 (`s24c_nonlinear_taylor_splice4D`) on `Ψ'`:
  obtain ⟨l_min, c_max4, hlmin0, hcmax4_0, hL_ge, hStep4⟩ :=
    s24c_nonlinear_taylor_splice4D z_pole hR₀ hRbd hΨ'_cd hΨ'0 hT'_bij hL_det_pos.ne'
  -- Step 1 (`s24c_linearBlock_step1_annulus`):
  obtain ⟨C_K, hCK0, hStep1⟩ := s24c_linearBlock_step1_annulus z_pole hL_det_pos hK_det_pos
  let c_max : ℝ := min c_max4 (R_bound / (4 * (‖M_u‖ + ‖L‖ + 1)))
  have hcmax0 : 0 < c_max := lt_min hcmax4_0 (div_pos hRbd (by positivity))
  let R_cap_scale : ℝ := min (l_min / 6) (1 / (8 * (‖s24cInv2D L‖ + 1)))
  have hRcs0 : 0 < R_cap_scale := lt_min (by positivity) (div_pos one_pos (by positivity))
  refine ⟨flipV, flipW, c_max, R_cap_scale, hcmax0, hRcs0, fun {c_0} hc0 hc0_le => ?_⟩
  have hRmid_cap_lt_L : ∀ σ : Euc 2, ‖σ‖ = 1 → (2 * c_0 * R_cap_scale) < ‖L ((c_0 / 2) • σ)‖ := fun σ hσ => by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by linarith)]
    have h1 : R_cap_scale ≤ l_min / 6 := min_le_left _ _
    have h2 := hL_ge σ hσ
    nlinarith [hc0, hlmin0]
  -- Pick uniform `δ_max` valid for Step 1, Step 2, Step 3, and Step 4 simultaneously:
  have hStep3_base := s24c_linearBlock_step3_annulus z_pole hL_det_pos.ne' hK_det_pos.ne' hc0
    (2 * c_0 * R_cap_scale) hRmid_cap_lt_L
  obtain ⟨δ_max3, hδmax3_0, hStep3_fn⟩ := hStep3_base
  let B_x : ℝ := ‖K‖ + ‖M_u‖ * ‖s24cInv2D L‖ * ‖C_v‖ + ‖C_v‖ + C_K + 1
  have hBx0 : 0 < B_x := by dsimp only [B_x]; positivity
  let δ_max : ℝ := min δ_max3 (min c_0 (min (c_0 * l_min / (8 * (‖C_v‖ + 1)))
    (min (c_0 / (8 * (‖s24cInv2D L‖ * ‖C_v‖ + 1))) (R_bound / (4 * B_x)))))
  have hδmax0 : 0 < δ_max :=
    lt_min hδmax3_0 (lt_min hc0 (lt_min (div_pos (by positivity) (by positivity))
      (lt_min (div_pos hc0 (by positivity)) (div_pos hRbd (by positivity)))))
  refine ⟨δ_max, hδmax0, fun {R_floor R_hi ρ_pole δ_w} hRfl0 hRfl_lt hRhi_lt hρ0 hδw0 hδw_le hρ_le hρgap => ?_⟩
  -- Choose `R_mid := (3 / 2) * R_hi` (strictly between `R_hi` and `2 * c_0 * R_cap_scale`, with small step ratio!):
  let R_mid : ℝ := (3 / 2 : ℝ) * R_hi
  have hRhi0 : 0 < R_hi := hRfl0.trans hRfl_lt
  have hRmid0 : 0 < R_mid := by dsimp only [R_mid]; linarith
  have hRlt : R_hi < R_mid := by dsimp only [R_mid]; linarith
  have hRgap : (1 / 10 : ℝ) * (R_mid - R_hi) < R_hi := by dsimp only [R_mid]; linarith
  have hRmid_lt_L : ∀ σ : Euc 2, ‖σ‖ = 1 → (11 / 10 : ℝ) * R_mid < ‖L ((c_0 / 2) • σ)‖ := fun σ hσ => by
    have h1 := hRmid_cap_lt_L σ hσ
    dsimp only [R_mid]; nlinarith [hRhi_lt]
  have hRmid_Linv : ‖s24cInv2D L‖ * R_mid < (9 / 20 : ℝ) * c_0 := by
    have h1 : R_cap_scale ≤ 1 / (8 * (‖s24cInv2D L‖ + 1)) := min_le_right _ _
    have hden : 0 < 8 * (‖s24cInv2D L‖ + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h1 hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at hmul
    have h2 : R_mid < (3 / 2 : ℝ) * c_0 * R_cap_scale := by dsimp only [R_mid]; linarith
    have h3 : ‖s24cInv2D L‖ * R_cap_scale ≤ 1 / 8 := by nlinarith [hmul, hRcs0, norm_nonneg (s24cInv2D L)]
    calc ‖s24cInv2D L‖ * R_mid ≤ ‖s24cInv2D L‖ * ((3 / 2 : ℝ) * c_0 * R_cap_scale) :=
          mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
      _ = (3 / 2 : ℝ) * c_0 * (‖s24cInv2D L‖ * R_cap_scale) := by ring
      _ ≤ (3 / 2 : ℝ) * c_0 * (1 / 8) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ < (9 / 20 : ℝ) * c_0 := by linarith
  -- Build all 4 regular annuli `A₁`, `A₂`, `A₃`, `A₄`:
  obtain ⟨A₁, hA1_in, hA1_out, hA1_bd⟩ := hStep1 hρ0 hδw0 hRhi0 hRlt hRgap hρgap
  obtain ⟨A₂, hA2_in, hA2_out, hA2_bd⟩ :=
    s24c_linearBlock_step2_annulus z_pole hL_det_pos.ne' hK_det_pos.ne' hc0 hδw0 hRmid0 hRmid_lt_L
  obtain ⟨A₃, hA3_in, hA3_out, hA3_bd⟩ := hStep3_fn hδw0 (hδw_le.trans (min_le_left _ _))
  have hδw_4 : δ_w ≤ min c_0 (min (c_0 * l_min / (8 * (‖C_v‖ + 1))) (c_0 / (8 * (‖s24cInv2D L‖ * ‖C_v‖ + 1)))) :=
    le_min (hδw_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (le_min (hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        (hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  obtain ⟨A₄, hA4_in, hA4_out, hA4_bd⟩ := hStep4 hc0 (hc0_le.trans (min_le_left _ _)) hδw0 hδw_4
  -- Check ball containment `y ∈ ball (z_pole, 0) R_bound` helper:
  have hBall_of : ∀ y : Euc4, ‖(euc4ToEuc2Prod y).1 - z_pole‖ + ‖(euc4ToEuc2Prod y).2‖ < R_bound →
      y ∈ Metric.ball (euc2ProdToEuc4 (z_pole, 0)) R_bound := fun y hsum => by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - euc2ProdToEuc4 (z_pole, 0) =
        euc2ProdToEuc4 ((euc4ToEuc2Prod y).1 - z_pole, (euc4ToEuc2Prod y).2) := by
      apply euc4ToEuc2Prod.injective
      ext i <;> fin_cases i <;> simp [euc4ToEuc2Prod, euc2ProdToEuc4]
    rw [hsub]
    exact (s24c_euc4_norm_le_add _ _).trans_lt hsum
  have hc0_rb : c_0 * (‖M_u‖ + ‖L‖ + 1) ≤ R_bound / 4 := by
    have h1 := hc0_le.trans (min_le_right _ _)
    have hden : 0 < 4 * (‖M_u‖ + ‖L‖ + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h1 hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at hmul
    linarith
  have hδ_rb : max ρ_pole δ_w * B_x ≤ R_bound / 4 := by
    have h1 : max ρ_pole δ_w ≤ R_bound / (4 * B_x) :=
      max_le (hρ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
        (hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    have hden : 0 < 4 * B_x := by positivity
    have hmul := mul_le_mul_of_nonneg_right h1 hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at hmul
    linarith
  have hRmid_rb : R_mid < R_bound / 4 := by
    have hσ0 : ‖s24cE0‖ = 1 := by
      have hsq : ‖s24cE0‖ ^ 2 = 1 := by rw [s24c_euc2_norm_sq']; simp [s24cE0]
      nlinarith [norm_nonneg s24cE0]
    have h1 := hRmid_lt_L s24cE0 hσ0
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by linarith)] at h1
    have hL0 : ‖L s24cE0‖ ≤ ‖L‖ := by simpa [hσ0] using L.le_opNorm s24cE0
    have h2 : (c_0 / 2) * ‖L s24cE0‖ ≤ (c_0 / 2) * ‖L‖ := mul_le_mul_of_nonneg_left hL0 (by linarith)
    nlinarith [h1, h2, hc0_rb, hc0, norm_nonneg M_u, norm_nonneg L]
  have hA1_safe : ∀ z ∈ cdx25B_annulus, R_floor < ‖(euc4ToEuc2Prod (A₁.F z)).2‖ ∧
      ‖s24cInv2D L (euc4ToEuc2Prod (A₁.F z)).2‖ < (9 / 20 : ℝ) * c_0 ∧
      A₁.F z ∈ Metric.ball (euc2ProdToEuc4 (z_pole, 0)) R_bound := fun z hz => by
    obtain ⟨h1, h2, _, h4⟩ := hA1_bd z hz
    refine ⟨by linarith, ?_, hBall_of _ ?_⟩
    · calc ‖s24cInv2D L (euc4ToEuc2Prod (A₁.F z)).2‖ ≤ ‖s24cInv2D L‖ * ‖(euc4ToEuc2Prod (A₁.F z)).2‖ :=
            (s24cInv2D L).le_opNorm _
        _ ≤ ‖s24cInv2D L‖ * R_mid := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ < (9 / 20 : ℝ) * c_0 := hRmid_Linv
    · have hCK_le : C_K ≤ B_x := by dsimp only [B_x]; linarith [norm_nonneg K, norm_nonneg M_u,
        norm_nonneg (s24cInv2D L), norm_nonneg C_v, mul_nonneg (norm_nonneg M_u)
          (mul_nonneg (norm_nonneg (s24cInv2D L)) (norm_nonneg C_v))]
      have hmax0 : 0 ≤ max ρ_pole δ_w := le_trans hρ0.le (le_max_left _ _)
      have hx : max ρ_pole δ_w * C_K ≤ R_bound / 4 :=
        (mul_le_mul_of_nonneg_left hCK_le hmax0).trans hδ_rb
      linarith
  have hA2_safe : ∀ z ∈ cdx25B_annulus, R_floor < ‖(euc4ToEuc2Prod (A₂.F z)).2‖ ∧
      A₂.F z ∈ Metric.ball (euc2ProdToEuc4 (z_pole, 0)) R_bound := fun z hz => by
    obtain ⟨h1, h2, _, _, h5⟩ := hA2_bd z hz
    refine ⟨by linarith, hBall_of _ ?_⟩
    have hK_le : ‖K‖ ≤ B_x := by dsimp only [B_x]; linarith [hCK0, norm_nonneg C_v,
      mul_nonneg (norm_nonneg M_u) (mul_nonneg (norm_nonneg (s24cInv2D L)) (norm_nonneg C_v))]
    have hδK : δ_w * ‖K‖ ≤ R_bound / 4 :=
      ((mul_le_mul_of_nonneg_left hK_le hδw0.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right ρ_pole δ_w) hBx0.le)).trans hδ_rb
    nlinarith [h2, h5, hc0_rb, hδK, hc0, norm_nonneg M_u, norm_nonneg L]
  have hA3_safe : ∀ z ∈ cdx25B_annulus, R_floor < ‖(euc4ToEuc2Prod (A₃.F z)).2‖ ∧
      A₃.F z ∈ Metric.ball (euc2ProdToEuc4 (z_pole, 0)) R_bound := fun z hz => by
    obtain ⟨h1, _, _, h4, h5⟩ := hA3_bd z hz
    refine ⟨by nlinarith [h1, hRfl_lt, hRhi_lt, hRcs0, hc0], hBall_of _ ?_⟩
    have hB_le : ‖K‖ + ‖M_u‖ * ‖s24cInv2D L‖ * ‖C_v‖ + ‖C_v‖ ≤ B_x := by dsimp only [B_x]; linarith [hCK0]
    have hδB : δ_w * (‖K‖ + ‖M_u‖ * ‖s24cInv2D L‖ * ‖C_v‖ + ‖C_v‖) ≤ R_bound / 4 :=
      ((mul_le_mul_of_nonneg_left hB_le hδw0.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right ρ_pole δ_w) hBx0.le)).trans hδ_rb
    nlinarith [h4, h5, hc0_rb, hδB, hc0]
  have hA4_safe : ∀ z ∈ cdx25B_annulus, R_floor < ‖(euc4ToEuc2Prod (A₄.F z)).2‖ ∧
      A₄.F z ∈ Metric.ball (euc2ProdToEuc4 (z_pole, 0)) R_bound := fun z hz => by
    obtain ⟨h1, _, _, h4⟩ := hA4_bd z hz
    have hRcs_l : R_cap_scale ≤ l_min / 6 := min_le_left _ _
    refine ⟨by nlinarith [h1, hRfl_lt, hRhi_lt, hRcs_l, hc0, hlmin0], ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, ← hΨ'0]; exact h4
  -- Join 1 (`A₁` + `A₂` → `C₁₂`) in room `V₁₂ := {y | R_floor < ‖v‖ ∧ ‖L⁻¹ v‖ < (9/20) c_0 ∧ y ∈ ball (z_pole, 0) R_bound}`:
  let V₁₂ : Set Euc4 := {y : Euc4 | R_floor < ‖(euc4ToEuc2Prod y).2‖ ∧
    ‖s24cInv2D L (euc4ToEuc2Prod y).2‖ < (9 / 20 : ℝ) * c_0 ∧
    y ∈ Metric.ball (euc2ProdToEuc4 (z_pole, 0)) R_bound}
  have hV12_open : IsOpen V₁₂ :=
    (isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
      ((isOpen_lt ((s24cInv2D L).continuous.comp euc4SndCLM.continuous).norm continuous_const).inter
        Metric.isOpen_ball)
  have hDisj12 : Disjoint (A₁.F '' cdx25B_openAnnulus) (A₂.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hlt := (hA1_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.1 hz₁
    have hge := (hA2_bd z₂ hz₂).1
    rw [hEq] at hge; linarith
  have hRoom12 : ∀ q : attachingRegion, A₂.F (handleToEuc4 q.1) ∈ V₁₂ := fun q => by
    rw [hA2_in q, ← hA1_out q]
    exact hA1_safe _ (cdx25B2_param_mem (by norm_num) le_rfl q)
  obtain ⟨C₁₂, hC12_in, hC12_out, hC12_sub, hC12_open⟩ :=
    cdx25B2_join_annuli A₁ A₂ hV12_open (fun q => (hA1_out q).trans (hA2_in q).symm) hDisj12 hRoom12
  -- Join 2 (`C₁₂` + `A₃` → `C₁₂₃`) in room `V₂₃ := {y | R_floor < ‖v‖ ∧ ‖L⁻¹ v‖ < (5/8) c_0 ∧ y ∈ ball (z_pole, 0) R_bound}`:
  let V₂₃ : Set Euc4 := {y : Euc4 | R_floor < ‖(euc4ToEuc2Prod y).2‖ ∧
    ‖s24cInv2D L (euc4ToEuc2Prod y).2‖ < (5 / 8 : ℝ) * c_0 ∧
    y ∈ Metric.ball (euc2ProdToEuc4 (z_pole, 0)) R_bound}
  have hV23_open : IsOpen V₂₃ :=
    (isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
      ((isOpen_lt ((s24cInv2D L).continuous.comp euc4SndCLM.continuous).norm continuous_const).inter
        Metric.isOpen_ball)
  have hDisj23 : Disjoint (C₁₂.F '' cdx25B_openAnnulus) (A₃.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro y hy1 ⟨z₃, hz₃, rfl⟩
    have hge := (hA3_bd z₃ hz₃).2.1
    rcases hC12_open hy1 with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · have hlt := (hA1_safe z₁ hz₁).2.1; rw [hEq] at hlt; linarith
    · linarith [hV.2.1]
    · have hlt := (hA2_bd z₂ ⟨hz₂.1, hz₂.2.1.le, hz₂.2.2⟩).2.2.2.1 hz₂; rw [hEq] at hlt; linarith
  have hRoom23 : ∀ q : attachingRegion, A₃.F (handleToEuc4 q.1) ∈ V₂₃ := fun q => by
    have hz : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
      cdx25B2_param_mem (by norm_num) le_rfl q
    rw [hA3_in q, ← hA2_out q]
    exact ⟨(hA2_safe _ hz).1, by linarith [(hA2_bd _ hz).2.2.1, hc0], (hA2_safe _ hz).2⟩
  obtain ⟨C₁₂₃, hC123_in, hC123_out, hC123_sub, hC123_open⟩ :=
    cdx25B2_join_annuli C₁₂ A₃ hV23_open (fun q => (hC12_out q).trans ((hA2_out q).trans (hA3_in q).symm))
      hDisj23 hRoom23
  -- Join 3 (`C₁₂₃` + `A₄` → `A_tot`) in room `V₃₄ := {y | R_floor < ‖v‖ ∧ y ∈ ball (z_pole, 0) R_bound}`:
  let V₃₄ : Set Euc4 := {y : Euc4 | R_floor < ‖(euc4ToEuc2Prod y).2‖ ∧
    y ∈ Metric.ball (euc2ProdToEuc4 (z_pole, 0)) R_bound}
  have hV34_open : IsOpen V₃₄ :=
    (isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter Metric.isOpen_ball
  have hDisj34 : Disjoint (C₁₂₃.F '' cdx25B_openAnnulus) (A₄.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro y hy1 ⟨z₄, hz₄, rfl⟩
    obtain ⟨_, h4_Linv, h4_Tinv, _⟩ := hA4_bd z₄ hz₄
    rcases hC123_open hy1 with (hC12m | hV23m) | ⟨z₃, hz₃, hEq⟩
    · rcases hC12_sub hC12m with (⟨z₁, hz₁, hEq⟩ | hV12m) | ⟨z₂, hz₂, hEq⟩
      · have hlt := (hA1_safe z₁ hz₁).2.1; rw [hEq] at hlt; linarith
      · linarith [hV12m.2.1]
      · have hle := (hA2_bd z₂ hz₂).2.2.1; rw [hEq] at hle; linarith
    · linarith [hV23m.2.1]
    · have hlt := (hA3_bd z₃ ⟨hz₃.1, hz₃.2.1.le, hz₃.2.2⟩).2.2.1 hz₃
      rw [hEq] at hlt
      have hEq_T : (euc4ToEuc2Prod (s24cBlockInv4D M_u L C_v K (A₄.F z₄ - Ψ' 0))).1 =
          s24cInv2D L ((euc4ToEuc2Prod (A₄.F z₄)).2 -
            C_v (s24cInv2D K ((euc4ToEuc2Prod (A₄.F z₄)).1 - z_pole -
              M_u (s24cInv2D L (euc4ToEuc2Prod (A₄.F z₄)).2)))) := by
        rw [s24cBlockInv4D_fst]
        have h1 : (euc4ToEuc2Prod (A₄.F z₄ - Ψ' 0)).1 = (euc4ToEuc2Prod (A₄.F z₄)).1 - z_pole := by
          change euc4FstCLM (A₄.F z₄ - Ψ' 0) = _; rw [map_sub, hΨ'0]; simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        have h2 : (euc4ToEuc2Prod (A₄.F z₄ - Ψ' 0)).2 = (euc4ToEuc2Prod (A₄.F z₄)).2 := by
          change euc4SndCLM (A₄.F z₄ - Ψ' 0) = _; rw [map_sub, hΨ'0]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [h1, h2]
      rw [hEq_T] at h4_Tinv
      linarith
  have hRoom34 : ∀ q : attachingRegion, A₄.F (handleToEuc4 q.1) ∈ V₃₄ := fun q => by
    have hmem : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4] using cdx25B2_param_mem le_rfl (by norm_num) q
    exact hA4_safe _ hmem
  obtain ⟨A_tot, hAtot_in, hAtot_out, hAtot_sub, _⟩ :=
    cdx25B2_join_annuli C₁₂₃ A₄ hV34_open
      (fun q => (hC123_out q).trans ((hA3_out q).trans (hA4_in q).symm)) hDisj34 hRoom34
  refine ⟨A_tot, fun q => (hAtot_in q).trans ((hC123_in q).trans ((hC12_in q).trans (hA1_in q))),
    fun q => ?_, fun z hz => ?_⟩
  · rw [hAtot_out q, hA4_out q]
    change Ψ (Refl (euc2ProdToEuc4 (((3 / 2 : ℝ) * c_0) • q.1.1.1, δ_w • q.1.2.1))) = _
    dsimp only [Refl]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      euc2ProdToEuc4CLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, map_smul]
  · rcases hAtot_sub ⟨z, hz, rfl⟩ with (h123 | hV34m) | ⟨z₄, hz₄, hEq⟩
    · rcases hC123_sub h123 with (h12 | hV23m) | ⟨z₃, hz₃, hEq⟩
      · rcases hC12_sub h12 with (⟨z₁, hz₁, hEq⟩ | hV12m) | ⟨z₂, hz₂, hEq⟩
        · rw [← hEq]; exact ⟨(hA1_safe z₁ hz₁).1, (hA1_safe z₁ hz₁).2.2⟩
        · exact ⟨hV12m.1, hV12m.2.2⟩
        · rw [← hEq]; exact hA2_safe z₂ hz₂
      · exact ⟨hV23m.1, hV23m.2.2⟩
      · rw [← hEq]; exact hA3_safe z₃ hz₃
    · exact hV34m
    · rw [← hEq]; exact hA4_safe z₄ hz₄

/-- Companion of `s24c_euc_pole_to_transverse_donor_annulus` with ZERO reflections on the outer
donor rim `Ψ (((3 / 2) * c_0) • σ, δ_w • w)` (placing `(flipV, flipW)` on the inner cylinder instead). -/
theorem s24c_euc_pole_to_transverse_donor_annulus_unflippedDonor
    (z_pole : Euc 2) {Ψ : Euc4 → Euc4} {R₀ R_bound : ℝ}
    (hR₀ : 0 < R₀) (hRbd : 0 < R_bound)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ (Metric.ball 0 R₀))
    (hΨ0 : Ψ 0 = euc2ProdToEuc4 (z_pole, 0))
    (hT_bij : Function.Bijective (fderiv ℝ Ψ 0))
    (hL : s24cDet2D (euc4SndCLM.comp ((fderiv ℝ Ψ 0).comp s24cIncl1CLM)) ≠ 0) :
    ∃ (flipV flipW : Bool) (c_max R_cap_scale : ℝ),
      0 < c_max ∧ 0 < R_cap_scale ∧
      ∀ {c_0 : ℝ}, 0 < c_0 → c_0 ≤ c_max →
        ∃ (δ_max : ℝ), 0 < δ_max ∧
        ∀ {R_floor R_hi ρ_pole δ_w : ℝ},
          0 < R_floor → R_floor < R_hi → R_hi < c_0 * R_cap_scale →
          0 < ρ_pole → 0 < δ_w → δ_w ≤ δ_max → ρ_pole ≤ δ_max →
          (1 / 10 : ℝ) * |δ_w - ρ_pole| < min ρ_pole δ_w →
          ∃ A : Cdx25B2RegularAnnulus Euc4,
            (∀ q : attachingRegion,
              A.F (handleToEuc4 q.1) =
                euc2ProdToEuc4 (z_pole + ρ_pole • s24cReflYCLM flipW q.1.2.1,
                  R_hi • s24cReflYCLM flipV q.1.1.1)) ∧
            (∀ q : attachingRegion,
              A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                Ψ (euc2ProdToEuc4 (((3 / 2 : ℝ) * c_0) • q.1.1.1, δ_w • q.1.2.1))) ∧
            (∀ z ∈ cdx25B_annulus,
              R_floor < ‖(euc4ToEuc2Prod (A.F z)).2‖ ∧
              A.F z ∈ Metric.ball (euc2ProdToEuc4 (z_pole, 0)) R_bound) := by
  obtain ⟨flipV, flipW, c_max, R_cap_scale, hcmax0, hRcs0, hMain⟩ :=
    s24c_euc_pole_to_transverse_donor_annulus z_pole hR₀ hRbd hΨ_cd hΨ0 hT_bij hL
  refine ⟨flipV, flipW, c_max, R_cap_scale, hcmax0, hRcs0, fun hc0 hc0_le => ?_⟩
  obtain ⟨δ_max, hδmax0, hBuild⟩ := hMain hc0 hc0_le
  refine ⟨δ_max, hδmax0, fun hRfl0 hRfl_lt hRhi_lt hρ0 hδw0 hδw_le hρ_le hρgap => ?_⟩
  obtain ⟨A, hIn, hOut, hBd⟩ := hBuild hRfl0 hRfl_lt hRhi_lt hρ0 hδw0 hδw_le hρ_le hρgap
  let A_r := s24c_precomp_refl_annulus A flipV flipW
  have hqr : ∀ q : attachingRegion,
      ∃ q' : attachingRegion, q'.1.1.1 = s24cReflYCLM flipV q.1.1.1 ∧
        q'.1.2.1 = s24cReflYCLM flipW q.1.2.1 := fun q =>
    ⟨⟨(⟨s24cReflYCLM flipV q.1.1.1, by
        rw [mem_closedBall_zero_iff, s24cReflYCLM_norm]; exact mem_closedBall_zero_iff.mp q.1.1.2⟩,
      ⟨s24cReflYCLM flipW q.1.2.1, by
        rw [mem_closedBall_zero_iff, s24cReflYCLM_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2⟩),
      by rw [mem_sphere_zero_iff_norm, s24cReflYCLM_norm]; exact mem_sphere_zero_iff_norm.mp q.2⟩, rfl, rfl⟩
  refine ⟨A_r, fun q => ?_, fun q => ?_, fun z hz => ?_⟩
  · obtain ⟨q', hq1, hq2⟩ := hqr q
    have harg : A_r.F (handleToEuc4 q.1) = A.F (handleToEuc4 q'.1) := by
      change A.F (euc2ProdToEuc4 (s24cReflYCLM flipV q.1.1.1, s24cReflYCLM flipW q.1.2.1)) = _
      rw [← hq1, ← hq2]; rfl
    rw [harg, hIn q', hq1, hq2]
  · obtain ⟨q', hq1, hq2⟩ := hqr q
    have harg : A_r.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q'.1.1.1, q'.1.2.1)) := by
      change A.F (euc2ProdToEuc4 (s24cReflYCLM flipV ((3 / 2 : ℝ) • q.1.1.1), s24cReflYCLM flipW q.1.2.1)) = _
      rw [map_smul, ← hq1, ← hq2]
    rw [harg, hOut q', hq1, hq2, s24cReflYCLM_invol, s24cReflYCLM_invol]
  · have hmem : euc2ProdToEuc4 (s24cReflYCLM flipV (euc4ToEuc2Prod z).1,
        s24cReflYCLM flipW (euc4ToEuc2Prod z).2) ∈ cdx25B_annulus := by
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [euc4ToEuc2Prod_euc2ProdToEuc4, s24cReflYCLM_norm, hz.1, hz.2.1, hz.2.2]
    exact hBd _ hmem

end FullPoleToDonorBridge

/-! ## Section 3: Pre-Stage-1 Parameterized Tight Angular Reserve (`s24c_tightAngularReserveUnion`) -/

section TightAngularReserve

/-- Generalized compact angular reserve shell for ANY positive margin `m > 0`, allowing Stage 1 to
clear the donor surface down to an arbitrarily tiny pre-chosen radius `m` around the puncture pole! -/
def s24c_tightAngularReserveShell (m : ℝ) : Set Euc4 :=
  {w ∈ sub24ModelNarrowClosedShell |
    m ≤ ‖‖euc4FstCLM w‖⁻¹ • euc4FstCLM w - torusBaseE0‖ ∨
    m ≤ ‖‖euc4SndCLM w‖⁻¹ • euc4SndCLM w - torusBaseE0‖}

lemma s24c_tightAngularReserveShell_sub_narrow (m : ℝ) :
    s24c_tightAngularReserveShell m ⊆ sub24ModelNarrowClosedShell :=
  fun _ hw => hw.1

lemma isCompact_s24c_tightAngularReserveShell (m : ℝ) :
    IsCompact (s24c_tightAngularReserveShell m) := by
  have hnf_pos : ∀ w ∈ sub24ModelNarrowClosedShell, ‖euc4FstCLM w‖ ≠ 0 := fun w hw =>
    (by linarith [hw.1.2.2] : 0 < ‖euc4FstCLM w‖).ne'
  have hns_pos : ∀ w ∈ sub24ModelNarrowClosedShell, ‖euc4SndCLM w‖ ≠ 0 := fun w hw =>
    (by linarith [s24cModelParTorusShell_snd_gt_63_128 hw.1] : 0 < ‖euc4SndCLM w‖).ne'
  have hf_cont : ContinuousOn (fun w : Euc4 => ‖‖euc4FstCLM w‖⁻¹ • euc4FstCLM w - torusBaseE0‖)
      sub24ModelNarrowClosedShell :=
    (((euc4FstCLM.continuous.norm.continuousOn.inv₀ hnf_pos).smul
      euc4FstCLM.continuous.continuousOn).sub continuousOn_const).norm
  have hs_cont : ContinuousOn (fun w : Euc4 => ‖‖euc4SndCLM w‖⁻¹ • euc4SndCLM w - torusBaseE0‖)
      sub24ModelNarrowClosedShell :=
    (((euc4SndCLM.continuous.norm.continuousOn.inv₀ hns_pos).smul
      euc4SndCLM.continuous.continuousOn).sub continuousOn_const).norm
  have hcl_sub : IsClosed {w : sub24ModelNarrowClosedShell |
      m ≤ ‖‖euc4FstCLM w.1‖⁻¹ • euc4FstCLM w.1 - torusBaseE0‖ ∨
      m ≤ ‖‖euc4SndCLM w.1‖⁻¹ • euc4SndCLM w.1 - torusBaseE0‖} := by
    have h2 : IsClosed {w : sub24ModelNarrowClosedShell |
        m ≤ ‖‖euc4FstCLM w.1‖⁻¹ • euc4FstCLM w.1 - torusBaseE0‖} :=
      isClosed_le continuous_const (hf_cont.comp_continuous continuous_subtype_val fun w => w.2)
    have h3 : IsClosed {w : sub24ModelNarrowClosedShell |
        m ≤ ‖‖euc4SndCLM w.1‖⁻¹ • euc4SndCLM w.1 - torusBaseE0‖} :=
      isClosed_le continuous_const (hs_cont.comp_continuous continuous_subtype_val fun w => w.2)
    exact h2.union h3
  have : CompactSpace sub24ModelNarrowClosedShell :=
    isCompact_iff_compactSpace.mp isCompact_sub24ModelNarrowClosedShell
  have hEq : s24c_tightAngularReserveShell m = Subtype.val '' {w : sub24ModelNarrowClosedShell |
      m ≤ ‖‖euc4FstCLM w.1‖⁻¹ • euc4FstCLM w.1 - torusBaseE0‖ ∨
      m ≤ ‖‖euc4SndCLM w.1‖⁻¹ • euc4SndCLM w.1 - torusBaseE0‖} := by
    ext w; constructor
    · intro hw; exact ⟨⟨w, hw.1⟩, hw.2, rfl⟩
    · rintro ⟨⟨w, hw1⟩, hw2, rfl⟩; exact ⟨hw1, hw2⟩
  rw [hEq]
  exact hcl_sub.isCompact.image continuous_subtype_val

lemma s24c_tightAngularReserveShell_disj_whitneyQuarter {m : ℝ} (hm : 0 < m) :
    Disjoint (s24c_tightAngularReserveShell m) DiffTop.ModelWhitneyQuarter := by
  rw [Set.disjoint_left]
  intro w hw hW
  have hnf_pos : 0 < ‖euc4FstCLM w‖ := by linarith [hw.1.1.2.2]
  have hns_pos : 0 < ‖euc4SndCLM w‖ := by linarith [s24cModelParTorusShell_snd_gt_63_128 hw.1.1]
  have hunit_eq : ∀ u : Euc 2, 0 < ‖u‖ → 0 ≤ u 0 → u 1 = 0 → ‖u‖⁻¹ • u = torusBaseE0 := by
    intro u hu h0 h1
    have hsq := EuclideanSpace.norm_sq_eq u
    rw [Fin.sum_univ_two, h1] at hsq
    simp only [Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hsq
    have hu0 : u 0 = ‖u‖ := by nlinarith
    ext i; fin_cases i <;> simp [torusBaseE0, hu0, h1, inv_mul_cancel₀ hu.ne']
  have hf_e0 : ‖euc4FstCLM w‖⁻¹ • euc4FstCLM w = torusBaseE0 :=
    hunit_eq (euc4FstCLM w) hnf_pos hW.1 hW.2.1
  have hs_e0 : ‖euc4SndCLM w‖⁻¹ • euc4SndCLM w = torusBaseE0 :=
    hunit_eq (euc4SndCLM w) hns_pos hW.2.2.1 hW.2.2.2
  rcases hw.2 with h1 | h2
  · rw [hf_e0, sub_self, norm_zero] at h1; linarith
  · rw [hs_e0, sub_self, norm_zero] at h2; linarith

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Per-label tight angular reserve union `⋃ l, (Qv.Q.cornerChart l).chart.scaledEmbed '' s24c_tightAngularReserveShell (m l)`. -/
def s24c_tightAngularReserveUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ → ℝ) : Set M :=
  ⋃ l : Qv.Q.S.κ, (Qv.Q.cornerChart l).chart.scaledEmbed '' s24c_tightAngularReserveShell (m l)

/-- **Admissibility of Any Per-Label Tight Angular Reserve (`s24c_tightAngularReserveUnion_admissible`)**:
For ANY positive per-label margin `m : Qv.Q.S.κ → ℝ` (`∀ l, 0 < m l`), `s24c_tightAngularReserveUnion Qv m`
is closed, disjoint from EVERY Whitney core, and disjoint from EVERY outer collar! -/
theorem s24c_tightAngularReserveUnion_admissible
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (m : Qv.Q.S.κ → ℝ) (hm : ∀ l, 0 < m l) :
    IsClosed (s24c_tightAngularReserveUnion Qv m) ∧
    (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core)
      (s24c_tightAngularReserveUnion Qv m)) ∧
    (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap)
      (s24c_tightAngularReserveUnion Qv m)) := by
  have hball (l : Qv.Q.S.κ) {z : Euc4} (hz : z ∈ s24c_tightAngularReserveShell (m l)) :
      z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 hz.1.1))
  refine ⟨?_, ?_, ?_⟩
  · refine (hFull.cornerChart_lf.subset fun l => ?_).isClosed_iUnion fun l => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
        ⟨z, hball l hz, rfl⟩
    · exact ((isCompact_s24c_tightAngularReserveShell (m l)).image_of_continuousOn
        (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono
          fun _ hz => hball l hz)).isClosed
  · intro k
    refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hlk : l = k
    · subst hlk
      rw [Set.disjoint_left]
      rintro y hyW ⟨z, hz, rfl⟩
      have hyBP : (Qv.Q.cornerChart l).chart.scaledEmbed z ∈
          (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing :=
        s24cParTorusShell_sub_carrier Qv hLift l ⟨z, hz.1.1, rfl⟩
      obtain ⟨w, ⟨hwQ, hw4⟩, hEq⟩ := Qv.body_own_whitney_model l ⟨hyW, hyBP⟩
      have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
      have hzw : w = z := hInj4 hw4 (hball l hz) hEq
      exact Set.disjoint_left.mp (s24c_tightAngularReserveShell_disj_whitneyQuarter (hm l)) hz (hzw ▸ hwQ)
    · have hsub : (Qv.Q.cornerChart l).chart.scaledEmbed '' s24c_tightAngularReserveShell (m l) ⊆
          (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing :=
        (Set.image_mono fun _ hz => hz.1.1).trans (s24cParTorusShell_sub_carrier Qv hLift l)
      exact (Disjoint.union_left
        (Qv.body_foreign_whitney_clear l k hlk)
        ((Qv.Q.puncture_avoids_whitney l).mono_right
          (Set.subset_iUnion (fun i => Set.range (Qv.Q.S.whitney i).core) k))).symm.mono_right hsub
  · intro k
    refine disjoint_iUnion_right.mpr fun l => ?_
    have hsub : (Qv.Q.cornerChart l).chart.scaledEmbed '' s24c_tightAngularReserveShell (m l) ⊆
        (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing :=
      (Set.image_mono fun _ hz => hz.1.1).trans (s24cParTorusShell_sub_carrier Qv hLift l)
    exact (Disjoint.union_left
      ((Qv.Q.transverse_full_collar_clear l k).mono_left (subset_union_left.trans subset_union_left))
      (Qv.torusPuncture_collar_clear l k)).symm.mono_right hsub

/-- **Unconditional Monotone-Entry Stage 1 + Round-1 Separation Avoiding Both `cdxUltra25B_angularReserveUnion`
AND Any Per-Label Tight Angular Reserve `s24c_tightAngularReserveUnion Qv m`**:
Directly combines compiled `Sub24Prot_03B.sub24Prot_exists_monotone_S1_and_sep_avoiding` with
`s24c_tightAngularReserveUnion_admissible`, eliminating Stage-1 thickness circularity completely! -/
theorem s24c_exists_monotone_S1_and_sep_avoiding_tightAngularReserve
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (m : Qv.Q.S.κ → ℝ) (hm : ∀ l, 0 < m l) :
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
          (cdxUltra25B_angularReserveUnion Qv ∪ s24c_tightAngularReserveUnion Qv m)) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  obtain ⟨h1_cl, h1_w, h1_c⟩ := cdxUltra25B_angularReserveUnion_admissible Qv hLift hEx.toFull
  obtain ⟨h2_cl, h2_w, h2_c⟩ := s24c_tightAngularReserveUnion_admissible Qv hLift hEx.toFull m hm
  exact sub24Prot_exists_monotone_S1_and_sep_avoiding η_fill Qv hLift hEx
    (cdxUltra25B_angularReserveUnion Qv ∪ s24c_tightAngularReserveUnion Qv m)
    (h1_cl.union h2_cl)
    (fun k => (h1_w k).union_right (h2_w k))
    (fun k => (h1_c k).union_right (h2_c k))

end TightAngularReserve

#print axioms s24c_schur_det_ne_zero
#print axioms s24c_nonlinear_taylor_splice4D
#print axioms s24c_euc_pole_to_transverse_donor_annulus
#print axioms s24c_euc_pole_to_transverse_donor_annulus_unflippedDonor
#print axioms s24c_tightAngularReserveUnion_admissible
#print axioms s24c_exists_monotone_S1_and_sep_avoiding_tightAngularReserve

end Poincare4DModern.Core
