import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_03_LocalNormalReframe4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_03_PrePunctureRealChartV3BStage4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_05_FiberImageRealWallAdapter4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# SwBBPush Module 04: Multi-Patch Real-Wall Normal-Bundle Re-Framing & `SwAlphaBody_03` / `V3B` Bridge

Iterates `SwBBPush_03.swBBPush03_reframe_smoothCap_to_localChart` across `Fin m` pairwise-disjoint
interior patches on a single `SmoothCap4D b` and wires the resulting reframed cap directly into
compiled `SwAlphaBody_03` + `SwRootWire_05` (`GPT-V3B-38` / `GPT-V3B-39`):

1. **Normal-Scaling Jacobian Covariance (`swBBPush04_normJac_scaleNormal`)**:
   Composing a core-fixing local pullback `G` with `(u, w) ↦ (u, ρ(u) • w)` (`0 < ρ u ≤ 1`, `C^∞`)
   multiplies `swBBPush03NormJac G u` by `ρ u`, preserving `hdet` and `hw₀` for the exact same
   `(sgn_n, φ₀)`!
2. **Automatic Orientation Sign & Local Reference Angle (`swBBPush04_auto_sgn`,
   `swBBPush04_auto_phi0_small_ball`)**:
   Automatically extracts `sgn_n ∈ {1, -1}` on ANY ball `ball c R_out` via IVT, and extracts
   `φ₀ : ℝ` on a small neighborhood `ball c R_small` around `c` from continuity alone.
3. **Finite-Family Multi-Patch Normal Re-Framing (`swBBPush04_iter_reframe_smoothCap_fin`)**:
   Given ANY `C : SmoothCap4D b` and `m` pairwise-disjoint interior balls
   `closedBall (c i) (R_out i) ⊂ ball 0 R_bdy`, produces ONE single `C' : SmoothCap4D b` with:
   - `C'.disc.core = C.disc.core` everywhere;
   - Pointwise 4D normal alignment on EVERY `closedBall (c i) (D i) × ClosedD2` with smooth
     `scale i u ∈ (0, 1]` and sign `sgn_n i ∈ {1, -1}`;
   - Blending-collar clearance against any closed `wall : Set M` on EVERY
     `closedBall (c i) (R_mid i) \ ball (c i) (D i) × ClosedD2`;
   - Global exterior radial normal scaling `C'.disc.extMap z = C.disc.extMap (u, ρ_ext u • w)`
     outside `⋃ i, ball (c i) (R_mid i)` with `ρ_ext u = 1` on `R_bdy ≤ ‖u‖`.
4. **Direct Pre-Puncture Real-Wall `V3B` Base Upgrade (`swBBPush04_reframed_realWall_to_prePuncture_v3b_base`)**:
   Feeds `swBBPush04_iter_reframe_smoothCap_fin` directly into compiled
   `SwAlphaBody_03.swAlphaBody03_prePuncture_realChart_v3b_base` (via
   `SwRootWire_05.swRootWire_signed_scaled_normal_parameter`), automatically discharging blending-collar
   `v6StepDKbB Qv` clearance AND producing ALL THREE pre-reparam `V3B` base invariants (`hOuter_pre`,
   full `ClosedD2` `hFiber_pre`, `hPath_pre`) for ANY `θ_of i` (including `GPT-V3B-39`'s offset
   `θ = Real.arcsin (-(4 * α))`!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Helpers

private lemma swBBPush04_fst (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swBBPush04_snd (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swBBPush04_fst_handle (p : StandardHandle) : euc4FstCLM (handleToEuc4 p) = p.1.1 :=
  swBBPush04_fst p.1.1 p.2.1

private lemma swBBPush04_snd_handle (p : StandardHandle) : euc4SndCLM (handleToEuc4 p) = p.2.1 :=
  swBBPush04_snd p.1.1 p.2.1

/-- **Normal-Scaling Jacobian Covariance (`swBBPush04_normJac_scaleNormal`)**:
Pre-composing a core-fixing local pullback `G` with `(u, w) ↦ (u, ρ(u) • w)` (`0 < ρ u ≤ 1`, `C^∞`)
preserves `ContDiffOn ℝ ∞` on `{‖u - c‖ < R_out ∧ ‖w‖ < r_G}` and multiplies `swBBPush03NormJac G u`
entrywise by `ρ u`. -/
theorem swBBPush04_normJac_scaleNormal
    {c : Euc 2} {R_out r_G : ℝ} (hrG : 0 < r_G)
    {G : Euc4 → Euc4}
    (hG_cd : ContDiffOn ℝ ∞ G {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G})
    {ρ : Euc 2 → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ u : Euc 2, 0 < ρ u) (hρ_le : ∀ u : Euc 2, ρ u ≤ 1) :
    let G' : Euc4 → Euc4 := fun z =>
      G (euc2ProdToEuc4 (euc4FstCLM z, ρ (euc4FstCLM z) • euc4SndCLM z))
    ContDiffOn ℝ ∞ G' {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G} ∧
    (∀ u : Euc 2, ‖u - c‖ < R_out → ∀ i j : Fin 2,
      swBBPush03NormJac G' u i j = ρ u * swBBPush03NormJac G u i j) := by
  intro G'
  let U_dom : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G}
  let S : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, ρ (euc4FstCLM z) • euc4SndCLM z)
  have hS_cd : ContDiff ℝ ∞ S :=
    euc2ProdToEuc4CLM.contDiff.comp
      (euc4FstCLM.contDiff.prodMk ((hρ_cd.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))
  have hS_maps : ∀ z ∈ U_dom, S z ∈ U_dom := fun z hz => by
    refine ⟨by change ‖euc4FstCLM (euc2ProdToEuc4 _) - c‖ < R_out; rw [swBBPush04_fst]; exact hz.1, ?_⟩
    change ‖euc4SndCLM (euc2ProdToEuc4 _)‖ < r_G
    rw [swBBPush04_snd, norm_smul, Real.norm_of_nonneg (hρ_pos _).le]
    nlinarith [hz.2, norm_nonneg (euc4SndCLM z), hρ_le (euc4FstCLM z)]
  have hG'_cd : ContDiffOn ℝ ∞ G' U_dom := hG_cd.comp hS_cd.contDiffOn hS_maps
  refine ⟨hG'_cd, fun u hu i j => ?_⟩
  have hU_open : IsOpen U_dom :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hz_in : euc2ProdToEuc4 (u, 0) ∈ U_dom :=
    ⟨by rw [swBBPush04_fst]; exact hu, by rw [swBBPush04_snd, norm_zero]; exact hrG⟩
  have hS0 : S (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (u, 0)),
      ρ (euc4FstCLM (euc2ProdToEuc4 (u, 0))) • euc4SndCLM (euc2ProdToEuc4 (u, 0))) = _
    rw [swBBPush04_fst, swBBPush04_snd, smul_zero]
  have hG_diff : DifferentiableAt ℝ G (S (euc2ProdToEuc4 (u, 0))) := by
    rw [hS0]; exact (hG_cd.contDiffAt (hU_open.mem_nhds hz_in)).differentiableAt (by simp)
  have hS_diff : DifferentiableAt ℝ S (euc2ProdToEuc4 (u, 0)) :=
    hS_cd.differentiable (by simp) _
  let ej : Euc 2 := EuclideanSpace.single j (1 : ℝ)
  let v : Euc4 := euc2ProdToEuc4 (0, ej)
  let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (u, 0) + t • v
  have hγ_d : HasDerivAt γ v (0 : ℝ) :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (euc2ProdToEuc4 (u, 0))).congr_deriv (one_smul ℝ v)
  have hγ0 : γ 0 = euc2ProdToEuc4 (u, 0) := by simp [γ]
  have hSγ_eq : (S ∘ γ) = fun t : ℝ => euc2ProdToEuc4 (u, 0) + t • (ρ u • v) := by
    funext t
    have hγt : γ t = euc2ProdToEuc4 (u, t • ej) := by
      ext k; fin_cases k <;> simp [γ, v, euc2ProdToEuc4]
    change S (γ t) = _
    rw [hγt]
    change euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (u, t • ej)),
      ρ (euc4FstCLM (euc2ProdToEuc4 (u, t • ej))) • euc4SndCLM (euc2ProdToEuc4 (u, t • ej))) = _
    rw [swBBPush04_fst, swBBPush04_snd]
    ext k; fin_cases k <;> (simp [v, euc2ProdToEuc4]; try ring)
  have hSγ_d1 : HasDerivAt (S ∘ γ) (fderiv ℝ S (euc2ProdToEuc4 (u, 0)) v) (0 : ℝ) :=
    (by rw [hγ0]; exact hS_diff.hasFDerivAt : HasFDerivAt S _ (γ 0)).comp_hasDerivAt (0 : ℝ) hγ_d
  have hSγ_d2 : HasDerivAt (S ∘ γ) (ρ u • v) (0 : ℝ) := by
    rw [hSγ_eq]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const (ρ u • v)).const_add
      (euc2ProdToEuc4 (u, 0))).congr_deriv (one_smul ℝ (ρ u • v))
  have hSv : fderiv ℝ S (euc2ProdToEuc4 (u, 0)) v = ρ u • v := hSγ_d1.unique hSγ_d2
  have hfc : fderiv ℝ G' (euc2ProdToEuc4 (u, 0)) =
      (fderiv ℝ G (euc2ProdToEuc4 (u, 0))).comp (fderiv ℝ S (euc2ProdToEuc4 (u, 0))) := by
    change fderiv ℝ (G ∘ S) (euc2ProdToEuc4 (u, 0)) = _
    rw [fderiv_comp _ hG_diff hS_diff, hS0]
  unfold swBBPush03NormJac
  change (euc4SndCLM (fderiv ℝ G' (euc2ProdToEuc4 (u, 0)) v)) i =
    ρ u * (euc4SndCLM (fderiv ℝ G (euc2ProdToEuc4 (u, 0)) v)) i
  rw [hfc, ContinuousLinearMap.comp_apply, hSv, map_smul, map_smul, PiLp.smul_apply, smul_eq_mul]

/-- **Automatic Orientation Sign (`swBBPush04_auto_sgn`)**:
On any ball `ball c R_out` (`R_out > 0`), a core-fixing `C^∞` map `G` with bijective `fderiv` along
the 2D core automatically has a constant nonzero normal-block determinant sign `sgn_n ∈ {1, -1}`! -/
theorem swBBPush04_auto_sgn
    {c : Euc 2} {R_out r_G : ℝ} (hRo0 : 0 < R_out) (hrG : 0 < r_G)
    {G : Euc4 → Euc4}
    (hG_cd : ContDiffOn ℝ ∞ G {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G})
    (hcore : ∀ u : Euc 2, ‖u - c‖ < R_out → G (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0))
    (hbij : ∀ u : Euc 2, ‖u - c‖ < R_out → Function.Bijective (fderiv ℝ G (euc2ProdToEuc4 (u, 0)))) :
    ∃ sgn_n : ℝ, (sgn_n = 1 ∨ sgn_n = -1) ∧
      ∀ u : Euc 2, ‖u - c‖ < R_out → 0 < sgn_n * swBBPush03Det2 (swBBPush03NormJac G u) := by
  let U_dom : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G}
  have hU_open : IsOpen U_dom :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hdet_ne : ∀ u : Euc 2, ‖u - c‖ < R_out → swBBPush03Det2 (swBBPush03NormJac G u) ≠ 0 := by
    intro u hu
    exact swBBPush03_normJac_det_ne_zero hU_open hG_cd
      ⟨by rw [swBBPush04_fst]; exact hu, by rw [swBBPush04_snd, norm_zero]; exact hrG⟩
      (fun u' hu' => hcore u' (by simpa [U_dom, swBBPush04_fst] using hu'.1))
      (hbij u hu)
  have hA_cd : ∀ i j, ContDiffOn ℝ ∞ (fun u => swBBPush03NormJac G u i j) (Metric.ball c R_out) :=
    swBBPush03_normJac_contDiffOn hU_open hG_cd fun u hu =>
      ⟨by rw [swBBPush04_fst]; simpa [Metric.mem_ball, dist_eq_norm] using hu,
       by rw [swBBPush04_snd, norm_zero]; exact hrG⟩
  have hdet_cont : ContinuousOn (fun u => swBBPush03Det2 (swBBPush03NormJac G u)) (Metric.ball c R_out) :=
    (((hA_cd 0 0).continuousOn.mul (hA_cd 1 1).continuousOn).sub
      ((hA_cd 0 1).continuousOn.mul (hA_cd 1 0).continuousOn))
  let d0 : ℝ := swBBPush03Det2 (swBBPush03NormJac G c)
  have hd0_ne : d0 ≠ 0 := hdet_ne c (by simpa using hRo0)
  let sgn_n : ℝ := if 0 < d0 then 1 else -1
  have hsgn : sgn_n = 1 ∨ sgn_n = -1 := by
    dsimp only [sgn_n]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hpos0 : 0 < sgn_n * d0 := by
    dsimp only [sgn_n]
    split_ifs with h
    · linarith
    · push Not at h; have hlt : d0 < 0 := lt_of_le_of_ne h hd0_ne; linarith
  refine ⟨sgn_n, hsgn, fun u hu => ?_⟩
  by_contra hle
  push Not at hle
  let seg : ℝ → Euc 2 := fun t => c + t • (u - c)
  have hseg_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ Metric.ball c R_out := fun t ht => by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖c + t • (u - c) - c‖ < R_out
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg (u - c)]
  let g : ℝ → ℝ := fun t => sgn_n * swBBPush03Det2 (swBBPush03NormJac G (seg t))
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul
      (hdet_cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hseg_in)
  have hg0 : g 0 = sgn_n * d0 := by simp [g, seg, d0]
  have hg1 : g 1 = sgn_n * swBBPush03Det2 (swBBPush03NormJac G u) := by simp [g, seg]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) :=
    ⟨by rw [hg1]; exact hle, by rw [hg0]; exact hpos0.le⟩
  obtain ⟨t, ht, hgt⟩ :=
    intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hg_cont h0_mem
  have ht_lt : ‖seg t - c‖ < R_out := by simpa [Metric.mem_ball, dist_eq_norm] using hseg_in t ht
  have hsgn_ne : sgn_n ≠ 0 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
  exact hdet_ne (seg t) ht_lt ((mul_eq_zero.mp hgt).resolve_left hsgn_ne)

/-- **Automatic Reference Angle on a Small Neighborhood (`swBBPush04_auto_phi0_small_ball`)**:
Given positive signed normal determinant at `c`, automatically yields a reference angle `φ₀ : ℝ`
and radius `0 < R_small ≤ R_out` on which `hw₀` holds strictly everywhere in `ball c R_small`! -/
theorem swBBPush04_auto_phi0_small_ball
    {c : Euc 2} {R_out r_G : ℝ} (hRo0 : 0 < R_out) (hrG : 0 < r_G)
    {G : Euc4 → Euc4}
    (hG_cd : ContDiffOn ℝ ∞ G {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G})
    {sgn_n : ℝ} (hdet_c : 0 < sgn_n * swBBPush03Det2 (swBBPush03NormJac G c)) :
    ∃ (φ₀ R_small : ℝ), 0 < R_small ∧ R_small ≤ R_out ∧
      ∀ u : Euc 2, ‖u - c‖ < R_small →
        let A := swBBPush03NormJac G u
        0 < Real.cos φ₀ * (sgn_n * A 0 0 + A 1 1) + Real.sin φ₀ * (A 1 0 - sgn_n * A 0 1) := by
  let U_dom : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z - c‖ < R_out ∧ ‖euc4SndCLM z‖ < r_G}
  have hU_open : IsOpen U_dom :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hA_cd : ∀ i j, ContDiffOn ℝ ∞ (fun u => swBBPush03NormJac G u i j) (Metric.ball c R_out) :=
    swBBPush03_normJac_contDiffOn hU_open hG_cd fun u hu =>
      ⟨by rw [swBBPush04_fst]; simpa [Metric.mem_ball, dist_eq_norm] using hu,
       by rw [swBBPush04_snd, norm_zero]; exact hrG⟩
  let A_pos : Fin 2 → Fin 2 → ℝ := fun i j =>
    match i with
    | 0 => sgn_n * swBBPush03NormJac G c 0 j
    | 1 => swBBPush03NormJac G c 1 j
  have hdet_pos : 0 < swBBPush03Det2 A_pos := by
    have hEq : swBBPush03Det2 A_pos = sgn_n * swBBPush03Det2 (swBBPush03NormJac G c) := by
      dsimp only [swBBPush03Det2, A_pos]; ring
    rwa [hEq]
  have hpq : 0 < (A_pos 0 0 + A_pos 1 1) ^ 2 + (A_pos 1 0 - A_pos 0 1) ^ 2 :=
    swBBPush03_polar_pq_pos hdet_pos
  set p := A_pos 0 0 + A_pos 1 1
  set q := A_pos 1 0 - A_pos 0 1
  set ρ := Real.sqrt (p ^ 2 + q ^ 2)
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hpq
  have hunit : (p / ρ) ^ 2 + (q / ρ) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpq.le, div_self hpq.ne']
  obtain ⟨φ₀, hcos, hsin⟩ := swBBPush03_exists_angle_of_unit hunit
  let f : Euc 2 → ℝ := fun u =>
    let A := swBBPush03NormJac G u
    Real.cos φ₀ * (sgn_n * A 0 0 + A 1 1) + Real.sin φ₀ * (A 1 0 - sgn_n * A 0 1)
  have hf_cont : ContinuousAt f c := by
    have hcon : ContinuousOn f (Metric.ball c R_out) :=
      (continuousOn_const.mul
        ((continuousOn_const.mul (hA_cd 0 0).continuousOn).add (hA_cd 1 1).continuousOn)).add
        (continuousOn_const.mul
          ((hA_cd 1 0).continuousOn.sub (continuousOn_const.mul (hA_cd 0 1).continuousOn)))
    exact hcon.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hRo0))
  have hfc : 0 < f c := by
    change Real.cos φ₀ * p + Real.sin φ₀ * q > 0
    rw [hcos, hsin]
    have hEq : p / ρ * p + q / ρ * q = (p ^ 2 + q ^ 2) / ρ := by ring
    rw [hEq]
    exact div_pos hpq hρ0
  have hEv : ∀ᶠ u in 𝓝 c, 0 < f u := hf_cont.eventually (isOpen_Ioi.mem_nhds hfc)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hEv
  refine ⟨φ₀, min δ R_out, lt_min hδ0 hRo0, min_le_right _ _, fun u hu => ?_⟩
  exact hδ (by rw [dist_eq_norm]; exact lt_of_lt_of_le hu (min_le_left _ _))

end Helpers

/-! ## Section 2: Finite-Family Multi-Patch Normal-Bundle Re-Framing (`Fin m`) -/

section MultiPatchReframe

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Multi-Patch Finite-Family Normal-Bundle Re-Framing (`swBBPush04_iter_reframe_smoothCap_fin`)**:
Simultaneously re-frames ANY `SmoothCap4D b` to exact local charts `F_wall i` across `Fin m`
pairwise-disjoint interior balls `closedBall (c i) (R_out i) ⊂ ball 0 R_bdy` (`R_bdy < 1`),
preserving `b` and `C.disc.core` verbatim, clearing any closed `wall : Set M` on every blending
collar `closedBall (c i) (R_mid i) \ ball (c i) (D i) × ClosedD2`, and radially scaling normals
outside `⋃ i, ball (c i) (R_mid i)` by a single smooth `ρ_ext : Euc 2 → ℝ` (`0 < ρ_ext u ≤ 1`,
`ρ_ext u = 1` on `R_bdy ≤ ‖u‖`)! -/
theorem swBBPush04_iter_reframe_smoothCap_fin
    {K : Set M} (hK_cl : IsClosed K) {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {R_bdy : ℝ} (hRb1 : R_bdy < 1)
    {wall : Set M} (hwall_cl : IsClosed wall)
    (m : ℕ)
    (c : Fin m → Euc 2) (D R_mid R_out r_G : Fin m → ℝ)
    (hD0 : ∀ i, 0 < D i) (hDR : ∀ i, D i < R_mid i) (hRo : ∀ i, R_mid i < R_out i)
    (hR_in : ∀ i, ‖c i‖ + R_out i < R_bdy) (hrG : ∀ i, 0 < r_G i)
    (hc_disj : Pairwise fun i j : Fin m => R_out i + R_out j < ‖c i - c j‖)
    (U_wall : Fin m → Set Euc4) (F_wall : Fin m → Euc4 → M)
    (hUw_open : ∀ i, IsOpen (U_wall i))
    (hFw_cd : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_wall i) (U_wall i))
    (hFw_bij : ∀ i, ∀ z ∈ U_wall i,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_wall i z) ∘ F_wall i) z))
    (G : Fin m → Euc4 → Euc4)
    (hG_cd : ∀ i, ContDiffOn ℝ ∞ (G i)
      {z : Euc4 | ‖euc4FstCLM z - c i‖ < R_out i ∧ ‖euc4SndCLM z‖ < r_G i})
    (hG_maps : ∀ i z, ‖euc4FstCLM z - c i‖ < R_out i → ‖euc4SndCLM z‖ < r_G i → G i z ∈ U_wall i)
    (hG_eq : ∀ i z, ‖euc4FstCLM z - c i‖ < R_out i → ‖euc4SndCLM z‖ < r_G i →
      F_wall i (G i z) = C.disc.extMap z)
    (hG_core : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i →
      G i (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0))
    (sgn_n φ₀ : Fin m → ℝ)
    (hsgn : ∀ i, sgn_n i = 1 ∨ sgn_n i = -1)
    (hdet : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i →
      0 < sgn_n i * swBBPush03Det2 (swBBPush03NormJac (G i) u))
    (hw₀ : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i →
      let A := swBBPush03NormJac (G i) u
      0 < Real.cos (φ₀ i) * (sgn_n i * A 0 0 + A 1 1) +
        Real.sin (φ₀ i) * (A 1 0 - sgn_n i * A 0 1))
    (hwall_collar : ∀ i (u : ClosedD2),
      u.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (D i) → C.disc.core u ∉ wall) :
    ∃ (C' : SmoothCap4D b) (scale : Fin m → Euc 2 → ℝ) (ρ_ext : Euc 2 → ℝ),
      (∀ i, ContDiff ℝ ∞ (scale i)) ∧
      (∀ i u, 0 < scale i u ∧ scale i u ≤ 1) ∧
      ContDiff ℝ ∞ ρ_ext ∧
      (∀ u, 0 < ρ_ext u ∧ ρ_ext u ≤ 1) ∧
      (∀ u, R_bdy ≤ ‖u‖ → ρ_ext u = 1) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ i (u : ClosedD2), u.1 ∈ closedBall (c i) (D i) → ∀ v : ClosedD2,
        C'.disc.framing (u, v) =
          F_wall i (euc2ProdToEuc4 (u.1,
            WithLp.toLp 2 ![sgn_n i * (scale i u.1 * v.1 0), scale i u.1 * v.1 1]))) ∧
      (∀ i (u : ClosedD2), u.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (D i) → ∀ v : ClosedD2,
        C'.disc.framing (u, v) ∉ wall) ∧
      (∀ z : Euc4, (∀ i : Fin m, R_mid i ≤ ‖euc4FstCLM z - c i‖) →
        C'.disc.extMap z =
          C.disc.extMap (euc2ProdToEuc4 (euc4FstCLM z, ρ_ext (euc4FstCLM z) • euc4SndCLM z))) := by
  induction m with
  | zero =>
    refine ⟨C, Fin.elim0, fun _ => 1, fun i => i.elim0, fun i => i.elim0, contDiff_const,
      fun _ => ⟨zero_lt_one, le_refl 1⟩, fun _ _ => rfl, fun _ => rfl,
      fun i => i.elim0, fun i => i.elim0, fun z _ => ?_⟩
    rw [one_smul]
    exact congrArg C.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
  | succ m ih =>
    -- Step 1: Apply IH to the first `m` patches (`j.castSucc`):
    let cs : Fin m → Fin (m + 1) := Fin.castSucc
    have hcs_inj : Function.Injective cs := Fin.castSucc_injective m
    obtain ⟨C_prev, scale_prev, ρ_prev, hsc_cd, hsc_bd, hρp_cd, hρp_bd, hρp_bdy,
      hcore_prev, halign_prev, hcol_prev, hext_prev⟩ :=
      ih (c ∘ cs) (D ∘ cs) (R_mid ∘ cs) (R_out ∘ cs) (r_G ∘ cs)
        (fun j => hD0 (cs j)) (fun j => hDR (cs j)) (fun j => hRo (cs j))
        (fun j => hR_in (cs j)) (fun j => hrG (cs j))
        (fun j₁ j₂ hne => hc_disj (fun h => hne (hcs_inj h)))
        (U_wall ∘ cs) (F_wall ∘ cs)
        (fun j => hUw_open (cs j)) (fun j => hFw_cd (cs j)) (fun j => hFw_bij (cs j))
        (G ∘ cs) (fun j => hG_cd (cs j)) (fun j => hG_maps (cs j))
        (fun j => hG_eq (cs j)) (fun j => hG_core (cs j))
        (sgn_n ∘ cs) (φ₀ ∘ cs)
        (fun j => hsgn (cs j)) (fun j => hdet (cs j)) (fun j => hw₀ (cs j))
        (fun j => hwall_collar (cs j))
    -- Step 2: Prepare rescaled local pullback `G_last'` on the final patch `last := Fin.last m`:
    let last : Fin (m + 1) := Fin.last m
    have hlast_sep : ∀ (j : Fin m) (u : Euc 2), ‖u - c last‖ < R_out last →
        R_mid (cs j) ≤ ‖u - c (cs j)‖ := by
      intro j u hu
      have hne : cs j ≠ last := Fin.castSucc_ne_last j
      have hdisj := hc_disj hne
      have htri := norm_add_le (c (cs j) - u) (u - c last)
      rw [sub_add_sub_cancel, norm_sub_rev (c (cs j)) u] at htri
      linarith [hRo (cs j)]
    have hj_sep : ∀ (j : Fin m) (u : Euc 2), ‖u - c (cs j)‖ ≤ R_mid (cs j) →
        R_mid last ≤ ‖u - c last‖ := by
      intro j u hu
      have hne : cs j ≠ last := Fin.castSucc_ne_last j
      have hdisj := hc_disj hne
      have htri := norm_add_le (c (cs j) - u) (u - c last)
      rw [sub_add_sub_cancel, norm_sub_rev (c (cs j)) u] at htri
      linarith [hRo (cs j), hRo last]
    let G_last' : Euc4 → Euc4 := fun z =>
      G last (euc2ProdToEuc4 (euc4FstCLM z, ρ_prev (euc4FstCLM z) • euc4SndCLM z))
    obtain ⟨hGl'_cd, hGl'_jac⟩ :=
      swBBPush04_normJac_scaleNormal (hrG last) (hG_cd last) hρp_cd
        (fun u => (hρp_bd u).1) (fun u => (hρp_bd u).2)
    have hGl'_maps : ∀ z, ‖euc4FstCLM z - c last‖ < R_out last → ‖euc4SndCLM z‖ < r_G last →
        G_last' z ∈ U_wall last := fun z hu hw =>
      hG_maps last _ (by rw [swBBPush04_fst]; exact hu) (by
        rw [swBBPush04_snd, norm_smul, Real.norm_of_nonneg (hρp_bd _).1.le]
        nlinarith [norm_nonneg (euc4SndCLM z), (hρp_bd (euc4FstCLM z)).2])
    have hGl'_eq : ∀ z, ‖euc4FstCLM z - c last‖ < R_out last → ‖euc4SndCLM z‖ < r_G last →
        F_wall last (G_last' z) = C_prev.disc.extMap z := fun z hu hw => by
      rw [hext_prev z (fun j => hlast_sep j (euc4FstCLM z) hu)]
      exact hG_eq last _ (by rw [swBBPush04_fst]; exact hu) (by
        rw [swBBPush04_snd, norm_smul, Real.norm_of_nonneg (hρp_bd _).1.le]
        nlinarith [norm_nonneg (euc4SndCLM z), (hρp_bd (euc4FstCLM z)).2])
    have hGl'_core : ∀ u : Euc 2, ‖u - c last‖ < R_out last →
        G_last' (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := fun u hu => by
      dsimp only [G_last']
      rw [swBBPush04_fst, swBBPush04_snd, smul_zero]
      exact hG_core last u hu
    have hGl'_det : ∀ u : Euc 2, ‖u - c last‖ < R_out last →
        0 < sgn_n last * swBBPush03Det2 (swBBPush03NormJac G_last' u) := fun u hu => by
      have hEq : sgn_n last * swBBPush03Det2 (swBBPush03NormJac G_last' u) =
          (ρ_prev u) ^ 2 * (sgn_n last * swBBPush03Det2 (swBBPush03NormJac (G last) u)) := by
        unfold swBBPush03Det2
        rw [hGl'_jac u hu 0 0, hGl'_jac u hu 1 1, hGl'_jac u hu 0 1, hGl'_jac u hu 1 0]
        ring
      rw [hEq]
      exact mul_pos (sq_pos_of_pos (hρp_bd u).1) (hdet last u hu)
    have hGl'_w₀ : ∀ u : Euc 2, ‖u - c last‖ < R_out last →
        let A := swBBPush03NormJac G_last' u
        0 < Real.cos (φ₀ last) * (sgn_n last * A 0 0 + A 1 1) +
          Real.sin (φ₀ last) * (A 1 0 - sgn_n last * A 0 1) := fun u hu => by
      dsimp only
      rw [hGl'_jac u hu 0 0, hGl'_jac u hu 1 1, hGl'_jac u hu 1 0, hGl'_jac u hu 0 1]
      have hEq :
          Real.cos (φ₀ last) * (sgn_n last * (ρ_prev u * swBBPush03NormJac (G last) u 0 0) +
            ρ_prev u * swBBPush03NormJac (G last) u 1 1) +
          Real.sin (φ₀ last) * (ρ_prev u * swBBPush03NormJac (G last) u 1 0 -
            sgn_n last * (ρ_prev u * swBBPush03NormJac (G last) u 0 1)) =
          ρ_prev u * (Real.cos (φ₀ last) * (sgn_n last * swBBPush03NormJac (G last) u 0 0 +
            swBBPush03NormJac (G last) u 1 1) +
            Real.sin (φ₀ last) * (swBBPush03NormJac (G last) u 1 0 -
              sgn_n last * swBBPush03NormJac (G last) u 0 1)) := by ring
      rw [hEq]
      exact mul_pos (hρp_bd u).1 (hw₀ last u hu)
    -- Step 3: Apply `SwBBPush_03` at `last` on `C_prev`!
    obtain ⟨C', ε_last, ρ_last, hεl0, hεl1, hρl_cd, hρl_bd, hρl_bdy,
      hcore_last, halign_last, hcol_last, hext_last⟩ :=
      swBBPush03_reframe_smoothCap_to_localChart hK_cl C_prev
        (hD0 last) (hDR last) (hRo last) (hR_in last) hRb1 (hrG last)
        (hUw_open last) (hFw_cd last) (hFw_bij last)
        hGl'_cd hGl'_maps hGl'_eq hGl'_core
        (hsgn last) hGl'_det hGl'_w₀ hwall_cl
        (fun u hu => by rw [hcore_prev u]; exact hwall_collar last u hu)
    have hρl_pos : ∀ u : Euc 2, 0 < ρ_last u := fun u => lt_of_lt_of_le hεl0 (hρl_bd u).1
    -- Step 4: Assemble `scale'` and `ρ_ext'` across all `Fin (m + 1)`:
    let scale' : Fin (m + 1) → Euc 2 → ℝ :=
      Fin.lastCases (fun _ => ε_last) (fun j u => scale_prev j u * ρ_last u)
    let ρ_ext' : Euc 2 → ℝ := fun u => ρ_prev u * ρ_last u
    have hframing_last_out : ∀ (u : ClosedD2) (v : ClosedD2), R_mid last ≤ ‖u.1 - c last‖ →
        C'.disc.framing (u, v) =
          C_prev.disc.framing (u, ⟨ρ_last u.1 • v.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρl_pos u.1).le]
            nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1, (hρl_bd u.1).2]⟩) := by
      intro u v hu_ge
      rw [← C'.disc.extMap_eq, ← C_prev.disc.extMap_eq]
      rw [hext_last (handleToEuc4 (u, v)) (by rw [swBBPush04_fst_handle]; exact hu_ge)]
      rw [swBBPush04_fst_handle, swBBPush04_snd_handle]; rfl
    refine ⟨C', scale', ρ_ext', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [scale'] using contDiff_const
      · intro j; simpa [scale'] using (hsc_cd j).mul hρl_cd
    · intro i u
      refine Fin.lastCases ?_ ?_ i
      · simpa [scale'] using ⟨hεl0, hεl1⟩
      · intro j
        simpa [scale'] using
          ⟨mul_pos (hsc_bd j u).1 (hρl_pos u),
           by nlinarith [(hsc_bd j u).1, (hsc_bd j u).2, hρl_pos u, (hρl_bd u).2]⟩
    · exact hρp_cd.mul hρl_cd
    · intro u
      exact ⟨mul_pos (hρp_bd u).1 (hρl_pos u),
        by nlinarith [(hρp_bd u).1, (hρp_bd u).2, hρl_pos u, (hρl_bd u).2]⟩
    · intro u hRb
      dsimp only [ρ_ext']
      rw [hρp_bdy u hRb, hρl_bdy u hRb, one_mul]
    · intro u; rw [hcore_last u, hcore_prev u]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro u hu v
        simpa [scale', last] using halign_last u hu v
      · intro j u hu v
        have hu_le : ‖u.1 - c (cs j)‖ ≤ R_mid (cs j) :=
          le_trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu) (hDR (cs j)).le
        rw [hframing_last_out u v (hj_sep j u.1 hu_le)]
        rw [halign_prev j u hu]
        simp only [scale', Fin.lastCases_castSucc, Function.comp_apply, cs]
        congr 1; ext k; fin_cases k
        · rfl
        · rfl
        · change sgn_n (Fin.castSucc j) * (scale_prev j u.1 * (ρ_last u.1 • v.1) 0) =
            sgn_n (Fin.castSucc j) * (scale_prev j u.1 * ρ_last u.1 * v.1 0)
          simp only [PiLp.smul_apply, smul_eq_mul]; ring
        · change scale_prev j u.1 * (ρ_last u.1 • v.1) 1 =
            scale_prev j u.1 * ρ_last u.1 * v.1 1
          simp only [PiLp.smul_apply, smul_eq_mul]; ring
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro u hu v; exact hcol_last u hu v
      · intro j u hu v
        have hu_le : ‖u.1 - c (cs j)‖ ≤ R_mid (cs j) := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1
        rw [hframing_last_out u v (hj_sep j u.1 hu_le)]
        exact hcol_prev j u hu _
    · intro z hge
      rw [hext_last z (hge last)]
      rw [hext_prev _ (fun j => by rw [swBBPush04_fst]; exact hge (cs j))]
      rw [swBBPush04_fst, swBBPush04_snd, smul_smul]

end MultiPatchReframe

/-! ## Section 3: Direct Wiring to Compiled `SwAlphaBody_03` (`V3B` Pre-Puncture Real-Wall Base) -/

section PrePunctureRealWallBridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Affine real-chart signed-wall map `F_wall : Euc4 → M` centered at `c` with `(s_r, s_w)` scaling. -/
def swBBPush04AffineRealWall (Qv : P1APreparedStage3Output_v5 η P)
    (l : Qv.Q.S.κ) (θ θ₀ e s_r s_w : ℝ) (c : Euc 2) (z : Euc4) : M :=
  swCaseAAltRealWallChart Qv l θ θ₀ e
    (WithLp.toLp 2 ![1 + s_r * (z 0 - c 0), s_w * (z 1 - c 1), z 2, z 3])

/-- **Direct 2D-Core-Only → Full-4D `SwAlphaBody_03` Pre-Puncture `V3B` Base Upgrade**:
Given ANY `C : SmoothCap4D b` whose **2D core ONLY** agrees with `swBBPush04AffineRealWall` on
`Fin m` pairwise-disjoint interior balls `closedBall (c i) (R_out i)` (via local pullbacks `G i`),
with `C` clearing full-width `v6StepDKbB Qv` outside `⋃ i, ball (c i) (R_mid i)` (and strict wall
fit `a_i < r_wall i`, so blending-collar clearance against `v6StepDKbB Qv` is **automatic**!),
constructs a reframed `C' : SmoothCap4D b` with the **EXACT SAME boundary `b` and 2D core `C.disc.core`**,
exterior radial scaling (`ρ_ext = 1` on `R_bdy ≤ ‖u‖`), AND ALL THREE pre-reparam `SwAlphaBody_03` /
`Sub24_07B` `V3B` base invariants (`hOuter_pre`, full `ClosedD2` `hFiber_pre`, `hPath_pre`)!
Works verbatim for BOTH standard and `GPT-V3B-39` offset angles (`θ = Real.arcsin (-(4 * α))`). -/
theorem swBBPush04_reframed_realWall_to_prePuncture_v3b_base
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {L : Set M} (hL_cl : IsClosed L) {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {g m : ℕ} {R_src R_bdy : ℝ} (hRsrc_lt : R_src < R_bdy) (hRb1 : R_bdy < 1)
    (u_p : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j)
    (hu_in : ∀ j, ‖u_p j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ : Fin g => δ j₁ + δ j₂ < ‖u_p j₁ - u_p j₂‖)
    (c : Fin m → Euc 2) (r_wall R_mid R_out R_wall r_G : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r_wall i) (hrM : ∀ i, r_wall i < R_mid i)
    (hMo : ∀ i, R_mid i < R_out i) (hoW : ∀ i, R_out i ≤ R_wall i)
    (hc_in : ∀ i, ‖c i‖ + R_wall i < R_src) (hrG : ∀ i, 0 < r_G i)
    (hc_disj : Pairwise fun i₁ i₂ : Fin m => R_wall i₁ + R_wall i₂ < ‖c i₁ - c i₂‖)
    (hc_avoid_u : ∀ (i : Fin m) (j : Fin g), R_wall i + δ j < ‖c i - u_p j‖)
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_of s_r s_w : Fin m → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 3 / 4) (he_of : ∀ i, |e_of i| ≤ 1 / 4)
    (hsr0 : ∀ i, 0 < s_r i) (hsw0 : ∀ i, 0 < s_w i)
    (hru_pos : ∀ i u', u' ∈ Metric.closedBall (c i) (R_mid i) → 0 < 1 + s_r i * (u' 0 - c i 0))
    (hru_le : ∀ i u', u' ∈ Metric.closedBall (c i) (R_mid i) → 1 + s_r i * (u' 0 - c i 0) ≤ 3 / 2)
    (hw_le : ∀ i u', u' ∈ Metric.closedBall (c i) (R_mid i) → |s_w i * (u' 1 - c i 1)| ≤ 2)
    (hseg_strict : ∀ i, Real.sqrt (1 - Real.sin (θ_of i) ^ 2) / s_w i < r_wall i)
    (U_wall : Fin m → Set Euc4)
    (hUw_open : ∀ i, IsOpen (U_wall i))
    (hFw_cd : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (swBBPush04AffineRealWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (s_r i) (s_w i) (c i))
      (U_wall i))
    (hFw_bij : ∀ i, ∀ z ∈ U_wall i,
      let Fw := swBBPush04AffineRealWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (s_r i) (s_w i) (c i)
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Fw z) ∘ Fw) z))
    (G : Fin m → Euc4 → Euc4)
    (hG_cd : ∀ i, ContDiffOn ℝ ∞ (G i)
      {z : Euc4 | ‖euc4FstCLM z - c i‖ < R_out i ∧ ‖euc4SndCLM z‖ < r_G i})
    (hG_maps : ∀ i z, ‖euc4FstCLM z - c i‖ < R_out i → ‖euc4SndCLM z‖ < r_G i → G i z ∈ U_wall i)
    (hG_eq : ∀ i z, ‖euc4FstCLM z - c i‖ < R_out i → ‖euc4SndCLM z‖ < r_G i →
      swBBPush04AffineRealWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (s_r i) (s_w i) (c i) (G i z) =
        C.disc.extMap z)
    (hG_core : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i →
      G i (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0))
    (sgn_n φ₀ : Fin m → ℝ)
    (hsgn : ∀ i, sgn_n i = 1 ∨ sgn_n i = -1)
    (hdet : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i →
      0 < sgn_n i * swBBPush03Det2 (swBBPush03NormJac (G i) u))
    (hw₀ : ∀ i (u : Euc 2), ‖u - c i‖ < R_out i →
      let A := swBBPush03NormJac (G i) u
      0 < Real.cos (φ₀ i) * (sgn_n i * A 0 0 + A 1 1) +
        Real.sin (φ₀ i) * (A 1 0 - sgn_n i * A 0 1))
    (hOutside_C : ∀ u' : Euc 2, ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
      (∀ i : Fin m, R_mid i ≤ ‖u' - c i‖) →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) :
    ∃ (C' : SmoothCap4D b) (ρ_ext : Euc 2 → ℝ),
      (∀ u, 0 < ρ_ext u ∧ ρ_ext u ≤ 1) ∧
      (∀ u, R_bdy ≤ ‖u‖ → ρ_ext u = 1) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ z : Euc4, (∀ i : Fin m, R_mid i ≤ ‖euc4FstCLM z - c i‖) →
        C'.disc.extMap z =
          C.disc.extMap (euc2ProdToEuc4 (euc4FstCLM z, ρ_ext (euc4FstCLM z) • euc4SndCLM z))) ∧
      (∀ (u' : Euc 2) (v : ClosedD2), R_src ≤ ‖u'‖ → ‖u'‖ < 1 →
        C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) ∧
      (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
        ∀ v : ClosedD2,
          C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
            C'.disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv) ∧
      (∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
        (∀ j : Fin g, δ j < ‖u₀' - u_p j‖) → (∀ j : Fin g, δ j < ‖u₁' - u_p j‖) →
        C'.disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ v6StepDKbB Qv →
        C'.disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ v6StepDKbB Qv →
        ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
          ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u_p j‖) ∧
            C'.disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ v6StepDKbB Qv) := by
  have hwall_cl : IsClosed (v6StepDKbB Qv) := bdyV2_v6StepDKbB_isClosed Qv
  -- Automatic blending-collar 2D core clearance from `hseg_strict` + `SwCaseAAlt_05`:
  have hwall_collar : ∀ i (u : ClosedD2),
      u.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (r_wall i) →
      C.disc.core u ∉ v6StepDKbB Qv := by
    intro i u hu hmem
    have hu_out : ‖u.1 - c i‖ < R_out i :=
      lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu.1) (hMo i)
    have hGe := hG_eq i (euc2ProdToEuc4 (u.1, 0))
      (by rw [swBBPush04_fst]; exact hu_out) (by rw [swBBPush04_snd, norm_zero]; exact hrG i)
    rw [hG_core i u.1 hu_out] at hGe
    have hcore_eq : C.disc.core u =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![1 + s_r i * (u.1 0 - c i 0), s_w i * (u.1 1 - c i 1), 0, 0]) := by
      have h1 : C.disc.extMap (euc2ProdToEuc4 (u.1, 0)) = C.disc.core u := by
        exact C.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [← h1, ← hGe]
      unfold swBBPush04AffineRealWall
      congr 1
    rw [hcore_eq] at hmem
    let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    have hiff := swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw (l_of i)
      (θ₀ := θ₀_of i) (hθ_of i) (he_of i) (hru_pos i u.1 hu.1) (hru_le i u.1 hu.1) (hw_le i u.1 hu.1) z0
    have hvseg := (swAlphaBody03_affineWall_iff_vseg (c i) (hsr0 i) (hsw0 i) u.1).mp (hiff.mp hmem)
    have hle_a : ‖u.1 - c i‖ ≤ Real.sqrt (1 - Real.sin (θ_of i) ^ 2) / s_w i := by
      have hsub := swAlphaBody03_vseg_sub_closedBall (c i) (le_refl _) hvseg
      simpa [Metric.mem_closedBall, dist_eq_norm] using hsub
    have hge_r : r_wall i ≤ ‖u.1 - c i‖ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu.2
    linarith [hseg_strict i]
  obtain ⟨C', scale, ρ_ext, _, hsc_bd, _, hρ_bd, hρ_bdy, hcore', halign', hcol', hext'⟩ :=
    swBBPush04_iter_reframe_smoothCap_fin hL_cl C hRb1 hwall_cl m
      c r_wall R_mid R_out r_G hr0 hrM hMo
      (fun i => lt_of_le_of_lt (by linarith [hoW i]) ((hc_in i).trans hRsrc_lt)) hrG
      (fun i₁ i₂ hne => lt_of_le_of_lt (add_le_add (hoW i₁) (hoW i₂)) (hc_disj hne))
      U_wall (fun i => swBBPush04AffineRealWall Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i) (s_r i) (s_w i) (c i))
      hUw_open hFw_cd hFw_bij G hG_cd hG_maps hG_eq hG_core sgn_n φ₀ hsgn hdet hw₀ hwall_collar
  let n_map : Fin m → Euc 2 → ClosedD2 → ClosedD2 := fun i u' v =>
    (swRootWire_signed_scaled_normal_parameter v (sgn_n i) (scale i u')
      (hsgn i) (hsc_bd i u').1.le (hsc_bd i u').2).choose
  have hn_spec : ∀ i u' v,
      (n_map i u' v).1 0 = sgn_n i * (scale i u' * v.1 0) ∧
      (n_map i u' v).1 1 = scale i u' * v.1 1 := fun i u' v =>
    (swRootWire_signed_scaled_normal_parameter v (sgn_n i) (scale i u')
      (hsgn i) (hsc_bd i u').1.le (hsc_bd i u').2).choose_spec
  have hPatch_eq : ∀ i u', u' ∈ Metric.closedBall (c i) (r_wall i) → ∀ v : ClosedD2,
      C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
          (WithLp.toLp 2 ![1 + s_r i * (u' 0 - c i 0), s_w i * (u' 1 - c i 1),
            (n_map i u' v).1 0, (n_map i u' v).1 1]) := by
    intro i u' hu' v
    have hu'_lt1 : ‖u'‖ < 1 := by
      have h1 : ‖u' - c i‖ ≤ r_wall i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu'
      have h2 := norm_add_le (u' - c i) (c i); rw [sub_add_cancel] at h2
      linarith [hrM i, hMo i, hoW i, hc_in i]
    let uD : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu'_lt1.le⟩
    have hfr := halign' i uD hu' v
    rw [← C'.disc.extMap_eq (uD, v)] at hfr
    change C'.disc.extMap (handleToEuc4 (uD, v)) = _
    rw [hfr]
    unfold swBBPush04AffineRealWall
    congr 1; ext k; fin_cases k
    · simp [euc2ProdToEuc4, uD]
    · simp [euc2ProdToEuc4, uD]
    · simp [euc2ProdToEuc4, (hn_spec i u' v).1, uD]
    · simp [euc2ProdToEuc4, (hn_spec i u' v).2, uD]
  have hOutside_full : ∀ u' : Euc 2, ‖u'‖ < 1 →
      (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
      (∀ i : Fin m, u' ∉ Metric.closedBall (c i) (r_wall i)) →
      ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv := by
    intro u' hu'1 hu'p hu'out v
    by_cases hmid : ∃ i : Fin m, ‖u' - c i‖ ≤ R_mid i
    · rcases hmid with ⟨i, hi⟩
      let uD : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu'1.le⟩
      have hcol_mem : uD.1 ∈ closedBall (c i) (R_mid i) \ ball (c i) (r_wall i) :=
        ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hi,
         fun hb => hu'out i (Metric.ball_subset_closedBall hb)⟩
      have h1 := hcol' i uD hcol_mem v
      rwa [← C'.disc.extMap_eq (uD, v)] at h1
    · push Not at hmid
      have hge : ∀ i : Fin m, R_mid i ≤ ‖u' - c i‖ := fun i => (hmid i).le
      rw [hext' (euc2ProdToEuc4 (u', v.1)) (by intro i; rw [swBBPush04_fst]; exact hge i)]
      rw [swBBPush04_fst, swBBPush04_snd]
      let v' : ClosedD2 := ⟨ρ_ext u' • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ_bd u').1.le]
        nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1, (hρ_bd u').2]⟩
      exact hOutside_C u' hu'1 hu'p hge v'
  have hbase := swAlphaBody03_prePuncture_realChart_v3b_base Qv hLift hCorner_pw C'.disc.extMap
    (hRsrc_lt.trans hRb1) u_p δ hδ0 hu_in hu_disj c r_wall R_wall hr0
    (fun i => (hrM i).trans ((hMo i).trans_le (hoW i))) hc_in hc_disj hc_avoid_u
    l_of θ_of θ₀_of e_of s_r s_w hθ_of he_of hsr0 hsw0
    (fun i u' hu' => hru_pos i u' (Metric.closedBall_subset_closedBall (hrM i).le hu'))
    (fun i u' hu' => hru_le i u' (Metric.closedBall_subset_closedBall (hrM i).le hu'))
    (fun i u' hu' => hw_le i u' (Metric.closedBall_subset_closedBall (hrM i).le hu'))
    (fun i => (hseg_strict i).le) n_map hPatch_eq hOutside_full
  exact ⟨C', ρ_ext, hρ_bd, hρ_bdy, hcore', hext', hbase.1, hbase.2.1, hbase.2.2⟩

end PrePunctureRealWallBridge

#print axioms swBBPush04_normJac_scaleNormal
#print axioms swBBPush04_auto_sgn
#print axioms swBBPush04_auto_phi0_small_ball
#print axioms swBBPush04_iter_reframe_smoothCap_fin
#print axioms swBBPush04_reframed_realWall_to_prePuncture_v3b_base

end Poincare4DModern.Core
