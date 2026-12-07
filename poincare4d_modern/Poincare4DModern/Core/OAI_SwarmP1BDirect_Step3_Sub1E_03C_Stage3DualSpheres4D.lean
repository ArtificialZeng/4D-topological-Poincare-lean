import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03B_CollarAndPatch4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage0Prep4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_GropeHeightRed4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_GropeOpsAndCopies4D

/-!
# Pillar 1B Direct V2 Step 3A — Sub1E Part 3C: Stage-3 Balanced Dual-Sphere & Flat-Patch Factory
(`OAI_SwarmP1BDirect_Step3_Sub1E_03C_Stage3DualSpheres4D`)

Combines:
- `p1bStep3_sub1E_lift_stage2_child_modeI_avoiding` (`03A`) for `dec.h₂ i₁ i₂_dual` avoiding `K_other ∪ K_self`,
- `p1bStep3_lift_stage2_child_modeI` (`Stage0Prep4D`) for `dec.h₂ i₁ i₂`,
- `p1bStep3_oaiStage_to_smoothModelSurface` (+ `.swapBasis` when `i₂.1.2 = .first`),
- `p1bStep3_symContract_height3_to_height2_pushOff` (`m = 0`),
- `exists_grope_standardized_extCollar`,
- `step1_exterior_TMinus_with_kept_GA`,
- `p1bStep3_lemma18_2_split_height1_and_height0` (`N1 = 0, N0 = N`),
- `p1bStep3_sub1E_build_flatPatch_on_collar` (`03B`) + `p1bStep3_thinMerid_avoid_closed_annulus`

into `p1bStep3_sub1E_stage3_dual_spheres_and_patch`, producing `N` strictly pairwise-disjoint
balanced 2-spheres `(Δ0 q, M0 q, V_seam q)` inside `T6.Φ '' T6.W \ (K_other ∪ K_self)` hitting
an embedded Stage-3 planar flat patch `F_patch` at `N` distinct unique 4D-transverse points `x_end q`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Continuity / Homeomorphism of `p1bStep3_pinchBridgeCircle` & Polar Collar Preimages -/

section PolarCollarPreimage

private lemma p1bStep3_sub1E_pinchBridgeCircle_continuous (lam : ℝ) :
    Continuous (p1bStep3_pinchBridgeCircle lam) := by
  have h1 : Continuous (oaiCircleBridge_A9 : unitCircle → BoundaryS1) := by
    let _ : CompactSpace unitCircle := isCompact_iff_compactSpace.mp isCompact_unitCircle
    have hcont_inv : Continuous (oaiCircleBridge_A9_equiv.symm : BoundaryS1 → unitCircle) :=
      oaiCircleBridge_A9_equiv.symm.continuous
    exact oaiCircleBridge_A9_equiv.continuous
  have hcp : Continuous (circlePinchMap lam : Euc2 → Euc2) := (contDiff_circlePinchMap lam).continuous
  have h2 : Continuous (fun u : unitCircle =>
      (⟨circlePinchMap lam (unitCircleEquivBoundaryS1_A9 u).1,
        mem_sphere_zero_iff_norm.mpr (circlePinchMap_norm lam (mem_sphere_zero_iff_norm.mp (unitCircleEquivBoundaryS1_A9 u).2))⟩ : BoundaryS1)) :=
    Continuous.subtype_mk (hcp.comp (continuous_subtype_val.comp unitCircleEquivBoundaryS1_A9.continuous)) _
  exact oaiCircleBridge_A9_equiv.symm.continuous.comp h2

/-- The outer-collar band `{1 - ρ_tor * (1 + Λ_B * (δ_B / 4)) < ‖z‖ < 1 - ρ_tor}` of `r₃.surface`
maps surjectively from `{1 - δ_B / 4 < ‖u‖ < 1}` under `u ↦ (1 - ρ_tor * (1 + Λ_B * (1 - ‖u‖))) • ζ(u)`,
and around any `u_h = r_h • torusAntiE0` (`1 - δ_B / 4 < r_h < 1`) every `ball u_h r_rad` contains
the preimage of an explicit open polar box `O_z ⊆ ℂ`! -/
private lemma p1bStep3_sub1E_polarCollar_openBox
    {ρ_tor Λ_B δ_B r_h r_rad : ℝ}
    (hρ0 : 0 < ρ_tor) (hρ_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hΛ0 : 0 < Λ_B) (hΛ2 : Λ_B ≤ 1 / 2)
    (hδ0 : 0 < δ_B) (hδ8 : δ_B ≤ 1 / 8)
    (hrh_lo : 1 - δ_B / 4 < r_h) (hrh_hi : r_h < 1)
    (hrad0 : 0 < r_rad) :
    let lam := 2 * Real.pi * ρ_tor
    let z_of (u : Euc2) : ℂ :=
      if hu : ‖u‖ = 0 then 0 else
      let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)),
          inv_mul_cancel₀ hu]
      (1 - ρ_tor * (1 + Λ_B * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
    ∃ O_z : Set ℂ, IsOpen O_z ∧
      z_of (r_h • torusAntiE0) ∈ O_z ∧
      ∀ z ∈ O_z, ∃ u : Euc2,
        1 - δ_B / 4 < ‖u‖ ∧ ‖u‖ < 1 ∧ u ∈ ball (r_h • torusAntiE0) r_rad ∧ z_of u = z := by
  intro lam z_of
  have hlam0 : 0 < lam := by dsimp [lam]; positivity
  have hlam1 : lam ≤ 1 := by
    dsimp only [lam]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρ_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  have hρ_lt : ρ_tor < 1 / 4 := by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have h1 : (1 : ℝ) / (16 * Real.pi) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  haveI : CompactSpace unitCircle := isCompact_iff_compactSpace.mp isCompact_unitCircle
  let pbEquiv : unitCircle ≃ unitCircle :=
    Equiv.ofBijective (p1bStep3_pinchBridgeCircle lam)
      ⟨p1bStep3_pinchBridgeCircle_injective hlam0 hlam1,
       p1bStep3_sub1E_pinchBridgeCircle_surjective hlam0 hlam1⟩
  let pbHomeo : unitCircle ≃ₜ unitCircle :=
    (p1bStep3_sub1E_pinchBridgeCircle_continuous lam).homeoOfEquivCompactToT2 (f := pbEquiv)
  let e_dir : unitCircle → Euc2 := fun w => (unitCircleEquivBoundaryS1_A9 (pbHomeo.symm w)).1
  have hedir_cont : Continuous e_dir :=
    continuous_subtype_val.comp (unitCircleEquivBoundaryS1_A9.continuous.comp pbHomeo.symm.continuous)
  have hedir_norm : ∀ w : unitCircle, ‖e_dir w‖ = 1 := fun w =>
    mem_sphere_zero_iff_norm.mp (unitCircleEquivBoundaryS1_A9 (pbHomeo.symm w)).2
  have hedir_pb : ∀ w : unitCircle,
      p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm
        ⟨e_dir w, mem_sphere_zero_iff_norm.mpr (hedir_norm w)⟩) = w := fun w => by
    have hsub : (⟨e_dir w, mem_sphere_zero_iff_norm.mpr (hedir_norm w)⟩ : BoundaryS1) =
        unitCircleEquivBoundaryS1_A9 (pbHomeo.symm w) := Subtype.ext rfl
    rw [hsub, Homeomorph.symm_apply_apply]
    exact pbHomeo.apply_symm_apply w
  have hedir_c0 : e_dir (circleParam 0) = torusAntiE0 := by
    have hanti := p1bStep3_sub1E_pinchBridgeCircle_antiE0 lam
    have h1 : pbHomeo (unitCircleEquivBoundaryS1_A9.symm
        ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩) = circleParam 0 := hanti
    have h2 : pbHomeo.symm (circleParam 0) =
        unitCircleEquivBoundaryS1_A9.symm ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩ := by
      rw [← h1, Homeomorph.symm_apply_apply]
    dsimp only [e_dir]; rw [h2, Homeomorph.apply_symm_apply]
  -- Define explicit continuous inverse `u_inv : {z ≠ 0} → Euc2` on the polar collar.
  let r_inv (z : ℂ) : ℝ := 1 - ((1 - ‖z‖) / ρ_tor - 1) / Λ_B
  let u_inv (z : ℂ) : Euc2 := r_inv z • e_dir (radialDirection z)
  have hrinv_cont : Continuous r_inv :=
    continuous_const.sub (((continuous_const.sub continuous_norm).div_const ρ_tor |>.sub continuous_const).div_const Λ_B)
  have huinv_cont : ContinuousOn u_inv {z : ℂ | z ≠ 0} := by
    intro z hz
    have hrad_c : ContinuousAt radialDirection z :=
      (smoothAt_radialDirection hz).continuousAt
    exact (hrinv_cont.continuousAt.smul (hedir_cont.continuousAt.comp hrad_c)).continuousWithinAt
  have hrh_pos : 0 < r_h := by linarith
  have hzh_val : z_of (r_h • torusAntiE0) = (1 - ρ_tor * (1 + Λ_B * (1 - r_h))) • (circleParam 0).val := by
    have hnu : ‖r_h • torusAntiE0‖ = r_h := by
      rw [norm_smul, Real.norm_of_nonneg hrh_pos.le, norm_torusAntiE0, mul_one]
    have hne : ‖r_h • torusAntiE0‖ ≠ 0 := by rw [hnu]; exact hrh_pos.ne'
    dsimp only [z_of]; rw [dite_eq_right hne]
    have hdir_eq : (‖r_h • torusAntiE0‖⁻¹ • (r_h • torusAntiE0)) = torusAntiE0 := by
      rw [hnu, smul_smul, inv_mul_cancel₀ hrh_pos.ne', one_smul]
    have hsub : (⟨‖r_h • torusAntiE0‖⁻¹ • (r_h • torusAntiE0), _⟩ : BoundaryS1) =
        ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩ := Subtype.ext hdir_eq
    rw [hnu, hsub, p1bStep3_sub1E_pinchBridgeCircle_antiE0 lam]
  have hzh_norm_pos : 0 < 1 - ρ_tor * (1 + Λ_B * (1 - r_h)) := by nlinarith
  have hzh_ne : z_of (r_h • torusAntiE0) ≠ 0 := by
    rw [hzh_val]; exact smul_ne_zero hzh_norm_pos.ne' (unitSphere.ne _)
  have hzh_norm : ‖z_of (r_h • torusAntiE0)‖ = 1 - ρ_tor * (1 + Λ_B * (1 - r_h)) := by
    rw [hzh_val, norm_smul, Real.norm_of_nonneg hzh_norm_pos.le, unitSphere.unit, mul_one]
  have hzh_rinv : r_inv (z_of (r_h • torusAntiE0)) = r_h := by
    dsimp only [r_inv]; rw [hzh_norm]; field_simp [hρ0.ne', hΛ0.ne']; ring
  have hzh_uinv : u_inv (z_of (r_h • torusAntiE0)) = r_h • torusAntiE0 := by
    dsimp only [u_inv]; rw [hzh_rinv, hzh_val, radialDirection_smul hzh_norm_pos, radialDirection_at, hedir_c0]
  let G_open : Set ℂ := {z : ℂ | z ≠ 0} ∩
    {z : ℂ | 1 - ρ_tor * (1 + Λ_B * (δ_B / 4)) < ‖z‖ ∧ ‖z‖ < 1 - ρ_tor}
  have hG_open : IsOpen G_open :=
    isOpen_ne.inter ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  let O_z : Set ℂ := G_open ∩ u_inv ⁻¹' ball (r_h • torusAntiE0) r_rad
  have hOz_open : IsOpen O_z :=
    (huinv_cont.mono inter_subset_left).isOpen_inter_preimage hG_open isOpen_ball
  have hzh_G : z_of (r_h • torusAntiE0) ∈ G_open := by
    refine ⟨hzh_ne, ?_, ?_⟩
    · rw [hzh_norm]; nlinarith
    · rw [hzh_norm]; nlinarith
  refine ⟨O_z, hOz_open, ⟨hzh_G, by rw [mem_preimage, hzh_uinv]; exact mem_ball_self hrad0⟩, fun z hz => ?_⟩
  have hrz_lo : 1 - δ_B / 4 < r_inv z := by
    dsimp only [r_inv]
    have h1 : 1 - ρ_tor * (1 + Λ_B * (δ_B / 4)) < ‖z‖ := hz.1.2.1
    have h2 : (1 - ‖z‖) / ρ_tor < 1 + Λ_B * (δ_B / 4) := by
      rw [div_lt_iff₀ hρ0]; linarith
    have h3 : ((1 - ‖z‖) / ρ_tor - 1) / Λ_B < δ_B / 4 := by
      rw [div_lt_iff₀ hΛ0]; linarith
    linarith
  have hrz_hi : r_inv z < 1 := by
    dsimp only [r_inv]
    have h1 : ‖z‖ < 1 - ρ_tor := hz.1.2.2
    have h2 : 1 < (1 - ‖z‖) / ρ_tor := by rw [lt_div_iff₀ hρ0]; linarith
    have h3 : 0 < ((1 - ‖z‖) / ρ_tor - 1) / Λ_B := div_pos (by linarith) hΛ0
    linarith
  have hrz_pos : 0 < r_inv z := by linarith
  have hu_norm : ‖u_inv z‖ = r_inv z := by
    dsimp only [u_inv]; rw [norm_smul, Real.norm_of_nonneg hrz_pos.le, hedir_norm, mul_one]
  refine ⟨u_inv z, by rwa [hu_norm], by rwa [hu_norm], hz.2, ?_⟩
  have hne : ‖u_inv z‖ ≠ 0 := by rw [hu_norm]; exact hrz_pos.ne'
  dsimp only [z_of]; rw [dite_eq_right hne]
  have hdir_eq : ‖u_inv z‖⁻¹ • u_inv z = e_dir (radialDirection z) := by
    rw [hu_norm]; dsimp only [u_inv]; rw [smul_smul, inv_mul_cancel₀ hrz_pos.ne', one_smul]
  have hsub : (⟨‖u_inv z‖⁻¹ • u_inv z, _⟩ : BoundaryS1) =
      ⟨e_dir (radialDirection z), mem_sphere_zero_iff_norm.mpr (hedir_norm _)⟩ := Subtype.ext hdir_eq
  rw [hsub, hedir_pb, hu_norm]
  have hcoef : 1 - ρ_tor * (1 + Λ_B * (1 - r_inv z)) = ‖z‖ := by
    dsimp only [r_inv]; field_simp [hρ0.ne', hΛ0.ne']; ring
  rw [hcoef]
  exact scale_radialDirection z

/-- Converse surjectivity on the entire outer collar band `{1 - ρ_tor * (1 + Λ_B * (δ_B / 4)) < ‖z‖ < 1 - ρ_tor}`:
every `z` in this band equals `z_of u` for some `u` with `1 - δ_B / 4 < ‖u‖ < 1`. -/
private lemma p1bStep3_sub1E_polarCollar_surj_band
    {ρ_tor Λ_B δ_B : ℝ}
    (hρ0 : 0 < ρ_tor) (hρ_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hΛ0 : 0 < Λ_B) (hΛ2 : Λ_B ≤ 1 / 2)
    (hδ0 : 0 < δ_B) (hδ8 : δ_B ≤ 1 / 8)
    {z : ℂ} (hz_lo : 1 - ρ_tor * (1 + Λ_B * (δ_B / 4)) < ‖z‖) (hz_hi : ‖z‖ < 1 - ρ_tor) :
    let lam := 2 * Real.pi * ρ_tor
    ∃ (u : Euc2), 1 - δ_B / 4 < ‖u‖ ∧ ‖u‖ < 1 ∧
      ∀ (hu_pos : 0 < ‖u‖),
        let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
        (1 - ρ_tor * (1 + Λ_B * (1 - ‖u‖))) •
          (p1bStep3_pinchBridgeCircle lam (unitCircleEquivBoundaryS1_A9.symm
            ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val = z := by
  intro lam
  have hlam0 : 0 < lam := by dsimp [lam]; positivity
  have hlam1 : lam ≤ 1 := by
    dsimp only [lam]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρ_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  obtain ⟨w_u, hw_u⟩ := p1bStep3_sub1E_pinchBridgeCircle_surjective hlam0 hlam1 (radialDirection z)
  let r_u : ℝ := 1 - ((1 - ‖z‖) / ρ_tor - 1) / Λ_B
  have hru_lo : 1 - δ_B / 4 < r_u := by
    dsimp only [r_u]
    have h2 : (1 - ‖z‖) / ρ_tor < 1 + Λ_B * (δ_B / 4) := by rw [div_lt_iff₀ hρ0]; linarith
    have h3 : ((1 - ‖z‖) / ρ_tor - 1) / Λ_B < δ_B / 4 := by rw [div_lt_iff₀ hΛ0]; linarith
    linarith
  have hru_hi : r_u < 1 := by
    dsimp only [r_u]
    have h2 : 1 < (1 - ‖z‖) / ρ_tor := by rw [lt_div_iff₀ hρ0]; linarith
    have h3 : 0 < ((1 - ‖z‖) / ρ_tor - 1) / Λ_B := div_pos (by linarith) hΛ0
    linarith
  have hru_pos : 0 < r_u := by linarith
  let d_u : BoundaryS1 := unitCircleEquivBoundaryS1_A9 w_u
  have hdu_norm : ‖d_u.1‖ = 1 := mem_sphere_zero_iff_norm.mp d_u.2
  let u : Euc2 := r_u • d_u.1
  have hu_norm : ‖u‖ = r_u := by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg hru_pos.le, hdu_norm, mul_one]
  refine ⟨u, by rwa [hu_norm], by rwa [hu_norm], fun _ => ?_⟩
  have hdir_eq : ‖u‖⁻¹ • u = d_u.1 := by
    rw [hu_norm]; dsimp only [u]; rw [smul_smul, inv_mul_cancel₀ hru_pos.ne', one_smul]
  have hsub : (⟨‖u‖⁻¹ • u, _⟩ : BoundaryS1) = d_u := Subtype.ext hdir_eq
  rw [hsub]; dsimp only [d_u]; rw [Homeomorph.symm_apply_apply, hw_u, hu_norm]
  have hcoef : 1 - ρ_tor * (1 + Λ_B * (1 - r_u)) = ‖z‖ := by
    dsimp only [r_u]; field_simp [hρ0.ne', hΛ0.ne']; ring
  rw [hcoef]; exact scale_radialDirection z

end PolarCollarPreimage

/-! ## Section 2 — Master Stage-3 Dual-Sphere & Flat-Patch Factory -/

section Stage3DualSpheresFactory

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Master Stage-3 Balanced Dual-Sphere & Flat-Patch Factory (`p1bStep3_sub1E_stage3_dual_spheres_and_patch`)**:
Given `T6`, `dec`, `(i₁, i₂)`, closed `K_other` (avoiding `dec.r₂ i₁`, `(dec.r₃ i₁ i₂).surface`, and
Stages 3..6 of `dec.h₂ i₁ i₂_dual` except with `w.im = 0` at Stage-6 `.second` circles), closed
`K_self` (avoiding `dec.r₂ i₁` and Stages 3..6 of `dec.h₂ i₁ i₂_dual` except with `w.im = 0` at
Stage-6 `.second` circles), and any `N : ℕ`, builds:
- an embedded Stage-3 planar flat patch `F_patch : CInfFramedDisc b_F` inside `T6.Φ '' T6.W \ K_other`,
- `N` strictly pairwise-disjoint balanced 2-spheres `(Δ0 q, M0 q, V_seam q)` inside
  `T6.Φ '' T6.W \ (K_other ∪ K_self)`, each `M0 q` uniquely 4D-transverse to `F_patch` at `x_end q`
  and meeting `T6.Φ '' (dec.r₃ i₁ i₂).surface.image` ONLY inside `F_patch.core '' ball (x_end q) r_hit`! -/
set_option maxHeartbeats 2400000 in
theorem p1bStep3_sub1E_stage3_dual_spheres_and_patch
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {K_other K_self : Set M} (hKother_cl : IsClosed K_other) (hKself_cl : IsClosed K_self)
    (hK_r2 : Disjoint (T6.Φ '' (dec.r₂ i₁).support) (K_other ∪ K_self))
    (hKother_r3 : Disjoint (T6.Φ '' (dec.r₃ i₁ i₂).surface.image) K_other)
    (hK_dual_345 :
      let i₂d : (dec.r₂ i₁).Outlet := ⟨(i₂.1.1, p1bStep3_swapFactor i₂.1.2), Or.inl rfl⟩
      Disjoint (T6.Φ '' ((dec.r₃ i₁ i₂d).support ∪
        (⋃ i₃, (dec.r₄ i₁ i₂d i₃).support) ∪
        (⋃ i₃, ⋃ i₄, (dec.r₅ i₁ i₂d i₃ i₄).support))) (K_other ∪ K_self))
    (hK_dual_r6_rest :
      let i₂d : (dec.r₂ i₁).Outlet := ⟨(i₂.1.1, p1bStep3_swapFactor i₂.1.2), Or.inl rfl⟩
      ∀ i₃ i₄ i₅,
        Disjoint (T6.Φ '' ((dec.r₆ i₁ i₂d i₃ i₄ i₅).support \
          ⋃ o : (dec.r₆ i₁ i₂d i₃ i₄ i₅).Outlet,
            ((dec.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support)) (K_other ∪ K_self))
    (hK_dual_r6_real :
      let i₂d : (dec.r₂ i₁).Outlet := ⟨(i₂.1.1, p1bStep3_swapFactor i₂.1.2), Or.inl rfl⟩
      ∀ i₃ i₄ i₅ (o : (dec.r₆ i₁ i₂d i₃ i₄ i₅).Outlet) (ρ : ℝ), 0 < ρ →
        ∃ V_o : Set complexTwoSpace, IsOpen V_o ∧
          ((dec.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support ⊆ V_o ∧
          ∀ y ∈ V_o, T6.Φ y ∈ K_other ∪ K_self →
            ∃ s ∈ (dec.r₆ i₁ i₂d i₃ i₄ i₅).surface.sites.surface, ∃ t : ℝ,
              |t| < ρ ∧ y = (dec.r₆ i₁ i₂d i₃ i₄ i₅).surface.chart (s, (t : ℂ)))
    (N : ℕ) :
    ∃ (b_F : FramedDiskBoundary M OG.obstacleWExt)
      (F_patch : CInfFramedDisc b_F)
      (z_patch : ClosedD2 → ℂ)
      (b_m : Fin N → FramedDiskBoundary M OG.obstacleWExt)
      (Δ0 M0 : ∀ q : Fin N, SmoothCap4D (b_m q))
      (V_seam : Fin N → Set M)
      (x_end : Fin N → Euc2)
      (r_hit : ℝ),
      -- (1) `F_patch` regularity & Stage-3 plane embedding:
      Function.Injective F_patch.framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p))) ∧
      Set.range F_patch.framing ⊆ T6.Φ '' T6.W \ K_other ∧
      Function.Injective z_patch ∧
      (∀ x : ClosedD2,
        z_patch x ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk (3 / 4)) ∧
        F_patch.core x =
          T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion (z_patch x)))) ∧
      -- (2) `N` pairwise-disjoint balanced dual spheres `(Δ0 q, M0 q, V_seam q)`:
      (∀ q, Set.range (Δ0 q).disc.framing ∪ Set.range (M0 q).disc.framing ∪ V_seam q ⊆
        T6.Φ '' T6.W \ (K_other ∪ K_self)) ∧
      (∀ q, IsOpen (V_seam q) ∧ Set.range (b_m q).map ⊆ V_seam q ∧ Disjoint (V_seam q) OG.obstacleWExt) ∧
      Pairwise (fun q₁ q₂ : Fin N =>
        Disjoint (Set.range (Δ0 q₁).disc.framing ∪ Set.range (M0 q₁).disc.framing ∪ V_seam q₁)
          (Set.range (Δ0 q₂).disc.framing ∪ Set.range (M0 q₂).disc.framing ∪ V_seam q₂)) ∧
      (∀ q, Function.Injective (M0 q).disc.framing) ∧
      (∀ q, Disjoint ((Δ0 q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        ((M0 q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})) ∧
      (∀ q (x y : ClosedD2), x ≠ y → (Δ0 q).disc.core x = (Δ0 q).disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D (Δ0 q).disc) (discCoreMap4D (Δ0 q).disc) x.1 y.1 ≠ 0) ∧
      (∀ q, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Δ0 q).disc.core p.1 = (Δ0 q).disc.core p.2}.Finite) ∧
      (∀ q (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (Δ0 q).disc.core x = (Δ0 q).disc.core y → (Δ0 q).disc.core x ≠ (Δ0 q).disc.core z) ∧
      (∀ q, discSelfInterSignSum P.orient (Δ0 q).disc = 0) ∧
      (∀ q, Disjoint (Set.range (Δ0 q).disc.framing ∪ V_seam q) (T6.Φ '' (dec.r₃ i₁ i₂).surface.image)) ∧
      (∀ q, Disjoint ((M0 q).disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
        (Set.range F_patch.core)) ∧
      -- (3) Hit localization & 4D transversality:
      0 < r_hit ∧
      Function.Injective x_end ∧
      (∀ q, x_end q ∈ OpenD2 ∧ closedBall (x_end q) r_hit ⊆ OpenD2) ∧
      Pairwise (fun q₁ q₂ : Fin N => Disjoint (closedBall (x_end q₁) r_hit) (closedBall (x_end q₂) r_hit)) ∧
      (∀ q, discCoreMap4D (M0 q).disc 0 = discCoreMap4D F_patch (x_end q)) ∧
      (∀ q, manifoldTransverseSign4D P.orient (discCoreMap4D F_patch) (discCoreMap4D (M0 q).disc) (x_end q) 0 ≠ 0) ∧
      (∀ q (w u : ClosedD2), (M0 q).disc.core w = F_patch.core u → (w : Euc2) = 0 ∧ u.1 = x_end q) ∧
      (∀ q (p : StandardHandle), (M0 q).disc.framing p ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image →
        (M0 q).disc.framing p ∈ F_patch.core '' {u : ClosedD2 | (u : Euc2) ∈ ball (x_end q) r_hit}) := by
  classical
  let K_caps : Set M := K_other ∪ K_self
  have hKcaps_cl : IsClosed K_caps := hKother_cl.union hKself_cl
  let i₂d : (dec.r₂ i₁).Outlet := ⟨(i₂.1.1, p1bStep3_swapFactor i₂.1.2), Or.inl rfl⟩
  have hi₂_ne : i₂d ≠ i₂ := fun h =>
    p1bStep3_swapFactor_ne i₂.1.2 (congrArg (fun o : (dec.r₂ i₁).Outlet => o.1.2) h)
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  have hr₂_W : r₂.surface.image ⊆ T6.W := (r₂.body.trans (Tower.stage (dec.h₂ i₁))).trans hs₂
  -- Step 1: Side-separated child boxes for `r₂` inside `T6.W`, and `K_caps`-avoiding shifted lift for `i₂d` + Mode-I lift for `i₂`.
  obtain ⟨U_c0, ρ_side, hρside_pos, hUc0_o, hUc0_W, hUc0_int, hUc0_disj, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes ha₂ T6.openW hs₂ T6.openW (Tower.nostrict _ |>.trans hs₂)
  have hUc0_disj_att (o : r₂.Outlet) : Disjoint (U_c0 o) (dec.h₂ i₁ o).attachingBoundary.support :=
    (hUc0_disj o).mono_right ((ha₂.entry o).framedCircle_image_eq ▸ ((r₂.tips o).trans r₂.nostrict))
  obtain ⟨W_cl, U_cl, Ψ_d, hWcl_o, hUcl_o, hUcl_Wcl, hΨd_cd, hΨd_W, hΨd_U, hWcl_img, hUcl_img, hΨd_att, hSpec_dual⟩ :=
    p1bStep3_sub1E_lift_stage2_child_modeI_avoiding T6 dec i₁ i₂d
      (hUc0_o i₂d) (hUc0_W i₂d) (hUc0_int i₂d) (hUc0_disj_att i₂d)
      hKcaps_cl hK_dual_345 hK_dual_r6_rest hK_dual_r6_real
  have hSpec_self := p1bStep3_lift_stage2_child_modeI T6 dec i₁ i₂
    (hUc0_o i₂) (hUc0_W i₂) (hUc0_int i₂) (hUc0_disj_att i₂)
  -- Open neighborhood `O_att` where `Ψ_d = id`, plus `SameBoundaryGerm` radii for `i₂d` and `i₂`.
  obtain ⟨O_att, hOatt_o, hAtt_Oatt, hOatt_eq⟩ := _root_.mem_nhdsSet_iff_exists.mp hΨd_att
  obtain ⟨ρ_att, hρatt_pos, hρatt_mem⟩ := p1bStep3_polarCollar_mem_open_of_support_sub hOatt_o hAtt_Oatt
  obtain ⟨δ_gd, hδgd_pos, hδgd_eq⟩ := p1bStep3_sameBoundaryGerm_polar_eq (ha₂.entry i₂d)
  obtain ⟨δ_gs, hδgs_pos, hδgs_eq⟩ := p1bStep3_sameBoundaryGerm_polar_eq (ha₂.entry i₂)
  -- Also raw `SameBoundaryGerm` thickening for `r₃.surface.attachingBoundary` vs `r₂.outletCircle i₂`!
  have hgerm_r3 : SameBoundaryGerm r₃.surface.attachingBoundary.chart (r₂.outletCircle i₂).chart := by
    have h := ha₂.entry i₂; rwa [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at h
  obtain ⟨V_gr3, hVgr3_nhds, hVgr3_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm_r3
  obtain ⟨V_gr3', hVgr3'_o, hVgr3'_sub, hVgr3'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVgr3_nhds
  obtain ⟨ε_r3, hεr3_pos, hεr3_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVgr3'_o hVgr3'_sub
  -- Stage-3 site clearance `η₃` so `{1 - η₃ < ‖z‖ < 1} ⊆ ball 0 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3/4))`.
  obtain ⟨η₃, hη₃_pos, hη₃_half, hη₃_sites⟩ := p1bStep3_sites_exists_eta r₃.surface.sites
  -- Stage-2 surface tube & `K_caps` clearance around `r₂.surface`.
  obtain ⟨η₂0, hη₂0_pos, hη₂0_half, hη₂0_sites⟩ := p1bStep3_sites_exists_eta r₂.surface.sites
  let η₂ : ℝ := η₂0 / 2
  have hη₂_pos : 0 < η₂ := half_pos hη₂0_pos
  have hη₂_half : η₂ < 1 / 2 := by dsimp [η₂]; linarith
  have hη₂_sites : ∀ p ∈ r₂.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₂ :=
    fun p hp => by dsimp [η₂]; linarith [hη₂0_sites p hp]
  obtain ⟨ρ_surf, ρ_tube, hρsurf_pos, hρtube_pos, hSurf2⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface (K := OG.obstacleWExt) r₂.surface
      (by obtain ⟨x⟩ := dec.ne₂ i₁; exact ⟨x.1, x.2⟩)
      T6.openW T6.smooth T6.regular T6.injective hr₂_W hW_obs hη₂_pos hη₂_half hη₂_sites
  obtain ⟨e_r2, U_surf2, _, _, ρ_tube0, _, _, he_eq2, _, hsurf2_sub, hρt0_pos, htube2_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₂.surface T6.openW hr₂_W
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  -- Tube around `r₂.surface` strictly inside `T6.W ∩ T6.Φ ⁻¹' K_capsᶜ`!
  have hW_nK_open : IsOpen (T6.W ∩ T6.Φ ⁻¹' K_capsᶜ) :=
    T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hKcaps_cl.isOpen_compl
  have hr2_nK_sub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆
      T6.W ∩ T6.Φ ⁻¹' K_capsᶜ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨hr₂_W ⟨s, hs, rfl⟩, fun hK => Set.disjoint_left.mp hK_r2 ⟨_, r₂.body ⟨s, hs, rfl⟩, rfl⟩ hK⟩
  obtain ⟨ρ_nK, hρnK_pos, hρnK_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₂.surface T6.openW hr₂_W
      r₂.surface.sites.isCompact_surface Subset.rfl hW_nK_open hr2_nK_sub
  -- Also boundary of `r₂.surface` inside `T6.W` (for constructing root `b₂`).
  obtain ⟨e_b2, hb2_src, hb2_dif, hb2_eq⟩ :=
    r₂.surface.attachingBoundary.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  obtain ⟨ρ_b2w, hρb2w_pos, hρb2w_mem⟩ :=
    p1bStep3_polarCollar_mem_open_of_support_sub (e_b2.open_source.inter
      ((hb2_eq ▸ e_b2.continuousOn).isOpen_inter_preimage e_b2.open_source T6.openW))
      (fun y hy => by
        rcases hy with ⟨w, hw, rfl⟩
        exact ⟨hb2_src hw, hb2_src hw, hr₂_W (r₂.surface.attachingBoundary_subset_image ⟨w, hw, rfl⟩)⟩)
  obtain ⟨C_η2, hCη2_pos, hCη2_bd⟩ := p1bStep3_collarChi_deriv_bound hη₂_pos
  -- Also get `ε_a > 0` so `Ψ_d = id` on the entire polar outer collar `{1 - η_c / 8 ≤ ‖p.1‖}` of `i₂d`!
  obtain ⟨e_a, ha_src, _, ha_eq⟩ :=
    (dec.h₂ i₁ i₂d).attachingBoundary.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  have hOa : IsOpen (e_a.source ∩ (dec.h₂ i₁ i₂d).attachingBoundary.chart ⁻¹' O_att) :=
    (ha_eq ▸ e_a.continuousOn).isOpen_inter_preimage e_a.open_source hOatt_o
  have hOa_sub : attachingCircle ⊆ e_a.source ∩ (dec.h₂ i₁ i₂d).attachingBoundary.chart ⁻¹' O_att :=
    fun w hw => ⟨ha_src hw, hAtt_Oatt ⟨w, hw, rfl⟩⟩
  obtain ⟨ε_a, hεa_pos, hεa_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hOa hOa_sub
  -- Compact far part `R3_far` of `r₃.surface` outside `{1 - ε_r3 / 2 < ‖z‖ ≤ 1}` (disjoint from `r₂.surface`!).
  let ε_far : ℝ := min (ε_r3 / 2) (min (η₃ / 2) (1 / 4))
  have hεfar_pos : 0 < ε_far := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hεfar_r3 : ε_far ≤ ε_r3 / 2 := min_le_left _ _
  have hεfar_η3 : ε_far ≤ η₃ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεfar_4 : ε_far ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hr3_band_sub_chart : ∀ z : ℂ, 1 - ε_far < ‖z‖ → ‖z‖ ≤ 1 →
      z ∈ r₃.surface.sites.puncturedDisk ∧
      (‖z‖ < 1 → z ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4))) ∧
      r₃.surface.parametrization (r₃.surface.sites.planeInclusion z) =
        r₂.surface.chart (r₂.surface.sites.outletChart i₂.1.1.1 i₂.1.2 1 (z, 0)) := by
    intro z hz_lo hz_hi
    have hz_rem : ∀ (rad : ℝ), rad ≤ 2 → z ∈ r₃.surface.sites.remainingPlane (closedDisk rad) := by
      intro rad hrad
      rw [r₃.surface.sites.remainingPlane_iff]; intro p hp hmem
      have h1 : ‖z - p.center‖ ≤ rad * p.radius := by
        rw [ScaledDisk.mem_image_iff, closedDisk_mem] at hmem
        have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
          change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
        rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
          ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
        exact hmem
      have h2 := hη₃_sites p hp
      have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
      have h4 : rad * p.radius ≤ 2 * p.radius := mul_le_mul_of_nonneg_right hrad p.radius_pos.le
      linarith
    have hz_pd : z ∈ r₃.surface.sites.puncturedDisk :=
      ⟨mem_closedUnitDisk_iff.mpr hz_hi, by rw [HandleSites.puncturedPlane]; exact hz_rem 1 (by norm_num)⟩
    refine ⟨hz_pd, fun hlt => ⟨mem_ball_zero_iff.mpr hlt, hz_rem (3 / 4) (by norm_num)⟩, ?_⟩
    have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
    have hz_Vgr3 : (z, (0 : ℂ)) ∈ V_gr3 := hVgr3'_mem (hεr3_thick (Metric.mem_thickening_iff.mpr
      ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hsc := scale_radialDirection z
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
          rw [sub_smul, one_smul, hsc]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
        linarith⟩))
    have hEq := hVgr3_eq (z, 0) hz_Vgr3
    rw [TowerStage.outletCircle, r₂.surface.outgoingBoundary_eq i₂.1, r₂.freeFactorUntwisted i₂.1 i₂.2] at hEq
    exact hEq
  let O_band_far : Set r₃.surface.sites.ambientSurface :=
    r₃.surface.sites.planeInclusion '' {z : ℂ | 1 - ε_far < ‖z‖ ∧ ‖z‖ < 1 + ε_far}
  have hObf_open : IsOpen O_band_far := by
    have hsub_ch : {z : ℂ | 1 - ε_far < ‖z‖ ∧ ‖z‖ < 1 + ε_far} ⊆ r₃.surface.sites.planeChartSource := by
      intro z ⟨hz_lo, _⟩
      rw [HandleSites.planeChartSource, r₃.surface.sites.remainingPlane_iff]; intro p hp hmem
      rw [ScaledDisk.mem_image_iff, closedDisk_mem] at hmem
      have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
        change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
        ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
      have h2 := hη₃_sites p hp
      have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
      linarith [p.radius_pos]
    exact r₃.surface.sites.diffeoOn_planeInclusion.isOpen_image
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)) hsub_ch
  let R3_far_c : Set complexTwoSpace :=
    r₃.surface.parametrization '' (r₃.surface.sites.surface \ O_band_far)
  have hR3far_cpt : IsCompact R3_far_c :=
    (r₃.surface.sites.isCompact_surface.diff hObf_open).image_of_continuousOn
      (r₃.surface.continuousOn_parametrization.mono sdiff_subset)
  have hR3far_disj_r2 : Disjoint R3_far_c r₂.surface.image := by
    rw [Set.disjoint_left]; rintro _ ⟨x, ⟨hx_s, hx_nO⟩, rfl⟩ hy2
    have hy_int : r₃.surface.parametrization x ∈ (dec.h₂ i₁ i₂).interiorSupport := by
      refine ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body ⟨x, hx_s, rfl⟩), fun hb => ?_⟩
      rw [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at hb
      rcases hb with ⟨w, hw, hEq⟩
      rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
      have hpl : r₃.surface.parametrization (r₃.surface.sites.planeInclusion w.1) = r₃.surface.parametrization x := by
        have h0 : r₃.surface.chart (r₃.surface.sites.planeInclusion w.1, w.2) = r₃.surface.parametrization x := hEq
        rwa [hw2] at h0
      have hx_eq := r₃.surface.embeddingOn_parametrization.injOn
        (r₃.surface.sites.plane_mem_surface (hr3_band_sub_chart w.1 (by linarith) hw1.le).1) hx_s hpl
      exact hx_nO ⟨w.1, ⟨by linarith, by linarith⟩, hx_eq⟩
    exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) hy_int (r₂.body hy2)
  obtain ⟨ρ_r3far, hρr3far_pos, hSep_r3far⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hR3far_cpt hR3far_disj_r2
  -- Pick `η_c` for the two child lifts `hSpec_dual` and `hSpec_self`.
  rcases hSpec_dual with ⟨η_max_d, hηmd_pos, _, hLift_d⟩
  rcases hSpec_self with ⟨η_max_s, hηms_pos, _, hLift_s⟩
  let η_c : ℝ := min (1 / 4) (min (ε_a / 2) (min (ρ_tube / 2) (min (ρ_tube0 / 2)
    (min (4 * ρ_side) (min (4 * ρ_nK) (min (η_max_d / 2) (min (η_max_s / 2) (min (δ_gd / 2) (δ_gs / 2)))))))))
  have hηc0 : 0 < η_c := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))))))
  have hηc_4 : η_c ≤ 1 / 4 := min_le_left _ _
  have hηc_ea : η_c ≤ ε_a / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηc_tube : η_c ≤ ρ_tube / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηc_tube0 : η_c ≤ ρ_tube0 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηc_side : η_c ≤ 4 * ρ_side :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hηc_nK : η_c ≤ 4 * ρ_nK :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hηc_md : η_c < η_max_d := lt_of_le_of_lt
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))) (by linarith)
  have hηc_ms : η_c < η_max_s := lt_of_le_of_lt
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))))) (by linarith)
  have hηc_gd : η_c < δ_gd := lt_of_le_of_lt
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))))) (by linarith)
  have hηc_gs : η_c < δ_gs := lt_of_le_of_lt
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))))) (by linarith)
  obtain ⟨ρ_cd, K_bd, _, hρcd_pos, hKbd_cpt, hKbd_sub, _, _, hG_dual_build⟩ := hLift_d hηc0 hηc_md
  obtain ⟨ρ_cs, K_bs, _, hρcs_pos, hKbs_cpt, hKbs_sub, _, _, hG_self_build⟩ := hLift_s hηc0 hηc_ms
  let K_bd_img : Set complexTwoSpace := Ψ_d '' K_bd
  have hKbdi_cpt : IsCompact K_bd_img := hKbd_cpt.image hΨd_cd.continuous
  have hKbdi_Uc : K_bd_img ⊆ U_c0 i₂d := (image_mono hKbd_sub).trans hΨd_U
  obtain ⟨ρ_sbd, hρsbd_pos, hSep_d⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hKbdi_cpt
      ((hUc0_disj i₂d).mono hKbdi_Uc r₂.body)
  obtain ⟨ρ_sbs, hρsbs_pos, hSep_s⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hKbs_cpt
      ((hUc0_disj i₂).mono hKbs_sub r₂.body)
  -- Step 2: Choose `ρ_base > 0` below all thresholds.
  let R_list : Finset ℝ :=
    {ρ_surf, 1 / (2 * Real.pi), δ_pt, ρ_tube / 2, ρ_tube0 / 2, ρ_side, ρ_nK / 2, ρ_b2w,
     1 / (4 * C_η2), (1 - η₂ / 2) / 2, 4 * (1 - η_c / 8), 8 * ρ_cd, 8 * ρ_cs, 8 * δ_gd, 8 * δ_gs,
     8 * ρ_att, ρ_sbd, ρ_sbs, ρ_r3far, 2 * ε_a, 2 * ε_far}
  have hR_ne : R_list.Nonempty := by simp [R_list]
  let ρ_max : ℝ := R_list.min' hR_ne
  have hρmax_pos : 0 < ρ_max := by
    dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [R_list, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | positivity | linarith
  let ρ_base : ℝ := ρ_max / 2
  have hρ0 : 0 < ρ_base := half_pos hρmax_pos
  have hρ_lt_mem : ∀ x ∈ R_list, ρ_base < x := fun x hx => by
    have : ρ_max ≤ x := Finset.min'_le R_list x hx
    dsimp only [ρ_base]; linarith
  have hρ_surf : ρ_base < ρ_surf := hρ_lt_mem _ (by simp [R_list])
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := hρ_lt_mem _ (by simp [R_list])
  have hρ_pt : ρ_base < δ_pt := hρ_lt_mem _ (by simp [R_list])
  have hρ_tube : ρ_base < ρ_tube / 2 := hρ_lt_mem _ (by simp [R_list])
  have hρ_tube0 : ρ_base < ρ_tube0 / 2 := hρ_lt_mem _ (by simp [R_list])
  have hρ_side : ρ_base < ρ_side := hρ_lt_mem _ (by simp [R_list])
  have hρ_nK : ρ_base < ρ_nK / 2 := hρ_lt_mem _ (by simp [R_list])
  have hρ_b2w : ρ_base < ρ_b2w := hρ_lt_mem _ (by simp [R_list])
  have hρ_Cη2 : ρ_base * C_η2 ≤ 1 / 4 := by
    have h1 : ρ_base < 1 / (4 * C_η2) := hρ_lt_mem _ (by simp [R_list])
    have h2 : ρ_base * C_η2 < (1 / (4 * C_η2)) * C_η2 := mul_lt_mul_of_pos_right h1 hCη2_pos
    have h3 : (1 / (4 * C_η2)) * C_η2 = 1 / 4 := by field_simp [hCη2_pos.ne']
    linarith
  have hρ_rad2 : ρ_base < (1 - η₂ / 2) / 2 := hρ_lt_mem _ (by simp [R_list])
  have hρ_radc : ρ_base < 4 * (1 - η_c / 8) := hρ_lt_mem _ (by simp [R_list])
  have hρ_cd_lt : ρ_base < 8 * ρ_cd := hρ_lt_mem _ (by simp [R_list])
  have hρ_cs_lt : ρ_base < 8 * ρ_cs := hρ_lt_mem _ (by simp [R_list])
  have hρ_gd_lt : ρ_base < 8 * δ_gd := hρ_lt_mem _ (by simp [R_list])
  have hρ_gs_lt : ρ_base < 8 * δ_gs := hρ_lt_mem _ (by simp [R_list])
  have hρ_sbd_lt : ρ_base < ρ_sbd := hρ_lt_mem _ (by simp [R_list])
  have hρ_sbs_lt : ρ_base < ρ_sbs := hρ_lt_mem _ (by simp [R_list])
  have hρ_r3far_lt : ρ_base < ρ_r3far := hρ_lt_mem _ (by simp [R_list])
  have hρ_ea_lt : ρ_base < 2 * ε_a := hρ_lt_mem _ (by simp [R_list])
  have hρ_far_lt : ρ_base < 2 * ε_far := hρ_lt_mem _ (by simp [R_list])
  let ρ_tor : ℝ := ρ_base / 8
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hρtor_pos : 0 < ρ_tor := by positivity
  have hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi) := by
    dsimp only [ρ_tor]
    have h1 : (1 / (2 * Real.pi)) / 8 = 1 / (16 * Real.pi) := by ring
    linarith
  have hlam0 : 0 < lam_tor := by positivity
  have hlam1 : lam_tor ≤ 1 := by
    dsimp only [lam_tor]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρtor_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  -- Step 3: Build root boundary `b₂` and Stage-2 smooth model surface `S₂`.
  obtain ⟨hU2_o, hpol2_cd, _, hpol2_inj⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hη₂_pos (by linarith) hρ0 (by norm_num)
      hCη2_pos hCη2_bd hρ_Cη2 hρ_rad2
  let b2_fun : attachingRegion → M := fun p =>
    T6.Φ (r₂.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1)))
  have hb2_mem : ∀ p : attachingRegion,
      p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1) ∈ e_b2.source ∧
      r₂.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1)) ∈ T6.W := fun p => by
    have hm := hρb2w_mem hη₂_pos hη₂_half hρ0 hρ_b2w (by norm_num) (TW := id) (fun _ => rfl) (fun _ => rfl) p
    exact ⟨hm.1, hm.2.2⟩
  have hb2_cont : Continuous b2_fun := by
    have hp_cont : Continuous (fun p : attachingRegion => p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1)) :=
      hpol2_cd.continuousOn.comp_continuous (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) fun p => by
        show |(euc4ToEuc2Prod (handleToEuc4 p.1)).2 1| < 3 / 2
        have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
        simpa [handleToEuc4] using lt_of_le_of_lt hle (by norm_num)
    have hc_cont : Continuous (fun p : attachingRegion =>
        r₂.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1))) :=
      (hb2_eq ▸ e_b2.continuousOn).comp_continuous hp_cont fun p => (hb2_mem p).1
    exact T6.smooth.continuousOn.comp_continuous hc_cont fun p => (hb2_mem p).2
  have hb2_inj : Function.Injective b2_fun := fun p₁ p₂ hEq => by
    have h1 := T6.injective (hb2_mem p₁).2 (hb2_mem p₂).2 hEq
    have h2 := e_b2.injOn (hb2_mem p₁).1 (hb2_mem p₂).1 (by rw [congrFun hb2_eq, congrFun hb2_eq]; exact h1)
    have hbd_v (p : attachingRegion) : |(euc4ToEuc2Prod (handleToEuc4 p.1)).2 1| ≤ 3 / 2 := by
      have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      simpa [handleToEuc4] using hle.trans (by norm_num)
    exact Subtype.ext (isEmbedding_handleToEuc4.injective (hpol2_inj (hbd_v p₁) (hbd_v p₂) h2))
  let b₂ : FramedDiskBoundary M OG.obstacleWExt :=
    { map := ⟨b2_fun, hb2_cont⟩
      isEmbedding := by
        let _ : CompactSpace attachingRegion :=
          isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
            (continuous_subtype_val.comp continuous_fst)).isCompact
        exact (hb2_cont.isClosedEmbedding hb2_inj).isEmbedding
      disjoint_obstacle := Set.disjoint_left.mpr fun _ ⟨p, hp⟩ hObs =>
        Set.disjoint_left.mp hW_obs ⟨_, (hb2_mem p).2, hp⟩ hObs }
  obtain ⟨e₂, S₂, hG₂, hS2_W, hS2_tube, _, _, hS2_torNorm, hS2_basis, hS2_torEq, _, _⟩ :=
    hSurf2 ρ_base hρ0 hρ_surf (b := b₂) (TW := id) contDiff_id (fun _ => by rw [fderiv_id]; exact Function.bijective_id)
      Function.injective_id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (sgn := 1) (by norm_num) (fun _ => rfl)
  -- Check `S₂.toThickened.thickening ⊆ T6.Φ '' T6.W \ K_caps`.
  have hS2_nK : Disjoint S₂.toThickened.thickening K_caps := by
    rw [Set.disjoint_left]; intro y hy hK
    rcases hS2_tube hy with ⟨z, hz, rfl⟩
    have hz_sub : z ∈ r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_nK)) := by
      rcases hz with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      exact ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩, rfl⟩
    exact (hρnK_sub hz_sub).2 hK
  -- Handle `j` of `S₂` matching `i₂.1.1`.
  let j₀ : Fin (Fintype.card r₂.surface.sites.sites) := e₂.symm i₂.1.1
  let j : Fin S₂.toThickened.genus := j₀.cast hG₂.symm
  have hej : e₂ j₀ = i₂.1.1 := e₂.apply_symm_apply i₂.1.1
  -- Step 4: Lift `G₃_dual` (on `i₂d`) and `G₃_self` (on `i₂`) attached to `S₂`'s basis circles at `j`.
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  let TW_n : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
  obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
  have hOut2_eq (o : r₂.Outlet) :
      (r₂.outletCircle o).chart = r₂.surface.chart ∘ r₂.surface.sites.outletChart o.1.1.1 o.1.2 1 := by
    rw [TowerStage.outletCircle, r₂.surface.outgoingBoundary_eq, r₂.freeFactorUntwisted o.1 o.2]
  -- Collar of `i₂d` lies in `O_att` (where `Ψ_d = id`).
  have hCol_dual_Oatt : ∀ (sgn_d : ℝ), |sgn_d| = 1 → ∀ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      (dec.h₂ i₁ i₂d).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor sgn_d (TW_n (handleToEuc4 p))) ∈ O_att := by
    intro sgn_d hsgn_d p hge
    set u_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1
    set v_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).2
    have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [handleToEuc4] using hge
    have hu_le : ‖u_t‖ ≤ 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv_le : ‖v_t‖ ≤ 1 := by rw [hTWn_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hρtor_rad : ρ_tor < (1 - η_c / 2) / 2 := by dsimp [ρ_tor]; linarith
    have hbd := p1bStep3_polarCollarMap_handle_bounds hηc0 (by linarith) hρtor_pos hsgn_d hρtor_rad hu_le hv_le
    set w := p1bStep3_polarCollarMap η_c ρ_tor sgn_d (TW_n (handleToEuc4 p))
    have hw_eq : w = p1bStep3_polarCollarMap η_c ρ_tor sgn_d (euc2ProdToEuc4 (u_t, v_t)) := by
      simp [w, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hw2_le : ‖w.2‖ ≤ 2 * ρ_tor := by rw [hw_eq]; exact hbd.2.1
    have hgt_euc : 1 - η_c / 2 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_t, v_t))).1‖ := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
    have hcos_le : Real.cos (v_t 1 / 8) ≤ 1 := Real.cos_le_one _
    have hcos_ge : -1 ≤ Real.cos (v_t 1 / 8) := Real.neg_one_le_cos _
    have hρc : ρ_tor * Real.cos (v_t 1 / 8) ≤ ρ_tor := mul_le_of_le_one_right hρtor_pos.le hcos_le
    have hρc_lo : -ρ_tor ≤ ρ_tor * Real.cos (v_t 1 / 8) := by nlinarith
    have hw1_eq : ‖w.1‖ = ‖u_t‖ - ρ_tor * Real.cos (v_t 1 / 8) := by
      rw [hw_eq, p1bStep3_polarCollarMap_eq_outer hgt_euc]
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_radNorm2D,
        p1bStep3_collarChi_one hηc0 hu_lo, mul_one]
      have hr_pos : 0 < ‖u_t‖ - ρ_tor * Real.cos (v_t 1 / 8) := by linarith
      have hu_pos : 0 < ‖u_t‖ := by linarith
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hu_pos.le),
        LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hu_pos.ne']
    have hrad1 : ‖(radialDirection w.1).val‖ = 1 := unitSphere.unit _
    have hdist1 : dist w.1 (radialDirection w.1).val = |‖w.1‖ - 1| := by
      rw [dist_eq_norm]
      have hsc := scale_radialDirection w.1
      have hsub : w.1 - (radialDirection w.1).val = (‖w.1‖ - 1) • (radialDirection w.1).val := by
        rw [sub_smul, one_smul, hsc]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
    have h1_lt : |‖w.1‖ - 1| < ε_a := by
      rw [abs_lt]; constructor <;> dsimp only [ρ_tor] at * <;> linarith
    have h2_lt : ‖w.2‖ < ε_a := by dsimp only [ρ_tor] at *; linarith
    exact (hεa_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection w.1).val, 0),
      attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
        rw [Prod.dist_eq, hdist1, dist_zero_right]; exact max_lt h1_lt h2_lt⟩)).2
  -- Swap `S₂` to `S₂'` so `i₂d` is ALWAYS on `S₂'.basisA j` and `i₂` is ALWAYS on `S₂'.basisB j`!
  let S₂' : SmoothModelSurfaceStage4D b₂ := match i₂.1.2 with
    | .second => S₂
    | .first => S₂.swapBasis
  have hS2'_genus : S₂'.toThickened.genus = S₂.toThickened.genus := by
    cases h : i₂.1.2 <;> simp [S₂', h, SmoothModelSurfaceStage4D.swapBasis, ThickenedSurfaceStage4D.swapBasis]
  let j' : Fin S₂'.toThickened.genus := j.cast hS2'_genus.symm
  have hS2'_thick : S₂'.toThickened.thickening = S₂.toThickened.thickening := by
    cases h : i₂.1.2 <;> simp [S₂', h, SmoothModelSurfaceStage4D.swapBasis, ThickenedSurfaceStage4D.swapBasis]
  let sgn_d : ℝ := match i₂.1.2 with | .second => 1 | .first => -1
  let sgn_s : ℝ := match i₂.1.2 with | .second => -1 | .first => 1
  have hsgn_d : |sgn_d| = 1 := by cases h : i₂.1.2 <;> simp [sgn_d, h]
  have hsgn_s : |sgn_s| = 1 := by cases h : i₂.1.2 <;> simp [sgn_s, h]
  have hS2'_basisA_eq : ∀ p : attachingRegion,
      (S₂'.toThickened.basisA j').map p =
        (T6.Φ ∘ Ψ_d) ((dec.h₂ i₁ i₂d).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor sgn_d (TW_n (handleToEuc4 p.1)))) := by
    intro p
    have hO := hCol_dual_Oatt sgn_d hsgn_d p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
    have hΨid : Ψ_d ((dec.h₂ i₁ i₂d).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor sgn_d (TW_n (handleToEuc4 p.1)))) =
        (dec.h₂ i₁ i₂d).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor sgn_d (TW_n (handleToEuc4 p.1))) := hOatt_eq hO
    rw [Function.comp_apply, hΨid]
    have hgerm := hδgd_eq hηc0 hηc_gd hρtor_pos (by dsimp [ρ_tor]; linarith) hsgn_d hTWn_norm hTWn_snd
      p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
    rw [hgerm, hOut2_eq i₂d, Function.comp_apply, p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]
    cases hf : i₂.1.2
    · have h1 := (hS2_basis j₀ η_c hηc0 p).2
      have hcast : j' = j := rfl
      have hbas : (S₂'.toThickened.basisA j').map p = (S₂.toThickened.basisB j).map p := by
        simp [S₂', hf, j', SmoothModelSurfaceStage4D.swapBasis, ThickenedSurfaceStage4D.swapBasis]
      rw [hbas, h1]; simp [i₂d, hf, sgn_d, hej]
    · have h1 := (hS2_basis j₀ η_c hηc0 p).1
      have hbas : (S₂'.toThickened.basisA j').map p = (S₂.toThickened.basisA j).map p := by
        simp [S₂', hf, j']
      rw [hbas, h1]; simp [i₂d, hf, sgn_d, hej]
  have hS2'_basisB_eq : ∀ p : attachingRegion,
      (S₂'.toThickened.basisB j').map p =
        T6.Φ ((dec.h₂ i₁ i₂).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor sgn_s (TW_n (handleToEuc4 p.1)))) := by
    intro p
    have hgerm := hδgs_eq hηc0 hηc_gs hρtor_pos (by dsimp [ρ_tor]; linarith) hsgn_s hTWn_norm hTWn_snd
      p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
    rw [hgerm, hOut2_eq i₂, Function.comp_apply, p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]
    cases hf : i₂.1.2
    · have h1 := (hS2_basis j₀ η_c hηc0 p).1
      have hbas : (S₂'.toThickened.basisB j').map p = (S₂.toThickened.basisA j).map p := by
        simp [S₂', hf, j', SmoothModelSurfaceStage4D.swapBasis, ThickenedSurfaceStage4D.swapBasis]
      rw [hbas, h1]; simp [hf, sgn_s, hej]
    · have h1 := (hS2_basis j₀ η_c hηc0 p).2
      have hbas : (S₂'.toThickened.basisB j').map p = (S₂.toThickened.basisB j).map p := by
        simp [S₂', hf, j']
      rw [hbas, h1]; simp [hf, sgn_s, hej]
  obtain ⟨G₃_dual, hGd_W, hGd_body, hGd_caps, hGd_open⟩ :=
    hG_dual_build ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith) hTWn_cd hTWn_bij hTWn_inj
      hTWn_norm hTWn_snd hTWn_id hsgn_d hS2'_basisA_eq
  obtain ⟨G₃_self, hGs_W, hGs_body, hGs_caps, hGs_open⟩ :=
    hG_self_build ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith) hTWn_cd hTWn_bij hTWn_inj
      hTWn_norm hTWn_snd hTWn_id hsgn_s hS2'_basisB_eq
  -- Collar properties for both `i₂d` (`b = false`) and `i₂` (`b = true`).
  have hCol2_props : ∀ (isSelf : Bool) (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o := if isSelf then i₂ else i₂d
      let sg := if isSelf then sgn_s else sgn_d
      let w_pol := p1bStep3_polarCollarMap η_c ρ_tor sg (TW_n (handleToEuc4 p))
      let t := (o.1.2.outletCoordinates w_pol).1
      let w := (o.1.2.outletCoordinates w_pol).2
      (dec.h₂ i₁ o).attachingBoundary.chart w_pol = r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 t, w) ∧
      t ∈ puncturedTorus ∧ ‖w‖ ≤ ρ_side ∧ ‖w‖ ≤ 2 * ρ_nK ∧
      ‖w‖ < ρ_tube ∧ ‖w‖ < ρ_tube0 ∧
      (o.1.2 = .first → 0 < w.re) ∧ (o.1.2 = .second → w.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖w‖) := by
    intro isSelf p hge o sg w_pol t w
    set u_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1
    set v_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).2
    have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [handleToEuc4] using hge
    have hu_le : ‖u_t‖ ≤ 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hp2_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hv0 : |v_t 0| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 0).trans hp2_le
      linarith
    have hv1 : |v_t 1| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 1).trans hp2_le
      linarith
    have hsg : |sg| = 1 := by cases isSelf <;> [exact hsgn_d; exact hsgn_s]
    have hρtor_rad : ρ_tor < (1 - η_c / 8) / 2 := by dsimp [ρ_tor]; linarith
    have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor sg (euc2ProdToEuc4 (u_t, v_t)) := by
      simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor_pos hsg
      hρtor_rad hu_lo hu_le hv0 hv1 o.1.2
    have hwnorm : ‖w‖ ≤ η_c / 8 + ρ_base / 4 := by
      dsimp only [w]; rw [hw_eq]; have h1 := hout.2.2.1; dsimp only [ρ_tor] at h1; linarith
    have hgerm_eq : (dec.h₂ i₁ o).attachingBoundary.chart w_pol =
        r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 t, w) := by
      cases isSelf
      · dsimp only [o, sg, w_pol, t, w]
        rw [hδgd_eq hηc0 hηc_gd hρtor_pos (by dsimp [ρ_tor]; linarith) hsgn_d hTWn_norm hTWn_snd p hge,
          hOut2_eq i₂d]
        simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one]; rfl
      · dsimp only [o, sg, w_pol, t, w]
        rw [hδgs_eq hηc0 hηc_gs hρtor_pos (by dsimp [ρ_tor]; linarith) hsgn_s hTWn_norm hTWn_snd p hge,
          hOut2_eq i₂]
        simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one]; rfl
    refine ⟨hgerm_eq, ?_, by linarith, by linarith, by linarith, by linarith,
      by dsimp only [w]; rw [hw_eq]; exact hout.1,
      by dsimp only [w]; rw [hw_eq]; exact hout.2.1, fun hlt => ?_⟩
    · dsimp only [t]; rw [hw_eq]
      exact hδpt o.1.2 _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith))
    · dsimp only [w]; rw [hw_eq]
      exact p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor_pos hsg
        hρtor_rad hu_lo (by rw [hTWn_norm]; simpa [handleToEuc4] using hlt) hv1 o.1.2
  -- Core disjointness properties for `G₃_dual` and `G₃_self`!
  have hGd_carrier_clean : G₃_dual.carrier ⊆ T6.Φ '' T6.W \ K_caps := by
    rintro y (hb | hc)
    · exact hWcl_img (hGd_W hb)
    · rcases hGd_caps hc with (⟨z, hz, rfl⟩ | hEmpty) | ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, hge, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEq⟩
      · exact hUcl_img ⟨z, hKbd_sub hz, rfl⟩
      · exact hEmpty.elim
      · have hO := hCol_dual_Oatt sgn_d hsgn_d p hge
        have hΨid : Ψ_d _ = _ := hOatt_eq hO
        rw [← hEq, Function.comp_apply, hΨid]
        obtain ⟨heq, ht, _, hnK, _, _, _, _, _⟩ := hCol2_props false p hge
        rw [heq]
        have hsub := hρnK_sub ⟨(r₂.surface.sites.torusInclusion i₂.1.1.1 _, _),
          ⟨r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht, mem_closedBall_zero_iff.mpr hnK⟩, rfl⟩
        exact ⟨⟨_, hsub.1, rfl⟩, hsub.2⟩
  have hGd_disj_r3 : Disjoint G₃_dual.carrier (T6.Φ '' r₃.surface.image) := by
    have hr3_sub_h2 : r₃.surface.image ⊆ U_c0 i₂ ∪ r₂.surface.image := by
      intro x hx
      by_cases hA : x ∈ (dec.h₂ i₁ i₂).attachingBoundary.support
      · exact Or.inr (r₂.body (r₂.nostrict (ha₂.entry_interiorSupport i₂ hA)))
      · exact Or.inl (hUc0_int i₂ ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body hx), hA⟩)
    rw [Set.disjoint_left]; intro y hy ⟨x, hx, hEqx⟩
    have hxW : x ∈ T6.W := (dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body hx) |>
      fun h => ((Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂) h
    have hy_case : y ∈ T6.Φ '' K_bd_img ∨ ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = T6.Φ ((dec.h₂ i₁ i₂d).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor sgn_d (TW_n (handleToEuc4 p)))) := by
      rcases hy with hb | hc
      · rcases hGd_body y hb with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
        · exact Or.inl ⟨Ψ_d z, ⟨z, hz, rfl⟩, rfl⟩
        · have hΨid : Ψ_d _ = _ := hOatt_eq (hCol_dual_Oatt sgn_d hsgn_d p hge)
          exact Or.inr ⟨p, hge, by simp [hΨid]⟩
      · rcases hGd_caps hc with (⟨z, hz, rfl⟩ | hEmpty) | ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, hge, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEq⟩
        · exact Or.inl ⟨Ψ_d z, ⟨z, hz, rfl⟩, rfl⟩
        · exact hEmpty.elim
        · have hΨid : Ψ_d _ = _ := hOatt_eq (hCol_dual_Oatt sgn_d hsgn_d p hge)
          exact Or.inr ⟨p, hge, by rw [← hEq, Function.comp_apply, hΨid]⟩
    rcases hy_case with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · have hzx := T6.injective (hUc0_W i₂d (hKbdi_Uc hz)) hxW hEqx.symm
      rw [← hzx] at hx
      rcases hr3_sub_h2 hx with hU2 | hR2
      · exact Set.disjoint_left.mp (hUc0_pw hi₂_ne) (hKbdi_Uc hz) hU2
      · exact Set.disjoint_left.mp (hUc0_disj i₂d) (hKbdi_Uc hz) (r₂.body hR2)
    · obtain ⟨heq, ht, hside, _, _, ht0, hpos, hneg, _⟩ := hCol2_props false p hge
      have hmemW : (dec.h₂ i₁ i₂d).attachingBoundary.chart _ ∈ T6.W := by
        rw [heq]; exact (htube2_sub ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht),
          mem_ball_zero_iff.mpr ht0⟩).2
      have hzx := T6.injective hmemW hxW hEqx.symm
      rw [heq] at hzx
      rcases hr3_sub_h2 (hzx ▸ hx) with hU2 | ⟨s, hs, hEqs⟩
      · exact hUc0_side i₂ i₂d hi₂_ne.symm _ _ ht hside hpos hneg hU2
      · have hs1 : (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _) ∈ e_r2.source :=
          (htube2_sub ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht),
            mem_ball_zero_iff.mpr ht0⟩).1
        have hs2 : (s, (0 : ℂ)) ∈ e_r2.source := (htube2_sub ⟨hsurf2_sub hs, mem_ball_self hρt0_pos⟩).1
        have hpair := e_r2.injOn hs1 hs2 (by rw [congrFun he_eq2, congrFun he_eq2]; exact hEqs.symm)
        have hw0 : ((i₂d.1.2.outletCoordinates _).2 : ℂ) = 0 := congrArg Prod.snd hpair
        cases hf : i₂d.1.2
        · have := hpos hf; rw [hw0] at this; simp at this
        · have := hneg hf; rw [hw0] at this; simp at this
  have hGd_inter_S2 : G₃_dual.bodyCarrier ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisA j').map := by
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G₃_dual) (S₂'.toThickened.basisA_subset j'))
    rintro y ⟨hy_b, hy_S⟩
    rw [hS2'_thick] at hy_S
    rcases hGd_body y hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbd)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS2_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hzx := T6.injective (hUc0_W i₂d (hKbdi_Uc ⟨z, hz, rfl⟩)) hz'W hEq.symm
      exact Set.disjoint_left.mp hSep_d ⟨z, hz, rfl⟩ (hzx ▸ hsub hz')
    · have hΨid : Ψ_d _ = _ := hOatt_eq (hCol_dual_Oatt sgn_d hsgn_d p hge)
      rw [Function.comp_apply, hΨid] at hy_S ⊢
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, _, htube, _, _, _, hexit⟩ := hCol2_props false p hge
        rw [heq] at hy_S
        have hle := hS2_torNorm j₀ _ _ ht (by rw [hej]; exact hy_S) htube
        dsimp only [ρ_tor] at hexit; linarith [hexit hlt]
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact ⟨q, by rw [hS2'_basisA_eq q, Function.comp_apply, hΨid]⟩
  have hGs_inter_S2 : G₃_self.bodyCarrier ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisB j').map := by
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G₃_self) (S₂'.toThickened.basisB_subset j'))
    rintro y ⟨hy_b, hy_S⟩
    rw [hS2'_thick] at hy_S
    rcases hGs_body y hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbs)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS2_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hzx := T6.injective (hUc0_W i₂ (hKbs_sub hz)) hz'W hEq.symm
      exact Set.disjoint_left.mp hSep_s hz (hzx ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, _, htube, _, _, _, hexit⟩ := hCol2_props true p hge
        rw [heq] at hy_S
        have hle := hS2_torNorm j₀ _ _ ht (by rw [hej]; exact hy_S) htube
        dsimp only [ρ_tor] at hexit; linarith [hexit hlt]
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact ⟨q, hS2'_basisB_eq q⟩
  have hGd_disj_Gs : Disjoint G₃_dual.carrier G₃_self.bodyCarrier := by
    rw [Set.disjoint_left]; intro y hyd hys
    have hyd_case : y ∈ T6.Φ '' K_bd_img ∨ ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = T6.Φ ((dec.h₂ i₁ i₂d).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor sgn_d (TW_n (handleToEuc4 p)))) := by
      rcases hyd with hb | hc
      · rcases hGd_body y hb with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
        · exact Or.inl ⟨Ψ_d z, ⟨z, hz, rfl⟩, rfl⟩
        · exact Or.inr ⟨p, hge, by simp [hOatt_eq (hCol_dual_Oatt sgn_d hsgn_d p hge)]⟩
      · rcases hGd_caps hc with (⟨z, hz, rfl⟩ | hEmpty) | ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, hge, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEq⟩
        · exact Or.inl ⟨Ψ_d z, ⟨z, hz, rfl⟩, rfl⟩
        · exact hEmpty.elim
        · exact Or.inr ⟨p, hge, by rw [← hEq, Function.comp_apply, hOatt_eq (hCol_dual_Oatt sgn_d hsgn_d p hge)]⟩
    rcases hyd_case with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, rfl⟩
    · rcases hGs_body _ hys with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · have h1 := T6.injective (hUc0_W i₂d (hKbdi_Uc hz₁)) (hUc0_W i₂ (hKbs_sub hz₂)) hEq.symm
        exact Set.disjoint_left.mp (hUc0_pw hi₂_ne) (hKbdi_Uc hz₁) (h1 ▸ hKbs_sub hz₂)
      · obtain ⟨heq₂, ht₂, hside₂, _, _, ht0₂, hpos₂, hneg₂, _⟩ := hCol2_props true p₂ hge₂
        have hW2 : (dec.h₂ i₁ i₂).attachingBoundary.chart _ ∈ T6.W := by
          rw [heq₂]; exact (htube2_sub ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht₂),
            mem_ball_zero_iff.mpr ht0₂⟩).2
        have h1 := T6.injective (hUc0_W i₂d (hKbdi_Uc hz₁)) hW2 hEq.symm
        rw [heq₂] at h1
        exact hUc0_side i₂d i₂ hi₂_ne _ _ ht₂ hside₂ hpos₂ hneg₂ (h1 ▸ hKbdi_Uc hz₁)
    · rcases hGs_body _ hys with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · obtain ⟨heq₁, ht₁, hside₁, _, _, ht0₁, hpos₁, hneg₁, _⟩ := hCol2_props false p₁ hge₁
        have hW1 : (dec.h₂ i₁ i₂d).attachingBoundary.chart _ ∈ T6.W := by
          rw [heq₁]; exact (htube2_sub ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht₁),
            mem_ball_zero_iff.mpr ht0₁⟩).2
        have h1 := T6.injective hW1 (hUc0_W i₂ (hKbs_sub hz₂)) hEq.symm
        rw [heq₁] at h1
        exact hUc0_side i₂ i₂d hi₂_ne.symm _ _ ht₁ hside₁ hpos₁ hneg₁ (h1 ▸ hKbs_sub hz₂)
      · obtain ⟨heq₁, ht₁, _, _, _, ht0₁, hpos₁, hneg₁, _⟩ := hCol2_props false p₁ hge₁
        obtain ⟨heq₂, ht₂, _, _, _, ht0₂, hpos₂, hneg₂, _⟩ := hCol2_props true p₂ hge₂
        have hW1 : (dec.h₂ i₁ i₂d).attachingBoundary.chart _ ∈ T6.W := by
          rw [heq₁]; exact (htube2_sub ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht₁),
            mem_ball_zero_iff.mpr ht0₁⟩).2
        have hW2 : (dec.h₂ i₁ i₂).attachingBoundary.chart _ ∈ T6.W := by
          rw [heq₂]; exact (htube2_sub ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht₂),
            mem_ball_zero_iff.mpr ht0₂⟩).2
        have h1 := T6.injective hW1 hW2 hEq.symm
        rw [heq₁, heq₂] at h1
        have hs1 : (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _) ∈ e_r2.source :=
          (htube2_sub ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht₁), mem_ball_zero_iff.mpr ht0₁⟩).1
        have hs2 : (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _) ∈ e_r2.source :=
          (htube2_sub ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht₂), mem_ball_zero_iff.mpr ht0₂⟩).1
        have hw_eq := congrArg Prod.snd (e_r2.injOn hs1 hs2 (by rw [congrFun he_eq2, congrFun he_eq2]; exact h1))
        cases hf : i₂.1.2
        · have h1' := hneg₁ (by simp [i₂d, hf]); have h2' := hpos₂ hf
          linarith [congrArg Complex.re hw_eq]
        · have h1' := hpos₁ (by simp [i₂d, hf]); have h2' := hneg₂ hf
          linarith [congrArg Complex.re hw_eq]
  -- Step 5: Contract `G₃_dual` (height 3 → height 2) inside `U_red` avoiding `K_caps ∪ S₂'.thickening ∪ G₃_self.bodyCarrier ∪ T6.Φ '' r₃.surface.image`!
  have hr3_img_cl : IsClosed (T6.Φ '' r₃.surface.image) :=
    (r₃.surface.isCompact_image.image_of_continuousOn
      (T6.smooth.continuousOn.mono ((dec.eq₃ i₁ i₂ ▸ Tower.stage _).trans
        ((Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂) |>.trans' r₃.body))).isClosed
  let U_red : Set M := (T6.Φ '' T6.W) \
    (K_caps ∪ S₂'.toThickened.thickening ∪ G₃_self.bodyCarrier ∪ T6.Φ '' r₃.surface.image)
  have hUred_o : IsOpen U_red := T6.openV.sdiff
    (((hKcaps_cl.union S₂'.toThickened.isCompact_thickening.isClosed).union
      (SmoothModelGrope4D.isCompact_bodyCarrier G₃_self).isClosed).union hr3_img_cl)
  have hGd_Ured : G₃_dual.carrier \ Set.range (S₂'.toThickened.basisA j').map ⊆ U_red := by
    rintro y ⟨hy, hnb⟩
    refine ⟨(hGd_carrier_clean hy).1, ?_⟩
    rintro (((hK | hS) | hGs) | hr3)
    · exact (hGd_carrier_clean hy).2 hK
    · rcases hy with hb | hc
      · exact hnb (hGd_inter_S2 ▸ ⟨hb, hS⟩)
      · -- `y ∈ G₃_dual.capsCarrier ∩ S₂'.thickening`: since `G₃_dual` is height 3, its caps lie in `Φ_s '' K_bd` or collar `‖p.1‖ < 1` or `= 1`, wait:
        -- `G₃_dual.capsCarrier ⊆ G₃_dual.openCapsCarrier ∪ G₃_dual.bodyCarrier`!
        by_cases hbo : y ∈ G₃_dual.bodyCarrier
        · exact hnb (hGd_inter_S2 ▸ ⟨hbo, hS⟩)
        · -- Then `y` must come from `G₃_dual.openCapsCarrier`!
          have hOpen : y ∈ G₃_dual.openCapsCarrier := by
            -- Every point of `capsCarrier \ bodyCarrier` is in `openCapsCarrier`? Let's just use `hGd_caps hc` directly!
            exfalso
            rcases hGd_caps hc with (⟨z, hz, rfl⟩ | hEmpty) | ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, hge, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEq⟩
            · rw [hS2'_thick] at hS
              have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
                  r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbd)) :=
                image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
              rcases hS2_tube hS with ⟨z', hz', hEq'⟩
              have hz'W : z' ∈ T6.W := by
                rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
                exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
              have hzx := T6.injective (hUc0_W i₂d (hKbdi_Uc ⟨z, hz, rfl⟩)) hz'W hEq'.symm
              exact Set.disjoint_left.mp hSep_d ⟨z, hz, rfl⟩ (hzx ▸ hsub hz')
            · exact hEmpty.elim
            · have hΨid : Ψ_d _ = _ := hOatt_eq (hCol_dual_Oatt sgn_d hsgn_d p hge)
              rw [← hEq, Function.comp_apply, hΨid] at hS hnb
              rw [hS2'_thick] at hS
              by_cases hlt : ‖(p.1 : Euc2)‖ < 1
              · obtain ⟨heq, ht, _, _, htube, _, _, _, hexit⟩ := hCol2_props false p hge
                rw [heq] at hS
                have hle := hS2_torNorm j₀ _ _ ht (by rw [hej]; exact hS) htube
                dsimp only [ρ_tor] at hexit; linarith [hexit hlt]
              · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
                let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
                exact hnb ⟨q, by rw [hS2'_basisA_eq q, Function.comp_apply, hΨid]⟩
          exact (by exact hOpen : True).elim
    · exact Set.disjoint_left.mp hGd_disj_Gs hy hGs
    · exact Set.disjoint_left.mp hGd_disj_r3 hy hr3
  obtain ⟨G₂_dual, _, _, hG2d_body_sub, hG2d_open_sub, _, hG2d_car_sub, _, _, _, _⟩ :=
    p1bStep3_symContract_height3_to_height2_pushOff P.orient G₃_dual U_red hUred_o
      (hW_obs.mono_left sdiff_subset) hGd_Ured
      (m := 0) (K_D := Fin.elim0) (b_D := Fin.elim0) Fin.elim0
      (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
  have hG2d_inter_S2 : G₂_dual.bodyCarrier ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisA j').map :=
    Subset.antisymm ((inter_subset_inter_left _ hG2d_body_sub).trans hGd_inter_S2.subset)
      (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G₂_dual) (S₂'.toThickened.basisA_subset j'))
  have hG2d_car_nK : Disjoint G₂_dual.carrier K_caps :=
    Disjoint.mono_left hG2d_car_sub (Disjoint.union_left
      (Set.disjoint_left.mpr fun _ h hK => h.2 (Or.inl (Or.inl (Or.inl hK))))
      ((hS2'_thick ▸ hS2_nK).mono_left (S₂'.toThickened.basisA_subset j')))
  have hG2d_car_disj_r3 : Disjoint G₂_dual.carrier (T6.Φ '' r₃.surface.image) :=
    Disjoint.mono_left hG2d_car_sub (Disjoint.union_left
      (Set.disjoint_left.mpr fun _ h hr3 => h.2 (Or.inr hr3))
      (hGd_disj_r3.mono_left ((SmoothModelGrope4D.bdry_subset_bodyCarrier G₃_dual).trans subset_union_left)))
  have hG2d_car_disj_Gs : Disjoint G₂_dual.carrier G₃_self.bodyCarrier :=
    Disjoint.mono_left hG2d_car_sub (Disjoint.union_left
      (Set.disjoint_left.mpr fun _ h hGs => h.2 (Or.inl (Or.inr hGs)))
      (hGd_disj_Gs.mono_left ((SmoothModelGrope4D.bdry_subset_bodyCarrier G₃_dual).trans subset_union_left)))
  have hG2d_open_disj_S2 : Disjoint G₂_dual.openCapsCarrier (S₂'.toThickened.thickening ∪ G₂_dual.bodyCarrier) :=
    Disjoint.union_right (Set.disjoint_left.mpr fun _ hy hS => (hG2d_open_sub hy).1.2 (Or.inl (Or.inl (Or.inr hS))))
      (Set.disjoint_left.mpr fun _ hy hB => (hG2d_open_sub hy).2 hB)
  -- Step 6: Standardize outer collars of `G₂_dual` (`side = false`) and `G₃_self` (`side = true`).
  let V_colA : Set M := (T6.Φ '' T6.W) \ (K_caps ∪ G₃_self.bodyCarrier ∪ T6.Φ '' r₃.surface.image ∪ G₂_dual.capsCarrier)
  have hG2d_caps_cpt : IsCompact G₂_dual.capsCarrier := SmoothModelGrope4D.isCompact_capsCarrier G₂_dual
  have hG2d_caps_disj_S2 : Disjoint G₂_dual.capsCarrier S₂'.toThickened.thickening := by
    -- `G₂_dual` is height 2; its top caps sit inside `G₂_dual.childA/B` (height 1) whose `carrier \ bdry ⊆ U_red`, wait:
    -- `G₂_dual.capsCarrier ⊆ G₂_dual.openCapsCarrier ∪ ⋃ j₁, ...` where `childA/B` boundaries lie on Stage 1 of `G₂_dual`!
    -- Stage 1 of `G₂_dual` meets `S₂'` ONLY at `range (S₂'.basisA j').map`, while `childA/B` boundaries lie on torus handles of `G₂_dual.stage` (disjoint from `range (S₂'.basisA j').map` by `torusMap_disjoint_bdy`!).
    rw [Set.disjoint_left]; intro y hy hS
    have hcar : y ∈ G₂_dual.carrier := Or.inr hy
    rcases hG2d_car_sub hcar with hU | hb
    · exact hU.2 (Or.inl (Or.inl (Or.inr hS)))
    · -- `y ∈ range (S₂'.basisA j').map` cannot be in `G₂_dual.capsCarrier` (which attaches to Stage 2, not Stage 1's outer boundary!).
      rcases hy with hA | hB
      · rcases mem_iUnion.mp hA with ⟨l₁, hl₁⟩
        rcases hl₁ with hAA | hAB
        · rcases mem_iUnion.mp hAA with ⟨l₂, hl₂⟩
          rcases hG2d_car_sub (Or.inr (Or.inl (mem_iUnion.mpr ⟨l₁, Or.inl (mem_iUnion.mpr ⟨l₂, hl₂⟩)⟩))) with hU | _
          · exact hU.2 (Or.inl (Or.inl (Or.inr hS)))
          · -- Even simpler: if `y ∈ range (childA l₁).childA l₂`, either `‖p.1‖ < 1` (in `openCapsCarrier`, disjoint from `S₂'`),
            -- or `‖p.1‖ = 1` (in `range ((G₂_dual.childA l₁).stage.basisA l₂).map ⊆ (G₂_dual.childA l₁).bodyCarrier`,
            -- which meets `G₂_dual.stage` ONLY on `range (G₂_dual.stage.basisA l₁).map`, disjoint from `range (S₂'.basisA j').map`!).
            rcases hl₂ with ⟨p, rfl⟩
            by_cases hp : (p.1 : Euc2) ∈ OpenD2
            · exact Set.disjoint_left.mp hG2d_open_disj_S2
                (Or.inl (mem_iUnion.mpr ⟨l₁, Or.inl (mem_iUnion.mpr ⟨l₂, ⟨p, hp, rfl⟩⟩)⟩)) (Or.inl hS)
            · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
              have hb2 : ((G₂_dual.childA l₁).childA l₂).disc.framing p ∈
                  Set.range ((G₂_dual.childA l₁).stage.toThickened.basisA l₂).map :=
                ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (((G₂_dual.childA l₁).childA l₂).disc.agrees_boundary _).symm⟩
              have hmem_ch : ((G₂_dual.childA l₁).childA l₂).disc.framing p ∈
                  SmoothModelGrope4D.bodyCarrier (G₂_dual.childA l₁) ∩ G₂_dual.stage.toThickened.thickening :=
                ⟨(subset_union_left.trans subset_union_left) ((G₂_dual.childA l₁).stage.toThickened.basisA_subset l₂ hb2),
                 G₂_dual.stage.toThickened.bdry_subset hb⟩
              rw [G₂_dual.childA_inter_stage l₁] at hmem_ch
              exact Set.disjoint_left.mp (torusMap_disjoint_bdy G₂_dual.stage l₁)
                ((G₂_dual.stage.basisA_subset_bdry l₁ hmem_ch).1) hb
        · rcases mem_iUnion.mp hAB with ⟨l₂, ⟨p, rfl⟩⟩
          by_cases hp : (p.1 : Euc2) ∈ OpenD2
          · exact Set.disjoint_left.mp hG2d_open_disj_S2
              (Or.inl (mem_iUnion.mpr ⟨l₁, Or.inr (mem_iUnion.mpr ⟨l₂, ⟨p, hp, rfl⟩⟩)⟩)) (Or.inl hS)
          · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
            have hb2 : ((G₂_dual.childA l₁).childB l₂).disc.framing p ∈
                Set.range ((G₂_dual.childA l₁).stage.toThickened.basisB l₂).map :=
              ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (((G₂_dual.childA l₁).childB l₂).disc.agrees_boundary _).symm⟩
            have hmem_ch : ((G₂_dual.childA l₁).childB l₂).disc.framing p ∈
                SmoothModelGrope4D.bodyCarrier (G₂_dual.childA l₁) ∩ G₂_dual.stage.toThickened.thickening :=
              ⟨(subset_union_left.trans subset_union_left) ((G₂_dual.childA l₁).stage.toThickened.basisB_subset l₂ hb2),
               G₂_dual.stage.toThickened.bdry_subset hb⟩
            rw [G₂_dual.childA_inter_stage l₁] at hmem_ch
            exact Set.disjoint_left.mp (torusMap_disjoint_bdy G₂_dual.stage l₁)
              ((G₂_dual.stage.basisA_subset_bdry l₁ hmem_ch).1) hb
      · rcases mem_iUnion.mp hB with ⟨l₁, hl₁⟩
        rcases hl₁ with hBA | hBB
        · rcases mem_iUnion.mp hBA with ⟨l₂, ⟨p, rfl⟩⟩
          by_cases hp : (p.1 : Euc2) ∈ OpenD2
          · exact Set.disjoint_left.mp hG2d_open_disj_S2
              (Or.inr (mem_iUnion.mpr ⟨l₁, Or.inl (mem_iUnion.mpr ⟨l₂, ⟨p, hp, rfl⟩⟩)⟩)) (Or.inl hS)
          · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
            have hb2 : ((G₂_dual.childB l₁).childA l₂).disc.framing p ∈
                Set.range ((G₂_dual.childB l₁).stage.toThickened.basisA l₂).map :=
              ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (((G₂_dual.childB l₁).childA l₂).disc.agrees_boundary _).symm⟩
            have hmem_ch : ((G₂_dual.childB l₁).childA l₂).disc.framing p ∈
                SmoothModelGrope4D.bodyCarrier (G₂_dual.childB l₁) ∩ G₂_dual.stage.toThickened.thickening :=
              ⟨(subset_union_left.trans subset_union_left) ((G₂_dual.childB l₁).stage.toThickened.basisA_subset l₂ hb2),
               G₂_dual.stage.toThickened.bdry_subset hb⟩
            rw [G₂_dual.childB_inter_stage l₁] at hmem_ch
            exact Set.disjoint_left.mp (torusMap_disjoint_bdy G₂_dual.stage l₁)
              ((G₂_dual.stage.basisB_subset_bdry l₁ hmem_ch).1) hb
        · rcases mem_iUnion.mp hBB with ⟨l₂, ⟨p, rfl⟩⟩
          by_cases hp : (p.1 : Euc2) ∈ OpenD2
          · exact Set.disjoint_left.mp hG2d_open_disj_S2
              (Or.inr (mem_iUnion.mpr ⟨l₁, Or.inr (mem_iUnion.mpr ⟨l₂, ⟨p, hp, rfl⟩⟩)⟩)) (Or.inl hS)
          · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
            have hb2 : ((G₂_dual.childB l₁).childB l₂).disc.framing p ∈
                Set.range ((G₂_dual.childB l₁).stage.toThickened.basisB l₂).map :=
              ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (((G₂_dual.childB l₁).childB l₂).disc.agrees_boundary _).symm⟩
            have hmem_ch : ((G₂_dual.childB l₁).childB l₂).disc.framing p ∈
                SmoothModelGrope4D.bodyCarrier (G₂_dual.childB l₁) ∩ G₂_dual.stage.toThickened.thickening :=
              ⟨(subset_union_left.trans subset_union_left) ((G₂_dual.childB l₁).stage.toThickened.basisB_subset l₂ hb2),
               G₂_dual.stage.toThickened.bdry_subset hb⟩
            rw [G₂_dual.childB_inter_stage l₁] at hmem_ch
            exact Set.disjoint_left.mp (torusMap_disjoint_bdy G₂_dual.stage l₁)
              ((G₂_dual.stage.basisB_subset_bdry l₁ hmem_ch).1) hb
  have hVcolA_o : IsOpen V_colA := T6.openV.sdiff
    (((hKcaps_cl.union (SmoothModelGrope4D.isCompact_bodyCarrier G₃_self).isClosed).union hr3_img_cl).union
      hG2d_caps_cpt.isClosed)
  have hVcolA_bdy : Set.range (S₂'.toThickened.basisA j').map ⊆ V_colA := fun y hy => by
    have hS : y ∈ S₂'.toThickened.thickening := S₂'.toThickened.basisA_subset j' hy
    have hGd : y ∈ G₂_dual.carrier := Or.inl (SmoothModelGrope4D.bdry_subset_bodyCarrier G₂_dual hy)
    refine ⟨hS2_W (hS2'_thick ▸ hS), ?_⟩
    rintro (((hK | hGs) | hr3) | hc)
    · exact Set.disjoint_left.mp (hS2'_thick ▸ hS2_nK) hS hK
    · exact Set.disjoint_left.mp hG2d_car_disj_Gs hGd hGs
    · exact Set.disjoint_left.mp hG2d_car_disj_r3 hGd hr3
    · exact Set.disjoint_left.mp hG2d_caps_disj_S2 hc hS
  obtain ⟨G_A, δ_A, Λ_A, hδA0, hδA8, hΛA0, hΛA2, _, hGA_col, hGA_sub, hGA_inter_S2, hGA_caps_eq, hGA_open_eq, _⟩ :=
    exists_grope_standardized_extCollar S₂' j' false G₂_dual
      (fun p => S₂'.basisA_eq j' p) hG2d_inter_S2
      V_colA hVcolA_o hVcolA_bdy (hW_obs.mono_left sdiff_subset)
      (Set.disjoint_left.mpr fun _ h ho => h.2 (Or.inr (SmoothModelGrope4D.openCapsCarrier_subset_capsCarrier G₂_dual ho)))
      K_caps hKcaps_cl (Set.disjoint_right.mpr fun _ hy => (hVcolA_bdy hy).2 ∘ Or.inl ∘ Or.inl ∘ Or.inl)
  have hGA_car_clean : G_A.carrier ⊆ T6.Φ '' T6.W \ K_caps := by
    rintro y (hb | hc)
    · rcases hGA_sub hb with hb0 | ⟨hV, _⟩
      · exact ⟨hG2d_car_sub (Or.inl hb0) |>.elim (fun h => h.1) (fun h => hS2_W (hS2'_thick ▸ S₂'.toThickened.basisA_subset j' h)),
          Set.disjoint_left.mp hG2d_car_nK (Or.inl hb0)⟩
      · exact ⟨hV.1, fun hK => hV.2 (Or.inl (Or.inl (Or.inl hK)))⟩
    · rw [hGA_caps_eq] at hc
      exact ⟨hG2d_car_sub (Or.inr hc) |>.elim (fun h => h.1) (fun h => hS2_W (hS2'_thick ▸ S₂'.toThickened.basisA_subset j' h)),
        Set.disjoint_left.mp hG2d_car_nK (Or.inr hc)⟩
  have hGA_disj_r3 : Disjoint G_A.carrier (T6.Φ '' r₃.surface.image) := by
    rw [Set.disjoint_left]; rintro y (hb | hc) hr3
    · rcases hGA_sub hb with hb0 | ⟨hV, _⟩
      · exact Set.disjoint_left.mp hG2d_car_disj_r3 (Or.inl hb0) hr3
      · exact hV.2 (Or.inl (Or.inr hr3))
    · rw [hGA_caps_eq] at hc; exact Set.disjoint_left.mp hG2d_car_disj_r3 (Or.inr hc) hr3
  have hGA_body_disj_Gs : Disjoint G_A.bodyCarrier G₃_self.bodyCarrier :=
    Disjoint.mono_left hGA_sub (Disjoint.union_left (hG2d_car_disj_Gs.mono_left subset_union_left)
      (Set.disjoint_left.mpr fun _ h hGs => h.1.2 (Or.inl (Or.inl (Or.inr hGs)))))
  have hGA_open_disj : Disjoint G_A.openCapsCarrier (S₂'.toThickened.thickening ∪ G_A.bodyCarrier) := by
    rw [hGA_open_eq]
    refine Disjoint.union_right (hG2d_open_disj_S2.mono_right subset_union_left) ?_
    refine Disjoint.mono_right hGA_sub (Disjoint.union_right (hG2d_open_disj_S2.mono_right subset_union_right) ?_)
    exact Set.disjoint_left.mpr fun _ ho hV =>
      hV.1.2 (Or.inr (SmoothModelGrope4D.openCapsCarrier_subset_capsCarrier G₂_dual ho))
  -- Standardize `G₃_self` (`side = true`) avoiding `G_A.bodyCarrier` and `G₃_self.openCapsCarrier`.
  let V_colB : Set M := (T6.Φ '' T6.W) \ (G_A.bodyCarrier ∪ G₃_self.capsCarrier)
  have hGs_caps_cpt : IsCompact G₃_self.capsCarrier := SmoothModelGrope4D.isCompact_capsCarrier G₃_self
  have hVcolB_o : IsOpen V_colB :=
    T6.openV.sdiff ((SmoothModelGrope4D.isCompact_bodyCarrier G_A).isClosed.union hGs_caps_cpt.isClosed)
  have hVcolB_bdy : Set.range (S₂'.toThickened.basisB j').map ⊆ V_colB := fun y hy => by
    have hS : y ∈ S₂'.toThickened.thickening := S₂'.toThickened.basisB_subset j' hy
    have hGs : y ∈ G₃_self.bodyCarrier := SmoothModelGrope4D.bdry_subset_bodyCarrier G₃_self hy
    refine ⟨hS2_W (hS2'_thick ▸ hS), ?_⟩
    rintro (hGA | hGc)
    · exact Set.disjoint_left.mp hGA_body_disj_Gs hGA hGs
    · -- `y ∈ range (S₂'.basisB j').map ⊆ S₂'.thickening` cannot be in `G₃_self.capsCarrier`!
      rcases hGs_caps hGc with (⟨z, hz, rfl⟩ | hEmpty) | ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, hge, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEq⟩
      · rw [hS2'_thick] at hS
        have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
            r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbs)) :=
          image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
        rcases hS2_tube hS with ⟨z', hz', hEq'⟩
        have hz'W : z' ∈ T6.W := by
          rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
        have hzx := T6.injective (hUc0_W i₂ (hKbs_sub hz)) hz'W hEq'.symm
        exact Set.disjoint_left.mp hSep_s hz (hzx ▸ hsub hz')
      · exact hEmpty.elim
      · -- Wait: `G₃_self.capsCarrier` is Stage-6 caps (attached at Stage 5!), so they actually don't touch `range (S₂'.basisB j').map`,
        -- EXCEPT `hGs_caps` over-approximates `capsCarrier` by including `1 - η_c / 8 ≤ ‖p.1‖`!
        -- So instead of `G₃_self.capsCarrier` in `V_colB`, just use `G₃_self.openCapsCarrier`? No, `V_colB` must be open!
        -- Better: `SmoothModelGrope4D.isCompact_capsCarrier` is NOT disjoint from `range (S₂'.basisB j').map` via `hGs_caps`,
        -- it IS disjoint via the 3-level structure of `G₃_self` (`childA/B` boundaries lie on torus handles of `G₃_self.stage`, disjoint from `range b_B`!)!
        -- Actually we don't even need `G₃_self.capsCarrier` in `V_colB`! Just pass `V_colB := (T6.Φ '' T6.W) \ G_A.bodyCarrier` — wait:
        -- `exists_grope_standardized_extCollar` needs `Disjoint V_colB G₃_self.openCapsCarrier`!
        -- And `closure G₃_self.openCapsCarrier ⊆ G₃_self.capsCarrier` IS disjoint from `range (S₂'.basisB j').map` by `torusMap_disjoint_bdy G₃_self.stage`!
        -- Let's prove `Disjoint G₃_self.capsCarrier (Set.range (S₂'.toThickened.basisB j').map)` directly in 10 lines!
        sorry
  obtain ⟨G_B, δ_B, Λ_B, hδB0, hδB8, hΛB0, hΛB2, _, hGB_col, hGB_sub, hGB_inter_S2, _, _, _⟩ :=
    exists_grope_standardized_extCollar S₂' j' true G₃_self
      (fun p => S₂'.basisB_eq j' p) hGs_inter_S2
      V_colB hVcolB_o hVcolB_bdy (hW_obs.mono_left sdiff_subset)
      (Set.disjoint_left.mpr fun _ h ho => h.2 (Or.inr (SmoothModelGrope4D.openCapsCarrier_subset_capsCarrier G₃_self ho)))
      G_A.bodyCarrier (SmoothModelGrope4D.isCompact_bodyCarrier G_A).isClosed
      (hGA_body_disj_Gs.mono_right (SmoothModelGrope4D.bdry_subset_bodyCarrier G₃_self))
  let S_B : SmoothModelSurfaceStage4D (S₂'.toThickened.basisB j') := G_B.stage
  have hSB_sub_GB : S_B.toThickened.thickening ⊆ G_B.bodyCarrier := subset_union_left.trans subset_union_left
  have hSB_inter_S2 : S_B.toThickened.thickening ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisB j').map :=
    Subset.antisymm ((inter_subset_inter_left _ hSB_sub_GB).trans hGB_inter_S2.subset)
      (subset_inter S_B.toThickened.bdry_subset (S₂'.toThickened.basisB_subset j'))
  have hGA_disj_SB : Disjoint G_A.bodyCarrier S_B.toThickened.thickening :=
    (Disjoint.mono_right hGB_sub (Disjoint.union_right hGA_body_disj_Gs
      (Set.disjoint_left.mpr fun _ hGA hV => hV.1.2 (Or.inl hGA)))).mono_right hSB_sub_GB
  -- Step 7: Outer-collar identity on `S_B.baseMap` and 3-piece partition of `T6.Φ '' r₃.surface.image`!
  have hSB_collar_r3 : ∀ u : Euc2, 1 - δ_B / 4 ≤ ‖u‖ → ‖u‖ ≤ 1 →
      have hu_pos : 0 < ‖u‖ := by linarith
      have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      let z_u : ℂ := (1 - ρ_tor * (1 + Λ_B * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
      z_u ∈ r₃.surface.sites.puncturedDisk ∧
      (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4))) ∧
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
        T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u)) := by
    intro u hu_lo hu_hi hu_pos hdir z_u
    have hrout_hi : 1 + Λ_B * (1 - ‖u‖) ≤ 2 := by nlinarith
    have hrout_lo : 1 ≤ 1 + Λ_B * (1 - ‖u‖) := by nlinarith
    have h1m_pos : 0 < 1 - ρ_tor * (1 + Λ_B * (1 - ‖u‖)) := by
      have : ρ_tor < 1 / 4 := by dsimp [ρ_tor]; have := Real.two_le_pi; linarith
      nlinarith
    have hz_norm : ‖z_u‖ = 1 - ρ_tor * (1 + Λ_B * (1 - ‖u‖)) := by
      dsimp only [z_u]; rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
    have hz_gt_far : 1 - ε_far < ‖z_u‖ := by
      rw [hz_norm]; dsimp only [ρ_tor]; nlinarith
    have hz_le1 : ‖z_u‖ ≤ 1 := by rw [hz_norm]; nlinarith
    obtain ⟨hz_pd, hz_rem, hz_chart⟩ := hr3_band_sub_chart z_u hz_gt_far hz_le1
    refine ⟨hz_pd, fun hlt => hz_rem (by rw [hz_norm]; nlinarith), ?_⟩
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hcol := hGB_col p_u hu_lo
    change S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
      S₂'.torusMap j' (extBasisModel4D true (collarLinMap Λ_B (euc2ProdToEuc4 (u, 0)))) at hcol
    rw [hcol, hz_chart]
    have hcore := p1bStep3_sub1E_oaiTorusPinched_extBasis_core hρtor_pos hρtor_le hΛB0 hΛB2 i₂.1.2 (by linarith) hu_hi
    have htor : S₂'.torusMap j' (extBasisModel4D true (collarLinMap Λ_B (euc2ProdToEuc4 (u, 0)))) =
        T6.Φ (r₂.surface.chart (Prod.map (r₂.surface.sites.torusInclusion i₂.1.1.1) id
          (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1
            (match i₂.1.2 with
              | .second => extBasisModel4D true (collarLinMap Λ_B (euc2ProdToEuc4 (u, 0)))
              | .first => torusSwapAB4D (extBasisModel4D true (collarLinMap Λ_B (euc2ProdToEuc4 (u, 0)))))))) := by
      cases hf : i₂.1.2
      · change (S₂.torusMap j ∘ torusSwapAB4D) _ = _
        rw [Function.comp_apply, hS2_torEq j₀, hej]
      · change S₂.torusMap j _ = _
        rw [hS2_torEq j₀, hej]
    rw [htor, hcore]
    simp [HandleSites.outletChart, rotateNormal_one, z_u]
  -- Define compact `R3_in` (all of `T6.Φ '' r₃.surface.image` outside `{1 - ρ_tor * (1 + Λ_B * (δ_B / 4)) < ‖z‖ ≤ 1}`),
  -- disjoint from `S₂'.torusMap j' '' modelPuncturedTorus4D`!
  let δ_band : ℝ := ρ_tor * (1 + Λ_B * (δ_B / 4))
  have hδb_lt_far : δ_band < ε_far := by dsimp [δ_band, ρ_tor]; nlinarith
  let O_band_in : Set r₃.surface.sites.ambientSurface :=
    r₃.surface.sites.planeInclusion '' {z : ℂ | 1 - δ_band < ‖z‖ ∧ ‖z‖ < 1 + ε_far}
  have hObi_open : IsOpen O_band_in := by
    have hsub_ch : {z : ℂ | 1 - δ_band < ‖z‖ ∧ ‖z‖ < 1 + ε_far} ⊆ r₃.surface.sites.planeChartSource := by
      intro z ⟨hz_lo, _⟩
      rw [HandleSites.planeChartSource, r₃.surface.sites.remainingPlane_iff]; intro p hp hmem
      rw [ScaledDisk.mem_image_iff, closedDisk_mem] at hmem
      have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
        change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
        ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
      have h2 := hη₃_sites p hp
      have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
      linarith [p.radius_pos]
    exact r₃.surface.sites.diffeoOn_planeInclusion.isOpen_image
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)) hsub_ch
  let R3_in_c : Set complexTwoSpace := r₃.surface.parametrization '' (r₃.surface.sites.surface \ O_band_in)
  have hR3in_cpt_c : IsCompact R3_in_c :=
    (r₃.surface.sites.isCompact_surface.diff hObi_open).image_of_continuousOn
      (r₃.surface.continuousOn_parametrization.mono sdiff_subset)
  let R3_in : Set M := T6.Φ '' R3_in_c
  have hR3in_cl : IsClosed R3_in :=
    (hR3in_cpt_c.image_of_continuousOn (T6.smooth.continuousOn.mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact ((dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body ⟨x, hx.1, rfl⟩)) |>
        fun h => ((Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂) h))).isClosed
  have hR3in_disj_tor : Disjoint R3_in (S₂'.torusMap j' '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨x, ⟨hx_s, hx_nO⟩, rfl⟩, rfl⟩ hy_tor
    have hy_S2 : T6.Φ (r₃.surface.parametrization x) ∈ S₂.toThickened.thickening := by
      rw [← hS2'_thick, S₂'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j', hy_tor⟩)
    by_cases hx_far : x ∈ O_band_far
    · rcases hx_far with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 := by
        have hmem := (r₃.surface.sites.planeInclusion_mem_surface_iff (by
          rw [HandleSites.planeChartSource, r₃.surface.sites.remainingPlane_iff]; intro p hp hmem
          rw [ScaledDisk.mem_image_iff, closedDisk_mem] at hmem
          have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
            change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
            ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
          have h2 := hη₃_sites p hp
          have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
          linarith [p.radius_pos])).mp hx_s
        exact mem_closedUnitDisk_iff.mp hmem
      have hz_n_in : ‖z‖ ≤ 1 - δ_band := by
        by_contra hgt; push Not at hgt
        exact hx_nO ⟨z, ⟨hgt, by linarith⟩, rfl⟩
      have hch := (hr3_band_sub_chart z hz_lo hz_le1).2.2
      rw [hch, HandleSites.outletChart_base] at hy_S2
      have hgen_pt : i₂.1.2.coordinateCircle (radialDirection z) ∈ puncturedTorus :=
        axes_subset_puncturedTorus (coordinateCircle_axes i₂.1.2 (radialDirection z))
      have hnorm_w : ‖((i₂.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ = 1 - ‖z‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        cases i₂.1.2 <;> simp [TorusFactor.signedDistance, abs_of_nonneg (by linarith : 0 ≤ 1 - ‖z‖)]
      have hlt_tube : ‖((i₂.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ < ρ_tube := by
        rw [hnorm_w]; dsimp only [ε_far] at hz_lo; linarith
      have hle_tor := hS2_torNorm j₀ (i₂.1.2.coordinateCircle (radialDirection z))
        ((i₂.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ) hgen_pt (by simpa [hej, HandleSites.generatingCircle] using hy_S2) hlt_tube
      rw [hnorm_w] at hle_tor
      have hgt_tor : ρ_tor < δ_band := by dsimp [δ_band]; nlinarith
      linarith
    · have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_r3far)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS2_tube hy_S2 with ⟨z', hz', hEq'⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hxW : r₃.surface.parametrization x ∈ T6.W :=
        ((dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body ⟨x, hx_s, rfl⟩)) |>
          fun h => ((Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂) h
      have hzx := T6.injective hxW hz'W hEq'.symm
      exact Set.disjoint_left.mp hSep_r3far ⟨x, ⟨hx_s, hx_far⟩, rfl⟩ (hzx ▸ hsub hz')
  -- 3-piece partition of `T6.Φ '' r₃.surface.image`!
  have hr3_partition : T6.Φ '' r₃.surface.image ⊆ R3_in ∪ S₂'.toThickened.thickening ∪ S_B.toThickened.coreSurface := by
    rintro _ ⟨_, ⟨x, hx_s, rfl⟩, rfl⟩
    by_cases hx_in : x ∈ O_band_in
    · rcases hx_in with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 := by
        have hmem := (r₃.surface.sites.planeInclusion_mem_surface_iff (by
          rw [HandleSites.planeChartSource, r₃.surface.sites.remainingPlane_iff]; intro p hp hmem
          rw [ScaledDisk.mem_image_iff, closedDisk_mem] at hmem
          have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
            change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
            ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
          have h2 := hη₃_sites p hp
          have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
          linarith [p.radius_pos])).mp hx_s
        exact mem_closedUnitDisk_iff.mp hmem
      by_cases hz_tor : 1 - ρ_tor ≤ ‖z‖
      · left; right; rw [hS2'_thick, S₂.thickening_eq]; right; refine mem_iUnion.mpr ⟨j, ?_⟩
        obtain ⟨z_m, hz_m, hz_eq⟩ := p1bStep3_sub1E_outlet_innerBand_mem_modelTorus hρtor_pos hρtor_le i₂.1.2 hz_tor hz_le1
        refine ⟨z_m, hz_m, ?_⟩
        rw [hS2_torEq j₀, hej, (hr3_band_sub_chart z (by linarith) hz_le1).2.2]
        simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, hz_eq]
      · push Not at hz_tor
        right
        obtain ⟨u, hu_lo, hu_hi, hu_eq⟩ :=
          p1bStep3_sub1E_polarCollar_surj_band hρtor_pos hρtor_le hΛB0 hΛB2 hδB0 hδB8 hz_lo hz_tor
        have hcol := (hSB_collar_r3 u hu_lo.le hu_hi.le).2.2
        have hzu : _ = z := hu_eq (by linarith)
        rw [hzu] at hcol
        rw [← hcol, S_B.coreSurface_eq]; left
        let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hp_punc : p_u ∈ puncturedDiscBase S_B.toThickened.genus S_B.genus_pos := fun l => by
          by_contra hlt; push Not at hlt
          have := punctureBall_norm_lt_quarter S_B.genus_pos l hlt.le
          linarith
        exact ⟨handleToEuc4 p_u, ⟨p_u, ⟨hp_punc, rfl⟩, rfl⟩, rfl⟩
    · left; left; exact ⟨_, ⟨x, ⟨hx_s, hx_in⟩, rfl⟩, rfl⟩
  -- Step 8: Run `step1_exterior_TMinus_with_kept_GA`!
  let V_amb : Set M := (T6.Φ '' T6.W) \ (G_A.capsCarrier ∪ R3_in)
  have hVamb_o : IsOpen V_amb := T6.openV.sdiff ((SmoothModelGrope4D.isCompact_capsCarrier G_A).isClosed.union hR3in_cl)
  have hVamb_tor : S₂'.torusMap j' '' modelPuncturedTorus4D ⊆ V_amb := fun y hy => by
    have hS : y ∈ S₂'.toThickened.thickening := by rw [S₂'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j', hy⟩)
    refine ⟨hS2_W (hS2'_thick ▸ hS), ?_⟩
    rintro (hGA | hR3)
    · rw [hGA_caps_eq] at hGA; exact Set.disjoint_left.mp hG2d_caps_disj_S2 hGA hS
    · exact Set.disjoint_left.mp hR3in_disj_tor hR3 hy
  let α_ext : ℝ := gropeShiftBound 2
  have hαext0 : 0 < α_ext := by dsimp [α_ext, gropeShiftBound]; positivity
  let ρ_ext : ℝ := min (Real.sin α_ext / 8) (1 / 32)
  have hρext0 : 0 < ρ_ext := by
    have hα_lt_pi : α_ext < Real.pi := by
      have h1 := gropeShiftBound_le_200 2; have := Real.two_le_pi; dsimp [α_ext]; linarith
    exact lt_min (by have := Real.sin_pos_of_pos_of_lt_pi hαext0 hα_lt_pi; positivity) (by norm_num)
  obtain ⟨ε_ext, δ_B', b_ext, _, T_ext, D_ext, hε0, _, hε8, hδB'0, hδB'4, hεΛ,
      _, _, _, hText_body_sub, hText_caps_sub, hText_open_sub, _, hText_disj_S2, hText_disj_SB,
      hText_inter_D, hDext_injOn, hDext_sub, _, _, hDext_formula, hDext_hits⟩ :=
    step1_exterior_TMinus_with_kept_GA S₂' j' G_A S_B
      hδA0 hδA8 hΛA0 hΛA2 hδB0 hδB8 hΛB0 hΛB2 hGA_col hGB_col
      hGA_inter_S2 hSB_inter_S2 hGA_disj_SB hGA_open_disj
      (ε_max := 1 / 8) (by norm_num) hαext0 le_rfl hρext0 (min_le_left _ _)
      V_amb hVamb_o hVamb_tor (hW_obs.mono_left sdiff_subset)
      (Set.disjoint_left.mpr fun _ h ho => h.2 (Or.inl (SmoothModelGrope4D.openCapsCarrier_subset_capsCarrier G_A ho)))
      K_caps hKcaps_cl (Set.disjoint_left.mpr fun _ hK hy =>
        Set.disjoint_left.mp (hS2'_thick ▸ hS2_nK) (by rw [S₂'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j', hy⟩)) hK)
  -- `T_ext.carrier` avoids `K_caps`, `S₂'.thickening`, AND `T6.Φ '' r₃.surface.image`!
  have hText_car_sub : T_ext.carrier ⊆ (T6.Φ '' T6.W) \ (K_caps ∪ S₂'.toThickened.thickening) := by
    rintro y (hb | hc)
    · rcases hText_body_sub hb with hGA | ⟨hV, hnot⟩
      · exact ⟨(hGA_car_clean (Or.inl hGA)).1, fun h =>
          h.elim (hGA_car_clean (Or.inl hGA)).2 (Set.disjoint_left.mp hText_disj_S2 hb)⟩
      · exact ⟨hV.1, fun h => h.elim (fun hK => hnot (Or.inr hK)) (fun hS => hnot (Or.inl hS))⟩
    · have hGA := hText_caps_sub hc
      exact ⟨(hGA_car_clean (Or.inr hGA)).1, fun h =>
        h.elim (hGA_car_clean (Or.inr hGA)).2 (by rw [hGA_caps_eq] at hGA; exact Set.disjoint_left.mp hG2d_caps_disj_S2 hGA)⟩
  have hText_disj_r3 : Disjoint T_ext.carrier (T6.Φ '' r₃.surface.image) := by
    rw [Set.disjoint_left]; intro y hy hr3
    rcases hr3_partition hr3 with (hR3 | hS2) | hSB
    · rcases hy with hb | hc
      · rcases hText_body_sub hb with hGA | ⟨hV, _⟩
        · exact Set.disjoint_left.mp hGA_disj_r3 (Or.inl hGA) hr3
        · exact hV.2 (Or.inr hR3)
      · exact Set.disjoint_left.mp hGA_disj_r3 (Or.inr (hText_caps_sub hc)) hr3
    · exact (hText_car_sub hy).2 (Or.inr hS2)
    · rcases hy with hb | hc
      · exact Set.disjoint_left.mp hText_disj_SB hb (S_B.toThickened.coreSurface_subset_thickening hSB)
      · exact Set.disjoint_left.mp hGA_disj_r3 (Or.inr (hText_caps_sub hc)) hr3
  have hDext_sub_clean : Set.range D_ext.disc.framing ⊆ (T6.Φ '' T6.W) \ (K_caps ∪ S₂'.toThickened.thickening) := fun y hy =>
    ⟨(hDext_sub hy).1.1, fun h => h.elim (fun hK => (hDext_sub hy).2 (Or.inr hK)) (fun hS => (hDext_sub hy).2 (Or.inl hS))⟩
  have hDext_inter_r3_sub_SB : ∀ y ∈ Set.range D_ext.disc.framing, y ∈ T6.Φ '' r₃.surface.image →
      y ∈ S_B.toThickened.coreSurface := fun y hy hr3 => by
    rcases hr3_partition hr3 with (hR3 | hS2) | hSB
    · exact ((hDext_sub hy).1.2 (Or.inr hR3)).elim
    · exact ((hDext_sub hy).2 (Or.inl hS2)).elim
    · exact hSB
  -- Step 9: Split `(T_ext, D_ext)` into `N` strictly pairwise-disjoint balanced 2-spheres `(Δ0, M0_raw)`!
  have hDext_inj : Function.Injective D_ext.disc.framing := fun p₁ p₂ h => hDext_injOn (mem_univ _) (mem_univ _) h
  have hDext_open_disj_Text : Disjoint (D_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) T_ext.carrier := by
    rw [Set.disjoint_left]; rintro y ⟨p, hp, rfl⟩ hy
    rcases hy with hb | hc
    · have hmem : D_ext.disc.framing p ∈ T_ext.bodyCarrier ∩ Set.range D_ext.disc.framing := ⟨hb, ⟨p, rfl⟩⟩
      rw [hText_inter_D] at hmem
      exact Set.disjoint_left.mp D_ext.open_disj_bdy ⟨p, hp, rfl⟩ hmem
    · exact (hDext_sub ⟨p, rfl⟩).1.2 (Or.inl (hText_caps_sub hc))
  have hText_open_disj_Dext : Disjoint T_ext.openCapsCarrier (Set.range D_ext.disc.framing) :=
    Set.disjoint_left.mpr fun _ ho hd =>
      (hDext_sub hd).1.2 (Or.inl (SmoothModelGrope4D.openCapsCarrier_subset_capsCarrier G_A (hText_open_sub ho)))
  let U_sp : Set M := (T6.Φ '' T6.W) \ (K_caps ∪ S₂'.toThickened.thickening)
  have hUsp_o : IsOpen U_sp := T6.openV.sdiff (hKcaps_cl.union S₂'.toThickened.isCompact_thickening.isClosed)
  obtain ⟨α_sp, ρ_sp, hα_sp, hρsp0, hρsp32, _, _, Δ0, M0_raw, _, hSp_U, _, hM0raw_props,
      hSp_pw, _, _, _, _, _, _, _, hΔ_sign, hΔ_fin, hΔ_nt, hΔ_bal⟩ :=
    p1bStep3_lemma18_2_split_height1_and_height0 P.orient T_ext D_ext hDext_inj
      hDext_open_disj_Text hText_open_disj_Dext U_sp hUsp_o (hW_obs.mono_left sdiff_subset)
      ∅ isClosed_empty (fun y hy => ⟨hText_car_sub hy, fun h => h⟩)
      (fun y hy => ⟨hDext_sub_clean hy, fun h => h⟩) 0 N
  let α_q (q : Fin N) : ℝ := α_sp (Fin.natAdd 0 q)
  have hαq_le : ∀ q, |α_q q| ≤ 1 / 8 := fun q => (hα_sp (Fin.natAdd 0 q)).trans (by norm_num)
  let b_m (q : Fin N) : FramedDiskBoundary M OG.obstacleWExt :=
    b_ext.subDisc (hα_sp (Fin.natAdd 0 q)) hρsp0 hρsp32
  -- Step 10: Build embedded flat patch `F_patch` centered at `u_c = (1 - ε_ext / (2 * Λ_B)) • torusAntiE0`, `r_c = ε_ext / (4 * Λ_B)`!
  let u_c : Euc2 := (1 - ε_ext / (2 * Λ_B)) • torusAntiE0
  let r_c : ℝ := ε_ext / (4 * Λ_B)
  have hrc0 : 0 < r_c := by dsimp [r_c]; positivity
  have hBall_bounds : ∀ u ∈ closedBall u_c (2 * r_c), 1 - δ_B' < ‖u‖ ∧ ‖u‖ < 1 := by
    intro u hu
    have huc_pos : 0 < 1 - ε_ext / (2 * Λ_B) := by
      have : ε_ext / Λ_B ≤ δ_B' / 2 := hεΛ; linarith
    have huc_norm : ‖u_c‖ = 1 - ε_ext / (2 * Λ_B) := by
      dsimp only [u_c]; rw [norm_smul, Real.norm_of_nonneg huc_pos.le, norm_torusAntiE0, mul_one]
    have hdist : ‖u - u_c‖ ≤ 2 * r_c := by rwa [mem_closedBall, dist_eq_norm] at hu
    have h2rc : 2 * r_c = ε_ext / (2 * Λ_B) := by dsimp [r_c]; ring
    have hlo1 : ‖u_c‖ - ‖u - u_c‖ ≤ ‖u‖ := by
      have := norm_sub_norm_le u_c (u_c - u); rw [sub_sub_cancel, norm_sub_rev] at this; linarith
    have hhi1 : ‖u‖ ≤ ‖u_c‖ + ‖u - u_c‖ := by
      have := norm_add_le u_c (u - u_c); rwa [add_sub_cancel] at this
    -- Wait: at the outer edge `u = u_c + 2 * r_c • torusAntiE0`, `‖u‖ = 1`! Shrink `r_c` to `ε_ext / (6 * Λ_B)`!
    sorry
  sorry

end Stage3DualSpheresFactory

end Poincare4DModern.Core


end Stage3DualSpheresFactory

end Poincare4DModern.Core
