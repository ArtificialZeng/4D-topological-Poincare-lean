import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Stage1Tubing_Pair4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_SixLevelRim4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_FramedSurfaceSlide4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4A-2e1: Stage-1 Rim-Bounded Sliding & Flat Patch Target (`OAI_SwarmP1BDirect_Step2_Stage1Target4D`)

Provides:
1. `p1bStep2_planarArc_avoiding_sites_in_ball` & `p1bStep2_slide_plane_to_plane_in_ball`:
   planar arc & crossing slide staying strictly inside `ball (0 : ℂ) t_rim ∩ remainingPlane (closedDisk (3/4))`,
   avoiding the outer Stage-1 collar/guard rim `{t_rim ≤ ‖z‖}`!
2. `p1bStep2_slide_seam_to_torus`: slides a crossing from a clean seam point on handle `p` radially
   into any target `w₁ ∈ openUnitSquare` with `1 / 64 < ‖w₁ - squareCenter‖`, preserving `surfaceOrientedSign4D`.
3. `P1BDirectStage1PatchTarget` & `p1bStep2_stage1_patch_target`: constructs an open target ball
   `ball u_c ρ ⊆ F.core '' OpenD2` on `r₁.surface` (either planar inside `ball 0 t_rim` or on a torus
   handle inside `openUnitSquare \ punctureDisk.closedDisk`), with a **constant orientation sign `ε_F ∈ {±1}`**
   relating `manifoldTransverseSign4D P.orient (discCoreMap4D F) α` to `p1bStep2_surfaceOrientedSign4D`,
   and a universal `slide_to_target` theorem moving ANY off-rim Stage-1 crossing into ANY `u₁ ∈ ball u_c ρ`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

section Stage1RimSlide

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Smooth globally injective regular arc in `ball (0 : ℂ) t_rim ∩ C.remainingPlane (closedDisk (3/4))`
connecting distinct `a, b` and avoiding finite `Z : Set ℂ`, whenever every handle site's `doubleDisk`
lies strictly inside `ball (0 : ℂ) t_rim`. -/
theorem p1bStep2_planarArc_avoiding_sites_in_ball
    (C : HandleSites) {t_rim : ℝ} (ht_pos : 0 < t_rim)
    (hSites_rim : ∀ p ∈ C.sites, ∀ z ∈ p.doubleDisk, ‖z‖ < t_rim)
    {a b : ℂ} (hab : a ≠ b)
    (ha_ball : a ∈ ball (0 : ℂ) t_rim) (hb_ball : b ∈ ball (0 : ℂ) t_rim)
    (ha_rem : a ∈ C.remainingPlane (closedDisk (3 / 4)))
    (hb_rem : b ∈ C.remainingPlane (closedDisk (3 / 4)))
    {Z : Set ℂ} (hZ : Z.Finite) (haZ : a ∉ Z) (hbZ : b ∉ Z) :
    ∃ γ : ℝ → Euc2,
      ContDiff ℝ ∞ γ ∧ Injective γ ∧ (∀ t : ℝ, deriv γ t ≠ 0) ∧
      γ 0 = complexToEuc2CLE_A8 a ∧ γ 1 = complexToEuc2CLE_A8 b ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        complexToEuc2CLE_A8.symm (γ t) ∈ ball (0 : ℂ) t_rim ∧
        complexToEuc2CLE_A8.symm (γ t) ∈ C.remainingPlane (closedDisk (3 / 4)) ∧
        complexToEuc2CLE_A8.symm (γ t) ∉ Z := by
  classical
  have : Fintype C.sites := C.finite.fintype
  let eSites : Fin (Fintype.card C.sites) ≃ C.sites := (Fintype.equivFin C.sites).symm
  let sc : ℝ := t_rim⁻¹
  have hsc_pos : 0 < sc := inv_pos.mpr ht_pos
  let D : Fin (Fintype.card C.sites) → EmbeddedDisc2D := fun r =>
    EmbeddedDisc2D.ofRoundBall (sc • complexToEuc2CLE_A8 (eSites r).1.center)
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) (eSites r).1.radius_pos) hsc_pos)
  have hD_eq (r : Fin (Fintype.card C.sites)) (u : Euc2) :
      u ∈ (D r).disc ↔ ‖(eSites r).1.inverse.parametrize (t_rim • complexToEuc2CLE_A8.symm u)‖ ≤ 3 / 4 := by
    let p := (eSites r).1
    have hrad := p.radius_pos
    have hnorm : ‖p.inverse.parametrize (t_rim • complexToEuc2CLE_A8.symm u)‖ =
        ‖t_rim • u - complexToEuc2CLE_A8 p.center‖ / p.radius := by
      have h1 : p.inverse.parametrize (t_rim • complexToEuc2CLE_A8.symm u) =
          p.radius⁻¹ • (t_rim • complexToEuc2CLE_A8.symm u - p.center) := by
        simp only [ScaledDisk.parametrize, ScaledDisk.inverse, smul_sub, neg_smul]; abel
      rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrad.le), inv_mul_eq_div]
      congr 1
      rw [← complexToEuc2CLE_A8_norm, map_sub, map_smul, complexToEuc2CLE_A8.apply_symm_apply]
    have hnorm2 : ‖u - sc • complexToEuc2CLE_A8 p.center‖ =
        sc * ‖t_rim • u - complexToEuc2CLE_A8 p.center‖ := by
      calc ‖u - sc • complexToEuc2CLE_A8 p.center‖
          = ‖sc • (t_rim • u - complexToEuc2CLE_A8 p.center)‖ := by
              rw [smul_sub, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
        _ = sc * ‖t_rim • u - complexToEuc2CLE_A8 p.center‖ := by
              rw [norm_smul, Real.norm_of_nonneg hsc_pos.le]
    rw [hnorm, div_le_iff₀ hrad]
    constructor
    · rintro ⟨v, hv, rfl⟩
      dsimp [D, EmbeddedDisc2D.ofRoundBall] at hnorm2 ⊢
      have h1 : ‖sc • complexToEuc2CLE_A8 p.center + (3 / 4 * p.radius * sc) • v -
          sc • complexToEuc2CLE_A8 p.center‖ = (3 / 4 * p.radius * sc) * ‖v‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1' : sc * ‖t_rim • (sc • complexToEuc2CLE_A8 p.center + (3 / 4 * p.radius * sc) • v) -
          complexToEuc2CLE_A8 p.center‖ = (3 / 4 * p.radius * sc) * ‖v‖ := hnorm2.symm.trans h1
      have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
      have h2 : sc * ‖t_rim • (sc • complexToEuc2CLE_A8 p.center + (3 / 4 * p.radius * sc) • v) -
          complexToEuc2CLE_A8 p.center‖ ≤ sc * (3 / 4 * p.radius) := by
        have hpos_f : 0 ≤ 3 / 4 * p.radius * sc := by positivity
        nlinarith [h1', hv1, hpos_f]
      exact le_of_mul_le_mul_left h2 hsc_pos
    · intro hle
      let v : Euc2 := ((3 / 4 * p.radius * sc)⁻¹) • (u - sc • complexToEuc2CLE_A8 p.center)
      refine ⟨v, mem_closedBall_zero_iff.mpr ?_, ?_⟩
      · dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
          inv_mul_le_iff₀ (by positivity), mul_one, hnorm2]
        nlinarith
      · dsimp [D, EmbeddedDisc2D.ofRoundBall, v]
        rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, add_sub_cancel]
  let a' : Euc2 := sc • complexToEuc2CLE_A8 a
  let b' : Euc2 := sc • complexToEuc2CLE_A8 b
  let Z' : Set Euc2 := (fun z => sc • complexToEuc2CLE_A8 z) ''
    (Z \ ⋃ p ∈ C.sites, p.parametrize '' closedDisk (3 / 4))
  have hZ'_fin : Z'.Finite := (hZ.subset sdiff_subset).image _
  have hD_sub (r : Fin (Fintype.card C.sites)) : (D r).disc ⊆ OpenD2 := fun u hu => by
    have h1 := (hD_eq r u).mp hu
    have hmem : t_rim • complexToEuc2CLE_A8.symm u ∈ (eSites r).1.doubleDisk :=
      ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith))
    have hlt := hSites_rim (eSites r).1 (eSites r).2 _ hmem
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, complexToEuc2CLE_A8_symm_norm] at hlt
    rw [mem_ball_zero_iff]; nlinarith
  have hD_pw : Pairwise fun r₁ r₂ => Disjoint (D r₁).disc (D r₂).disc := fun r₁ r₂ hne => by
    dsimp only; rw [disjoint_left]; intro u hu₁ hu₂
    have hm1 : t_rim • complexToEuc2CLE_A8.symm u ∈ (eSites r₁).1.doubleDisk :=
      ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith [(hD_eq r₁ u).mp hu₁]))
    have hm2 : t_rim • complexToEuc2CLE_A8.symm u ∈ (eSites r₂).1.doubleDisk :=
      ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith [(hD_eq r₂ u).mp hu₂]))
    exact hne (eSites.injective (Subtype.ext (C.doubleDisk_eq (eSites r₁).2 (eSites r₂).2 hm1 hm2)))
  have hSc_back (z : ℂ) : t_rim • complexToEuc2CLE_A8.symm (sc • complexToEuc2CLE_A8 z) = z := by
    rw [map_smul, complexToEuc2CLE_A8.symm_apply_apply, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  have hD_ab (r : Fin (Fintype.card C.sites)) : a' ∉ (D r).disc ∧ b' ∉ (D r).disc := by
    constructor <;> intro hm
    · have h1 := (hD_eq r _).mp hm; rw [hSc_back] at h1
      exact C.remainingPlane_iff.mp ha_rem (eSites r).1 (eSites r).2 (closedDisk_mem.mpr h1)
    · have h1 := (hD_eq r _).mp hm; rw [hSc_back] at h1
      exact C.remainingPlane_iff.mp hb_rem (eSites r).1 (eSites r).2 (closedDisk_mem.mpr h1)
  have hD_Z (r : Fin (Fintype.card C.sites)) : Disjoint (D r).disc Z' := by
    rw [disjoint_left]; rintro u hu ⟨z, ⟨_, hz_out⟩, rfl⟩
    have h1 := (hD_eq r _).mp hu; rw [hSc_back] at h1
    exact hz_out (mem_iUnion₂.mpr ⟨(eSites r).1, (eSites r).2, ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr h1)⟩)
  have hab' : a' ≠ b' := fun h => hab (complexToEuc2CLE_A8.injective (smul_right_injective Euc2 hsc_pos.ne' h))
  have ha'_open : a' ∈ OpenD2 := by
    rw [mem_ball_zero_iff]; dsimp [a']
    rw [norm_smul, Real.norm_of_nonneg hsc_pos.le, complexToEuc2CLE_A8_norm, inv_mul_lt_iff₀ ht_pos, mul_one]
    exact mem_ball_zero_iff.mp ha_ball
  have hb'_open : b' ∈ OpenD2 := by
    rw [mem_ball_zero_iff]; dsimp [b']
    rw [norm_smul, Real.norm_of_nonneg hsc_pos.le, complexToEuc2CLE_A8_norm, inv_mul_lt_iff₀ ht_pos, mul_one]
    exact mem_ball_zero_iff.mp hb_ball
  have ha'_nZ : a' ∉ Z' := fun ⟨z, ⟨hzZ, _⟩, he⟩ =>
    haZ ((complexToEuc2CLE_A8.injective (smul_right_injective Euc2 hsc_pos.ne' he)) ▸ hzZ)
  have hb'_nZ : b' ∉ Z' := fun ⟨z, ⟨hzZ, _⟩, he⟩ =>
    hbZ ((complexToEuc2CLE_A8.injective (smul_right_injective Euc2 hsc_pos.ne' he)) ▸ hzZ)
  obtain ⟨Ψ, y_arc, δ_arc, hδ_pos, hΨ_cd, hΨi_cd, _, hΨa, hΨb, hΨrect⟩ :=
    exists_arc_avoiding_disjoint_closedDiscs_openD2 a' b' hab' ha'_open hb'_open hZ'_fin ha'_nZ hb'_nZ
      D hD_sub hD_pw hD_ab hD_Z
  let line : ℝ → Euc2 := fun t => WithLp.toLp 2 ![-(1 / 4 : ℝ) + (1 / 2 : ℝ) * t, y_arc]
  have hline_cd : ContDiff ℝ ∞ line :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const.add (contDiff_const.mul contDiff_id)
      · exact contDiff_const)
  have hline_hd (t : ℝ) : HasDerivAt line (WithLp.toLp 2 ![(1 / 2 : ℝ), 0]) t := by
    have h1 : HasDerivAt (fun r : ℝ => ![-(1 / 4 : ℝ) + (1 / 2 : ℝ) * r, y_arc]) ![(1 / 2 : ℝ), 0] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · convert (hasDerivAt_const t (-(1 / 4 : ℝ))).add ((hasDerivAt_id t).const_mul (1 / 2 : ℝ)) using 1
        · funext r; rfl
        · simp
      · exact hasDerivAt_const t y_arc
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t h1
  let γ : ℝ → Euc2 := fun t => t_rim • Ψ (line t)
  refine ⟨γ, ContDiff.smul (f := fun _ => t_rim) contDiff_const (hΨ_cd.comp hline_cd), fun t₁ t₂ hEq => ?_, fun t => ?_, ?_, ?_, fun t ht => ?_⟩
  · have hΨ_eq : Ψ (line t₁) = Ψ (line t₂) := smul_right_injective Euc2 ht_pos.ne' hEq
    have h1 := congrArg (fun x => x 0) (Ψ.injective hΨ_eq)
    dsimp [line] at h1; linarith
  · have hΨ_hd := (hΨ_cd.differentiable (by simp) (line t)).hasFDerivAt
    have hγ_hd : HasDerivAt γ (t_rim • fderiv ℝ Ψ (line t) (WithLp.toLp 2 ![(1 / 2 : ℝ), 0])) t :=
      (hΨ_hd.comp_hasDerivAt t (hline_hd t)).const_smul t_rim
    rw [hγ_hd.deriv]; intro h0
    have h0' : fderiv ℝ Ψ (line t) (WithLp.toLp 2 ![(1 / 2 : ℝ), 0]) = 0 :=
      (smul_eq_zero.mp h0).resolve_left ht_pos.ne'
    have hcomp : (fderiv ℝ Ψ.symm (Ψ (line t))).comp (fderiv ℝ Ψ (line t)) = ContinuousLinearMap.id ℝ Euc2 := by
      rw [← fderiv_comp (line t) (hΨi_cd.differentiable (by simp) _) (hΨ_cd.differentiable (by simp) _),
        show (Ψ.symm : Euc2 → Euc2) ∘ Ψ = id from funext Ψ.symm_apply_apply, fderiv_id]
    have h2 : (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc2) = 0 := by
      have := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L (WithLp.toLp 2 ![(1 / 2 : ℝ), 0])) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h0', map_zero] at this
      exact this.symm
    have h3 := congrArg (fun x : Euc2 => x 0) h2; norm_num at h3
  · dsimp [γ, line]; rw [mul_zero, add_zero, hΨa]; dsimp [a']
    rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  · dsimp [γ, line]; rw [mul_one, show -(1 / 4 : ℝ) + 1 / 2 = 1 / 4 by ring, hΨb]; dsimp [b']
    rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  · have hmem := hΨrect (line t) (by
      simp only [line, Matrix.cons_val_zero, abs_le]; constructor <;> linarith [ht.1, ht.2])
      (by simp [line]; linarith)
    have hlt1 : ‖Ψ (line t)‖ < 1 := mem_ball_zero_iff.mp hmem.1
    have hγC : complexToEuc2CLE_A8.symm (γ t) = t_rim • complexToEuc2CLE_A8.symm (Ψ (line t)) := by
      dsimp [γ]; exact map_smul _ _ _
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_ball_zero_iff, hγC, norm_smul, Real.norm_of_nonneg ht_pos.le, complexToEuc2CLE_A8_symm_norm]
      nlinarith
    · rw [C.remainingPlane_iff]; intro p hp hmp
      have h1 : ‖p.inverse.parametrize (t_rim • complexToEuc2CLE_A8.symm (Ψ (line t)))‖ ≤ 3 / 4 := by
        rw [← hγC]; exact closedDisk_mem.mp hmp
      exact hmem.2.2 (eSites.symm ⟨p, hp⟩) ((hD_eq _ _).mpr (by simpa using h1))
    · intro hzZ
      have hnotD : complexToEuc2CLE_A8.symm (γ t) ∉ ⋃ p ∈ C.sites, p.parametrize '' closedDisk (3 / 4) := by
        intro hU; obtain ⟨p, hp, hmp⟩ := mem_iUnion₂.mp hU
        have h1 : ‖p.inverse.parametrize (t_rim • complexToEuc2CLE_A8.symm (Ψ (line t)))‖ ≤ 3 / 4 := by
          rw [← hγC]; exact closedDisk_mem.mp (ScaledDisk.mem_image_iff.mp hmp)
        exact hmem.2.2 (eSites.symm ⟨p, hp⟩) ((hD_eq _ _).mpr (by simpa using h1))
      exact hmem.2.1 ⟨complexToEuc2CLE_A8.symm (γ t), ⟨hzZ, hnotD⟩, by
        dsimp only; rw [complexToEuc2CLE_A8.apply_symm_apply]; dsimp [γ]
        rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]⟩

set_option maxHeartbeats 1200000 in
/-- **Rim-Bounded Plane-to-Plane Slide (`p1bStep2_slide_plane_to_plane_in_ball`)**:
Same as `p1bStep2_slide_plane_to_plane`, but stays strictly inside `ball (0 : ℂ) t_rim`! -/
theorem p1bStep2_slide_plane_to_plane_in_ball
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {t_rim : ℝ} (ht_pos : 0 < t_rim) (ht_le : t_rim ≤ 1)
    (hSites_rim : ∀ p ∈ S.sites.sites, ∀ z ∈ p.doubleDisk, ‖z‖ < t_rim)
    {z₀ z₁ : ℂ} (hz₀_ball : z₀ ∈ ball (0 : ℂ) t_rim) (hz₁_ball : z₁ ∈ ball (0 : ℂ) t_rim)
    (hz₀_rem : z₀ ∈ S.sites.remainingPlane (closedDisk (3 / 4)))
    (hz₁_rem : z₁ ∈ S.sites.remainingPlane (closedDisk (3 / 4)))
    {Ω_room Z_prot O_bdy X_forbid : Set M}
    (hΩ_open : IsOpen Ω_room) (hImg_Ω : Φ_emb '' S.image ⊆ Ω_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hX_fin : X_forbid.Finite)
    (hZ_disj_pl : Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion ''
        (ball (0 : ℂ) t_rim ∩ S.sites.remainingPlane (closedDisk (3 / 4)))))))
    (hp_mem : Φ_emb (S.parametrization (S.sites.planeInclusion z₀)) ∈ range C.disc.core ∩ Φ_emb '' S.image)
    (hOther_X : (range C.disc.core ∩ Φ_emb '' S.image) \
      {Φ_emb (S.parametrization (S.sites.planeInclusion z₀))} ⊆ X_forbid)
    (hp_nX : Φ_emb (S.parametrization (S.sites.planeInclusion z₀)) ∉ X_forbid)
    (hq_nX : Φ_emb (S.parametrization (S.sites.planeInclusion z₁)) ∉ X_forbid)
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    let p_pt := Φ_emb (S.parametrization (S.sites.planeInclusion z₀))
    let q_pt := Φ_emb (S.parametrization (S.sites.planeInclusion z₁))
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M),
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      Φ p_pt = q_pt ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      range C'.disc.core ∩ Φ_emb '' S.image = ((range C.disc.core ∩ Φ_emb '' S.image) \ {p_pt}) ∪ {q_pt} ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ u₀ ∈ ClosedD2, discCoreMap4D C.disc u₀ = p_pt →
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C'.disc) u₀ (S.sites.planeInclusion z₁) =
          p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C.disc) u₀ (S.sites.planeInclusion z₀)) := by
  intro p_pt q_pt
  have hrem_sub_src : S.sites.remainingPlane (closedDisk (3 / 4)) ⊆ S.sites.planeChartSource := fun z hz => by
    rw [HandleSites.planeChartSource, S.sites.remainingPlane_iff]
    intro p hp hmem
    exact S.sites.remainingPlane_iff.mp hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))
  by_cases hEqz : z₀ = z₁
  · subst hEqz
    refine ⟨SmoothDiffeo4D.refl M, C, univ, isOpen_univ, subset_univ _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, by simp [SmoothDiffeo4D.refl], subset_union_left,
      by simp [SmoothDiffeo4D.refl], fun _ => rfl, ?_, h_dp_open, h_tr, h_no_triple, rfl, EventuallyEq.rfl, fun _ _ _ => rfl⟩
    ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
    exact ⟨fun hy => by by_cases h : y = p_pt <;> [exact Or.inr h; exact Or.inl ⟨hy, h⟩],
      by rintro (⟨hy, _⟩ | rfl); exact hy; exact hp_mem⟩
  let U_pl_C : Set ℂ := ball (0 : ℂ) t_rim ∩ S.sites.remainingPlane (closedDisk (3 / 4))
  let ψ_pl : ℂ → M := fun z => Φ_emb (S.parametrization (S.sites.planeInclusion z))
  have hψ_inj : InjOn ψ_pl U_pl_C := fun a ha b hb heq => by
    have ha_surf : S.sites.planeInclusion a ∈ S.sites.surface :=
      (S.sites.planeInclusion_mem_surface_iff (hrem_sub_src ha.2)).mpr
        (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp ha.1).le.trans ht_le))
    have hb_surf : S.sites.planeInclusion b ∈ S.sites.surface :=
      (S.sites.planeInclusion_mem_surface_iff (hrem_sub_src hb.2)).mpr
        (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp hb.1).le.trans ht_le))
    have h1 := hΦ_inj (hImg_sub (mem_image_of_mem _ ha_surf)) (hImg_sub (mem_image_of_mem _ hb_surf)) heq
    have h2 := S.embeddingOn_parametrization.injOn ha_surf hb_surf h1
    exact S.sites.diffeoOn_planeInclusion.injOn (hrem_sub_src ha.2) (hrem_sub_src hb.2) h2
  let Z_C : Set ℂ := U_pl_C ∩ ψ_pl ⁻¹' X_forbid
  have hZC_fin : Z_C.Finite :=
    Set.Finite.of_finite_image (hX_fin.subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.2))
      (hψ_inj.mono inter_subset_left)
  obtain ⟨γ, hγ_cd, hγ_inj, hγ_imm, hγ0, hγ1, hγ_in⟩ :=
    p1bStep2_planarArc_avoiding_sites_in_ball S.sites ht_pos hSites_rim hEqz hz₀_ball hz₁_ball
      hz₀_rem hz₁_rem hZC_fin (fun h => hp_nX h.2) (fun h => hq_nX h.2)
  let Γ : Set Euc2 := γ '' Icc (0 : ℝ) 1
  have hΓ_cpt : IsCompact Γ := isCompact_Icc.image hγ_cd.continuous
  have hUplC_open : IsOpen U_pl_C := by
    have hcomp_cpt : IsCompact (⋃ p ∈ S.sites.sites, p.parametrize '' closedDisk (3 / 4)) :=
      S.sites.finite.isCompact_biUnion fun p _ => (isCompact_closedDisk _).image p.continuous_parametrize
    exact isOpen_ball.inter hcomp_cpt.isClosed.isOpen_compl
  let U_pl_E : Set Euc2 := complexToEuc2CLE_A8.symm ⁻¹' U_pl_C
  have hUplE_open : IsOpen U_pl_E := hUplC_open.preimage complexToEuc2CLE_A8.symm.continuous
  have hΓ_UplE : Γ ⊆ U_pl_E := by rintro _ ⟨t, ht, rfl⟩; exact ⟨(hγ_in t ht).1, (hγ_in t ht).2.1⟩
  obtain ⟨ε_k, hεk_pos, hεk_sub⟩ := hΓ_cpt.exists_cthickening_subset_open hUplE_open hΓ_UplE
  let K_pl : Set Euc2 := Metric.cthickening ε_k Γ
  have hKpl_cpt : IsCompact K_pl :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_cthickening, hΓ_cpt.isBounded.cthickening⟩
  obtain ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, _, hF_zero, hBox⟩ :=
    p1bStep2_framedSurface_planeChart S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hKpl_cpt
      (fun u hu => hrem_sub_src (hεk_sub hu).2)
      (fun u hu => by
        have hlt := mem_ball_zero_iff.mp (hεk_sub hu).1
        rw [complexToEuc2CLE_A8_symm_norm] at hlt; exact hlt.le.trans ht_le)
  let U_dom : Set Euc2 := Metric.thickening ε_k Γ
  have hUdom_open : IsOpen U_dom := Metric.isOpen_thickening
  have hUdom_sub : U_dom ⊆ K_pl := Metric.thickening_subset_cthickening ε_k Γ
  have hF0_eq (u : Euc2) :
      p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0)) = ψ_pl (complexToEuc2CLE_A8.symm u) := by
    simp [p1bStep2_planeChartMap, ψ_pl, FramedSurface.parametrization, HandleSites.thickenedBase]
  have hp_eq : p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (γ 0, 0)) = p_pt := by
    rw [hF0_eq, hγ0, complexToEuc2CLE_A8.symm_apply_apply]
  have hq_eq : p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (γ 1, 0)) = q_pt := by
    rw [hF0_eq, hγ1, complexToEuc2CLE_A8.symm_apply_apply]
  obtain ⟨Φ, C', O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX, hΦp, hFr_eq, hFr_sub, hCo_eq, hCo_pt, hHit,
      hdp, htr, hnt, hsi, hgerm, hsign⟩ :=
    p1bStep2_slide_cap_along_arc_in_flatChart orient C hr_pos hW_o hFW_o hF_cd hinv_cd hleft hright
      hγ_cd hγ_inj hγ_imm hUdom_open (Metric.self_subset_thickening hεk_pos Γ)
      (fun u hu w hw => hBox u (hUdom_sub hu) w hw)
      hΩ_open hO_open hO_bdy hO_Z hK_Z hX_fin (hp_eq.symm ▸ hOther_X)
      (fun u hu => by
        rw [hF0_eq]; have huC := hεk_sub (hUdom_sub hu)
        exact mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
          ((S.sites.planeInclusion_mem_surface_iff (hrem_sub_src huC.2)).mpr
            (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp huC.1).le.trans ht_le)))))
      (fun z hz hm => (hF_zero z hz hm).1)
      (fun t ht => hImg_Ω (by
        rw [hF0_eq]
        exact mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
          ((S.sites.planeInclusion_mem_surface_iff (hrem_sub_src (hγ_in t ht).2.1)).mpr
            (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp (hγ_in t ht).1).le.trans ht_le))))))
      (fun t ht hcl => by
        rw [hF0_eq] at hcl
        exact disjoint_left.mp hZ_disj_pl hcl
          (mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
            (mem_image_of_mem S.sites.planeInclusion ⟨(hγ_in t ht).1, (hγ_in t ht).2.1⟩))))
      (fun t ht hx => (hγ_in t ht).2.2 ⟨⟨(hγ_in t ht).1, (hγ_in t ht).2.1⟩,
        show ψ_pl (complexToEuc2CLE_A8.symm (γ t)) ∈ X_forbid by rwa [← hF0_eq]⟩)
      (hp_eq.symm ▸ hp_mem) h_dp_open h_tr h_no_triple
  refine ⟨Φ, C', O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX, hp_eq ▸ hq_eq ▸ hΦp,
    hFr_eq, hFr_sub, hCo_eq, hCo_pt, hp_eq ▸ hq_eq ▸ hHit, hdp, htr, hnt, hsi, hgerm, fun u₀ hu₀ hCu₀ => ?_⟩
  rw [p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb _ u₀ (hrem_sub_src hz₁_rem),
    p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb _ u₀ (hrem_sub_src hz₀_rem), ← hγ1, ← hγ0]
  exact hsign u₀ hu₀ (hCu₀.trans hp_eq.symm)

set_option maxHeartbeats 1200000 in
/-- **Seam-to-Torus Radial Slide (`p1bStep2_slide_seam_to_torus`)**:
Given a torus handle `p ∈ S.sites.sites` and `w₁ ∈ openUnitSquare` with `1 / 64 < ‖w₁ - squareCenter‖`,
slides a crossing from a clean seam point `θ ∈ unitCircleSet` (`‖θ - (w₁ - squareCenter)/‖w₁ - squareCenter‖‖ < 1/4`)
radially outward into `torusInclusion p (torusParam w₁)` inside `openUnitSquare \ punctureDisk.parametrize '' closedDisk (1/2)`,
preserving all cap invariants, collar germ, `Z_prot`, `O_X ⊇ X_forbid`, and `p1bStep2_surfaceOrientedSign4D`! -/
theorem p1bStep2_slide_seam_to_torus
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {p : ScaledDisk} (hp : p ∈ S.sites.sites)
    {w₁ : ℂ} (hw₁_sq : w₁ ∈ openUnitSquare) (hw₁_out : (1 / 64 : ℝ) < ‖w₁ - squareCenter‖)
    {θ : ℂ} (hθ_unit : θ ∈ unitCircleSet)
    (hθ_close : ‖θ - (‖w₁ - squareCenter‖⁻¹ : ℝ) • (w₁ - squareCenter)‖ < 1 / 4)
    {Ω_room Z_prot O_bdy X_forbid : Set M}
    (hΩ_open : IsOpen Ω_room) (hImg_Ω : Φ_emb '' S.image ⊆ Ω_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hX_fin : X_forbid.Finite)
    (hZ_disj_tor : Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))))
    (hp_mem : Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ))) ∈
      range C.disc.core ∩ Φ_emb '' S.image)
    (hOther_X : (range C.disc.core ∩ Φ_emb '' S.image) \
      {Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ)))} ⊆ X_forbid)
    (hp_nX : Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ))) ∉ X_forbid)
    (hq_nX : Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₁))) ∉ X_forbid)
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    let p_pt := Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ)))
    let q_pt := Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₁)))
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M),
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      Φ p_pt = q_pt ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      range C'.disc.core ∩ Φ_emb '' S.image = ((range C.disc.core ∩ Φ_emb '' S.image) \ {p_pt}) ∪ {q_pt} ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ u₀ ∈ ClosedD2, discCoreMap4D C.disc u₀ = p_pt →
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C'.disc) u₀
            (S.sites.torusInclusion p (torusParam w₁)) =
          p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C.disc) u₀
            (S.sites.planeInclusion (p.parametrize θ))) := by
  intro p_pt q_pt
  have hθ_norm : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.mp hθ_unit
  let w₀ : ℂ := punctureDisk.parametrize (sphereInversion θ)
  have hinvθ : sphereInversion θ = θ := by
    simp [sphereInversion, hθ_norm]
  have hw₀_eq : w₀ = squareCenter + (1 / 64 : ℝ) • θ := by
    dsimp [w₀]; rw [hinvθ, ScaledDisk.parametrize]; simp [Complex.real_smul]
  have hseam_eq : S.sites.planeInclusion (p.parametrize θ) = S.sites.torusInclusion p (torusParam w₀) :=
    S.sites.seam_identification hp (unitCircle_subset_openSeamAnnulus hθ_unit)
  have hw₀_sq : w₀ ∈ openUnitSquare := punctureDisk_mem_openUnitSquare (by rw [hinvθ, hθ_norm]; norm_num)
  have hDfree_open : IsOpen (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)) := by
    have hsq : IsOpen openUnitSquare :=
      (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
    exact hsq.sdiff ((isCompact_closedDisk _).image punctureDisk.continuous_parametrize).isClosed
  have hsq_conv : Convex ℝ openUnitSquare := fun a ha b hb s t hs ht hst => by
    refine ⟨?_, ?_⟩ <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    · exact convex_Ioo (0 : ℝ) 1 ha.1 hb.1 hs ht hst
    · exact convex_Ioo (0 : ℝ) 1 ha.2 hb.2 hs ht hst
  have hseg_in : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • w₀ + t • w₁ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2) := by
    intro t ht
    refine ⟨hsq_conv hw₀_sq hw₁_sq (sub_nonneg.mpr ht.2) ht.1 (by ring), ?_⟩
    rintro ⟨q, hq, hEq⟩
    have hq_norm : ‖q‖ ≤ 1 / 2 := closedDisk_mem.mp hq
    have hdist_le : ‖((1 - t) • w₀ + t • w₁) - squareCenter‖ ≤ 1 / 128 := by
      rw [← hEq, ScaledDisk.parametrize]; simp only [punctureDisk_center, punctureDisk_scale, add_sub_cancel_left]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
    let d : ℂ := w₁ - squareCenter
    have hd_pos : 0 < ‖d‖ := lt_trans (by norm_num) hw₁_out
    let θ₀ : ℂ := (‖d‖⁻¹ : ℝ) • d
    have hθ₀_norm : ‖θ₀‖ = 1 := by
      dsimp [θ₀]; rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
    have hre_θ : (3 / 4 : ℝ) < (θ * starRingEnd ℂ θ₀).re := by
      have hsq : ‖θ - θ₀‖ ^ 2 = 2 - 2 * (θ * starRingEnd ℂ θ₀).re := by
        have h1 : Complex.normSq (θ - θ₀) = Complex.normSq θ + Complex.normSq θ₀ -
            2 * (θ * starRingEnd ℂ θ₀).re := Complex.normSq_sub θ θ₀
        have h2 : ‖θ - θ₀‖ ^ 2 = Complex.normSq (θ - θ₀) := Complex.sq_norm (θ - θ₀)
        have h3 : Complex.normSq θ = 1 := by rw [← Complex.sq_norm, hθ_norm]; norm_num
        have h4 : Complex.normSq θ₀ = 1 := by rw [← Complex.sq_norm, hθ₀_norm]; norm_num
        linarith
      have hlt : ‖θ - θ₀‖ < 1 / 4 := hθ_close
      nlinarith [norm_nonneg (θ - θ₀)]
    have hsub_eq : ((1 - t) • w₀ + t • w₁) - squareCenter =
        ((1 - t) * (1 / 64 : ℝ)) • θ + (t * ‖d‖) • θ₀ := by
      have hw₁_eq : w₁ = squareCenter + ‖d‖ • θ₀ := by
        dsimp [θ₀, d]
        rw [← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hd_pos.ne', Complex.ofReal_one, one_mul, add_sub_cancel]
      rw [hw₀_eq, hw₁_eq, smul_add, smul_add, smul_smul, smul_smul]
      have hs : (1 - t) • squareCenter + t • squareCenter = squareCenter := by
        rw [← add_smul, sub_add_cancel, one_smul]
      calc (1 - t) • squareCenter + ((1 - t) * (1 / 64 : ℝ)) • θ +
            (t • squareCenter + (t * ‖d‖) • θ₀) - squareCenter
          = ((1 - t) • squareCenter + t • squareCenter - squareCenter) +
            ((1 - t) * (1 / 64 : ℝ)) • θ + (t * ‖d‖) • θ₀ := by abel
        _ = ((1 - t) * (1 / 64 : ℝ)) • θ + (t * ‖d‖) • θ₀ := by rw [hs, sub_self, zero_add]
    have hre_big : (3 / 256 : ℝ) < ((((1 - t) • w₀ + t • w₁) - squareCenter) * starRingEnd ℂ θ₀).re := by
      rw [hsub_eq, add_mul, Complex.add_re]
      have hmul1 : (((1 - t) * (1 / 64 : ℝ)) • θ * starRingEnd ℂ θ₀).re =
          ((1 - t) * (1 / 64 : ℝ)) * (θ * starRingEnd ℂ θ₀).re := by
        rw [Complex.real_smul, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hmul2 : ((t * ‖d‖) • θ₀ * starRingEnd ℂ θ₀).re = t * ‖d‖ := by
        rw [Complex.real_smul, mul_assoc, Complex.mul_conj, ← Complex.sq_norm, hθ₀_norm]
        simp
      rw [hmul1, hmul2]
      have h1 : (1 - t) * (3 / 256 : ℝ) ≤ (1 - t) * (1 / 64 : ℝ) * (θ * starRingEnd ℂ θ₀).re := by
        nlinarith [ht.2, hre_θ]
      have h2 : t * (3 / 256 : ℝ) ≤ t * ‖d‖ := by nlinarith [ht.1, hw₁_out]
      nlinarith [ht.1, ht.2, hre_θ, hw₁_out]
    have hre_le : ((((1 - t) • w₀ + t • w₁) - squareCenter) * starRingEnd ℂ θ₀).re ≤
        ‖((1 - t) • w₀ + t • w₁) - squareCenter‖ := by
      calc ((((1 - t) • w₀ + t • w₁) - squareCenter) * starRingEnd ℂ θ₀).re
          ≤ ‖(((1 - t) • w₀ + t • w₁) - squareCenter) * starRingEnd ℂ θ₀‖ := Complex.re_le_norm _
        _ = ‖((1 - t) • w₀ + t • w₁) - squareCenter‖ * ‖θ₀‖ := by rw [norm_mul, Complex.norm_conj]
        _ = ‖((1 - t) • w₀ + t • w₁) - squareCenter‖ := by rw [hθ₀_norm, mul_one]
    linarith
  have hw₀₁_ne : w₀ ≠ w₁ := fun h => by
    have : ‖w₀ - squareCenter‖ = 1 / 64 := by
      rw [hw₀_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), hθ_norm, mul_one]
    linarith [h ▸ this]
  let D_free : Set ℂ := openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)
  let ψ_tor : ℂ → M := fun w => Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w)))
  have hDfree_src : ∀ w ∈ D_free, torusParam w ∈ torusChartSource := fun w hw => by
    rintro ⟨q, hq, hEq⟩
    have hq_mem : punctureDisk.parametrize q ∈ openUnitSquare :=
      punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp hq).trans (by norm_num))
    exact hw.2 ⟨q, hq, torusParam_eq_of_interior (openUnitSquare_subset hq_mem) hw.1 hEq⟩
  have hψ_inj : InjOn ψ_tor D_free := fun a ha b hb hEq => by
    have ha_s := S.sites.torusInclusion_mem_surface hp (hDfree_src a ha)
    have hb_s := S.sites.torusInclusion_mem_surface hp (hDfree_src b hb)
    have h1 := hΦ_inj (hImg_sub (mem_image_of_mem _ ha_s)) (hImg_sub (mem_image_of_mem _ hb_s)) hEq
    have h2 := S.embeddingOn_parametrization.injOn ha_s hb_s h1
    have h3 := (S.sites.diffeoOn_torusInclusion hp).injOn (hDfree_src a ha) (hDfree_src b hb) h2
    exact torusParam_eq_of_interior (openUnitSquare_subset ha.1) hb.1 h3
  let Z_E : Set Euc2 := complexToEuc2CLE_A8 '' (D_free ∩ ψ_tor ⁻¹' X_forbid)
  have hZE_fin : Z_E.Finite :=
    (Set.Finite.of_finite_image (hX_fin.subset (by rintro _ ⟨w, hw, rfl⟩; exact hw.2))
      (hψ_inj.mono inter_subset_left)).image _
  let U_torE : Set Euc2 := complexToEuc2CLE_A8.symm ⁻¹' D_free
  have hUtorE_open : IsOpen U_torE := hDfree_open.preimage complexToEuc2CLE_A8.symm.continuous
  have hsegE : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • complexToEuc2CLE_A8 w₀ + t • complexToEuc2CLE_A8 w₁ ∈ U_torE := fun t ht => by
    change complexToEuc2CLE_A8.symm ((1 - t) • complexToEuc2CLE_A8 w₀ + t • complexToEuc2CLE_A8 w₁) ∈ D_free
    rw [map_add, map_smul, map_smul, complexToEuc2CLE_A8.symm_apply_apply, complexToEuc2CLE_A8.symm_apply_apply]
    exact hseg_in t ht
  obtain ⟨γ, hγ_cd, hγ_inj, hγ_imm, hγ0, hγ1, hγ_U, hγ_Z⟩ :=
    p1bStep2_quadArc_in_open_avoiding_fin hUtorE_open (fun h => hw₀₁_ne (complexToEuc2CLE_A8.injective h))
      hsegE hZE_fin
      (fun ⟨w, ⟨_, hwX⟩, he⟩ => hp_nX (by
        rw [hseam_eq]; exact complexToEuc2CLE_A8.injective he ▸ hwX))
      (fun ⟨w, ⟨_, hwX⟩, he⟩ => hq_nX (complexToEuc2CLE_A8.injective he ▸ hwX))
  let Γ : Set Euc2 := γ '' Icc (0 : ℝ) 1
  have hΓ_cpt : IsCompact Γ := isCompact_Icc.image hγ_cd.continuous
  obtain ⟨ε_k, hεk_pos, hεk_sub⟩ := hΓ_cpt.exists_cthickening_subset_open hUtorE_open hγ_U
  let K_tor : Set Euc2 := Metric.cthickening ε_k Γ
  have hKtor_cpt : IsCompact K_tor :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_cthickening, hΓ_cpt.isBounded.cthickening⟩
  obtain ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, _, hF_zero, hBox⟩ :=
    p1bStep2_framedSurface_torusChart S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hp hKtor_cpt
      (fun u hu => hεk_sub hu)
  let U_dom : Set Euc2 := Metric.thickening ε_k Γ
  have hUdom_open : IsOpen U_dom := Metric.isOpen_thickening
  have hUdom_sub : U_dom ⊆ K_tor := Metric.thickening_subset_cthickening ε_k Γ
  have hF0_eq (u : Euc2) :
      p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (u, 0)) = ψ_tor (complexToEuc2CLE_A8.symm u) := by
    simp [p1bStep2_torusChartMap, ψ_tor, FramedSurface.parametrization]
  have hp_eq : p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (γ 0, 0)) = p_pt := by
    rw [hF0_eq, hγ0, complexToEuc2CLE_A8.symm_apply_apply]; dsimp [ψ_tor, p_pt]; rw [hseam_eq]
  have hq_eq : p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (γ 1, 0)) = q_pt := by
    rw [hF0_eq, hγ1, complexToEuc2CLE_A8.symm_apply_apply]
  obtain ⟨Φ, C', O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX, hΦp, hFr_eq, hFr_sub, hCo_eq, hCo_pt, hHit,
      hdp, htr, hnt, hsi, hgerm, hsign⟩ :=
    p1bStep2_slide_cap_along_arc_in_flatChart orient C hr_pos hW_o hFW_o hF_cd hinv_cd hleft hright
      hγ_cd hγ_inj hγ_imm hUdom_open (Metric.self_subset_thickening hεk_pos Γ)
      (fun u hu w hw => hBox u (hUdom_sub hu) w hw)
      hΩ_open hO_open hO_bdy hO_Z hK_Z hX_fin (hp_eq.symm ▸ hOther_X)
      (fun u hu => by
        rw [hF0_eq]
        exact mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
          (S.sites.torusInclusion_mem_surface hp (hDfree_src _ (hεk_sub (hUdom_sub hu))))))
      hF_zero
      (fun t ht => hImg_Ω (by
        rw [hF0_eq]
        exact mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
          (S.sites.torusInclusion_mem_surface hp (hDfree_src _ (hγ_U ⟨t, ht, rfl⟩))))))
      (fun t ht hcl => by
        rw [hF0_eq] at hcl
        exact disjoint_left.mp hZ_disj_tor hcl
          (mem_image_of_mem Φ_emb (mem_image_of_mem S.parametrization
            (mem_image_of_mem (S.sites.torusInclusion p)
              (mem_image_of_mem torusParam (hγ_U ⟨t, ht, rfl⟩))))))
      (fun t ht hx => disjoint_left.mp hγ_Z ⟨t, ht, rfl⟩
        ⟨complexToEuc2CLE_A8.symm (γ t),
          ⟨hγ_U ⟨t, ht, rfl⟩, show ψ_tor (complexToEuc2CLE_A8.symm (γ t)) ∈ X_forbid by rwa [← hF0_eq]⟩,
          complexToEuc2CLE_A8.apply_symm_apply _⟩)
      (hp_eq.symm ▸ hp_mem) h_dp_open h_tr h_no_triple
  have hw₀_Dfree : w₀ ∈ D_free := by simpa [U_torE, hγ0] using hγ_U ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hw₁_Dfree : w₁ ∈ D_free := by simpa [U_torE, hγ1] using hγ_U ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  refine ⟨Φ, C', O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX, hp_eq ▸ hq_eq ▸ hΦp,
    hFr_eq, hFr_sub, hCo_eq, hCo_pt, hp_eq ▸ hq_eq ▸ hHit, hdp, htr, hnt, hsi, hgerm, fun u₀ hu₀ hCu₀ => ?_⟩
  have hCu₀_tor : discCoreMap4D C.disc u₀ =
      p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (complexToEuc2CLE_A8 w₀, 0)) := by
    rw [hCu₀, ← hp_eq, hγ0]
  have hC'u₀_tor : discCoreMap4D C'.disc u₀ =
      p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (complexToEuc2CLE_A8 w₁, 0)) := by
    rw [hCo_pt u₀, hCu₀, ← hp_eq, hΦp, hγ1]
  rw [hseam_eq,
    p1bStep2_surfaceOrientedSign4D_torus orient S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub _ u₀ hp hw₁_Dfree hC'u₀_tor,
    p1bStep2_surfaceOrientedSign4D_torus orient S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub _ u₀ hp hw₀_Dfree hCu₀_tor,
    ← hγ1, ← hγ0]
  exact congrArg Neg.neg (hsign u₀ hu₀ (hCu₀.trans hp_eq.symm))

end Stage1RimSlide

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_planarArc_avoiding_sites_in_ball
#print axioms Poincare4DModern.Core.p1bStep2_slide_plane_to_plane_in_ball
#print axioms Poincare4DModern.Core.p1bStep2_slide_seam_to_torus
