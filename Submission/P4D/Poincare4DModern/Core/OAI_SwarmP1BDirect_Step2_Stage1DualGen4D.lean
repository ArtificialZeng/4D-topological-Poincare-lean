/-
# AGY #54 — Pillar 1B Direct Step 2: Generic Dual Sphere Relative to Stage-1 Patch

Produces a shifted handoff `Q'` and a generic framed dual sphere `G_gen` for Stage 1 of
`E : P1BDirectRerootedSixLevelExtra D H5 k`, ready for `exists_good_parallel_sphere_pushoff`
on `D_fin := ![C.disc, F]`:
- `G_gen` is self-transverse, transverse to both `C.disc` and the Stage-1 flat patch disc `F`,
- `G_gen.core s ∈ E.T6.baseCarrier ↔ s = Q'.hitSphere k` (unique hit with `F` at `x_end`),
- All triple-freeness conditions (`G∩G∩G`, `G∩G∩{C,F}`, `G∩{C∩C, C∩F}`),
- Exact linear product patch around `Q'.hitSphere k` with positive normal radius `r_p ≤ Q'.patchRadius k`.
-/

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_DualTripleElim4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

open private sphere_extMap_core_eq from Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D

section DualMakeGeneric

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

private lemma p1bStep2_manifoldTransverseSign4D_congr_nhds
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α₁ α₂ β₁ β₂ : Euc 2 → M} {x y : Euc 2}
    (hα : α₁ =ᶠ[𝓝 x] α₂) (hβ : β₁ =ᶠ[𝓝 y] β₂) :
    manifoldTransverseSign4D orient α₁ β₁ x y = manifoldTransverseSign4D orient α₂ β₂ x y := by
  unfold manifoldTransverseSign4D
  rw [hα.eq_of_nhds]
  congr 1
  unfold transverseSign transverseDiffMap; dsimp only
  have hf1 : fderiv ℝ (⇑(chartAt Euc4 (α₂ x)) ∘ α₁) x = fderiv ℝ (⇑(chartAt Euc4 (α₂ x)) ∘ α₂) x :=
    (hα.fun_comp _).fderiv_eq
  have hf2 : fderiv ℝ (⇑(chartAt Euc4 (α₂ x)) ∘ β₁) y = fderiv ℝ (⇑(chartAt Euc4 (α₂ x)) ∘ β₂) y :=
    (hβ.fun_comp _).fderiv_eq
  rw [hf1, hf2]

set_option maxHeartbeats 1600000 in
/-- **Generic Dual Sphere Relative to Stage-1 Product Patch (`p1bStep2_dual_make_generic_rel_hit`)**:
Given `E : P1BDirectRerootedSixLevelExtra D H5 k`, a self-transverse triple-free `SmoothCap4D b_C`,
and the Stage-1 flat patch disc `F`, produces a shifted handoff `Q'` and a generic framed sphere
`G_gen : CInfFramedSphere M OG.obstacleWExt` ready for `exists_good_parallel_sphere_pushoff` on
`D_fin := ![C.disc, F]`. -/
theorem p1bStep2_dual_make_generic_rel_hit
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 k)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hT : E.T6.tower = Tower.attach r₁ h₁)
    {r_v : ℝ} {b_F : FramedDiskBoundary M OG.obstacleWExt} {F : CInfFramedDisc b_F}
    (hrv_pos : 0 < r_v) (hrv_le1 : r_v ≤ 1)
    (hF_core : ∀ u : ClosedD2, F.core u =
      (D.G_W k).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase k + ((7 / 8 : ℝ) * D.Q.patchRadius k) • u.1, 0)))
    (hF_ext : ∀ u v : Euc2, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      F.extMap (euc2ProdToEuc4 (u, v)) =
        (D.G_W k).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase k + ((7 / 8 : ℝ) * D.Q.patchRadius k) • u, r_v • v)))
    (hF_inj : Function.Injective F.framing)
    (hF_core_r1 : range F.core ⊆ E.T6.Φ '' r₁.surface.image)
    {b_C : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b_C)
    (hbC_disj_dual : Disjoint (range (D.Q.dual k).framing) (range b_C.map))
    (hC_hits_fin : {u : ClosedD2 | C.disc.core u ∈ (D.G_W k).stage1.toThickened.coreSurface}.Finite)
    (hC_dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite)
    (hCF_fin : {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = F.core p.2}.Finite) :
    ∃ (Q' : P1BGeometricHandoffV3 OG D.N₀ D.G_W) (G_gen : CInfFramedSphere M OG.obstacleWExt)
      (x_end : ClosedD2) (r_p R_cap : ℝ),
      Q'.hitSphere k = D.Q.hitSphere k ∧
      Q'.patch k = D.Q.patch k ∧
      x_end.1 ∈ OpenD2 ∧
      0 < r_p ∧ r_p ≤ Q'.patchRadius k ∧ 0 < R_cap ∧
      range G_gen.framing ⊆ range (D.Q.dual k).framing ∧
      (∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G_gen.framing (x, v)) ∘ sphereLocalFramedMap4D G_gen x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) ∧
      (∀ y₁ y₂ : SphereS2, y₁ ≠ y₂ → G_gen.core y₁ = G_gen.core y₂ →
        manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D G_gen y₁) (sphereLocalCoreMap4D G_gen y₂)
          (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0) ∧
      (∀ (x : ClosedD2) (y : SphereS2), C.disc.core x = G_gen.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (sphereLocalCoreMap4D G_gen y)
          x.1 (sphereLocalCoord4D y) ≠ 0) ∧
      (∀ (x : ClosedD2) (y : SphereS2), F.core x = G_gen.core y →
        x = x_end ∧ y = Q'.hitSphere k ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D F) (sphereLocalCoreMap4D G_gen y)
          x.1 (sphereLocalCoord4D y) ≠ 0) ∧
      F.core x_end = G_gen.core (Q'.hitSphere k) ∧
      (∀ s : SphereS2, G_gen.core s ∈ E.T6.baseCarrier ↔ s = Q'.hitSphere k) ∧
      (∀ (u v : ClosedD2), Q'.patch k u ∈ v3LatitudePlus (Q'.hitSphere k) '' Metric.closedBall 0 R_cap →
        G_gen.framing (Q'.patch k u, v) =
          (D.G_W k).stage1.baseMap (euc2ProdToEuc4 (Q'.hitBase k + r_p • v.1, u.1))) ∧
      (∀ y₁ y₂ y₃ : SphereS2, y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
        G_gen.core y₁ = G_gen.core y₂ → G_gen.core y₁ ≠ G_gen.core y₃) ∧
      (∀ (y₁ y₂ : SphereS2) (x : ClosedD2), y₁ ≠ y₂ →
        G_gen.core y₁ = G_gen.core y₂ → G_gen.core y₁ ≠ C.disc.core x ∧ G_gen.core y₁ ≠ F.core x) ∧
      (∀ (x₁ x₂ : ClosedD2) (y : SphereS2), x₁ ≠ x₂ →
        C.disc.core x₁ = C.disc.core x₂ → G_gen.core y ≠ C.disc.core x₁) ∧
      (∀ (x₁ x₂ : ClosedD2) (y : SphereS2),
        C.disc.core x₁ = F.core x₂ → G_gen.core y ≠ C.disc.core x₁) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc 2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  let R_p : ℝ := (7 / 8 : ℝ) * D.Q.patchRadius k
  have hR_pos : 0 < D.Q.patchRadius k := D.Q.patchRadius_pos k
  have hRp_pos : 0 < R_p := mul_pos (by norm_num) hR_pos
  have hF_core_inj : Injective F.core := fun u₁ u₂ h => congrArg Prod.fst (hF_inj h)
  -- Step 1: Shift `D.Q` so `Q'.hitBase k` avoids `C.disc.core` (preserving `hitSphere` and `patch`).
  let T_hits : Set Euc2 := {p | p ∈ strictRootPuncturedBase (D.G_W k).stage1.toThickened.genus ∧
    (D.G_W k).stage1.baseMap (euc2ProdToEuc4 (p, 0)) ∈ range C.disc.core}
  have hT_fin : T_hits.Finite := (D.G_W k).finite_strictBaseRootHits C.disc hC_hits_fin
  obtain ⟨Q', v_sh, hv_norm, hv_base, hv_avoid, hv_rad, hv_sph, hv_patch, hQ'_rng, hQ'_fr⟩ :=
    D.Q.exists_shifted_handoff_avoiding (fun l => if l = k then T_hits else ∅)
      (fun l => by split_ifs; exact hT_fin; exact finite_empty)
  let u₀ : SphereS2 := Q'.hitSphere k
  let x_end_v : Euc2 := R_p⁻¹ • (D.Q.patchRadius k • v_sh k)
  have hxend_open : x_end_v ∈ OpenD2 := by
    rw [mem_ball_zero_iff]; dsimp [x_end_v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRp_pos.le), norm_smul, Real.norm_of_nonneg hR_pos.le]
    have h1 : R_p⁻¹ * (D.Q.patchRadius k * ‖v_sh k‖) ≤ R_p⁻¹ * (D.Q.patchRadius k * (1 / 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv_norm k) hR_pos.le) (inv_nonneg.mpr hRp_pos.le)
    have h2 : R_p⁻¹ * (D.Q.patchRadius k * (1 / 4)) = 2 / 7 := by dsimp [R_p]; field_simp [hR_pos.ne']; ring
    linarith
  let x_end : ClosedD2 := ⟨x_end_v, Metric.ball_subset_closedBall hxend_open⟩
  have hBase_end : D.Q.hitBase k + R_p • x_end_v = Q'.hitBase k := by
    rw [hv_base k]; dsimp [x_end_v]; rw [smul_smul, mul_inv_cancel₀ hRp_pos.ne', one_smul]
  have hHit_nC : (Q'.dual k).core u₀ ∉ range C.disc.core := by
    rw [← Q'.hit_eq k]; intro hmem
    have hstr : Q'.hitBase k ∈ strictRootPuncturedBase (D.G_W k).stage1.toThickened.genus :=
      ⟨by linarith [Q'.hit_room k, Q'.patchRadius_pos k], fun j => by linarith [Q'.hit_avoids_punctures k j, Q'.patchRadius_pos k]⟩
    have hv := hv_avoid k; simp only [↓reduceIte] at hv; exact hv ⟨hstr, hmem⟩
  have hQ'_uniq_base : ∀ (w : ClosedD2) (s : SphereS2), (Q'.dual k).framing (s, w) ∈ E.T6.baseCarrier ↔ s = u₀ :=
    fun w s => p1bStep2_shifted_dual_unique_hit E (hv_sph k) (fun s' v => let ⟨w', _, hw'⟩ := hQ'_fr k s' v; ⟨w', hw'⟩) w s
  -- Step 2: Small latitude radius `R_lat ∈ (0, 1/4)` so `v3LatitudePlus u₀ '' closedBall 0 (2 * R_lat)`
  -- lies in `Q'.patch k '' OpenD2` AND avoids `range C.disc.core`.
  obtain ⟨R₀, hR₀_pos, hR₀_patch⟩ := exists_v3Latitude_radius (Q'.patch k) (Q'.patch_embedding k) u₀ (Q'.patch_center k)
  have hC_cl : IsClosed (range C.disc.core) := (isCompact_range C.disc.core.continuous).isClosed
  have hO_C_open : IsOpen ((fun w : Euc2 => (Q'.dual k).core (v3LatitudePlus u₀ w)) ⁻¹' (range C.disc.core)ᶜ) :=
    hC_cl.isOpen_compl.preimage ((Q'.dual k).core.continuous.comp (v3LatitudePlus_continuous u₀))
  obtain ⟨R_C, hRC_pos, hRC_sub⟩ := Metric.isOpen_iff.mp hO_C_open 0 (by simpa using hHit_nC)
  let R_lat : ℝ := min (min (R₀ / 2) (R_C / 4)) (1 / 8)
  have hRlat_pos : 0 < R_lat := lt_min (lt_min (half_pos hR₀_pos) (by linarith)) (by norm_num)
  have hLat_in_patch : ∀ w : Euc2, ‖w‖ ≤ 2 * R_lat →
      v3LatitudePlus u₀ w ∈ Q'.patch k '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} := fun w hw =>
    hR₀_patch w (hw.trans (by linarith [min_le_left (R₀ / 2) (R_C / 4), min_le_left (min (R₀ / 2) (R_C / 4)) (1 / 8 : ℝ)]))
  have hLat_nC : ∀ w : Euc2, ‖w‖ ≤ 2 * R_lat → (Q'.dual k).core (v3LatitudePlus u₀ w) ∉ range C.disc.core := fun w hw =>
    hRC_sub (mem_ball_zero_iff.mpr (by linarith [min_le_right (R₀ / 2) (R_C / 4), min_le_left (min (R₀ / 2) (R_C / 4)) (1 / 8 : ℝ)]))
  -- Build complementary latitude disc `D_lat` of `Q'.dual k` at radius `R_lat`.
  let f_lat := puncturedSphereCap u₀ hRlat_pos
  have hf_half_lat (u : ClosedD2) (hu : (1 / 2 : ℝ) ≤ ‖u.1‖) :
      ∃ w : Euc2, ‖w‖ ≤ 2 * R_lat ∧ f_lat u = v3LatitudePlus u₀ w := by
    have hu_pos : 0 < ‖u.1‖ := by linarith
    let a : Euc2 := R_lat⁻¹ • u.1
    have ha_ne : a ≠ 0 := smul_ne_zero (inv_ne_zero hRlat_pos.ne') (norm_pos_iff.mp hu_pos)
    refine ⟨(‖a‖ ^ 2)⁻¹ • a, ?_, Subtype.ext (congrArg (sphereReflectTo u₀) (p1bStep2_hemisphereMinus_eq_plus_inv ha_ne))⟩
    have ha_norm : ‖a‖ = ‖u.1‖ / R_lat := by
      dsimp [a]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRlat_pos.le), inv_mul_eq_div]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), ha_norm]
    have h1 : ((‖u.1‖ / R_lat) ^ 2)⁻¹ * (‖u.1‖ / R_lat) = R_lat / ‖u.1‖ := by field_simp [hRlat_pos.ne', hu_pos.ne']
    rw [h1, div_le_iff₀ hu_pos]; nlinarith
  have hDlat_bdy_inj : Injective (fun p : attachingRegion => (Q'.dual k).framing (f_lat p.1.1, p.1.2)) := fun p q hEq => by
    obtain ⟨wp, hwp, hfp⟩ := hf_half_lat p.1.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)
    obtain ⟨wq, hwq, hfq⟩ := hf_half_lat q.1.1 (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
    have h1 := Q'.dualFraming_injOn_patch k (hfp ▸ image_subset_range _ _ (hLat_in_patch wp hwp))
      (hfq ▸ image_subset_range _ _ (hLat_in_patch wq hwq)) hEq
    exact Subtype.ext (Prod.ext (puncturedSphereCap_injective_v3 u₀ hRlat_pos
      (congrArg (fun r : SphereS2 × ClosedD2 => r.1) h1)) (congrArg (fun r : SphereS2 × ClosedD2 => r.2) h1))
  let b_lat : FramedDiskBoundary M OG.obstacleWExt := {
    map := fun p => (Q'.dual k).framing (f_lat p.1.1, p.1.2)
    isEmbedding := (((Q'.dual k).framing.continuous.comp
      ((f_lat.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val))).isClosedEmbedding hDlat_bdy_inj).isEmbedding
    disjoint_obstacle := (Q'.dual k).disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact mem_range_self _) }
  let D_lat : CInfFramedDisc b_lat := {
    framing := ⟨fun p => (Q'.dual k).framing (f_lat p.1, p.2),
      (Q'.dual k).framing.continuous.comp ((f_lat.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    agrees_boundary := fun _ => rfl
    disjoint_K := (Q'.dual k).disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact mem_range_self _)
    locally_injective := fun p => by
      let a : StandardHandle → SphereS2 × ClosedD2 := fun q => (f_lat q.1, q.2)
      obtain ⟨U, hU, hUinj⟩ := (Q'.dual k).locally_injective (a p)
      exact ⟨a ⁻¹' U, (((f_lat.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt.preimage_mem_nhds hU),
        fun q₁ hq₁ q₂ hq₂ hEq => by
          have h := hUinj hq₁ hq₂ hEq
          exact Prod.ext (puncturedSphereCap_injective_v3 u₀ hRlat_pos
            (congrArg (fun r : SphereS2 × ClosedD2 => r.1) h)) (congrArg (fun r : SphereS2 × ClosedD2 => r.2) h)⟩
    extMap := puncturedSphereFramedMap4D (Q'.dual k) u₀ R_lat
    contMDiff_extMap := puncturedSphereFramedMap4D_smooth (Q'.dual k) u₀ R_lat
    extMap_eq := fun p => puncturedSphereFramedMap4D_eq (Q'.dual k) u₀ hRlat_pos p }
  have hDlat_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_lat.extMap (handleToEuc4 p)) ∘ D_lat.extMap) (handleToEuc4 p)) :=
    puncturedSphereFramedMap4D_regular (Q'.dual k) (Q'.dual_regular k) u₀ hRlat_pos
  have hDlat_self_cent : ∀ x y : ClosedD2, x ≠ y → D_lat.core x = D_lat.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2 := by
    suffices h : ∀ a b : ClosedD2, a ≠ b → D_lat.core a = D_lat.core b → ‖a.1‖ < 1 / 2 from
      fun x y hne hEq => ⟨h x y hne hEq, h y x hne.symm hEq.symm⟩
    intro a b hne hEq; by_contra hge
    obtain ⟨wa, hwa, hfa⟩ := hf_half_lat a (not_lt.mp hge)
    have h1 := swarm_dual_frame_patch_unique Q' k (hfa ▸ image_subset_range _ _ (hLat_in_patch wa hwa)) hEq
    exact hne (puncturedSphereCap_injective_v3 u₀ hRlat_pos (congrArg (fun r : SphereS2 × ClosedD2 => r.1) h1))
  have hDlat_base : ∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → D_lat.core x ∉ E.T6.baseCarrier := fun x _ hmem =>
    puncturedSphereCap_avoids_pole u₀ hRlat_pos x ((hQ'_uniq_base ⟨0, mem_closedBall_self zero_le_one⟩ (f_lat x)).mp hmem)
  -- Step 3: Collar-preserving general position on `D_lat` at `R = 1 / 2`.
  let Z_av : Set M := (fun p : ClosedD2 × ClosedD2 => C.disc.core p.1) ''
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2} ∪
    (fun p : ClosedD2 × ClosedD2 => C.disc.core p.1) '' {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = F.core p.2}
  have hZav_fin : Z_av.Finite := (hC_dp_fin.image _).union (hCF_fin.image _)
  have hZav_sub_C : Z_av ⊆ range C.disc.core := by
    rintro _ (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) <;> exact mem_range_self _
  have hBase_cl : IsClosed E.T6.baseCarrier := E.T6.isCompact_baseCarrier.isClosed
  obtain ⟨r_s1, hr₁_pos, hr₁_lt, φ₁, hφ₁_cd, hφ₁_supp, hφ₁_bd, _, hD₁_self_c, hD₁_self_tr, hD₁_cl, _⟩ :=
    swarmW09B_disc_make_self_transverse_collar P.orient (S := (Fin.elim0 : Fin 0 → CInfFramedSphere M OG.obstacleWExt))
      (fun l => l.elim0) D_lat (R := 1 / 2) (by norm_num) (by norm_num) hDlat_bij hDlat_self_cent
      hBase_cl hDlat_base (fun l => l.elim0) zero_lt_one
  let D₁ := collarShearDisc D_lat hr₁_pos hr₁_lt (by norm_num) φ₁ hφ₁_cd hφ₁_supp hφ₁_bd hDlat_bij
  have hD₁_bij := collarShearDisc_bijective_fderiv D_lat hr₁_pos hr₁_lt (by norm_num) φ₁ hφ₁_cd hφ₁_supp hφ₁_bd hDlat_bij
  have hD₁_sub_Q' : range D₁.framing ⊆ range (Q'.dual k).framing :=
    (collarShearDisc_range_subset D_lat hr₁_pos hr₁_lt (by norm_num) φ₁ hφ₁_cd hφ₁_supp hφ₁_bd hDlat_bij).trans
      (by rintro _ ⟨p, rfl⟩; exact mem_range_self _)
  have hD₁_col : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖p.1.1‖ → D₁.framing p = D_lat.framing p :=
    fun _ hp => collarShearDisc_framing_eq_of_norm_ge D_lat hr₁_pos hr₁_lt (by norm_num) φ₁ hφ₁_cd hφ₁_supp hφ₁_bd hDlat_bij hp
  have hD₁_C_cent : ∀ (j : Fin 1) (x y : ClosedD2), D₁.core x = (![C.disc] j).core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 := by
    intro j x y hEq; fin_cases j
    have hx_lt : ‖x.1‖ < 1 / 2 := by
      by_contra hge
      obtain ⟨wx, hwx, hfx⟩ := hf_half_lat x (not_lt.mp hge)
      have h1 : D₁.core x = (Q'.dual k).core (v3LatitudePlus u₀ wx) := by
        rw [← hfx]; exact hD₁_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) (not_lt.mp hge)
      exact hLat_nC wx hwx (h1 ▸ hEq ▸ mem_range_self y)
    have hy_lt : ‖y.1‖ < 1 := by
      by_contra hge
      have hy1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge)
      let qa : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
      exact disjoint_left.mp (hbC_disj_dual.mono_left (hD₁_sub_Q'.trans (hQ'_rng k)))
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ ⟨qa, (C.disc.agrees_boundary qa).symm.trans hEq.symm⟩
    exact ⟨hx_lt, hy_lt⟩
  have hD₁_Z_cent : ∀ x : ClosedD2, D₁.core x ∈ Z_av → ‖x.1‖ < 1 / 2 := fun x hx => by
    obtain ⟨y, hy⟩ := hZav_sub_C hx; exact (hD₁_C_cent 0 x y hy.symm).1
  obtain ⟨r_s2, hr₂_pos, hr₂_lt, φ₂, hφ₂_cd, hφ₂_supp, hφ₂_bd, _, hD₂_self_c, hD₂_C_c, hD₂_cl, hD₂_Z,
      ⟨e_self12, he_self12⟩, _, hD₂_C_tr⟩ :=
    swarmW09B_disc_make_transverse_to_discs_and_avoid_collar P.orient
      (S := (Fin.elim0 : Fin 0 → CInfFramedSphere M OG.obstacleWExt)) (E := ![C.disc]) hZav_fin D₁
      (R := 1 / 2) (by norm_num) (by norm_num) (fun l => l.elim0) hD₁_bij hD₁_self_c hD₁_C_cent
      (fun j => by fin_cases j; exact hbC_disj_dual.mono_left (hD₁_sub_Q'.trans (hQ'_rng k)))
      hD₁_Z_cent hBase_cl hD₁_cl hD₁_self_tr (fun l => l.elim0) zero_lt_one
  let D₂ := collarShearDisc D₁ hr₂_pos hr₂_lt (by norm_num) φ₂ hφ₂_cd hφ₂_supp hφ₂_bd hD₁_bij
  have hD₂_self_tr : ∀ x y : ClosedD2, x ≠ y → D₂.core x = D₂.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 ≠ 0 := fun x y hne hEq => by
    let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₂.core p.1 = D₂.core p.2} := ⟨(x, y), hne, hEq⟩
    have h := he_self12 (e_self12.symm q); rw [Equiv.apply_symm_apply] at h
    rw [h]; exact hD₁_self_tr _ _ (e_self12.symm q).2.1 (e_self12.symm q).2.2
  -- Step 4: Lift `D₂` to global smooth normal shear `G₂` of `Q'.dual k`!
  let c_half : ℝ := (1 - 4 * R_lat ^ 2) / (1 + 4 * R_lat ^ 2)
  have hc_half_lt1 : c_half < 1 := by
    dsimp [c_half]; rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos hRlat_pos]
  let u_of : Euc3 → Euc2 := fun y =>
    let z := sphereReflectTo u₀ y; R_lat • WithLp.toLp 2 ![z 0 / (1 - z 2), z 1 / (1 - z 2)]
  obtain ⟨G₂, hG₂_sub, hG₂_fr, hG₂_bij, hG₂_cap_eq, hG₂_below_eq⟩ :=
    p1bStep2_sphere_lift_doubleCollarShear (Q'.dual k) (Q'.dual_regular k) u₀ hRlat_pos D_lat rfl
      hDlat_bij hr₁_pos hr₁_lt hr₂_pos hr₂_lt φ₁ φ₂ hφ₁_cd hφ₂_cd hφ₁_supp hφ₂_supp hφ₁_bd hφ₂_bd
  have hz2_cont : Continuous (fun y : Euc3 => (sphereReflectTo u₀ y) 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (continuous_sphereReflectTo u₀)
  let K_cap : Set SphereS2 := {y : SphereS2 | c_half ≤ (sphereReflectTo u₀ y.1) 2}
  let U_cap : Set SphereS2 := {y : SphereS2 | c_half < (sphereReflectTo u₀ y.1) 2}
  have hKcap_cl : IsClosed K_cap := isClosed_le continuous_const (hz2_cont.comp continuous_subtype_val)
  have hUcap_open : IsOpen U_cap := isOpen_lt continuous_const (hz2_cont.comp continuous_subtype_val)
  have hu0_U : u₀ ∈ U_cap := by
    change c_half < (sphereReflectTo u₀ u₀.1) 2
    rw [← sphereReflectTo_northPole u₀, sphereReflectTo_involutive]; simpa [northPoleS2] using hc_half_lt1
  have hu_of_S2_inv (y : SphereS2) (hy : (sphereReflectTo u₀ y.1) 2 < 1) :
      sphereReflectTo u₀ (sphereS2HemisphereMinus (R_lat⁻¹ • u_of y.1)) = y.1 := by
    have hz1 : ‖sphereReflectTo u₀ y.1‖ = 1 := by
      rw [sphereReflectTo_norm, mem_sphere_zero_iff_norm.mp y.2]
    obtain ⟨hinv, _⟩ := p1bStep2_hemisphereMinus_inv_on_S2 hz1 hy
    have hsm : R_lat⁻¹ • u_of y.1 = WithLp.toLp 2 ![(sphereReflectTo u₀ y.1) 0 / (1 - (sphereReflectTo u₀ y.1) 2),
        (sphereReflectTo u₀ y.1) 1 / (1 - (sphereReflectTo u₀ y.1) 2)] := by
      dsimp [u_of]; rw [smul_smul, inv_mul_cancel₀ hRlat_pos.ne', one_smul]
    rw [hsm, hinv, sphereReflectTo_involutive]
  have hCap_in_patch (y : SphereS2) (hy : y ∈ K_cap) :
      y ∈ Q'.patch k '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ∧ (Q'.dual k).core y ∉ range C.disc.core := by
    have hz1 : ‖sphereReflectTo u₀ y.1‖ = 1 := by rw [sphereReflectTo_norm, mem_sphere_zero_iff_norm.mp y.2]
    have hz2_le1 : (sphereReflectTo u₀ y.1) 2 ≤ 1 := by
      have h := congrArg (· ^ 2) hz1; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith [sq_nonneg ((sphereReflectTo u₀ y.1) 0), sq_nonneg ((sphereReflectTo u₀ y.1) 1)]
    by_cases hz2_eq1 : (sphereReflectTo u₀ y.1) 2 = 1
    · have hy_u0 : y = u₀ := Subtype.ext (by
        have h := congrArg (· ^ 2) hz1; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
        simp only [Real.norm_eq_abs, sq_abs, hz2_eq1] at h
        have h0 : (sphereReflectTo u₀ y.1) 0 = 0 := by nlinarith [sq_nonneg ((sphereReflectTo u₀ y.1) 0), sq_nonneg ((sphereReflectTo u₀ y.1) 1)]
        have h1 : (sphereReflectTo u₀ y.1) 1 = 0 := by nlinarith [sq_nonneg ((sphereReflectTo u₀ y.1) 0), sq_nonneg ((sphereReflectTo u₀ y.1) 1)]
        have hnp : sphereReflectTo u₀ y.1 = northPoleS2.1 := by ext i; fin_cases i <;> simp [northPoleS2, h0, h1, hz2_eq1]
        have := congrArg (sphereReflectTo u₀) hnp
        rwa [sphereReflectTo_involutive, sphereReflectTo_northPole] at this)
      rw [hy_u0]
      have h0 : v3LatitudePlus u₀ 0 = u₀ := Subtype.ext (by
        have hnp : sphereS2HemispherePlus 0 = northPoleS2.1 := by
          ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
        change sphereReflectTo u₀ (sphereS2HemispherePlus 0) = u₀.1
        rw [hnp, sphereReflectTo_northPole])
      rw [← h0]; exact ⟨hLat_in_patch 0 (by simp; positivity), hLat_nC 0 (by simp; positivity)⟩
    · have hz2_lt1 : (sphereReflectTo u₀ y.1) 2 < 1 := lt_of_le_of_ne hz2_le1 hz2_eq1
      obtain ⟨hinv, hnsq⟩ := p1bStep2_hemisphereMinus_inv_on_S2 hz1 hz2_lt1
      let a : Euc2 := WithLp.toLp 2 ![(sphereReflectTo u₀ y.1) 0 / (1 - (sphereReflectTo u₀ y.1) 2),
        (sphereReflectTo u₀ y.1) 1 / (1 - (sphereReflectTo u₀ y.1) 2)]
      have hden : 0 < 1 - (sphereReflectTo u₀ y.1) 2 := sub_pos.mpr hz2_lt1
      have ha_sq : 1 / (4 * R_lat ^ 2) ≤ ‖a‖ ^ 2 := by
        rw [hnsq]; have hc' : 1 - 4 * R_lat ^ 2 ≤ (sphereReflectTo u₀ y.1) 2 * (1 + 4 * R_lat ^ 2) :=
          (div_le_iff₀ (by positivity)).mp hy
        rw [div_le_div_iff₀ (by positivity) hden]; nlinarith
      have ha_ge : 1 / (2 * R_lat) ≤ ‖a‖ := by
        have h0 : 0 ≤ 1 / (2 * R_lat) := by positivity
        have hsq : (1 / (2 * R_lat)) ^ 2 = 1 / (4 * R_lat ^ 2) := by ring
        nlinarith [norm_nonneg a]
      have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le (by positivity) ha_ge
      let w : Euc2 := (‖a‖ ^ 2)⁻¹ • a
      have hy_eq : y = v3LatitudePlus u₀ w := Subtype.ext (by
        have h0 : sphereReflectTo u₀ (sphereS2HemisphereMinus a) = y.1 := by rw [hinv, sphereReflectTo_involutive]
        rw [← h0]; exact congrArg (sphereReflectTo u₀) (p1bStep2_hemisphereMinus_eq_plus_inv (norm_pos_iff.mp ha_pos)))
      have hw_norm : ‖w‖ ≤ 2 * R_lat := by
        dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
        have h1 : (‖a‖ ^ 2)⁻¹ * ‖a‖ = 1 / ‖a‖ := by field_simp [ha_pos.ne']
        rw [h1, div_le_iff₀ ha_pos]; have h2 := (div_le_iff₀ (by positivity : 0 < 2 * R_lat)).mp ha_ge; linarith
      rw [hy_eq]; exact ⟨hLat_in_patch w hw_norm, hLat_nC w hw_norm⟩
  -- Verify ALL preconditions of `p1bStep2_sphere_eliminate_bad_self_dp_rel_cap` on `G₂`.
  have hG₂_core_cap (y : SphereS2) (hy : y ∈ K_cap) : G₂.core y = (Q'.dual k).core y :=
    hG₂_cap_eq y ⟨0, mem_closedBall_self zero_le_one⟩ hy
  have hu0_K : u₀ ∈ K_cap := le_of_lt (show c_half < (sphereReflectTo u₀ u₀.1) 2 from hu0_U)
  have hG₂_cap_unique : ∀ y₁ y₂ : SphereS2, y₁ ≠ y₂ → G₂.core y₁ = G₂.core y₂ → y₁ ∉ K_cap ∧ y₂ ∉ K_cap := by
    suffices h : ∀ a b : SphereS2, a ≠ b → G₂.core a = G₂.core b → a ∉ K_cap from
      fun y₁ y₂ hne hEq => ⟨h y₁ y₂ hne hEq, h y₂ y₁ hne.symm hEq.symm⟩
    intro a b hne hEq ha
    rw [hG₂_core_cap a ha] at hEq
    obtain ⟨w_b, hw_b⟩ := hG₂_fr b ⟨0, mem_closedBall_self zero_le_one⟩
    have hEq' : (Q'.dual k).framing (a, ⟨0, mem_closedBall_self zero_le_one⟩) = (Q'.dual k).framing (b, w_b) := hEq.trans hw_b
    exact hne (congrArg (fun r : SphereS2 × ClosedD2 => r.1)
      (swarm_dual_frame_patch_unique Q' k (image_subset_range _ _ (hCap_in_patch a ha).1) hEq'))
  have hG₂_base_iff (s : SphereS2) : G₂.core s ∈ E.T6.baseCarrier ↔ s = u₀ := by
    by_cases hs : s ∈ K_cap
    · rw [hG₂_core_cap s hs]
      exact hQ'_uniq_base ⟨0, mem_closedBall_self zero_le_one⟩ s
    · obtain ⟨u, _, hlt, hcore, _, _, _⟩ := hG₂_below_eq s (not_le.mp hs)
      exact ⟨fun hmem => (hD₂_cl u hlt (hcore ▸ hmem)).elim, fun hEq => (hs (hEq ▸ hu0_K)).elim⟩
  have hG₂_Z : Disjoint (range G₂.core) Z_av := by
    rw [disjoint_left]; rintro _ ⟨y, rfl⟩ hyZ
    by_cases hy : y ∈ K_cap
    · rw [hG₂_core_cap y hy] at hyZ; exact (hCap_in_patch y hy).2 (hZav_sub_C hyZ)
    · obtain ⟨u, _, _, hcore, _, _, _⟩ := hG₂_below_eq y (not_le.mp hy)
      exact disjoint_left.mp hD₂_Z ⟨u, hcore.symm⟩ hyZ
  have hpar_at (y : SphereS2) : sphereLocalParam4D y (sphereLocalCoord4D y) = y.1 := by
    unfold sphereLocalParam4D sphereLocalCoord4D; split_ifs with h
    · exact sphereS2HemispherePlus_uPlus (by linarith)
    · exact sphereS2HemisphereMinusOriented_uMinus (by linarith [not_le.mp h])
  have hD₂_diff : ∀ u : ClosedD2, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D₂ u.1) ∘ discCoreMap4D D₂) u.1 := fun u => by
    have hsm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D₂) :=
      D₂.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    exact (contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_chart.contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp u.1 hsm.contMDiffAt)).differentiableAt (by simp)
  have hG₂_self_tr : ∀ y₁ y₂ : SphereS2, y₁ ≠ y₂ → G₂.core y₁ = G₂.core y₂ →
      manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D G₂ y₁) (sphereLocalCoreMap4D G₂ y₂)
        (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0 := fun y₁ y₂ hne hEq => by
    have ⟨h1, h2⟩ := hG₂_cap_unique y₁ y₂ hne hEq
    obtain ⟨u₁, hu₁, _, hc₁, hev₁, hdiff₁, hbij₁⟩ := hG₂_below_eq y₁ (not_le.mp h1)
    obtain ⟨u₂, hu₂, _, hc₂, hev₂, hdiff₂, hbij₂⟩ := hG₂_below_eq y₂ (not_le.mp h2)
    change u₁.1 = u_of y₁.1 at hu₁; change u₂.1 = u_of y₂.1 at hu₂
    have hu_ne : u₁ ≠ u₂ := fun hEqU => hne (Subtype.ext (by
      rw [← hu_of_S2_inv y₁ (lt_trans (not_le.mp h1) hc_half_lt1), ← hu_of_S2_inv y₂ (lt_trans (not_le.mp h2) hc_half_lt1),
        ← hu₁, ← hu₂, congrArg Subtype.val hEqU]))
    have htrD := hD₂_self_tr u₁ u₂ hu_ne (hc₁.symm.trans (hEq.trans hc₂))
    have hcongr1 := p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient hev₁ hev₂
    have hpa1 : (u_of ∘ sphereLocalParam4D y₁) (sphereLocalCoord4D y₁) = u₁.1 := by change u_of _ = _; rw [hpar_at y₁, hu₁]
    have hpa2 : (u_of ∘ sphereLocalParam4D y₂) (sphereLocalCoord4D y₂) = u₂.1 := by change u_of _ = _; rw [hpar_at y₂, hu₂]
    rw [hcongr1, manifoldTransverseSign4D_comp_diffeo_left P.orient (by rw [hpa1]; exact hD₂_diff u₁) hdiff₁ (det_ne_zero_of_bijective_euc2 hbij₁), hpa1]
    have hEq12 : discCoreMap4D D₂ u₁.1 = (discCoreMap4D D₂ ∘ (u_of ∘ sphereLocalParam4D y₂)) (sphereLocalCoord4D y₂) := by
      change discCoreMap4D D₂ u₁.1 = discCoreMap4D D₂ ((u_of ∘ sphereLocalParam4D y₂) (sphereLocalCoord4D y₂))
      rw [hpa2, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hc₁.symm.trans (hEq.trans hc₂)
    rw [← manifoldTransverseSign4D_swap P.orient hEq12,
      manifoldTransverseSign4D_comp_diffeo_left P.orient (by rw [hpa2]; exact hD₂_diff u₂) hdiff₂ (det_ne_zero_of_bijective_euc2 hbij₂),
      hpa2, manifoldTransverseSign4D_swap P.orient (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hc₁.symm.trans (hEq.trans hc₂))]
    intro h0; apply htrD
    rcases mul_eq_zero.mp h0 with ha | hb
    · split_ifs at ha; all_goals norm_num at ha
    · rcases mul_eq_zero.mp hb with ha2 | hb2
      · split_ifs at ha2; all_goals norm_num at ha2
      · exact hb2
  let bD : Fin 2 → FramedDiskBoundary M OG.obstacleWExt := fun l => match l with
    | ⟨0, _⟩ => b_C
    | ⟨1, _⟩ => b_F
  let D_fin : ∀ l : Fin 2, CInfFramedDisc (bD l) := fun l => match l with
    | ⟨0, _⟩ => C.disc
    | ⟨1, _⟩ => F
  have hG₂_D_tr : ∀ (l : Fin 2) (x : ClosedD2) (y : SphereS2), (D_fin l).core x = G₂.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D (D_fin l)) (sphereLocalCoreMap4D G₂ y)
        x.1 (sphereLocalCoord4D y) ≠ 0 := fun l x y hEq => by
    fin_cases l
    · change C.disc.core x = G₂.core y at hEq
      change manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (sphereLocalCoreMap4D G₂ y) x.1 (sphereLocalCoord4D y) ≠ 0
      have hy_nK : y ∉ K_cap := fun hy =>
        (hCap_in_patch y hy).2 (by rw [← hG₂_core_cap y hy, ← hEq]; exact mem_range_self x)
      obtain ⟨u, hu, _, hc, hev, hdiff_h, hbij⟩ := hG₂_below_eq y (not_le.mp hy_nK)
      change u.1 = u_of y.1 at hu
      have htr := hD₂_C_tr 0 u x (hc.symm.trans hEq.symm)
      have hpa : (u_of ∘ sphereLocalParam4D y) (sphereLocalCoord4D y) = u.1 := by change u_of _ = _; rw [hpar_at y, hu]
      have hEq_cm : discCoreMap4D C.disc x.1 = sphereLocalCoreMap4D G₂ y (sphereLocalCoord4D y) := by
        rw [discCoreMap4D_eq_core, hEq]; exact (sphere_extMap_core_eq G₂ y).symm.trans (by
          unfold sphereLocalCoreMap4D; rw [hpar_at y])
      rw [← manifoldTransverseSign4D_swap P.orient hEq_cm]
      have hcongr := p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient hev (EventuallyEq.rfl : discCoreMap4D C.disc =ᶠ[𝓝 x.1] _)
      rw [hcongr, manifoldTransverseSign4D_comp_diffeo_left P.orient (by rw [hpa]; exact hD₂_diff u) hdiff_h (det_ne_zero_of_bijective_euc2 hbij), hpa]
      intro h0; apply htr; rcases mul_eq_zero.mp h0 with ha | hb
      · split_ifs at ha; all_goals norm_num at ha
      · exact hb
    · change F.core x = G₂.core y at hEq
      change manifoldTransverseSign4D P.orient (discCoreMap4D F) (sphereLocalCoreMap4D G₂ y) x.1 (sphereLocalCoord4D y) ≠ 0
      have hy_u0 : y = u₀ := (hG₂_base_iff y).mp (by
        rw [← hEq]; refine Or.inl (image_mono (fun q hq => Or.inl ?_) (hF_core_r1 (mem_range_self x)))
        rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl hq)
      subst hy_u0
      have hx_end_eq : x = x_end := hF_core_inj (by
        rw [hEq, hG₂_core_cap u₀ hu0_K, hF_core x_end, hBase_end, Q'.hit_eq k])
      subst hx_end_eq
      have hevG : sphereLocalCoreMap4D G₂ u₀ =ᶠ[𝓝 (sphereLocalCoord4D u₀)] sphereLocalCoreMap4D (Q'.dual k) u₀ := by
        have hpar_cd : ContDiff ℝ ∞ (sphereLocalParam4D u₀) := by
          unfold sphereLocalParam4D; split_ifs; exact contDiff_sphereS2HemispherePlus; exact contDiff_sphereS2HemisphereMinusOriented
        have hO : IsOpen {t : Euc2 | c_half < (sphereReflectTo u₀ (sphereLocalParam4D u₀ t)) 2} :=
          isOpen_lt continuous_const (hz2_cont.comp hpar_cd.continuous)
        filter_upwards [hO.mem_nhds (by change c_half < (sphereReflectTo u₀ (sphereLocalParam4D u₀ (sphereLocalCoord4D u₀))) 2; rw [hpar_at u₀]; exact hu0_U)] with t ht
        have ht_S2 : sphereLocalParam4D u₀ t ∈ SphereS2 := by
          unfold sphereLocalParam4D; split_ifs; exact sphereS2HemispherePlus_mem_sphere t; exact sphereS2HemisphereMinusOriented_mem_sphere t
        let yt : SphereS2 := ⟨sphereLocalParam4D u₀ t, ht_S2⟩
        have h1 : sphereLocalCoreMap4D G₂ u₀ t = G₂.framing (yt, ⟨0, mem_closedBall_self zero_le_one⟩) :=
          G₂.extMap_eq yt ⟨0, mem_closedBall_self zero_le_one⟩
        have h2 : sphereLocalCoreMap4D (Q'.dual k) u₀ t = (Q'.dual k).framing (yt, ⟨0, mem_closedBall_self zero_le_one⟩) :=
          (Q'.dual k).extMap_eq yt ⟨0, mem_closedBall_self zero_le_one⟩
        rw [h1, h2]; exact hG₂_cap_eq yt ⟨0, mem_closedBall_self zero_le_one⟩ ht.le
      let α_base : Euc2 → M := fun z => (D.G_W k).stage1.baseMap (euc2ProdToEuc4 (z, 0))
      let h_aff : Euc2 → Euc2 := fun u => D.Q.hitBase k + R_p • u
      have hevF : discCoreMap4D F =ᶠ[𝓝 x_end_v] α_base ∘ h_aff := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxend_open] with u hu
        change F.extMap (euc2ProdToEuc4 (u, 0)) = (D.G_W k).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase k + R_p • u, 0))
        rw [hF_ext u 0 (mem_ball_zero_iff.mp hu).le (by simp), smul_zero]
      have hcongr := p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient hevF hevG
      change manifoldTransverseSign4D P.orient (discCoreMap4D F) (sphereLocalCoreMap4D G₂ u₀) x_end_v (sphereLocalCoord4D u₀) ≠ 0
      rw [hcongr]
      have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α_base (h_aff x_end_v)) ∘ α_base) (h_aff x_end_v) := by
        dsimp only [h_aff]; rw [hBase_end]
        have hstr := Q'.patchBase_strict k ⟨0, mem_closedBall_self zero_le_one⟩; simp only [smul_zero, add_zero] at hstr
        have hdom := (D.G_W k).stage1.base_subset_dom ⟨(⟨Q'.hitBase k, mem_closedBall_zero_iff.mpr hstr.1.le⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), fun j => (hstr.2 j).le, rfl⟩
        have hmap_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ α_base (Q'.hitBase k) :=
          ((D.G_W k).stage1.contMDiffOn_baseMap.contMDiffAt ((D.G_W k).stage1.isOpen_baseOpenDom.mem_nhds hdom)).comp
            (Q'.hitBase k) (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
        exact (contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_chart.contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (Q'.hitBase k) hmap_at)).differentiableAt (by simp)
      have hh_hfd : HasFDerivAt h_aff (R_p • ContinuousLinearMap.id ℝ Euc2) x_end_v :=
        ((hasFDerivAt_id (𝕜 := ℝ) x_end_v).const_smul R_p).const_add (D.Q.hitBase k)
      have hdet : LinearMap.det (fderiv ℝ h_aff x_end_v).toLinearMap ≠ 0 := by
        rw [hh_hfd.fderiv]; change LinearMap.det (R_p • LinearMap.id (R := ℝ) (M := Euc2)) ≠ 0
        rw [LinearMap.det_smul, LinearMap.det_id, mul_one]; exact pow_ne_zero _ hRp_pos.ne'
      rw [manifoldTransverseSign4D_comp_diffeo_left P.orient hα_diff hh_hfd.differentiableAt hdet]
      dsimp only [h_aff]; rw [hBase_end]
      have hhs := Q'.hit_sign k
      intro h0; rcases mul_eq_zero.mp h0 with ha | hb
      · split_ifs at ha; all_goals norm_num at ha
      · rw [hb, abs_zero] at hhs; norm_num at hhs
  -- Step 5: Eliminate all bad self-DPs `G₂ ∩ G₂ ∩ G₂` and `G₂ ∩ G₂ ∩ {C, F}` relative to `K_cap`!
  have hbF_disj_G₂ : Disjoint (range G₂.framing) (range b_F.map) := by
    rw [disjoint_left]; rintro _ ⟨p_g, rfl⟩ ⟨q, hq⟩
    obtain ⟨pQ, hpQ⟩ := hG₂_sub (mem_range_self p_g)
    have hq_fr : b_F.map q = (D.G_W k).stage1.baseMap
        (euc2ProdToEuc4 (D.Q.hitBase k + R_p • q.1.1.1, r_v • q.1.2.1)) := by
      rw [← F.agrees_boundary q, ← F.extMap_eq q.1, handleToEuc4]
      exact hF_ext q.1.1.1 q.1.2.1 (mem_closedBall_zero_iff.mp q.1.1.2) (mem_closedBall_zero_iff.mp q.1.2.2)
    have hq_norm : ‖R_p • q.1.1.1‖ = (7 / 8 : ℝ) * D.Q.patchRadius k := by
      rw [norm_smul, Real.norm_of_nonneg hRp_pos.le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hq_str : D.Q.hitBase k + R_p • q.1.1.1 ∈ strictRootPuncturedBase (D.G_W k).stage1.toThickened.genus := by
      let vq : ClosedD2 := ⟨(7 / 8 : ℝ) • q.1.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2]; norm_num)⟩
      have he : D.Q.hitBase k + D.Q.patchRadius k • vq.1 = D.Q.hitBase k + R_p • q.1.1.1 := by
        dsimp [vq, R_p]; rw [smul_smul, mul_comm (D.Q.patchRadius k)]
      rw [← he]; exact D.Q.patchBase_strict k vq
    let uq : ClosedD2 := ⟨r_v • q.1.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hrv_pos.le]; nlinarith [mem_closedBall_zero_iff.mp q.1.2.2])⟩
    have hq_body : b_F.map q ∈ (D.G_W k).toEmbeddedCappedGrope4D.bodyCarrier := by
      rw [hq_fr]; exact Or.inl (Or.inl ((D.G_W k).strictBase_core_and_higher hq_str uq).1)
    obtain ⟨u_p, hu_p⟩ := (swarm_dual_frame_mem_body_iff_patch Q' k pQ).mp (hpQ.symm ▸ hq ▸ hq_body)
    have hEq_base : (D.G_W k).stage1.baseMap (euc2ProdToEuc4 (Q'.hitBase k + Q'.patchRadius k • pQ.2.1, u_p.1)) =
        (D.G_W k).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase k + R_p • q.1.1.1, uq.1)) := by
      rw [← Q'.product_patch k u_p pQ.2, hu_p, hpQ, ← hq, hq_fr]
    have h1_dom : euc2ProdToEuc4 (Q'.hitBase k + Q'.patchRadius k • pQ.2.1, u_p.1) ∈
        handleToEuc4 '' puncturedDiscBase (D.G_W k).stage1.toThickened.genus (D.G_W k).stage1.genus_pos := by
      have hs := Q'.patchBase_strict k pQ.2
      exact ⟨(⟨_, mem_closedBall_zero_iff.mpr hs.1.le⟩, u_p), fun j => (hs.2 j).le, rfl⟩
    have h2_dom : euc2ProdToEuc4 (D.Q.hitBase k + R_p • q.1.1.1, uq.1) ∈
        handleToEuc4 '' puncturedDiscBase (D.G_W k).stage1.toThickened.genus (D.G_W k).stage1.genus_pos :=
      ⟨(⟨_, mem_closedBall_zero_iff.mpr hq_str.1.le⟩, uq), fun j => (hq_str.2 j).le, rfl⟩
    have hw_eq : Q'.hitBase k + Q'.patchRadius k • pQ.2.1 = D.Q.hitBase k + R_p • q.1.1.1 := by
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1)
        ((D.G_W k).stage1.injOn_base h1_dom h2_dom hEq_base)
    rw [hv_base k, hv_rad k] at hw_eq
    have hdiff : D.Q.patchRadius k • v_sh k + (D.Q.patchRadius k / 2) • pQ.2.1 = R_p • q.1.1.1 := by
      simpa [add_assoc, add_sub_cancel_left] using congrArg (fun x => x - D.Q.hitBase k) hw_eq
    have hle : ‖R_p • q.1.1.1‖ ≤ (3 / 4 : ℝ) * D.Q.patchRadius k := by
      rw [← hdiff]
      calc ‖D.Q.patchRadius k • v_sh k + (D.Q.patchRadius k / 2) • pQ.2.1‖
          ≤ ‖D.Q.patchRadius k • v_sh k‖ + ‖(D.Q.patchRadius k / 2) • pQ.2.1‖ := norm_add_le _ _
        _ ≤ (1 / 4 : ℝ) * D.Q.patchRadius k + (1 / 2 : ℝ) * D.Q.patchRadius k := by
          rw [norm_smul, Real.norm_of_nonneg hR_pos.le, norm_smul, Real.norm_of_nonneg (half_pos hR_pos).le]
          nlinarith [hv_norm k, mem_closedBall_zero_iff.mp pQ.2.2]
        _ = (3 / 4 : ℝ) * D.Q.patchRadius k := by ring
    linarith [hq_norm, hle, hR_pos]
  have hG₂_disj_bdy : ∀ l : Fin 2, Disjoint (range G₂.framing) (range (bD l).map) := fun l => by
    fin_cases l
    · exact hbC_disj_dual.mono_left (hG₂_sub.trans (hQ'_rng k))
    · exact hbF_disj_G₂
  have hG₂_disj_Cl : ∀ y : SphereS2, y ∉ U_cap → G₂.core y ∉ E.T6.baseCarrier := fun y hy hmem =>
    hy (((hG₂_base_iff y).mp hmem) ▸ hu0_U)
  obtain ⟨G_gen, s_sc, hs_pos, hs_le1, hGg_sub, hGg_cap, hGg_bij, hGg_Z, hGg_Cl,
      ⟨e_self, he_self⟩, hD_eq, hnt_GGG, hnt_GGD⟩ :=
    p1bStep2_sphere_eliminate_bad_self_dp_rel_cap P.orient (mD := 2) (bD := bD)
      (D := D_fin) hZav_fin hBase_cl hKcap_cl hUcap_open G₂ hG₂_bij hG₂_disj_bdy
      hG₂_Z hG₂_disj_Cl hG₂_cap_unique hG₂_self_tr hG₂_D_tr
  -- Derive final properties of `G_gen`.
  have hGg_core_cap (s : SphereS2) (hs : s ∈ K_cap) : G_gen.core s = G₂.core s := by
    have h := hGg_cap s ⟨0, mem_closedBall_self zero_le_one⟩ hs
    change G_gen.framing (s, ⟨0, mem_closedBall_self zero_le_one⟩) = G₂.framing (s, ⟨0, mem_closedBall_self zero_le_one⟩)
    simpa [smul_zero] using h
  have hGg_base_iff (s : SphereS2) : G_gen.core s ∈ E.T6.baseCarrier ↔ s = u₀ := by
    by_cases hs : s ∈ U_cap
    · rw [hGg_core_cap s (le_of_lt (show c_half < (sphereReflectTo u₀ s.1) 2 from hs))]; exact hG₂_base_iff s
    · exact ⟨fun hmem => (hGg_Cl s hs hmem).elim, fun hEq => (hs (hEq ▸ hu0_U)).elim⟩
  have hF_hit_eq : F.core x_end = G_gen.core u₀ := by
    rw [hGg_core_cap u₀ hu0_K, hG₂_core_cap u₀ hu0_K, hF_core x_end, hBase_end, Q'.hit_eq k]
  have hLat_in_Kcap (w : Euc2) (hw : ‖w‖ ≤ 2 * R_lat) : v3LatitudePlus u₀ w ∈ K_cap := by
    change c_half ≤ (sphereReflectTo u₀ (sphereReflectTo u₀ (sphereS2HemispherePlus w))) 2
    rw [sphereReflectTo_involutive]
    change (1 - 4 * R_lat ^ 2) / (1 + 4 * R_lat ^ 2) ≤ (1 - w 0 ^ 2 - w 1 ^ 2) / stereoDenom w
    have hwsq : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hst : stereoDenom w = 1 + ‖w‖ ^ 2 := by unfold stereoDenom; linarith
    rw [show 1 - w 0 ^ 2 - w 1 ^ 2 = 1 - ‖w‖ ^ 2 by linarith, hst, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg w]
  refine ⟨Q', G_gen, x_end, s_sc * Q'.patchRadius k, 2 * R_lat, hv_sph k, hv_patch k, hxend_open,
    mul_pos hs_pos (Q'.patchRadius_pos k), by nlinarith [Q'.patchRadius_pos k], by positivity,
    hGg_sub.trans (hG₂_sub.trans (hQ'_rng k)), hGg_bij, ?_, ?_, ?_, hF_hit_eq, hGg_base_iff, ?_, hnt_GGG, ?_, ?_, ?_⟩
  · intro y₁ y₂ hne hEq
    let q : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G_gen.core p.1 = G_gen.core p.2} := ⟨(y₁, y₂), hne, hEq⟩
    have h := he_self (e_self.symm q); rw [Equiv.apply_symm_apply] at h
    rw [h]; exact hG₂_self_tr _ _ (e_self.symm q).2.1 (e_self.symm q).2.2
  · intro x y hEq
    obtain ⟨eC, heC⟩ := hD_eq 0
    let q : {p : ClosedD2 × SphereS2 | (D_fin 0).core p.1 = G_gen.core p.2} := ⟨(x, y), hEq⟩
    have h := heC (eC.symm q); rw [Equiv.apply_symm_apply] at h
    change manifoldTransverseSign4D P.orient (discCoreMap4D (D_fin 0)) (sphereLocalCoreMap4D G_gen y) x.1 (sphereLocalCoord4D y) ≠ 0
    rw [h]; exact hG₂_D_tr 0 _ _ (eC.symm q).2
  · intro x y hEq
    have hy_u0 : y = u₀ := (hGg_base_iff y).mp (by
      rw [← hEq]; refine Or.inl (image_mono (fun q hq => Or.inl ?_) (hF_core_r1 (mem_range_self x)))
      rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl hq)
    have hx_eq : x = x_end := hF_core_inj (hEq.trans (hy_u0 ▸ hF_hit_eq.symm))
    obtain ⟨eF, heF⟩ := hD_eq 1
    let q : {p : ClosedD2 × SphereS2 | (D_fin 1).core p.1 = G_gen.core p.2} := ⟨(x, y), hEq⟩
    have h := heF (eF.symm q); rw [Equiv.apply_symm_apply] at h
    exact ⟨hx_eq, hy_u0, by
      change manifoldTransverseSign4D P.orient (discCoreMap4D (D_fin 1)) (sphereLocalCoreMap4D G_gen y) x.1 (sphereLocalCoord4D y) ≠ 0
      rw [h]; exact hG₂_D_tr 1 _ _ (eF.symm q).2⟩
  · intro u v ⟨w, hw, hweq⟩
    have hK : Q'.patch k u ∈ K_cap := hweq ▸ hLat_in_Kcap w (mem_closedBall_zero_iff.mp hw)
    rw [hGg_cap _ v hK, hG₂_cap_eq _ _ hK, Q'.product_patch k u _]
    congr 2; dsimp only; rw [smul_smul, mul_comm (Q'.patchRadius k)]
  · intro y₁ y₂ x hne hEq; exact ⟨hnt_GGD 0 y₁ y₂ x hne hEq, hnt_GGD 1 y₁ y₂ x hne hEq⟩
  · intro x₁ x₂ y hne hEq hHit; exact disjoint_left.mp hGg_Z ⟨y, hHit⟩ (Or.inl ⟨(x₁, x₂), ⟨hne, hEq⟩, rfl⟩)
  · intro x₁ x₂ y hEq hHit; exact disjoint_left.mp hGg_Z ⟨y, hHit⟩ (Or.inr ⟨(x₁, x₂), hEq, rfl⟩)

end DualMakeGeneric

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_dual_make_generic_rel_hit
