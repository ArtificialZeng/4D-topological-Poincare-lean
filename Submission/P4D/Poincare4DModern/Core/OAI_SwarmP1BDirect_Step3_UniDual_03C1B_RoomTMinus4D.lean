import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C1A_RoomStep5_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — UniDual Part 3C1B: Room-Scoped Exterior `T_ext / D_ext` Builder
(`OAI_SwarmP1BDirect_Step3_UniDual_03C1B_RoomTMinus4D`)

Upgrades any `P1BStep3UniDualRoomStep5Pkg T6 dec i₁ i₂ U_room K_avoid_tot` (`03C1A`) via
`p1bStep3A_exterior_TMinus_coreAvoid` (`RouteB_03B`) into `P1BStep3UniDualRoomTMinusPkg`
with `T_ext.carrier ⊆ U_room \ (K_avoid_tot ∪ Z_core ∪ S₂' ∪ r₃)` and
`D_ext ⊆ (T6.Φ '' T6.W ∩ U_room) \ (K_avoid_tot ∪ Z_core ∪ S₂')`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section RoomTMinus

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

lemma uniDual_03C1B_norm_zero_s_le_one {s : ℝ} (hs : |s| ≤ 1 / 8) :
    ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ≤ 1 := by
  have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ^ 2 = s ^ 2 := by
    rw [euc2_norm_sq_expand]; simp
  have hs1 : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![0, s] : Euc2)]

/-- Room-scoped exterior linking grope `(T_ext, D_ext)` packet feeding `UniDual_03C2`. -/
structure P1BStep3UniDualRoomTMinusPkg
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (U_room K_avoid_tot K_body_avoid : Set M) where
  b₂' : FramedDiskBoundary M OG.obstacleWExt
  S₂' : SmoothModelSurfaceStage4D b₂'
  j' : Fin S₂'.toThickened.genus
  S_B : SmoothModelSurfaceStage4D (S₂'.toThickened.basisB j')
  Λ_c : ℝ
  ρ_tor : ℝ
  lam_tor : ℝ
  α_ext : ℝ
  ρ_ext : ℝ
  δ_B : ℝ
  ε_ext : ℝ
  δ_B' : ℝ
  b_ext : FramedDiskBoundary M OG.obstacleWExt
  T_ext : SmoothModelGrope4D b_ext 3
  D_ext : SmoothCap4D b_ext
  hΛc0 : 0 < Λ_c
  hΛc2 : Λ_c ≤ 1 / 2
  hρtor0 : 0 < ρ_tor
  hρtor4 : ρ_tor < 1 / 4
  hlam0 : 0 < lam_tor
  hlam1 : lam_tor < 1
  hρext0 : 0 < ρ_ext
  hρext32 : ρ_ext ≤ 1 / 32
  hδB0 : 0 < δ_B
  hδB8 : δ_B ≤ 1 / 8
  hε0 : 0 < ε_ext
  hδB'0 : 0 < δ_B'
  hδB'4 : δ_B' ≤ δ_B / 4
  hεΛ : ε_ext / Λ_c ≤ δ_B'
  hText_car_clean : T_ext.carrier ⊆ U_room \
    ((K_avoid_tot ∪ (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
      T6.Φ '' (dec.r₂ i₁).surface.image)) ∪
      S₂'.toThickened.thickening ∪ T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  hText_inter_D : T_ext.bodyCarrier ∩ Set.range D_ext.disc.framing = Set.range b_ext.map
  hText_caps_disj_D : Disjoint T_ext.capsCarrier (Set.range D_ext.disc.framing)
  hDext_injOn : InjOn D_ext.disc.framing univ
  hDext_clean : Set.range D_ext.disc.framing ⊆ (T6.Φ '' T6.W ∩ U_room) \
    ((K_avoid_tot ∪ (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
      T6.Φ '' (dec.r₂ i₁).surface.image)) ∪
      S₂'.toThickened.thickening)
  hDext_r3_to_SB : ∀ y ∈ Set.range D_ext.disc.framing,
    y ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image → y ∈ S_B.toThickened.coreSurface
  hDext_formula : ∀ p : StandardHandle,
    D_ext.disc.framing p = S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext (extAffMerid (handleToEuc4 p)))
  hDext_hits : ∀ (s : ℝ) (hs : |s| ≤ 1 / 8),
    let sC : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs)⟩
    let u_h : Euc2 := extMeridHitPt ε_ext Λ_c ρ_ext s
    1 - δ_B' < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
    D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, sC) = S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
    (∀ (w : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
      D_ext.disc.framing (w, sC) = y → w = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
    IsManifoldTransverseAt 4
      (fun x : Euc2 => S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
        (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
      (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h
  hSB_collar_r3 : ∀ (u : Euc2) (hu_lo : 1 - δ_B / 4 ≤ ‖u‖), ‖u‖ ≤ 1 →
    have hu_pos : 0 < ‖u‖ := by linarith [hδB8, hu_lo]
    have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    let z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
    z_u ∈ (dec.r₃ i₁ i₂).surface.sites.puncturedDisk ∧
    (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2)) ∧
    S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
      T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion z_u))
  hSB_core_clean : ∀ u : Euc2, 1 - δ_B' < ‖u‖ → ‖u‖ < 1 →
    S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W ∩ U_room) \
      (K_avoid_tot ∪ (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
        T6.Φ '' (dec.r₂ i₁).surface.image))
  huInv_open : ∀ O : Set Euc2, IsOpen O → (∀ u ∈ O, 1 - δ_B / 4 < ‖u‖ ∧ ‖u‖ < 1) →
    IsOpen ((fun u : Euc2 =>
      if hu : ‖u‖ = 0 then (0 : ℂ) else
      let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)), inv_mul_cancel₀ hu]
      (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val) '' O)
  hOff_core : ∀ (u_p v_p : Euc2), 1 - δ_B' < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
    S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ T6.Φ '' (dec.r₃ i₁ i₂).surface.image
  hText_body_disj_Kbody : Disjoint T_ext.bodyCarrier K_body_avoid
  hDext_disj_Kbody : Disjoint (Set.range D_ext.disc.framing) K_body_avoid

/-! ## Compact Local Helpers -/

omit [SecondCountableTopology M] in
private lemma roomT_shrinkOuterCollar_subGropeRot_sub
    {obs : Set M} {b : FramedDiskBoundary M obs} {d : ℕ}
    (G : SmoothModelGrope4D b (d + 1))
    {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
    {β ρ : ℝ} (hβ : |β| ≤ gropeShiftBound (d + 1)) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) :
    ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρ0 hρ32).1.carrier ⊆ G.carrier := by
  have hsub : ∀ {b' : FramedDiskBoundary M obs} (H : SmoothModelGrope4D b' (d + 1)),
      (H.subGropeRot hβ hρ0 hρ32).1.carrier ⊆ H.carrier := fun H y hy => by
    rcases hy with hb | hc'
    · exact Or.inl ((H.subGropeRot hβ hρ0 hρ32).2.1 hb)
    · exact Or.inr ((H.subGropeRot hβ hρ0 hρ32).2.2.1 hc')
  intro y hy
  rcases hsub (G.shrinkOuterCollar hc0 hc).1 hy with hb | hc'
  · exact Or.inl ((G.shrinkOuterCollar hc0 hc).2.1 hb).1
  · exact Or.inr ((G.shrinkOuterCollar hc0 hc).2.2.1 ▸ hc')

omit [SecondCountableTopology M] in
private lemma roomT_openCapsCarrier_subset_capsCarrier
    {obs : Set M} :
    ∀ {d : ℕ} {b : FramedDiskBoundary M obs} (G : SmoothModelGrope4D b d),
      SmoothModelGrope4D.openCapsCarrier G ⊆ SmoothModelGrope4D.capsCarrier G
  | 0, _, _ => image_subset_range _ _
  | _ + 1, _, G => union_subset_union
      (iUnion_mono fun j => roomT_openCapsCarrier_subset_capsCarrier (G.childA j))
      (iUnion_mono fun j => roomT_openCapsCarrier_subset_capsCarrier (G.childB j))

private lemma roomT_norm_gt_mem_remainingPlane (C : HandleSites) {η : ℝ}
    (hη_sites : ∀ p ∈ C.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    {z : ℂ} (hz : 1 - η < ‖z‖) {rad : ℝ} (hrad : rad ≤ 2) :
    z ∈ C.remainingPlane (closedDisk rad) := by
  rw [C.remainingPlane_iff]
  intro p hp hmem
  rw [closedDisk_mem] at hmem
  have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
    change (-p.radius⁻¹) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
  rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
    ← div_eq_inv_mul, div_le_iff₀ p.radius_pos] at hmem
  have h3 : ‖z‖ - ‖p.center‖ ≤ ‖z - p.center‖ := norm_sub_norm_le z p.center
  have h4 : rad * p.radius ≤ 2 * p.radius := mul_le_mul_of_nonneg_right hrad p.radius_pos.le
  linarith [hη_sites p hp]

private lemma roomT_norm_gt_mem_planeChartSource (C : HandleSites) {η : ℝ}
    (hη_sites : ∀ p ∈ C.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    {z : ℂ} (hz : 1 - η < ‖z‖) : z ∈ C.planeChartSource := by
  rw [HandleSites.planeChartSource]
  exact roomT_norm_gt_mem_remainingPlane C hη_sites hz (by norm_num)

private lemma roomT_norm_gt_mem_puncturedDisk (C : HandleSites) {η : ℝ}
    (hη_sites : ∀ p ∈ C.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    {z : ℂ} (hz_lo : 1 - η < ‖z‖) (hz_hi : ‖z‖ ≤ 1) : z ∈ C.puncturedDisk := by
  refine ⟨mem_closedUnitDisk_iff.mpr hz_hi, ?_⟩
  rw [HandleSites.puncturedPlane, C.remainingPlane_iff]
  intro p hp hmem
  exact C.remainingPlane_iff.mp (roomT_norm_gt_mem_remainingPlane C hη_sites hz_lo (by norm_num))
    p hp (closedDisk_mem.mpr (mem_ball_zero_iff.mp hmem).le)

private lemma roomT_extRadUnitProj_mem_torusPunctured2D
    {α_ext ρ_ext : ℝ} (hαext0 : 0 < α_ext) (hαext16 : α_ext ≤ 1 / 16)
    (hρext0 : 0 < ρ_ext) (hρext32 : ρ_ext ≤ 1 / 32)
    {z : Euc4} (h1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖)
    (h2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2) (h3 : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    let u := (euc4ToEuc2Prod z).1
    let v := (euc4ToEuc2Prod z).2
    let θ : Euc2 := ‖u‖⁻¹ • u
    let φ_a : ℝ := (1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α_ext + ρ_ext * v 1)
    let φ : Euc2 := rotAngle2D φ_a torusAntiE0
    have hθ1 : ‖θ‖ = 1 := by
      dsimp [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
    have hφ1 : ‖φ‖ = 1 := by dsimp [φ]; rw [norm_rotAngle2D, norm_torusAntiE0]
    (⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩) ∈ torusPunctured2D := by
  intro u v θ φ_a φ hθ1 hφ1
  have hφ_bd : |φ_a| ≤ 1 / 8 := by
    have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans h3
    have hsin : |Real.sin α_ext| ≤ 1 / 16 :=
      Real.abs_sin_le_abs.trans (by rw [abs_of_pos hαext0]; exact hαext16)
    have h2u : |2 * (‖u‖ - 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsum : |Real.sin α_ext + ρ_ext * v 1| ≤ 1 := by
      calc |Real.sin α_ext + ρ_ext * v 1| ≤ |Real.sin α_ext| + |ρ_ext * v 1| := abs_add_le _ _
        _ ≤ 1 / 16 + (1 / 32) * 1 := by
            rw [abs_mul, abs_of_pos hρext0]; nlinarith [hρext32, abs_nonneg (v 1)]
        _ ≤ 1 := by norm_num
    dsimp only [φ_a]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    nlinarith [abs_nonneg (2 * (‖u‖ - 1)), abs_nonneg (Real.sin α_ext + ρ_ext * v 1)]
  have hcos : 1 / 2 ≤ Real.cos φ_a := by
    have := Real.one_sub_sq_div_two_le_cos (x := φ_a)
    have h2' : φ_a ^ 2 ≤ (1 / 8) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg φ_a]
    nlinarith
  have hsq : ‖φ - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos φ_a := by
    rw [euc2_norm_sq_expand]
    simp only [φ, rotAngle2D, torusAntiE0, torusBaseE0, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, mul_neg, mul_one, add_zero, sub_zero]
    linear_combination Real.cos_sq_add_sin_sq φ_a
  change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2
  nlinarith [sq_nonneg ‖θ - torusBaseE0‖]

omit [SecondCountableTopology M] in
private lemma roomT_Kproj_disj_r3Dual_of_torEq
    {obs : Set M} {b₂ b₂' : FramedDiskBoundary M obs}
    (r₂ r_dual : FramedSurface) {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hΦ_inj : InjOn Φ W)
    {e_r2 : OpenPartialHomeomorph (r₂.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf2 : Set r₂.sites.ambientSurface} {ρ_tube2 : ℝ}
    (he2_eq : ⇑e_r2 = r₂.chart) (hsurf2_sub : r₂.sites.surface ⊆ U_surf2)
    (htube2_sub : U_surf2 ×ˢ ball (0 : ℂ) ρ_tube2 ⊆ e_r2.source ∩ r₂.chart ⁻¹' W)
    (p_j : r₂.sites.sites) (f_tgt : TorusFactor)
    (S₂ : SmoothModelSurfaceStage4D b₂) (S₂' : SmoothModelSurfaceStage4D b₂')
    (j : Fin S₂.toThickened.genus) (j' : Fin S₂'.toThickened.genus)
    {ρ_tor : ℝ} (hρtor0 : 0 < ρ_tor) (hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi)) (hρtor_tube : ρ_tor < ρ_tube2)
    (hS2_tor : ∀ z : Euc4, S₂.torusMap j z = Φ (r₂.chart (Prod.map (r₂.sites.torusInclusion p_j.1) id
      (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1 z))))
    (hS2'_tor_eq : ∀ z : Euc4, S₂'.torusMap j' z =
      match f_tgt with | .first => S₂.torusMap j (p1bStep3A_torusSwapInv z) | .second => S₂.torusMap j z)
    (hRdual_split : ∀ y ∈ Φ '' r_dual.image,
      y ∉ S₂.toThickened.thickening ∨
      ∃ z_d : ℂ, 1 - ρ_tube2 < ‖z_d‖ ∧ ‖z_d‖ ≤ 1 ∧
        y = Φ (r₂.chart (r₂.sites.outletChart p_j.1 (p1bStep3_swapFactor f_tgt) 1 (z_d, 0))))
    {α ρ : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 8) :
    Disjoint (Φ '' r_dual.image)
      (S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  have hraw := p1bStep3A_Kproj_disj_r3Dual r₂ r_dual hΦ_inj he2_eq hsurf2_sub htube2_sub
    p_j f_tgt S₂ j hρtor0 hρtor_le hρtor_tube hS2_tor hRdual_split hα0 hα16 hρ0 hρ
  cases f_tgt
  · refine hraw.mono_right ?_; rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw, (hS2'_tor_eq w).symm⟩
  · refine hraw.mono_right ?_; rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw, (hS2'_tor_eq w).symm⟩

private lemma roomT_stage2_zcore_disj_proj
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {U_room K_avoid_tot K_body_avoid : Set M}
    (P5 : P1BStep3UniDualRoomStep5Pkg T6 dec i₁ i₂ U_room K_avoid_tot K_body_avoid)
    (hh2d_W : (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ⊆ T6.W)
    {α_ext ρ_ext : ℝ} (hαext0 : 0 < α_ext) (hαext16 : α_ext ≤ 1 / 16)
    (hρext0 : 0 < ρ_ext) (hρext_sin : ρ_ext ≤ Real.sin α_ext / 8) (hρext32 : ρ_ext ≤ 1 / 32) :
    Disjoint (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪ T6.Φ '' (dec.r₂ i₁).surface.image)
      (P5.S₂'.torusMap P5.j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  let r₂ := dec.r₂ i₁
  let r₃d := dec.r₃ i₁ i₂d
  have hKproj_sub_S2 : P5.S₂'.torusMap P5.j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆ P5.S₂.toThickened.thickening := by
    rintro _ ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    rw [← P5.hS2'_thick, P5.S₂'.thickening_eq]; right; refine mem_iUnion.mpr ⟨P5.j', _, ?_, rfl⟩
    rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hαext0 hαext16 hρext0 hρext_sin h1 h2 h3]
    let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
    let θ : BoundaryS1 := ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)])⟩
    let φ_a : ℝ := (1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α_ext + ρ_ext * v 1)
    let φ : BoundaryS1 := ⟨rotAngle2D φ_a torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let wv : ClosedD2 := ⟨rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ_ext * v 0) torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    exact ⟨((θ, φ), wv), ⟨roomT_extRadUnitProj_mem_torusPunctured2D hαext0 hαext16 hρext0 hρext32 h1 h2 h3, trivial⟩, rfl⟩
  have hRdual_split : ∀ y ∈ T6.Φ '' r₃d.surface.image,
      y ∉ P5.S₂.toThickened.thickening ∨
      ∃ z_d : ℂ, 1 - P5.ρ_tube0 < ‖z_d‖ ∧ ‖z_d‖ ≤ 1 ∧
        y = T6.Φ (r₂.surface.chart (r₂.surface.sites.outletChart i₂.1.1.1 (p1bStep3_swapFactor i₂.1.2) 1 (z_d, 0))) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxb : x ∈ (dec.h₂ i₁ i₂d).support := by rw [dec.eq₃ i₁ i₂d]; exact Tower.stage _ (r₃d.body hx)
    rcases P5.hKhdin_split x hxb with hIn | ⟨z_d, hlo, hhi, hEq⟩
    · left; intro hyS
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * P5.ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * P5.ρ_hdin)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [P5.hρ_hdin_lt])))
      rcases P5.hS2_tube hyS with ⟨z', hz', hEq'⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (P5.htube2_sub ⟨P5.hsurf2_sub hs,
          mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw, P5.hρ_tube0])⟩).2
      have hzx := T6.injective (hh2d_W hxb) hz'W hEq'.symm
      exact Set.disjoint_left.mp P5.hSep_hdin hIn (hzx ▸ hsub hz')
    · right
      have h1 : 1 - P5.ε_gd / 2 < ‖z_d‖ := by
        linarith [min_le_left (P5.ε_gd / 2) (P5.η₃d / 2), min_le_left (min (P5.ε_gd / 2) (P5.η₃d / 2)) (P5.ρ_tube0 / 2)]
      have h2 : 1 - P5.ρ_tube0 < ‖z_d‖ := by
        linarith [min_le_right (min (P5.ε_gd / 2) (P5.η₃d / 2)) (P5.ρ_tube0 / 2), P5.hρt0_pos]
      have hrad1 : ‖(radialDirection z_d).val‖ = 1 := unitSphere.unit _
      have hz_V : (z_d, (0 : ℂ)) ∈ P5.V_gd := P5.hVgd_thick (Metric.mem_thickening_iff.mpr
        ⟨((radialDirection z_d).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
          have hsub : z_d - (radialDirection z_d).val = (‖z_d‖ - 1) • (radialDirection z_d).val := by
            rw [sub_smul, one_smul, scale_radialDirection z_d]
          rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
          linarith [P5.hεgd_pos]⟩)
      have hEq2 := P5.hVgd_eq (z_d, 0) hz_V
      rw [P5.hOut2d_eq] at hEq2
      exact ⟨z_d, h2, hhi, by rw [hEq, hEq2]; rfl⟩
  have hKproj_r3d := roomT_Kproj_disj_r3Dual_of_torEq r₂.surface r₃d.surface T6.injective
    P5.he_eq2 P5.hsurf2_sub P5.htube2_sub i₂.1.1 i₂.1.2 P5.S₂ P5.S₂' P5.j P5.j' P5.hρtor_pos P5.hρtor_le
    (by linarith [P5.hρtor_eq, P5.hρ_tube0, P5.hρ0]) (fun z => by rw [P5.hS2_torEq z, P5.hlam_eq])
    P5.hS2'_tor_eq hRdual_split hαext0 hαext16 hρext0 hρext_sin
  refine Disjoint.union_left ?_ ?_
  · rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hyP
    rcases P5.hKhdin_split x hx with hIn | ⟨z_d, hlo, hhi, hEq⟩
    · have hyS := hKproj_sub_S2 hyP
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * P5.ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * P5.ρ_hdin)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [P5.hρ_hdin_lt])))
      rcases P5.hS2_tube hyS with ⟨z', hz', hEq'⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (P5.htube2_sub ⟨P5.hsurf2_sub hs,
          mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw, P5.hρ_tube0])⟩).2
      have hzx := T6.injective (hh2d_W hx) hz'W hEq'.symm
      exact Set.disjoint_left.mp P5.hSep_hdin hIn (hzx ▸ hsub hz')
    · have hx_r3d : x ∈ r₃d.surface.image := by
        have h1 : 1 - P5.η₃d / 2 < ‖z_d‖ := by
          have hle : min (min (P5.ε_gd / 2) (P5.η₃d / 2)) (P5.ρ_tube0 / 2) ≤ P5.η₃d / 2 :=
            (min_le_left _ _).trans (min_le_right _ _)
          linarith
        have hz_pd : z_d ∈ r₃d.surface.sites.puncturedDisk :=
          roomT_norm_gt_mem_puncturedDisk r₃d.surface.sites P5.hη₃d_sites (by linarith) hhi
        rw [hEq, dec.eq₃ i₁ i₂d]
        exact ⟨r₃d.surface.sites.planeInclusion z_d, r₃d.surface.sites.plane_mem_surface hz_pd, rfl⟩
      exact Set.disjoint_left.mp hKproj_r3d ⟨x, hx_r3d, rfl⟩ hyP
  · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨w, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, hEq⟩
    rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hαext0 hαext16 hρext0 hρext_sin h1 h2 h3] at hEq
    let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
    let θ : Euc2 := ‖u‖⁻¹ • u
    let φ_a : ℝ := (1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α_ext + ρ_ext * v 1)
    let φ : Euc2 := rotAngle2D φ_a torusAntiE0
    let wv : Euc2 := rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ_ext * v 0) torusBaseE0
    have hθ1 : ‖θ‖ = 1 := by dsimp [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
    have hφ1 : ‖φ‖ = 1 := by dsimp [φ]; rw [norm_rotAngle2D, norm_torusAntiE0]
    have hwv1 : ‖wv‖ = 1 := by dsimp [wv]; rw [norm_rotAngle2D, norm_torusBaseE0]
    have hq_pt : (⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩) ∈ torusPunctured2D :=
      roomT_extRadUnitProj_mem_torusPunctured2D hαext0 hαext16 hρext0 hρext32 h1 h2 h3
    have hS2_eq : ∃ (t : twoTorus) (wc : ℂ), t ∈ puncturedTorus ∧ ‖wc‖ = P5.ρ_tor ∧
        P5.S₂'.torusMap P5.j' (torusThickMap θ φ wv) =
          T6.Φ (r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 t, wc)) := by
      rw [P5.hS2'_tor_eq]
      cases hf : i₂.1.2
      · simp only
        rw [p1bStep3A_torusSwapInv_torusThickMap hθ1 hφ1 (by linarith), P5.hS2_torEq]
        let wv' : ClosedD2 := ⟨-wv, mem_closedBall_zero_iff.mpr (by rw [norm_neg]; exact hwv1.le)⟩
        have hwv'1 : ‖wv'.1‖ = 1 := by dsimp [wv']; rw [norm_neg]; exact hwv1
        have hq' : (⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩, ⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩) ∈ torusPunctured2D := by
          change (1 / 16 : ℝ) ≤ ‖φ - torusBaseE0‖ ^ 2 + ‖θ - torusBaseE0‖ ^ 2
          change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 at hq_pt; linarith
        refine ⟨(p1bStep3_oaiTorusPinchedMapSigned P5.lam_tor P5.ρ_tor 1 (torusThickMap φ θ wv'.1)).1,
          (p1bStep3_oaiTorusPinchedMapSigned P5.lam_tor P5.ρ_tor 1 (torusThickMap φ θ wv'.1)).2,
          p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus P5.hlam0 P5.hlam1.le hq' wv', ?_, rfl⟩
        dsimp only [p1bStep3_oaiTorusPinchedMapSigned]
        rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hφ1 hθ1 hwv'1.le]
        simp only [p1bStep3_normalSign, one_mul, Complex.eta]
        rw [norm_smul, Real.norm_of_nonneg P5.hρtor_pos.le, LinearIsometryEquiv.norm_map, hwv'1, mul_one]
      · simp only
        rw [P5.hS2_torEq]
        refine ⟨(p1bStep3_oaiTorusPinchedMapSigned P5.lam_tor P5.ρ_tor 1 (torusThickMap θ φ wv)).1,
          (p1bStep3_oaiTorusPinchedMapSigned P5.lam_tor P5.ρ_tor 1 (torusThickMap θ φ wv)).2,
          p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus P5.hlam0 P5.hlam1.le hq_pt
            ⟨wv, mem_closedBall_zero_iff.mpr hwv1.le⟩, ?_, rfl⟩
        dsimp only [p1bStep3_oaiTorusPinchedMapSigned]
        rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hθ1 hφ1 hwv1.le]
        simp only [p1bStep3_normalSign, one_mul, Complex.eta]
        rw [norm_smul, Real.norm_of_nonneg P5.hρtor_pos.le, LinearIsometryEquiv.norm_map, hwv1, mul_one]
    obtain ⟨t, wc, ht, hwc_norm, htor_eq⟩ := hS2_eq
    rw [htor_eq] at hEq
    have hs1 := P5.htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 t, wc))
      ⟨P5.hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht),
       mem_ball_zero_iff.mpr (by rw [hwc_norm]; linarith [P5.hρtor_eq, P5.hρ_tube0, P5.hρ0])⟩
    have hs2 := P5.htube2_sub (a := (s, 0)) ⟨P5.hsurf2_sub hs, mem_ball_self P5.hρt0_pos⟩
    have h1 := T6.injective hs1.2 hs2.2 hEq
    have h2 := P5.e_r2.injOn hs1.1 hs2.1 (by rw [congrFun P5.he_eq2, congrFun P5.he_eq2]; exact h1)
    have hw0 : wc = 0 := congrArg Prod.snd h2
    rw [hw0, norm_zero] at hwc_norm; linarith [P5.hρtor_pos]

/-! ## Room-Scoped Exterior `T_ext / D_ext` Builder -/

set_option maxHeartbeats 2800000 in
/-- **Room-Scoped Exterior `T_ext / D_ext` Builder (`p1bStep3_uniDual_03C1B_build_roomTMinus`)**:
Upgrades `P5 : P1BStep3UniDualRoomStep5Pkg T6 dec i₁ i₂ U_room K_avoid_tot` via
`p1bStep3A_exterior_TMinus_coreAvoid` inside `V_amb := (T6.Φ '' T6.W ∩ U_room) \ (G_A.capsCarrier ∪ R3_in)`. -/
theorem p1bStep3_uniDual_03C1B_build_roomTMinus
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {U_room K_avoid_tot K_body_avoid : Set M}
    (hUroom_o : IsOpen U_room) (hKtot_cl : IsClosed K_avoid_tot) (hKbody_cl : IsClosed K_body_avoid)
    (P5 : P1BStep3UniDualRoomStep5Pkg T6 dec i₁ i₂ U_room K_avoid_tot K_body_avoid) :
    Nonempty (P1BStep3UniDualRoomTMinusPkg T6 dec i₁ i₂ U_room K_avoid_tot K_body_avoid) := by
  classical
  let i₂d : (dec.r₂ i₁).Outlet := p1bStep3_dualStage2Outlet dec i₂
  have hi₂_ne : i₂d ≠ i₂ := p1bStep3_dualStage2Outlet_ne dec i₂
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  have hr₂_W : r₂.surface.image ⊆ T6.W := (r₂.body.trans (Tower.stage (dec.h₂ i₁))).trans hs₂
  have hr₃_W : r₃.surface.image ⊆ T6.W :=
    r₃.body.trans ((dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂)).trans ((Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂))
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  have hρtor4 : P5.ρ_tor < 1 / 4 := lt_of_le_of_lt P5.hρtor_le (by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
  -- Step 6: 3-piece partition of `T6.Φ '' r₃.surface.image`:
  have hSB_collar_r3 : ∀ (u : Euc2) (hu_lo : 1 - P5.δ_B / 4 ≤ ‖u‖), ‖u‖ ≤ 1 →
      have hu_pos : 0 < ‖u‖ := by linarith [P5.hδB8, hu_lo]
      have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      let z_u : ℂ := (1 - P5.ρ_tor * (1 + P5.Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle P5.lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
      z_u ∈ r₃.surface.sites.puncturedDisk ∧
      (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2)) ∧
      P5.S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
        T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u)) := by
    intro u hu_lo hu_hi hu_pos hdir z_u
    have hrout_hi : 1 + P5.Λ_c * (1 - ‖u‖) ≤ 2 := by nlinarith [P5.hΛc0, P5.hΛc2, P5.hδB8]
    have hrout_lo : 1 ≤ 1 + P5.Λ_c * (1 - ‖u‖) := by nlinarith [P5.hΛc0]
    have h1m_pos : 0 < 1 - P5.ρ_tor * (1 + P5.Λ_c * (1 - ‖u‖)) := by nlinarith [P5.hρtor_pos, hρtor4]
    have hz_norm : ‖z_u‖ = 1 - P5.ρ_tor * (1 + P5.Λ_c * (1 - ‖u‖)) := by
      dsimp only [z_u]; rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
    have hz_gt_far : 1 - P5.ε_far < ‖z_u‖ := by
      rw [hz_norm]; nlinarith [P5.hρtor_eq, P5.hρ_far_lt, P5.hρtor_pos]
    have hz_le1 : ‖z_u‖ ≤ 1 := by rw [hz_norm]; nlinarith [P5.hρtor_pos]
    obtain ⟨hz_pd, hz_rem, hz_chart⟩ := P5.hr3_band_sub_chart z_u hz_gt_far hz_le1
    refine ⟨hz_pd, fun hlt => hz_rem (by rw [hz_norm]; nlinarith [P5.hρtor_pos]), ?_⟩
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hcol := P5.hSB_col p_u hu_lo
    change P5.S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
      P5.S₂'.torusMap P5.j' (extBasisModel4D true (collarLinMap P5.Λ_c (euc2ProdToEuc4 (u, 0)))) at hcol
    rw [hcol, hz_chart]
    have hcore := p1bStep3_sub1E_oaiTorusPinched_extBasis_core P5.hρtor_pos P5.hρtor_le P5.hΛc0 P5.hΛc2 i₂.1.2 (by linarith [P5.hδB8]) hu_hi
    have htor : P5.S₂'.torusMap P5.j' (extBasisModel4D true (collarLinMap P5.Λ_c (euc2ProdToEuc4 (u, 0)))) =
        T6.Φ (r₂.surface.chart (Prod.map (r₂.surface.sites.torusInclusion i₂.1.1.1) id
          (p1bStep3_oaiTorusPinchedMapSigned P5.lam_tor P5.ρ_tor 1
            (match i₂.1.2 with
              | .second => extBasisModel4D true (collarLinMap P5.Λ_c (euc2ProdToEuc4 (u, 0)))
              | .first => torusSwapAB4D (extBasisModel4D true (collarLinMap P5.Λ_c (euc2ProdToEuc4 (u, 0)))))))) := by
      have hcl_n : ‖(euc4ToEuc2Prod (collarLinMap P5.Λ_c (euc2ProdToEuc4 (u, 0)))).1‖ = 1 - P5.Λ_c * (1 - ‖u‖) := by
        rw [collarLinMap_norm_fst (by simpa using hu_pos)
            (by simpa using show (0 : ℝ) < 1 - P5.Λ_c * (1 - ‖u‖) by nlinarith [P5.hΛc0, P5.hΛc2, P5.hδB8]),
          euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [P5.hS2'_tor_ext true _ (by rw [hcl_n]; nlinarith [P5.hΛc0, P5.hΛc2, P5.hδB8])
          (by rw [hcl_n]; nlinarith [P5.hΛc0, P5.hΛc2])]
      cases hf : i₂.1.2
      · dsimp only; simp only [Bool.not_true]
        rw [← p1bStep3_sub1E_torusSwapAB4D_extBasisTrue_core P5.hΛc0 P5.hΛc2 (by linarith [P5.hδB8]) hu_hi, P5.hS2_torEq]
      · dsimp only; rw [P5.hS2_torEq]
    rw [htor, P5.hlam_eq]
    cases hf : i₂.1.2
    · simp only [hf] at hcore ⊢; rw [hcore]
      simp [HandleSites.outletChart, rotateNormal_one, z_u, P5.hlam_eq]; rfl
    · simp only [hf] at hcore ⊢; rw [hcore]
      simp [HandleSites.outletChart, rotateNormal_one, z_u, P5.hlam_eq]; rfl
  obtain ⟨uInv, _, _, huInv_surj, huInv_open⟩ :=
    p1bStep3A_polarCollar_homeo_props P5.hρtor_pos P5.hρtor_le P5.hΛc0 P5.hΛc2 P5.hδB0 P5.hδB8
  let δ_band : ℝ := P5.ρ_tor * (1 + P5.Λ_c * (P5.δ_B / 4))
  have hδb_lt_far : δ_band < P5.ε_far := by
    have hamp : 1 + P5.Λ_c * (P5.δ_B / 4) ≤ 2 := by nlinarith [P5.hΛc0, P5.hΛc2, P5.hδB0, P5.hδB8]
    dsimp [δ_band]; nlinarith [P5.hρtor_eq, P5.hρ_far_lt, P5.hρtor_pos, hamp]
  let O_band_in : Set r₃.surface.sites.ambientSurface :=
    r₃.surface.sites.planeInclusion '' {z : ℂ | 1 - δ_band < ‖z‖ ∧ ‖z‖ < 1 + P5.ε_far}
  have hObi_open : IsOpen O_band_in := by
    have hsub_ch : {z : ℂ | 1 - δ_band < ‖z‖ ∧ ‖z‖ < 1 + P5.ε_far} ⊆ r₃.surface.sites.planeChartSource :=
      fun _ ⟨hz_lo, _⟩ => roomT_norm_gt_mem_planeChartSource r₃.surface.sites P5.hη₃_sites (by linarith [P5.hεfar_η3])
    exact (r₃.surface.sites.diffeoOn_planeInclusion.mono hsub_ch).image
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  let R3_in_c : Set complexTwoSpace := r₃.surface.parametrization '' (r₃.surface.sites.surface \ O_band_in)
  have hR3in_cpt_c : IsCompact R3_in_c :=
    (r₃.surface.sites.isCompact_surface.diff hObi_open).image_of_continuousOn
      (r₃.surface.continuousOn_parametrization.mono sdiff_subset)
  let R3_in : Set M := T6.Φ '' R3_in_c
  have hR3in_cl : IsClosed R3_in :=
    (hR3in_cpt_c.image_of_continuousOn (T6.smooth.continuousOn.mono (by
      rintro _ ⟨x, hx, rfl⟩; exact hr₃_W ⟨x, hx.1, rfl⟩))).isClosed
  have hR3in_disj_tor : Disjoint R3_in (P5.S₂'.torusMap P5.j' '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨x, ⟨hx_s, hx_nO⟩, rfl⟩, rfl⟩ hy_tor
    have hy_S2 : T6.Φ (r₃.surface.parametrization x) ∈ P5.S₂.toThickened.thickening := by
      rw [← P5.hS2'_thick, P5.S₂'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨P5.j', hy_tor⟩)
    by_cases hx_far : x ∈ P5.O_band_far
    · rw [P5.hObf_eq] at hx_far; rcases hx_far with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 :=
        mem_closedUnitDisk_iff.mp ((r₃.surface.sites.planeInclusion_mem_surface_iff
          (roomT_norm_gt_mem_planeChartSource r₃.surface.sites P5.hη₃_sites (by linarith [P5.hεfar_η3]))).mp hx_s)
      have hz_n_in : ‖z‖ ≤ 1 - δ_band := by
        by_contra hgt; push Not at hgt; exact hx_nO ⟨z, ⟨hgt, by linarith [P5.hεfar_pos]⟩, rfl⟩
      have hch := (P5.hr3_band_sub_chart z hz_lo hz_le1).2.2
      rw [hch, HandleSites.outletChart_base] at hy_S2
      have hgen_pt : i₂.1.2.coordinateCircle (radialDirection z) ∈ puncturedTorus :=
        axes_subset_puncturedTorus (coordinateCircle_axes i₂.1.2 (radialDirection z))
      have hnorm_w : ‖((i₂.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ = 1 - ‖z‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        cases i₂.1.2
        · simp [TorusFactor.signedDistance, abs_of_nonneg (by linarith : 0 ≤ 1 - ‖z‖)]
        · simp only [TorusFactor.signedDistance, neg_sub]
          rw [abs_of_nonpos (by linarith : ‖z‖ - 1 ≤ 0)]; ring
      have hlt_tube : ‖((i₂.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ < P5.ρ_tube2 := by
        rw [hnorm_w]; linarith [P5.hεfar_pos, P5.hεfar_t2]
      have hle_tor := P5.hS2_torNorm _ _ hgen_pt (by simpa [HandleSites.generatingCircle] using hy_S2) hlt_tube
      rw [hnorm_w] at hle_tor
      have hgt_tor : P5.ρ_tor < δ_band := by
        have hpos : 0 < P5.Λ_c * (P5.δ_B / 4) := by have := P5.hΛc0; have := P5.hδB0; positivity
        dsimp [δ_band]; nlinarith [P5.hρtor_pos, hpos]
      linarith
    · have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * P5.ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * P5.ρ_r3far)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [P5.hρ_r3far_lt])))
      rcases P5.hS2_tube hy_S2 with ⟨z', hz', hEq'⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (P5.htube2_sub ⟨P5.hsurf2_sub hs,
          mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw, P5.hρ_tube0])⟩).2
      have hzx := T6.injective (hr₃_W ⟨x, hx_s, rfl⟩) hz'W hEq'.symm
      exact Set.disjoint_left.mp P5.hSep_r3far ⟨x, ⟨hx_s, hx_far⟩, rfl⟩ (hzx ▸ hsub hz')
  have hr3_partition : T6.Φ '' r₃.surface.image ⊆ R3_in ∪ P5.S₂'.toThickened.thickening ∪ P5.S_B.toThickened.coreSurface := by
    rintro _ ⟨_, ⟨x, hx_s, rfl⟩, rfl⟩
    by_cases hx_in : x ∈ O_band_in
    · rcases hx_in with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 :=
        mem_closedUnitDisk_iff.mp ((r₃.surface.sites.planeInclusion_mem_surface_iff
          (roomT_norm_gt_mem_planeChartSource r₃.surface.sites P5.hη₃_sites (by linarith [P5.hεfar_η3]))).mp hx_s)
      by_cases hz_tor : 1 - P5.ρ_tor ≤ ‖z‖
      · left; right; rw [P5.hS2'_thick, P5.S₂.thickening_eq]; right; refine mem_iUnion.mpr ⟨P5.j, ?_⟩
        obtain ⟨z_m, hz_m, hz_eq⟩ := p1bStep3_sub1E_outlet_innerBand_mem_modelTorus P5.hρtor_pos P5.hρtor_le i₂.1.2 hz_tor hz_le1
        refine ⟨z_m, hz_m, ?_⟩
        rw [P5.hS2_torEq, P5.hlam_eq, (P5.hr3_band_sub_chart z (by linarith) hz_le1).2.2]
        simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one, id_eq, hz_eq]
      · push Not at hz_tor; right
        obtain ⟨hu_lo, hu_hi, hu_eq⟩ := huInv_surj z hz_lo hz_tor
        set u := uInv z
        have hu_ne : ‖u‖ ≠ 0 := by linarith [P5.hδB8]
        have hu_ne_z : u ≠ 0 := norm_ne_zero_iff.mp hu_ne
        have hcol := (hSB_collar_r3 u hu_lo.le hu_hi.le).2.2
        have hzu : (1 - P5.ρ_tor * (1 + P5.Λ_c * (1 - ‖u‖))) •
            (p1bStep3_pinchBridgeCircle P5.lam_tor (unitCircleEquivBoundaryS1_A9.symm
              ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
                rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [P5.hδB8]), inv_mul_cancel₀ hu_ne])⟩)).val = z := by
          rw [P5.hlam_eq]; simpa [dite_eq_right hu_ne_z, Complex.real_smul] using hu_eq
        rw [hzu] at hcol; rw [← hcol, P5.S_B.coreSurface_eq]; left
        let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hp_punc : p_u ∈ puncturedDiscBase P5.S_B.toThickened.genus P5.S_B.genus_pos := fun l => by
          by_contra hlt; push Not at hlt
          have := punctureBall_norm_lt_quarter P5.S_B.genus_pos l hlt.le; linarith [P5.hδB8]
        exact ⟨handleToEuc4 p_u, ⟨p_u, ⟨hp_punc, rfl⟩, rfl⟩, rfl⟩
    · left; left; exact ⟨_, ⟨x, ⟨hx_s, hx_in⟩, rfl⟩, rfl⟩
  -- Step 7: Build `Z_core` and apply `p1bStep3A_exterior_TMinus_coreAvoid` inside `V_amb ⊆ T6.Φ '' T6.W ∩ U_room`!
  let Z_core : Set M := T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ T6.Φ '' r₂.surface.image
  have hZcore_cl : IsClosed Z_core :=
    (((dec.h₂ i₁ i₂d).compact_support.image_of_continuousOn (T6.smooth.continuousOn.mono hh2d_W)).union
      (r₂.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₂_W))).isClosed
  let α_ext : ℝ := gropeShiftBound 3
  have hαext0 : 0 < α_ext := by dsimp [α_ext, gropeShiftBound]; positivity
  have hαext16 : α_ext ≤ 1 / 16 := (gropeShiftBound_le_200 3).trans (by norm_num)
  obtain ⟨ρ_ext, hρext0, hρext_sin, hρext32⟩ :
      ∃ ρ_ext : ℝ, 0 < ρ_ext ∧ ρ_ext ≤ Real.sin α_ext / 8 ∧ ρ_ext ≤ 1 / 32 := by
    have hα_lt_pi : α_ext < Real.pi := by linarith [Real.two_le_pi]
    exact ⟨min (Real.sin α_ext / 8) (1 / 32),
      lt_min (by have := Real.sin_pos_of_pos_of_lt_pi hαext0 hα_lt_pi; positivity) (by norm_num),
      min_le_left _ _, min_le_right _ _⟩
  have hZcore_disj_proj :=
    roomT_stage2_zcore_disj_proj T6 dec i₁ i₂ P5 hh2d_W hαext0 hαext16 hρext0 hρext_sin hρext32
  have hZcore_rot_disj : ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
      {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3)
      (hρs : ρ_ext ≤ |Real.sin β| / 8),
      have hρ32 : ρ_ext ≤ 1 / 32 := by
        have h1 : |Real.sin β| ≤ 1 / 200 := Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 3))
        linarith
      Disjoint ((P5.G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).1.carrier Z_core := by
    intro c hc0 hc β hβ0 hβ hρs hρ32
    exact Disjoint.union_right (P5.hGA_rot_avoid hc0 hc hβ0 hβ hρext0 hρs)
      (P5.hGA_car_disj_r2.mono_left (roomT_shrinkOuterCollar_subGropeRot_sub P5.G_A hc0 hc hβ hρext0 hρ32))
  have hSB_core_clean_B : ∀ u : Euc2, 1 - P5.δ_B / 4 ≤ ‖u‖ → ‖u‖ < 1 →
      P5.S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W ∩ U_room) \ (K_avoid_tot ∪ Z_core) := fun u hu_loB hu_hi => by
    obtain ⟨hz_pd, _, hcol⟩ := hSB_collar_r3 u hu_loB hu_hi.le
    rw [hcol]
    set z_u : ℂ := (1 - P5.ρ_tor * (1 + P5.Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle P5.lam_tor (unitCircleEquivBoundaryS1_A9.symm
        ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [P5.hδB8]),
            inv_mul_cancel₀ (by linarith [P5.hδB8])])⟩)).val
    have hamp_le2 : 1 + P5.Λ_c * (1 - ‖u‖) ≤ 2 := by nlinarith [P5.hΛc0, P5.hΛc2, P5.hδB8]
    have h1m_pos : 0 < 1 - P5.ρ_tor * (1 + P5.Λ_c * (1 - ‖u‖)) := by nlinarith [P5.hρtor_pos, hρtor4]
    have hz_norm : ‖z_u‖ = 1 - P5.ρ_tor * (1 + P5.Λ_c * (1 - ‖u‖)) := by
      dsimp only [z_u]; rw [norm_smul, Real.norm_of_nonneg h1m_pos.le, unitSphere.unit, mul_one]
    have hz_gt_far : 1 - P5.ε_far < ‖z_u‖ := by
      rw [hz_norm]; nlinarith [P5.hρtor_eq, P5.hρ_far_lt, P5.hρtor_pos]
    have hz_lt1 : ‖z_u‖ < 1 := by
      have hpos : 0 < 1 + P5.Λ_c * (1 - ‖u‖) := by nlinarith [P5.hΛc0, hu_hi]
      rw [hz_norm]; nlinarith [P5.hρtor_pos, hpos]
    have hch := (P5.hr3_band_sub_chart z_u hz_gt_far hz_lt1.le).2.2
    have hwn : ‖((i₂.1.2.signedDistance (1 - ‖z_u‖) : ℝ) : ℂ)‖ ≤ P5.ρ_nK := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have : |i₂.1.2.signedDistance (1 - ‖z_u‖)| = 1 - ‖z_u‖ := by
        cases i₂.1.2
        · simp [TorusFactor.signedDistance, abs_of_nonneg (by linarith : 0 ≤ 1 - ‖z_u‖)]
        · simp only [TorusFactor.signedDistance, neg_sub]
          rw [abs_of_nonpos (by linarith : ‖z_u‖ - 1 ≤ 0)]; ring
      rw [this, hz_norm]; nlinarith [P5.hρtor_eq, P5.hρ_nK, P5.hρtor_pos]
    have hmem_nK := P5.hρnK_sub ⟨(r₂.surface.sites.generatingCircle i₂.1.1.1 i₂.1.2 (radialDirection z_u), _),
      ⟨⟨i₂.1.2.coordinateCircle (radialDirection z_u),
        axes_subset_puncturedTorus (coordinateCircle_axes _ _), rfl⟩, mem_closedBall_zero_iff.mpr hwn⟩, rfl⟩
    have hpt_W : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) ∈ T6.W :=
      hr₃_W ⟨r₃.surface.sites.planeInclusion z_u, r₃.surface.sites.plane_mem_surface hz_pd, rfl⟩
    have hpt_room : T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u)) ∈ U_room := by
      rw [hch, HandleSites.outletChart_base]; exact hmem_nK.2.1
    refine ⟨⟨⟨_, hpt_W, rfl⟩, hpt_room⟩, fun hbad => ?_⟩
    rcases hbad with hK | hZ
    · rw [hch, HandleSites.outletChart_base] at hK; exact hmem_nK.2.2 hK
    · have hint : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) ∈ (dec.h₂ i₁ i₂).interiorSupport := by
        refine ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body ⟨_, r₃.surface.sites.plane_mem_surface hz_pd, rfl⟩), fun hb => ?_⟩
        rw [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at hb
        rcases hb with ⟨w, hw, hEq⟩; rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
        have hpl : r₃.surface.parametrization (r₃.surface.sites.planeInclusion w.1) =
            r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) := by
          have h0 : r₃.surface.chart (r₃.surface.sites.planeInclusion w.1, w.2) = _ := hEq; rwa [hw2] at h0
        have heq_p := r₃.surface.embeddingOn_parametrization.injOn
          (r₃.surface.sites.plane_mem_surface (P5.hr3_band_sub_chart w.1 (by linarith [P5.hεfar_pos]) hw1.le).1)
          (r₃.surface.sites.plane_mem_surface hz_pd) hpl
        have heq_z := r₃.surface.sites.diffeoOn_planeInclusion.injOn
          (r₃.surface.sites.puncturedDisk_subset_chart (P5.hr3_band_sub_chart w.1 (by linarith [P5.hεfar_pos]) hw1.le).1)
          (r₃.surface.sites.puncturedDisk_subset_chart hz_pd) heq_p
        rw [← heq_z, hw1] at hz_lt1; exact lt_irrefl _ hz_lt1
      rcases hZ with ⟨x, hx, hEq⟩ | ⟨x, hx, hEq⟩
      · have hzx := T6.injective (hh2d_W hx) hpt_W hEq
        exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hi₂_ne.symm) hint (hzx ▸ hx)
      · have hzx := T6.injective (hr₂_W hx) hpt_W hEq
        exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) hint (hzx ▸ r₂.body hx)
  let V_amb : Set M := (T6.Φ '' T6.W ∩ U_room) \ ((P5.G_A.capsCarrier ∪ R3_in) ∪ K_body_avoid)
  have hVamb_o : IsOpen V_amb :=
    (T6.openV.inter hUroom_o).sdiff (((SmoothModelGrope4D.isCompact_capsCarrier P5.G_A).isClosed.union hR3in_cl).union hKbody_cl)
  have hVamb_tor : P5.S₂'.torusMap P5.j' '' modelPuncturedTorus4D ⊆ V_amb := fun y hy => by
    have hS : y ∈ P5.S₂'.toThickened.thickening := by rw [P5.S₂'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨P5.j', hy⟩)
    refine ⟨(P5.hS2'_tor_room hy).1, ?_⟩
    rintro ((hGA | hR3) | hKb)
    · exact Set.disjoint_left.mp P5.hGA_caps_disj_S2 hGA hS
    · exact Set.disjoint_left.mp hR3in_disj_tor hR3 hy
    · exact Set.disjoint_left.mp P5.hS2'_tor_disj_Kbody hy hKb
  have hTor_nK : Disjoint K_avoid_tot (P5.S₂'.torusMap P5.j' '' modelPuncturedTorus4D) :=
    Set.disjoint_right.mpr fun _ hy => (P5.hS2'_tor_room hy).2
  obtain ⟨ε_ext, δ_B', b_ext, T_ext, D_ext, hε0, _, _, hδB'0, hδB'4, hεΛ_half,
      hText_body_sub, hText_caps_sub, _, hText_body_Z, hText_caps_Z,
      hText_disj_S2, hText_disj_SB, hText_inter_D, hDext_injOn, hDext_sub, hDext_Z, _,
      hDext_formula, hDext_hits⟩ :=
    p1bStep3A_exterior_TMinus_coreAvoid (a := 2) P5.S₂' P5.j' P5.G_A P5.S_B
      P5.hδA0 P5.hδA8 P5.hΛc0 P5.hΛc2 P5.hδB0 P5.hδB8 P5.hΛc0 P5.hΛc2 P5.hGA_col P5.hSB_col
      P5.hGA_inter_S2 P5.hSB_inter_S2 P5.hGA_disj_SB P5.hGA_openCaps_disj
      (ε_max := 1 / 8) (by norm_num) hαext0 le_rfl hρext0 hρext_sin
      V_amb hVamb_o hVamb_tor (hW_obs.mono_left (sdiff_subset.trans inter_subset_left))
      (Set.disjoint_left.mpr fun _ h ho => h.2 (Or.inl (Or.inl (roomT_openCapsCarrier_subset_capsCarrier P5.G_A ho))))
      K_avoid_tot hKtot_cl hTor_nK Z_core hZcore_cl hZcore_disj_proj hZcore_rot_disj
  have hText_car_clean : T_ext.carrier ⊆ U_room \ ((K_avoid_tot ∪ Z_core) ∪ P5.S₂'.toThickened.thickening ∪ T6.Φ '' r₃.surface.image) := by
    rintro y (hb | hc)
    · have hR : y ∈ U_room := by
        rcases hText_body_sub hb with hGA | ⟨hV, _⟩
        · exact P5.hGA_room (Or.inl hGA)
        · exact hV.1.2
      have hnK : y ∉ K_avoid_tot := by
        rcases hText_body_sub hb with hGA | ⟨_, hnot⟩
        · exact Set.disjoint_left.mp P5.hGA_car_nK (Or.inl hGA)
        · exact fun h => hnot (Or.inl (Or.inr h))
      have hnZ : y ∉ Z_core := Set.disjoint_left.mp hText_body_Z hb
      have hnS2 : y ∉ P5.S₂'.toThickened.thickening := Set.disjoint_left.mp hText_disj_S2 hb
      have hnR3 : y ∉ T6.Φ '' r₃.surface.image := fun hr3 => by
        rcases hr3_partition hr3 with (hR3 | hS2) | hSB
        · rcases hText_body_sub hb with hGA | ⟨hV, _⟩
          · exact Set.disjoint_left.mp P5.hGA_car_disj_r3 (Or.inl hGA) hr3
          · exact hV.2 (Or.inl (Or.inr hR3))
        · exact hnS2 hS2
        · exact Set.disjoint_left.mp hText_disj_SB hb (P5.S_B.toThickened.coreSurface_subset hSB)
      exact ⟨hR, fun h => h.elim (fun h1 => h1.elim (fun h2 => h2.elim hnK hnZ) hnS2) hnR3⟩
    · have hGA := hText_caps_sub hc
      exact ⟨P5.hGA_room (Or.inr hGA), fun h => h.elim (fun h1 => h1.elim
        (fun h2 => h2.elim (Set.disjoint_left.mp P5.hGA_car_nK (Or.inr hGA)) (Set.disjoint_left.mp hText_caps_Z hc))
        (Set.disjoint_left.mp P5.hGA_caps_disj_S2 hGA))
        (Set.disjoint_left.mp P5.hGA_car_disj_r3 (Or.inr hGA))⟩
  have hDext_clean : Set.range D_ext.disc.framing ⊆ (T6.Φ '' T6.W ∩ U_room) \ ((K_avoid_tot ∪ Z_core) ∪ P5.S₂'.toThickened.thickening) := fun y hy => by
    have h1 := hDext_sub hy
    exact ⟨h1.1.1, fun h => h.elim (fun h2 => h2.elim (fun hK => h1.2 (Or.inl (Or.inr hK))) (Set.disjoint_left.mp hDext_Z hy))
      (fun hS => h1.2 (Or.inl (Or.inl hS)))⟩
  have hText_caps_disj_D : Disjoint T_ext.capsCarrier (Set.range D_ext.disc.framing) :=
    Set.disjoint_left.mpr fun _ hc hD => (hDext_sub hD).1.2 (Or.inl (Or.inl (hText_caps_sub hc)))
  have hDext_r3_to_SB : ∀ y ∈ Set.range D_ext.disc.framing, y ∈ T6.Φ '' r₃.surface.image → y ∈ P5.S_B.toThickened.coreSurface := by
    intro y hD hr3
    rcases hr3_partition hr3 with (hR3 | hS2) | hSB
    · exact ((hDext_sub hD).1.2 (Or.inl (Or.inr hR3))).elim
    · exact ((hDext_sub hD).2 (Or.inl (Or.inl hS2))).elim
    · exact hSB
  have hText_body_disj_Kbody : Disjoint T_ext.bodyCarrier K_body_avoid := by
    rw [Set.disjoint_left]; intro y hb hKb
    rcases hText_body_sub hb with hGA | ⟨hV, _⟩
    · exact Set.disjoint_left.mp P5.hGA_body_disj_Kbody hGA hKb
    · exact hV.2 (Or.inr hKb)
  have hDext_disj_Kbody : Disjoint (Set.range D_ext.disc.framing) K_body_avoid :=
    Set.disjoint_left.mpr fun _ hD hKb => (hDext_sub hD).1.2 (Or.inr hKb)
  have hOff_core : ∀ (u_p v_p : Euc2), 1 - δ_B' < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
      P5.S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ T6.Φ '' r₃.surface.image := by
    rintro u_p v_p hup_lo hup_hi hvp_le hvp_ne ⟨_, ⟨s, hs, rfl⟩, hEq_s⟩
    have hup_pos : 0 < ‖u_p‖ := by linarith only [hup_lo, hδB'4, P5.hδB8]
    let p_in : StandardHandle :=
      (⟨u_p, mem_closedBall_zero_iff.mpr hup_hi.le⟩, ⟨v_p, mem_closedBall_zero_iff.mpr hvp_le⟩)
    have hcol := P5.hSB_col p_in (by dsimp [p_in]; linarith only [hup_lo, hδB'4])
    change P5.S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) =
      P5.S₂'.torusMap P5.j' (extBasisModel4D true (collarLinMap P5.Λ_c (euc2ProdToEuc4 (u_p, v_p)))) at hcol
    rw [hcol] at hEq_s
    let dir : Euc2 := ‖u_p‖⁻¹ • u_p
    have hdir1 : ‖dir‖ = 1 := by
      dsimp [dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hup_pos, inv_mul_cancel₀ hup_pos.ne']
    let r_cl : ℝ := 1 - P5.Λ_c * (1 - ‖u_p‖)
    have hrcl_pos : 0 < r_cl := by dsimp [r_cl]; nlinarith only [P5.hΛc0, P5.hΛc2, hup_lo, hup_hi, hδB'4, P5.hδB8]
    have hrcl_lt2 : r_cl < 2 := by dsimp [r_cl]; nlinarith only [P5.hΛc0, hup_hi]
    have hcl_eq : collarLinMap P5.Λ_c (euc2ProdToEuc4 (u_p, v_p)) = euc2ProdToEuc4 (r_cl • dir, v_p) := by
      unfold collarLinMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only [r_cl, dir]; rw [smul_smul]
    have hcl_n : ‖(euc4ToEuc2Prod (collarLinMap P5.Λ_c (euc2ProdToEuc4 (u_p, v_p)))).1‖ = r_cl := by
      rw [hcl_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hrcl_pos.le, hdir1, mul_one]
    let amp : ℝ := 2 - r_cl
    have hamp_pos : 0 < amp := by dsimp [amp, r_cl]; nlinarith only [P5.hΛc0, hup_hi]
    have hamp_lt2 : amp < 2 := by dsimp [amp, r_cl]; nlinarith only [P5.hΛc0, P5.hΛc2, hup_lo, hδB'4, P5.hδB8]
    let cross : Euc2 := rotAngle2D (v_p 0 / 8) torusAntiE0
    have hcross1 : ‖cross‖ = 1 := by dsimp [cross]; rw [norm_rotAngle2D, p1bStep3_norm_torusAntiE0]
    have hv0_le : |v_p 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_p 0).trans hvp_le
    have hv1_le : |v_p 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_p 1).trans hvp_le
    have hcross_dist : (1 / 16 : ℝ) ≤ ‖cross - torusBaseE0‖ ^ 2 := by
      have hcos_pos : 0 < Real.cos (v_p 0 / 8) := Real.cos_pos_of_mem_Ioo (abs_lt.mp (by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [Real.two_le_pi]))
      have hsq : ‖cross - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos (v_p 0 / 8) := by
        rw [euc2_norm_sq_expand]
        simp only [PiLp.sub_apply, cross, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsc := Real.sin_sq_add_cos_sq (v_p 0 / 8); nlinarith
      linarith
    let side : Bool := match i₂.1.2 with | .first => false | .second => true
    have htor_step : P5.S₂'.torusMap P5.j' (extBasisModel4D true (collarLinMap P5.Λ_c (euc2ProdToEuc4 (u_p, v_p)))) =
        T6.Φ (r₂.surface.chart (Prod.map (r₂.surface.sites.torusInclusion i₂.1.1.1) id
          (p1bStep3_oaiTorusPinchedMapSigned P5.lam_tor P5.ρ_tor 1
            (extBasisModel4D side (collarLinMap P5.Λ_c (euc2ProdToEuc4 (u_p, v_p))))))) := by
      rw [P5.hS2'_tor_ext true _ (by rw [hcl_n]; exact hrcl_pos) (by rw [hcl_n]; exact hrcl_lt2)]
      cases hf : i₂.1.2 <;> simp [side, hf, P5.hS2_torEq, r₂]
    rw [htor_step] at hEq_s
    set out := p1bStep3_oaiTorusPinchedMapSigned P5.lam_tor P5.ρ_tor 1
      (extBasisModel4D side (collarLinMap P5.Λ_c (euc2ProdToEuc4 (u_p, v_p))))
    have hout_props : out.1 ∈ puncturedTorus ∧ ‖out.2‖ ≤ 2 * P5.ρ_tor ∧
        (out.2.im = 0 → v_p 1 = 0) ∧
        (∀ ζ : unitCircle, out.1 = i₂.1.2.coordinateCircle ζ → v_p 0 = 0) := by
      have hpinch_cross : ∀ (h1 : p1bStep3_pinchBridgeCircle P5.lam_tor
            (unitCircleEquivBoundaryS1_A9.symm ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩) = 1), v_p 0 = 0 := by
        intro h1
        have h1' : p1bStep3_pinchBridgeCircle P5.lam_tor
            (unitCircleEquivBoundaryS1_A9.symm ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩) =
            circleParam 0 := by rwa [circleParam_zero]
        have hanti := p1bStep3_sub1E_pinchBridgeCircle_antiE0 P5.lam_tor
        have hbr := congrArg oaiCircleBridge_A9 (h1'.trans hanti.symm)
        rw [p1bStep3_oaiCircleBridge_apply_pinchBridge, p1bStep3_oaiCircleBridge_apply_pinchBridge] at hbr
        have hbr_eq : circlePinchMap P5.lam_tor cross = circlePinchMap P5.lam_tor torusAntiE0 := by simpa using hbr
        have hcp : (circlePinchMap P5.lam_tor cross) 1 = (circlePinchMap P5.lam_tor torusAntiE0) 1 :=
          congrArg (fun q : Euc2 => q 1) hbr_eq
        have hv0_bd : |(1 / 8 : ℝ) * v_p 0| ≤ 1 / 4 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
        have hcp_lhs : (circlePinchMap P5.lam_tor cross) 1 =
            -Real.sin (P5.lam_tor * ((1 / 8 : ℝ) * v_p 0)) := by
          have hcr : cross = rotAngle2D ((1 / 8 : ℝ) * v_p 0) torusAntiE0 := by dsimp [cross]; ring_nf
          rw [hcr, circlePinchMap_rotAntiE0 P5.lam_tor hv0_bd, rotAngle2D_torusAntiE0]; simp [Matrix.cons_val_one]
        have hcp_rhs : (circlePinchMap P5.lam_tor torusAntiE0) 1 = 0 := by
          have h0 : torusAntiE0 = rotAngle2D 0 torusAntiE0 := by simp [rotAngle2D_zero]
          rw [h0, circlePinchMap_rotAntiE0 P5.lam_tor (by norm_num : |(0 : ℝ)| ≤ 1 / 4), mul_zero, rotAngle2D_zero]
          simp [torusAntiE0, Matrix.cons_val_one]
        rw [hcp_lhs, hcp_rhs] at hcp
        have hsin0 : Real.sin (P5.lam_tor * ((1 / 8 : ℝ) * v_p 0)) = 0 := by linarith
        have harg_lt : |P5.lam_tor * ((1 / 8 : ℝ) * v_p 0)| < Real.pi := by
          rw [abs_mul, abs_of_pos P5.hlam0]
          have h1 : P5.lam_tor * |(1 / 8 : ℝ) * v_p 0| ≤ 1 * (1 / 4) :=
            mul_le_mul P5.hlam1.le hv0_bd (abs_nonneg _) zero_le_one
          linarith [Real.two_le_pi]
        have harg0 : P5.lam_tor * ((1 / 8 : ℝ) * v_p 0) = 0 := by
          rcases lt_trichotomy (P5.lam_tor * ((1 / 8 : ℝ) * v_p 0)) 0 with hlt | heq | hgt
          · exfalso
            have hneg := Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [(abs_lt.mp harg_lt).1])
            linarith
          · exact heq
          · exfalso
            have hpos := Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp harg_lt).2
            linarith
        have h8 : (1 / 8 : ℝ) * v_p 0 = 0 := (mul_eq_zero.mp harg0).resolve_left P5.hlam0.ne'
        linarith
      have hsin8_zero : Real.sin (v_p 1 / 8) = 0 → v_p 1 = 0 := fun hs0 => by
        have hlt_pi : |v_p 1 / 8| < Real.pi := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [Real.two_le_pi]
        have h8 : v_p 1 / 8 = 0 := by
          rcases lt_trichotomy (v_p 1 / 8) 0 with hlt | heq | hgt
          · exfalso; have := Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [(abs_lt.mp hlt_pi).1]); linarith
          · exact heq
          · exfalso; have := Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp hlt_pi).2; linarith
        linarith
      cases hf : i₂.1.2
      · have hside_eq : side = false := by simp [side, hf]
        have hv_lt : ‖amp • rotAngle2D (v_p 1 / 8) torusBaseE0‖ < 2 := by
          rw [norm_smul, Real.norm_of_nonneg hamp_pos.le, norm_rotAngle2D, p1bStep3_norm_torusBaseE0, mul_one]; exact hamp_lt2
        have hinv := torusThickMap_wide_inv_ext hdir1 hcross1 hv_lt
        have hout_eq : out =
            ((p1bStep3_pinchBridgeCircle P5.lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨dir, mem_sphere_zero_iff_norm.mpr hdir1⟩),
              p1bStep3_pinchBridgeCircle P5.lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩)),
             P5.ρ_tor • euc2ToComplex_A9 (amp • rotAngle2D (v_p 1 / 8) torusBaseE0)) := by
          dsimp only [out]; rw [hside_eq, hcl_eq]
          simp only [extBasisModel4D, euc4ToEuc2Prod_euc2ProdToEuc4,
            norm_smul, Real.norm_of_nonneg hrcl_pos.le, hdir1, mul_one, Bool.false_eq_true, ↓reduceIte]
          rw [smul_smul, inv_mul_cancel₀ hrcl_pos.ne', one_smul]
          unfold p1bStep3_oaiTorusPinchedMapSigned p1bStep3_oaiTorusPinchedMap p1bStep3_normalSign
          rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2]; dsimp only
          rw [dite_eq_left hdir1, dite_eq_left hcross1]; refine Prod.ext rfl ?_
          apply Complex.ext <;> simp [euc2ToComplex_A9]
        have hpt_mem : out.1 ∈ puncturedTorus := by
          have hq : (⟨dir, mem_sphere_zero_iff_norm.mpr hdir1⟩, ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩) ∈ torusPunctured2D :=
            by dsimp [torusPunctured2D]; nlinarith [sq_nonneg ‖dir - torusBaseE0‖, hcross_dist]
          have h0 := p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus (ρ := P5.ρ_tor) (sgn := 1) P5.hlam0 P5.hlam1.le hq
            ⟨0, mem_closedBall_self zero_le_one⟩
          have heq1 : (p1bStep3_oaiTorusPinchedMapSigned P5.lam_tor P5.ρ_tor 1 (torusThickMap dir cross 0)).1 = out.1 := by
            rw [hout_eq]; dsimp only [p1bStep3_oaiTorusPinchedMapSigned]
            rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hdir1 hcross1 (by simp)]
          rwa [heq1] at h0
        refine ⟨hpt_mem, ?_, ?_, fun ζ hζ => ?_⟩
        · rw [hout_eq]; dsimp only
          rw [norm_smul, Real.norm_of_nonneg P5.hρtor_pos.le, LinearIsometryEquiv.norm_map]; nlinarith [P5.hρtor_pos, hv_lt]
        · rw [hout_eq]; dsimp only
          intro him
          have hsin0 : P5.ρ_tor * (amp * Real.sin (v_p 1 / 8)) = 0 := by
            simpa [euc2ToComplex_A9, rotAngle2D_torusBaseE0, Matrix.cons_val_one, mul_assoc] using him
          have hs0 : Real.sin (v_p 1 / 8) = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp hsin0).resolve_left P5.hρtor_pos.ne')).resolve_left hamp_pos.ne'
          exact hsin8_zero hs0
        · rw [hout_eq] at hζ
          exact hpinch_cross (by simpa [TorusFactor.coordinateCircle, TorusFactor.permute] using congrArg Prod.snd hζ)
      · have hside_eq : side = true := by simp [side, hf]
        have hv_lt : ‖amp • rotAngle2D (v_p 1 / 8) torusAntiE0‖ < 2 := by
          rw [norm_smul, Real.norm_of_nonneg hamp_pos.le, norm_rotAngle2D, p1bStep3_norm_torusAntiE0, mul_one]; exact hamp_lt2
        have hinv := torusThickMap_wide_inv_ext hcross1 hdir1 hv_lt
        have hout_eq : out =
            ((p1bStep3_pinchBridgeCircle P5.lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩),
              p1bStep3_pinchBridgeCircle P5.lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨dir, mem_sphere_zero_iff_norm.mpr hdir1⟩)),
             P5.ρ_tor • euc2ToComplex_A9 (amp • rotAngle2D (v_p 1 / 8) torusAntiE0)) := by
          dsimp only [out]; rw [hside_eq, hcl_eq]
          simp only [extBasisModel4D, euc4ToEuc2Prod_euc2ProdToEuc4,
            norm_smul, Real.norm_of_nonneg hrcl_pos.le, hdir1, mul_one, ↓reduceIte]
          rw [smul_smul, inv_mul_cancel₀ hrcl_pos.ne', one_smul]
          unfold p1bStep3_oaiTorusPinchedMapSigned p1bStep3_oaiTorusPinchedMap p1bStep3_normalSign
          rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2]; dsimp only
          rw [dite_eq_left hcross1, dite_eq_left hdir1]; refine Prod.ext rfl ?_
          apply Complex.ext <;> simp [euc2ToComplex_A9]
        have hpt_mem : out.1 ∈ puncturedTorus := by
          have hq : (⟨cross, mem_sphere_zero_iff_norm.mpr hcross1⟩, ⟨dir, mem_sphere_zero_iff_norm.mpr hdir1⟩) ∈ torusPunctured2D :=
            by dsimp [torusPunctured2D]; nlinarith [sq_nonneg ‖dir - torusBaseE0‖, hcross_dist]
          have h0 := p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus (ρ := P5.ρ_tor) (sgn := 1) P5.hlam0 P5.hlam1.le hq
            ⟨0, mem_closedBall_self zero_le_one⟩
          have heq1 : (p1bStep3_oaiTorusPinchedMapSigned P5.lam_tor P5.ρ_tor 1 (torusThickMap cross dir 0)).1 = out.1 := by
            rw [hout_eq]; dsimp only [p1bStep3_oaiTorusPinchedMapSigned]
            rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hcross1 hdir1 (by simp)]
          rwa [heq1] at h0
        refine ⟨hpt_mem, ?_, ?_, fun ζ hζ => ?_⟩
        · rw [hout_eq]; dsimp only
          rw [norm_smul, Real.norm_of_nonneg P5.hρtor_pos.le, LinearIsometryEquiv.norm_map]; nlinarith [P5.hρtor_pos, hv_lt]
        · rw [hout_eq]; dsimp only
          intro him
          have hsin0 : -(P5.ρ_tor * (amp * Real.sin (v_p 1 / 8))) = 0 := by
            simpa [euc2ToComplex_A9, rotAngle2D_torusAntiE0, Matrix.cons_val_one, mul_assoc] using him
          have hs0 : Real.sin (v_p 1 / 8) = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp (by linarith : P5.ρ_tor * (amp * Real.sin (v_p 1 / 8)) = 0)).resolve_left P5.hρtor_pos.ne')).resolve_left hamp_pos.ne'
          exact hsin8_zero hs0
        · rw [hout_eq] at hζ
          exact hpinch_cross (by simpa [TorusFactor.coordinateCircle, TorusFactor.permute] using congrArg Prod.fst hζ)
    obtain ⟨hout_pt, hout_norm, hout_im, hout_v0⟩ := hout_props
    have hs1 := P5.htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2))
      ⟨P5.hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 out.1 hout_pt),
       mem_ball_zero_iff.mpr (by linarith [P5.hρtor_eq, P5.hρ_tube0, P5.hρ0])⟩
    have hzx := T6.injective (hr₃_W ⟨s, hs, rfl⟩) hs1.2 hEq_s
    by_cases hs_far : s ∈ P5.O_band_far
    · rw [P5.hObf_eq] at hs_far; rcases hs_far with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp ((r₃.surface.sites.planeInclusion_mem_surface_iff
        (roomT_norm_gt_mem_planeChartSource r₃.surface.sites P5.hη₃_sites (by linarith [P5.hεfar_η3]))).mp hs)
      have hch := (P5.hr3_band_sub_chart z hz_lo hz_le1).2.2
      rw [hch, HandleSites.outletChart_base] at hzx
      have hgen_pt : i₂.1.2.coordinateCircle (radialDirection z) ∈ puncturedTorus :=
        axes_subset_puncturedTorus (coordinateCircle_axes i₂.1.2 (radialDirection z))
      have hwn_lt : ‖((i₂.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ < P5.ρ_tube0 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have : |i₂.1.2.signedDistance (1 - ‖z‖)| = 1 - ‖z‖ := by
          cases i₂.1.2
          · simp [TorusFactor.signedDistance, abs_of_nonneg (by linarith : 0 ≤ 1 - ‖z‖)]
          · simp only [TorusFactor.signedDistance, neg_sub]
            rw [abs_of_nonpos (by linarith : ‖z‖ - 1 ≤ 0)]; ring
        rw [this]; linarith [P5.hεfar_t0, P5.hρt0_pos]
      have hs2 := P5.htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 (i₂.1.2.coordinateCircle (radialDirection z)),
          ((i₂.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)))
        ⟨P5.hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ hgen_pt), mem_ball_zero_iff.mpr hwn_lt⟩
      have hpair := P5.e_r2.injOn hs2.1 hs1.1 (by rw [congrFun P5.he_eq2, congrFun P5.he_eq2]; exact hzx)
      have hv1_0 : v_p 1 = 0 := hout_im (by
        have hw := congrArg (fun q : r₂.surface.sites.ambientSurface × ℂ => q.2.im) hpair
        simpa using hw.symm)
      have ht_eq : out.1 = i₂.1.2.coordinateCircle (radialDirection z) :=
        (r₂.surface.sites.diffeoOn_torusInclusion i₂.1.1.2).injOn
          (puncturedTorus_subset_chart hout_pt) (puncturedTorus_subset_chart hgen_pt)
          (congrArg Prod.fst hpair).symm
      have hv0_0 : v_p 0 = 0 := hout_v0 (radialDirection z) ht_eq
      exact hvp_ne (by ext i; fin_cases i <;> assumption)
    · exact Set.disjoint_left.mp P5.hSep_r3far ⟨s, ⟨hs, hs_far⟩, rfl⟩
        (hzx ▸ ⟨(r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2),
          ⟨r₂.surface.sites.torus_mem_surface i₂.1.1.2 out.1 hout_pt,
           mem_closedBall_zero_iff.mpr (by linarith [P5.hρtor_eq, P5.hρ_r3far_lt, P5.hρ0])⟩, rfl⟩)
  exact ⟨{
    b₂' := P5.b₂', S₂' := P5.S₂', j' := P5.j', S_B := P5.S_B
    Λ_c := P5.Λ_c, ρ_tor := P5.ρ_tor, lam_tor := P5.lam_tor, α_ext := α_ext, ρ_ext := ρ_ext
    δ_B := P5.δ_B, ε_ext := ε_ext, δ_B' := δ_B'
    b_ext := b_ext, T_ext := T_ext, D_ext := D_ext
    hΛc0 := P5.hΛc0, hΛc2 := P5.hΛc2
    hρtor0 := P5.hρtor_pos, hρtor4 := hρtor4
    hlam0 := P5.hlam0, hlam1 := P5.hlam1
    hρext0 := hρext0, hρext32 := hρext32
    hδB0 := P5.hδB0, hδB8 := P5.hδB8
    hε0 := hε0, hδB'0 := hδB'0, hδB'4 := hδB'4, hεΛ := by linarith
    hText_car_clean := hText_car_clean, hText_inter_D := hText_inter_D
    hText_caps_disj_D := hText_caps_disj_D, hDext_injOn := hDext_injOn
    hDext_clean := hDext_clean, hDext_r3_to_SB := hDext_r3_to_SB
    hDext_formula := hDext_formula, hDext_hits := hDext_hits
    hSB_collar_r3 := hSB_collar_r3
    hSB_core_clean := fun u hu_lo hu_hi => hSB_core_clean_B u (by linarith) hu_hi
    huInv_open := by rw [P5.hlam_eq]; exact huInv_open
    hOff_core := hOff_core
    hText_body_disj_Kbody := hText_body_disj_Kbody
    hDext_disj_Kbody := hDext_disj_Kbody
  }⟩

end RoomTMinus

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDual_03C1B_build_roomTMinus
