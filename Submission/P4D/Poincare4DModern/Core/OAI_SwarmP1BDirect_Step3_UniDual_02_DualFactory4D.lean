import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_02A_FullAvoidLift4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_02B_DualFactoryHelpers4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03B_CoreAvoidExtTMinus4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03B_CollarAndPatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — UniDual Part 2: `baseCarrier ∪ K_caps`-Clear Stage-2 Dual Sphere Factory
(`OAI_SwarmP1BDirect_Step3_UniDual_02_DualFactory4D`)

Combines `UniDual_01` (`UniDualStage6AvoidSpec`, Mode-I & Mode-II) + `UniDual_02A`
(`p1bStep3_uniDual_lift_stage2_child_extCollar_fullAvoid`) + `RouteB_03B`
(`p1bStep3A_exterior_TMinus_coreAvoid`, `p1bStep3A_lemma18_2_split_height0_avoid_ZT`) +
`RouteB_03C1` (`p1bStep3A_Kproj_disj_r3Dual`, `p1bStep3A_polarCollar_homeo_props`) +
`Sub1E_03B` (`p1bStep3_sub1E_build_flatPatch_on_collar`) to emit the exact `Sub1E_03D1` /
`Sub1E_03D2` Stage-3 dual-sphere contract `P1BStep3Stage3DualSpheres`, **100% disjoint from ALL
`(C1.T6 m).baseCarrier ∪ K_caps`** (except the unique 4D-transverse hit on the target Stage-3 child
`(dec.r₃ i₁ i₂).surface`):

1. **`p1bStep3_uniDual_stage2_dualFactory_of_stage6Spec`**: general dual-sphere factory parametric
   over ANY Stage-6 `UniDualStage6AvoidSpec` family on `dec.h₂ i₁ i₂d`.
2. **`p1bStep3_uniDual_stage2_dualFactory_allBaseClear_of_stage6Spec`**: wraps `uniDual_baseRest`
   and foreign `H5.U m` disjointness to emit `P1BStep3Stage3DualSpheres` clearing EVERY
   `(C1.T6 m).baseCarrier` (all `m ≠ k`, plus `(C1.T6 k).baseCarrier \ T6.Φ '' r₃.surface.image`)
   AND `K_prot ∪ K_self`!
3. **`p1bStep3_uniDual_stage2_dualFactory_modeI_untwisted`**: Stage-2 Mode-I dual sphere factory
   under the sharp hypothesis `hFirstUntwisted` (necessary by `UniDual_01A`'s `4×4` matrix & `A₅`
   obstruction theorems), 100% disjoint from ALL `(C1.T6 m).baseCarrier ∪ K_prot ∪ K_self`!
4. **`p1bStep3_uniDual_stage2_dualFactory_modeII`**: 100% UNCONDITIONAL Stage-2 Mode-II dual sphere
   factory for arbitrary twisted Stage-6 `r₆` (ANY `.first`-cap twist `k ∈ ℤ`!) given embedded
   `.second`-outlet auxiliary disks `D_aux`, 100% disjoint from ALL `(C1.T6 m).baseCarrier ∪ K_prot ∪ K_self`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — `P1BStep3Stage3DualSpheres` `K_other`-Monotonicity & Helper Lemmas -/

section FactoryMonotonicity

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Monotonicity of `P1BStep3Stage3DualSpheres` in `K_other` inside `T6.Φ '' T6.W`: any `K₂` whose
intersection with `T6.Φ '' T6.W` lies inside `K₁` inherits the exact same dual-sphere packet! -/
def P1BStep3Stage3DualSpheres.mono_Kother
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {K₁ K₂ K_self : Set M} {N : ℕ}
    (DS : P1BStep3Stage3DualSpheres T6 dec i₁ i₂ K₁ K_self N)
    (hSub : K₂ ∩ T6.Φ '' T6.W ⊆ K₁) :
    P1BStep3Stage3DualSpheres T6 dec i₁ i₂ K₂ K_self N where
  b_F := DS.b_F
  F_patch := DS.F_patch
  z_patch := DS.z_patch
  b_m := DS.b_m
  Δ0 := DS.Δ0
  M0 := DS.M0
  V_seam := DS.V_seam
  x_end := DS.x_end
  r_hit := DS.r_hit
  r_z := DS.r_z
  F_inj := DS.F_inj
  F_bij := DS.F_bij
  F_range_sub := fun _y hy => ⟨(DS.F_range_sub hy).1, fun hK2 => (DS.F_range_sub hy).2 (hSub ⟨hK2, (DS.F_range_sub hy).1⟩)⟩
  z_cont := DS.z_cont
  z_inj := DS.z_inj
  z_open_img := DS.z_open_img
  z_props := DS.z_props
  sp_sub := fun q _y hy => ⟨(DS.sp_sub q hy).1, fun hbad =>
    (DS.sp_sub q hy).2 (hbad.elim (fun hK2 => Or.inl (hSub ⟨hK2, (DS.sp_sub q hy).1⟩)) Or.inr)⟩
  V_seam_props := DS.V_seam_props
  sp_pw := DS.sp_pw
  M0_inj := DS.M0_inj
  Δ_open_disj_M := DS.Δ_open_disj_M
  Δ_sign := DS.Δ_sign
  Δ_fin := DS.Δ_fin
  Δ_nt := DS.Δ_nt
  Δ_bal := DS.Δ_bal
  Δ_V_disj_r3 := DS.Δ_V_disj_r3
  M_col_disj_r3 := DS.M_col_disj_r3
  hr_hit := DS.hr_hit
  hr_z := DS.hr_z
  x_end_inj := DS.x_end_inj
  x_end_open := DS.x_end_open
  x_end_pw := DS.x_end_pw
  M_hit_eq := DS.M_hit_eq
  M_hit_transv := DS.M_hit_transv
  M_hit_uniq := DS.M_hit_uniq
  M_r3_loc := DS.M_r3_loc
  z_ball_sub := DS.z_ball_sub
  z_ball_pw := DS.z_ball_pw
  z_ball_disj_Kself := DS.z_ball_disj_Kself
  z_ball_cover := DS.z_ball_cover
  x_safe := DS.x_safe
  hx_safe_open := DS.hx_safe_open
  hx_safe_out := DS.hx_safe_out

private lemma uniDual_norm_zero_s_le_one {s : ℝ} (hs : |s| ≤ 1 / 8) :
    ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ≤ 1 := by
  have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ^ 2 = s ^ 2 := by rw [euc2_norm_sq_expand]; simp
  nlinarith only [hsq, (abs_le.mp hs).1, (abs_le.mp hs).2, norm_nonneg (WithLp.toLp 2 ![0, s] : Euc2)]

private lemma uniDual_fin_positive_radius {α : Type*} [MetricSpace α] {N : ℕ}
    (x : Fin N → α) (hx_inj : Function.Injective x) :
    ∃ r : ℝ, 0 < r ∧ Pairwise fun q₁ q₂ : Fin N => Disjoint (closedBall (x q₁) r) (closedBall (x q₂) r) := by
  classical
  let S : Finset ℝ :=
    ((Finset.univ : Finset (Fin N × Fin N)).filter fun p => p.1 ≠ p.2).image fun p => dist (x p.1) (x p.2) / 3
  let S' : Finset ℝ := insert (1 : ℝ) S
  let r : ℝ := S'.min' (Finset.insert_nonempty _ _)
  have hr_pos : 0 < r := by
    dsimp only [r]; rw [Finset.lt_min'_iff]; intro v hv
    simp only [S', S, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with rfl | ⟨⟨q₁, q₂⟩, hne, rfl⟩
    · norm_num
    · exact div_pos (dist_pos.mpr fun h => hne (hx_inj h)) (by norm_num)
  refine ⟨r, hr_pos, fun q₁ q₂ hne => Set.disjoint_left.mpr fun z hz1 hz2 => ?_⟩
  have hr_le : r ≤ dist (x q₁) (x q₂) / 3 := Finset.min'_le S' _ (by
    simp only [S', S, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨(q₁, q₂), hne, rfl⟩)
  have htri : dist (x q₁) (x q₂) ≤ dist (x q₁) z + dist z (x q₂) := dist_triangle _ _ _
  rw [dist_comm (x q₁) z] at htri
  have hd1 : dist z (x q₁) ≤ r := mem_closedBall.mp hz1
  have hd2 : dist z (x q₂) ≤ r := mem_closedBall.mp hz2
  have hpos : 0 < dist (x q₁) (x q₂) := dist_pos.mpr fun h => hne (hx_inj h)
  linarith

end FactoryMonotonicity

/-! ## Section 2 — Core Full-Support Stage-2 Dual-Sphere Factory (`P1BStep3Stage3DualSpheres`) -/

section CoreStage2DualFactory

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma uniDual_shrinkOuterCollar_subGropeRot_sub
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {d : ℕ}
    (G : SmoothModelGrope4D b (d + 1))
    {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
    {β ρ : ℝ} (hβ : |β| ≤ gropeShiftBound (d + 1)) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) :
    ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρ0 hρ32).1.carrier ⊆ G.carrier := by
  have hsub : ∀ {b' : FramedDiskBoundary M K} (H : SmoothModelGrope4D b' (d + 1)),
      (H.subGropeRot hβ hρ0 hρ32).1.carrier ⊆ H.carrier := fun H y hy => by
    rcases hy with hb | hc'
    · exact Or.inl ((H.subGropeRot hβ hρ0 hρ32).2.1 hb)
    · exact Or.inr ((H.subGropeRot hβ hρ0 hρ32).2.2.1 hc')
  intro y hy
  rcases hsub (G.shrinkOuterCollar hc0 hc).1 hy with hb | hc'
  · exact Or.inl ((G.shrinkOuterCollar hc0 hc).2.1 hb).1
  · exact Or.inr ((G.shrinkOuterCollar hc0 hc).2.2.1 ▸ hc')

/-- Intermediate opaque packet holding the Stage-2 exterior linking grope `(T_ext, D_ext)` and
Stage-3 collar geometry built by Steps 1–7, preventing kernel `whnf` blowup across the Step 8–10
contraction & flat-patch packaging. -/
private structure UniDualStage2TMinusPkg
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (K_ext K_self : Set M) where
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
  hText_car_clean : T_ext.carrier ⊆ (T6.Φ '' T6.W) \
    (((K_ext ∪ K_self) ∪ (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
      T6.Φ '' (dec.r₂ i₁).surface.image)) ∪
      S₂'.toThickened.thickening ∪ T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  hText_inter_D : T_ext.bodyCarrier ∩ Set.range D_ext.disc.framing = Set.range b_ext.map
  hText_caps_disj_D : Disjoint T_ext.capsCarrier (Set.range D_ext.disc.framing)
  hDext_injOn : InjOn D_ext.disc.framing univ
  hDext_clean : Set.range D_ext.disc.framing ⊆ (T6.Φ '' T6.W) \
    (((K_ext ∪ K_self) ∪ (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
      T6.Φ '' (dec.r₂ i₁).surface.image)) ∪
      S₂'.toThickened.thickening)
  hDext_r3_to_SB : ∀ y ∈ Set.range D_ext.disc.framing,
    y ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image → y ∈ S_B.toThickened.coreSurface
  hDext_formula : ∀ p : StandardHandle,
    D_ext.disc.framing p = S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext (extAffMerid (handleToEuc4 p)))
  hDext_hits : ∀ (s : ℝ) (hs : |s| ≤ 1 / 8),
    let sC : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (uniDual_norm_zero_s_le_one hs)⟩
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
    S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W) \
      ((K_ext ∪ K_self) ∪ (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
        T6.Φ '' (dec.r₂ i₁).surface.image))
  huInv_open : ∀ O : Set Euc2, IsOpen O → (∀ u ∈ O, 1 - δ_B / 4 < ‖u‖ ∧ ‖u‖ < 1) →
    IsOpen ((fun u : Euc2 =>
      if hu : ‖u‖ = 0 then (0 : ℂ) else
      let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)), inv_mul_cancel₀ hu]
      (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val) '' O)

private lemma uniDual_openCapsCarrier_subset_capsCarrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} :
    ∀ {d : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b d),
      SmoothModelGrope4D.openCapsCarrier G ⊆ SmoothModelGrope4D.capsCarrier G
  | 0, _, _ => image_subset_range _ _
  | _ + 1, _, G => union_subset_union
      (iUnion_mono fun j => uniDual_openCapsCarrier_subset_capsCarrier (G.childA j))
      (iUnion_mono fun j => uniDual_openCapsCarrier_subset_capsCarrier (G.childB j))

private lemma uniDual_norm_gt_mem_remainingPlane (C : HandleSites) {η : ℝ}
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

private lemma uniDual_norm_gt_mem_planeChartSource (C : HandleSites) {η : ℝ}
    (hη_sites : ∀ p ∈ C.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    {z : ℂ} (hz : 1 - η < ‖z‖) :
    z ∈ C.planeChartSource := by
  rw [HandleSites.planeChartSource]
  exact uniDual_norm_gt_mem_remainingPlane C hη_sites hz (by norm_num)

private lemma uniDual_norm_gt_mem_puncturedDisk (C : HandleSites) {η : ℝ}
    (hη_sites : ∀ p ∈ C.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    {z : ℂ} (hz : 1 - η < ‖z‖) (hz1 : ‖z‖ ≤ 1) :
    z ∈ C.puncturedDisk := by
  refine ⟨mem_closedUnitDisk_iff.mpr hz1, ?_⟩
  rw [HandleSites.puncturedPlane, C.remainingPlane_iff]
  intro p hp hmem
  exact C.remainingPlane_iff.mp (uniDual_norm_gt_mem_remainingPlane C hη_sites hz (by norm_num))
    p hp (closedDisk_mem.mpr (mem_ball_zero_iff.mp hmem).le)

private lemma uniDual_exists_pos_lt_list : ∀ (L : List ℝ), (∀ x ∈ L, 0 < x) →
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ L, r < x
  | [], _ => ⟨1, zero_lt_one, fun _ h => (List.not_mem_nil h).elim⟩
  | a :: t, hL => by
      have ha : 0 < a := hL a List.mem_cons_self
      obtain ⟨r, hr0, hrt⟩ := uniDual_exists_pos_lt_list t fun x hx => hL x (List.mem_cons_of_mem a hx)
      refine ⟨min (a / 2) r, lt_min (half_pos ha) hr0, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha)
      · exact lt_of_le_of_lt (min_le_right _ _) (hrt x hxt)

private lemma uniDual_extRadUnitProj_mem_torusPunctured2D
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
private lemma uniDual_Kproj_disj_r3Dual_of_torEq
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
  · refine hraw.mono_right ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw, (hS2'_tor_eq w).symm⟩
  · refine hraw.mono_right ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw, (hS2'_tor_eq w).symm⟩

private lemma uniDual_stage2_zcore_disj_proj
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (_hr₂_W : (dec.r₂ i₁).surface.image ⊆ T6.W)
    (hh2d_W : (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ⊆ T6.W)
    {e_r2 : OpenPartialHomeomorph ((dec.r₂ i₁).surface.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf2 : Set (dec.r₂ i₁).surface.sites.ambientSurface}
    {ρ_tube0 ρ_base ρ_tor lam_tor ρ_hdin ε_gd η₃d α_ext ρ_ext : ℝ}
    (he_eq2 : ⇑e_r2 = (dec.r₂ i₁).surface.chart)
    (hsurf2_sub : (dec.r₂ i₁).surface.sites.surface ⊆ U_surf2)
    (hρt0_pos : 0 < ρ_tube0)
    (htube2_sub : U_surf2 ×ˢ ball (0 : ℂ) ρ_tube0 ⊆ e_r2.source ∩ (dec.r₂ i₁).surface.chart ⁻¹' T6.W)
    (hρ_tube0 : ρ_base < ρ_tube0 / 2)
    (hρ_hdin_lt : ρ_base < ρ_hdin)
    (hρtor_pos : 0 < ρ_tor) (hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hρtor_eq : ρ_tor = ρ_base / 8)
    (hlam0 : 0 < lam_tor) (hlam1 : lam_tor < 1)
    (hlam_eq : lam_tor = 2 * Real.pi * ρ_tor)
    (hαext0 : 0 < α_ext) (hαext16 : α_ext ≤ 1 / 16)
    (hρext0 : 0 < ρ_ext) (hρext_sin : ρ_ext ≤ Real.sin α_ext / 8) (hρext32 : ρ_ext ≤ 1 / 32)
    (hη₃d_sites : ∀ p ∈ (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).surface.sites.sites,
      ‖p.center‖ + 2 * p.radius < 1 - η₃d)
    {V_gd : Set complexTwoSpace}
    (hVgd_eq : ∀ w ∈ V_gd, (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).attachingBoundary.chart w =
      ((dec.r₂ i₁).outletCircle (p1bStep3_dualStage2Outlet dec i₂)).chart w)
    (hVgd_thick : Metric.thickening ε_gd attachingCircle ⊆ V_gd)
    (hOut2_eq : ((dec.r₂ i₁).outletCircle (p1bStep3_dualStage2Outlet dec i₂)).chart =
      (dec.r₂ i₁).surface.chart ∘ (dec.r₂ i₁).surface.sites.outletChart i₂.1.1.1 (p1bStep3_swapFactor i₂.1.2) 1)
    {K_hd_in : Set complexTwoSpace}
    (hKhdin_split : ∀ x ∈ (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support,
      x ∈ K_hd_in ∨ ∃ z : ℂ, 1 - min (min (ε_gd / 2) (η₃d / 2)) (ρ_tube0 / 2) < ‖z‖ ∧ ‖z‖ ≤ 1 ∧
        x = (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).attachingBoundary.chart (z, 0))
    (hSep_hdin : Disjoint K_hd_in ((dec.r₂ i₁).surface.chart ''
      ((dec.r₂ i₁).surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_hdin))))
    {b₂ b₂' : FramedDiskBoundary M OG.obstacleWExt}
    (S₂ : SmoothModelSurfaceStage4D b₂) (S₂' : SmoothModelSurfaceStage4D b₂')
    (j : Fin S₂.toThickened.genus) (j' : Fin S₂'.toThickened.genus)
    (hS2'_thick : S₂'.toThickened.thickening = S₂.toThickened.thickening)
    (hS2_tube : S₂.toThickened.thickening ⊆ T6.Φ '' ((dec.r₂ i₁).surface.chart ''
      ((dec.r₂ i₁).surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))))
    (hS2_torEq : ∀ z : Euc4, S₂.torusMap j z = T6.Φ ((dec.r₂ i₁).surface.chart
      (Prod.map ((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1) id
        (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 z))))
    (hS2'_tor_eq : ∀ z : Euc4, S₂'.torusMap j' z =
      match i₂.1.2 with | .first => S₂.torusMap j (p1bStep3A_torusSwapInv z) | .second => S₂.torusMap j z) :
    Disjoint (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪ T6.Φ '' (dec.r₂ i₁).surface.image)
      (S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  let r₂ := dec.r₂ i₁
  let r₃d := dec.r₃ i₁ i₂d
  have hKproj_sub_S2 : S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆ S₂.toThickened.thickening := by
    rintro _ ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    rw [← hS2'_thick, S₂'.thickening_eq]; right; refine mem_iUnion.mpr ⟨j', _, ?_, rfl⟩
    rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hαext0 hαext16 hρext0 hρext_sin h1 h2 h3]
    let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
    let θ : BoundaryS1 := ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)])⟩
    let φ_a : ℝ := (1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α_ext + ρ_ext * v 1)
    let φ : BoundaryS1 := ⟨rotAngle2D φ_a torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let wv : ClosedD2 := ⟨rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ_ext * v 0) torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    exact ⟨((θ, φ), wv), ⟨uniDual_extRadUnitProj_mem_torusPunctured2D hαext0 hαext16 hρext0 hρext32 h1 h2 h3, trivial⟩, rfl⟩
  have hRdual_split : ∀ y ∈ T6.Φ '' r₃d.surface.image,
      y ∉ S₂.toThickened.thickening ∨
      ∃ z_d : ℂ, 1 - ρ_tube0 < ‖z_d‖ ∧ ‖z_d‖ ≤ 1 ∧
        y = T6.Φ (r₂.surface.chart (r₂.surface.sites.outletChart i₂.1.1.1 (p1bStep3_swapFactor i₂.1.2) 1 (z_d, 0))) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxb : x ∈ (dec.h₂ i₁ i₂d).support := by
      rw [dec.eq₃ i₁ i₂d]; exact Tower.stage _ (r₃d.body hx)
    rcases hKhdin_split x hxb with hIn | ⟨z_d, hlo, hhi, hEq⟩
    · left; intro hyS
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_hdin)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS2_tube hyS with ⟨z', hz', hEq'⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hzx := T6.injective (hh2d_W hxb) hz'W hEq'.symm
      exact Set.disjoint_left.mp hSep_hdin hIn (hzx ▸ hsub hz')
    · right
      have h1 : 1 - ε_gd / 2 < ‖z_d‖ := by
        linarith [min_le_left (ε_gd / 2) (η₃d / 2), min_le_left (min (ε_gd / 2) (η₃d / 2)) (ρ_tube0 / 2)]
      have h2 : 1 - ρ_tube0 < ‖z_d‖ := by linarith [min_le_right (min (ε_gd / 2) (η₃d / 2)) (ρ_tube0 / 2)]
      have hrad1 : ‖(radialDirection z_d).val‖ = 1 := unitSphere.unit _
      have hz_V : (z_d, (0 : ℂ)) ∈ V_gd := hVgd_thick (Metric.mem_thickening_iff.mpr
        ⟨((radialDirection z_d).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
          have hsub : z_d - (radialDirection z_d).val = (‖z_d‖ - 1) • (radialDirection z_d).val := by
            rw [sub_smul, one_smul, scale_radialDirection z_d]
          rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
          linarith⟩)
      have hEq2 := hVgd_eq (z_d, 0) hz_V
      rw [hOut2_eq] at hEq2
      exact ⟨z_d, h2, hhi, by rw [hEq, hEq2]; rfl⟩
  have hKproj_r3d := uniDual_Kproj_disj_r3Dual_of_torEq r₂.surface r₃d.surface T6.injective
    he_eq2 hsurf2_sub htube2_sub i₂.1.1 i₂.1.2 S₂ S₂' j j' hρtor_pos hρtor_le
    (by linarith) (fun z => by rw [hS2_torEq z, hlam_eq]) hS2'_tor_eq hRdual_split
    hαext0 hαext16 hρext0 hρext_sin
  refine Disjoint.union_left ?_ ?_
  · rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hyP
    rcases hKhdin_split x hx with hIn | ⟨z_d, hlo, hhi, hEq⟩
    · have hyS := hKproj_sub_S2 hyP
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_hdin)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS2_tube hyS with ⟨z', hz', hEq'⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hzx := T6.injective (hh2d_W hx) hz'W hEq'.symm
      exact Set.disjoint_left.mp hSep_hdin hIn (hzx ▸ hsub hz')
    · have hx_r3d : x ∈ r₃d.surface.image := by
        have h1 : 1 - η₃d / 2 < ‖z_d‖ := by
          have hle : min (min (ε_gd / 2) (η₃d / 2)) (ρ_tube0 / 2) ≤ η₃d / 2 :=
            (min_le_left _ _).trans (min_le_right _ _)
          linarith
        have hz_pd : z_d ∈ r₃d.surface.sites.puncturedDisk :=
          uniDual_norm_gt_mem_puncturedDisk r₃d.surface.sites hη₃d_sites (by linarith) hhi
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
      uniDual_extRadUnitProj_mem_torusPunctured2D hαext0 hαext16 hρext0 hρext32 h1 h2 h3
    have hS2_eq : ∃ (t : twoTorus) (wc : ℂ), t ∈ puncturedTorus ∧ ‖wc‖ = ρ_tor ∧
        S₂'.torusMap j' (torusThickMap θ φ wv) = T6.Φ (r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 t, wc)) := by
      rw [hS2'_tor_eq]
      cases hf : i₂.1.2
      · simp only
        rw [p1bStep3A_torusSwapInv_torusThickMap hθ1 hφ1 (by linarith), hS2_torEq]
        let wv' : ClosedD2 := ⟨-wv, mem_closedBall_zero_iff.mpr (by rw [norm_neg]; exact hwv1.le)⟩
        have hwv'1 : ‖wv'.1‖ = 1 := by dsimp [wv']; rw [norm_neg]; exact hwv1
        have hq' : (⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩, ⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩) ∈ torusPunctured2D := by
          change (1 / 16 : ℝ) ≤ ‖φ - torusBaseE0‖ ^ 2 + ‖θ - torusBaseE0‖ ^ 2
          change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 at hq_pt; linarith
        refine ⟨(p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap φ θ wv'.1)).1,
          (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap φ θ wv'.1)).2,
          p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1.le hq' wv', ?_, rfl⟩
        dsimp only [p1bStep3_oaiTorusPinchedMapSigned]
        rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hφ1 hθ1 hwv'1.le]
        simp only [p1bStep3_normalSign, one_mul, Complex.eta]
        rw [norm_smul, Real.norm_of_nonneg hρtor_pos.le, LinearIsometryEquiv.norm_map, hwv'1, mul_one]
      · simp only
        rw [hS2_torEq]
        refine ⟨(p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap θ φ wv)).1,
          (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap θ φ wv)).2,
          p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1.le hq_pt ⟨wv, mem_closedBall_zero_iff.mpr hwv1.le⟩, ?_, rfl⟩
        dsimp only [p1bStep3_oaiTorusPinchedMapSigned]
        rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hθ1 hφ1 hwv1.le]
        simp only [p1bStep3_normalSign, one_mul, Complex.eta]
        rw [norm_smul, Real.norm_of_nonneg hρtor_pos.le, LinearIsometryEquiv.norm_map, hwv1, mul_one]
    obtain ⟨t, wc, ht, hwc_norm, htor_eq⟩ := hS2_eq
    rw [htor_eq] at hEq
    have hs1 := htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 t, wc))
      ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht),
       mem_ball_zero_iff.mpr (by rw [hwc_norm]; linarith)⟩
    have hs2 := htube2_sub (a := (s, 0)) ⟨hsurf2_sub hs, mem_ball_self hρt0_pos⟩
    have h1 := T6.injective hs1.2 hs2.2 hEq
    have h2 := e_r2.injOn hs1.1 hs2.1 (by rw [congrFun he_eq2, congrFun he_eq2]; exact h1)
    have hw0 : wc = 0 := congrArg Prod.snd h2
    rw [hw0, norm_zero] at hwc_norm; linarith

/-- The rotated copies of a shrunken grope avoid `S`. Stated for an arbitrary grope, so that the kernel does not have to
compare the copies again for every package that has this as a field. -/
def UniDualRotAvoid {obs : Set M} {b : FramedDiskBoundary M obs} (G : SmoothModelGrope4D b 3) (S : Set M) : Prop :=
  ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
    {β ρ_s : ℝ} (_hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3)
    (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
    have hρ32 : ρ_s ≤ 1 / 32 := by
      have h1 : |Real.sin β| ≤ 1 / 200 := Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 3))
      linarith
    Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier S

/-- The same for one fixed width of the copies. -/
def UniDualRotAvoidAt {obs : Set M} {b : FramedDiskBoundary M obs} (G : SmoothModelGrope4D b 3) (S : Set M)
    {ρ_ext : ℝ} (hρext0 : 0 < ρ_ext) : Prop :=
  ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
    {β : ℝ} (_hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3)
    (hρs : ρ_ext ≤ |Real.sin β| / 8),
    have hρ32 : ρ_ext ≤ 1 / 32 := by
      have h1 : |Real.sin β| ≤ 1 / 200 := Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 3))
      linarith
    Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).1.carrier S

private structure UniDualStage2PreExtPkg
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (K_ext K_self : Set M) where
  b₂' : FramedDiskBoundary M OG.obstacleWExt
  S₂' : SmoothModelSurfaceStage4D b₂'
  j' : Fin S₂'.toThickened.genus
  G_A : SmoothModelGrope4D (S₂'.toThickened.basisA j') 3
  S_B : SmoothModelSurfaceStage4D (S₂'.toThickened.basisB j')
  Λ_c : ℝ
  ρ_tor : ℝ
  lam_tor : ℝ
  δ_A : ℝ
  δ_B : ℝ
  α_ext : ℝ
  ρ_ext : ℝ
  R3_in : Set M
  hΛc0 : 0 < Λ_c
  hΛc2 : Λ_c ≤ 1 / 2
  hρtor0 : 0 < ρ_tor
  hρtor4 : ρ_tor < 1 / 4
  hlam0 : 0 < lam_tor
  hlam1 : lam_tor < 1
  hδA0 : 0 < δ_A
  hδA8 : δ_A ≤ 1 / 8
  hδB0 : 0 < δ_B
  hδB8 : δ_B ≤ 1 / 8
  hαext0 : 0 < α_ext
  hαext_le : α_ext ≤ gropeShiftBound 3
  hρext0 : 0 < ρ_ext
  hρext_sin : ρ_ext ≤ Real.sin α_ext / 8
  hρext32 : ρ_ext ≤ 1 / 32
  hR3in_cl : IsClosed R3_in
  hR3in_disj_tor : Disjoint R3_in (S₂'.torusMap j' '' modelPuncturedTorus4D)
  hr3_partition : T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
    R3_in ∪ S₂'.toThickened.thickening ∪ S_B.toThickened.coreSurface
  hS2'_W : S₂'.toThickened.thickening ⊆ T6.Φ '' T6.W
  hS2'_tor_nK : Disjoint (K_ext ∪ K_self) (S₂'.torusMap j' '' modelPuncturedTorus4D)
  hGA_col : ∀ p : StandardHandle, 1 - δ_A / 4 ≤ ‖(p.1 : Euc2)‖ →
    G_A.stage.baseMap (handleToEuc4 p) =
      S₂'.torusMap j' (extBasisModel4D false (collarLinMap Λ_c (handleToEuc4 p)))
  hSB_col : ∀ p : StandardHandle, 1 - δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
    S_B.baseMap (handleToEuc4 p) =
      S₂'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (handleToEuc4 p)))
  hGA_W : G_A.bodyCarrier ⊆ T6.Φ '' T6.W
  hGA_caps_W : G_A.capsCarrier ⊆ T6.Φ '' T6.W
  hGA_car_nK : Disjoint G_A.carrier (K_ext ∪ K_self)
  hGA_inter_S2 : G_A.bodyCarrier ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisA j').map
  hSB_inter_S2 : S_B.toThickened.thickening ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisB j').map
  hGA_disj_SB : Disjoint G_A.bodyCarrier S_B.toThickened.thickening
  hGA_caps_disj_S2 : Disjoint G_A.capsCarrier S₂'.toThickened.thickening
  hGA_openCaps_disj : Disjoint G_A.openCapsCarrier (S₂'.toThickened.thickening ∪ G_A.bodyCarrier)
  hGA_car_disj_r3 : Disjoint G_A.carrier (T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  hZcore_disj_proj : Disjoint
    (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪ T6.Φ '' (dec.r₂ i₁).surface.image)
    (S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
  hZcore_rot_disj : UniDualRotAvoidAt G_A
    (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪ T6.Φ '' (dec.r₂ i₁).surface.image) hρext0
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
  hSB_core_clean_B : ∀ u : Euc2, 1 - δ_B / 4 ≤ ‖u‖ → ‖u‖ < 1 →
    S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W) \
      ((K_ext ∪ K_self) ∪ (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
        T6.Φ '' (dec.r₂ i₁).surface.image))
  huInv_open : ∀ O : Set Euc2, IsOpen O → (∀ u ∈ O, 1 - δ_B / 4 < ‖u‖ ∧ ‖u‖ < 1) →
    IsOpen ((fun u : Euc2 =>
      if hu : ‖u‖ = 0 then (0 : ℂ) else
      let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)), inv_mul_cancel₀ hu]
      (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val) '' O)

/-- Intermediate Step 1–5 package (splits `uniDual_stage2_build_preExt` cleanly for fast kernel checks). -/
private structure UniDualStage2Step5Pkg
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (K_ext K_self : Set M) where
  b₂ : FramedDiskBoundary M OG.obstacleWExt
  S₂ : SmoothModelSurfaceStage4D b₂
  j : Fin S₂.toThickened.genus
  b₂' : FramedDiskBoundary M OG.obstacleWExt
  S₂' : SmoothModelSurfaceStage4D b₂'
  j' : Fin S₂'.toThickened.genus
  G_A : SmoothModelGrope4D (S₂'.toThickened.basisA j') 3
  S_B : SmoothModelSurfaceStage4D (S₂'.toThickened.basisB j')
  e_r2 : OpenPartialHomeomorph ((dec.r₂ i₁).surface.sites.ambientSurface × ℂ) complexTwoSpace
  U_surf2 : Set (dec.r₂ i₁).surface.sites.ambientSurface
  O_band_far : Set (dec.r₃ i₁ i₂).surface.sites.ambientSurface
  V_gd : Set complexTwoSpace
  K_hd_in : Set complexTwoSpace
  ρ_tube0 : ℝ
  ρ_base : ℝ
  ρ_tor : ℝ
  lam_tor : ℝ
  Λ_c : ℝ
  δ_A : ℝ
  δ_B : ℝ
  ρ_tube2 : ℝ
  ρ_nK : ℝ
  ρ_r3far : ℝ
  ρ_hdin : ℝ
  ε_far : ℝ
  ε_gd : ℝ
  η₃ : ℝ
  η₃d : ℝ
  he_eq2 : (e_r2 : (dec.r₂ i₁).surface.sites.ambientSurface × ℂ → complexTwoSpace) = (dec.r₂ i₁).surface.chart
  hsurf2_sub : (dec.r₂ i₁).surface.sites.surface ⊆ U_surf2
  hρt0_pos : 0 < ρ_tube0
  htube2_sub : U_surf2 ×ˢ ball (0 : ℂ) ρ_tube0 ⊆ e_r2.source ∩ (dec.r₂ i₁).surface.chart ⁻¹' T6.W
  hρ0 : 0 < ρ_base
  hρ_tube2 : ρ_base < ρ_tube2 / 2
  hρ_tube0 : ρ_base < ρ_tube0 / 2
  hρ_nK : ρ_base < ρ_nK / 2
  hρ_r3far_lt : ρ_base < ρ_r3far
  hρ_hdin_lt : ρ_base < ρ_hdin
  hρ_far_lt : ρ_base < 2 * ε_far
  hρtor_pos : 0 < ρ_tor
  hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi)
  hρtor_eq : ρ_tor = ρ_base / 8
  hlam0 : 0 < lam_tor
  hlam1 : lam_tor < 1
  hlam_eq : lam_tor = 2 * Real.pi * ρ_tor
  hΛc0 : 0 < Λ_c
  hΛc2 : Λ_c ≤ 1 / 2
  hδA0 : 0 < δ_A
  hδA8 : δ_A ≤ 1 / 8
  hδB0 : 0 < δ_B
  hδB8 : δ_B ≤ 1 / 8
  hεfar_pos : 0 < ε_far
  hεfar_η3 : ε_far ≤ η₃ / 2
  hεfar_t2 : ε_far ≤ ρ_tube2 / 2
  hεgd_pos : 0 < ε_gd
  hη₃_sites : ∀ p ∈ (dec.r₃ i₁ i₂).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₃
  hη₃d_sites : ∀ p ∈ (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₃d
  hS2_W : S₂.toThickened.thickening ⊆ T6.Φ '' T6.W
  hS2_tube : S₂.toThickened.thickening ⊆ T6.Φ '' ((dec.r₂ i₁).surface.chart ''
    ((dec.r₂ i₁).surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)))
  hS2_torNorm : ∀ (t : twoTorus) (w : ℂ), t ∈ puncturedTorus →
    T6.Φ ((dec.r₂ i₁).surface.chart ((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 t, w)) ∈ S₂.toThickened.thickening →
    ‖w‖ < ρ_tube2 → ‖w‖ ≤ ρ_tor
  hS2_torEq : ∀ z : Euc4, S₂.torusMap j z = T6.Φ ((dec.r₂ i₁).surface.chart
    (Prod.map ((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1) id
      (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 z)))
  hS2'_thick : S₂'.toThickened.thickening = S₂.toThickened.thickening
  hS2'_tor_ext : ∀ (side : Bool) (z : Euc4), 0 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 2 →
    S₂'.torusMap j' (extBasisModel4D side z) =
      S₂.torusMap j (extBasisModel4D (match i₂.1.2 with | .first => !side | .second => side) z)
  hS2'_tor_eq : ∀ z : Euc4, S₂'.torusMap j' z =
    match i₂.1.2 with | .first => S₂.torusMap j (p1bStep3A_torusSwapInv z) | .second => S₂.torusMap j z
  hS2'_tor_nK : Disjoint (K_ext ∪ K_self) (S₂'.torusMap j' '' modelPuncturedTorus4D)
  hGA_col : ∀ p : StandardHandle, 1 - δ_A / 4 ≤ ‖(p.1 : Euc2)‖ →
    G_A.stage.baseMap (handleToEuc4 p) =
      S₂'.torusMap j' (extBasisModel4D false (collarLinMap Λ_c (handleToEuc4 p)))
  hSB_col : ∀ p : StandardHandle, 1 - δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
    S_B.baseMap (handleToEuc4 p) =
      S₂'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (handleToEuc4 p)))
  hGA_W : G_A.bodyCarrier ⊆ T6.Φ '' T6.W
  hGA_caps_W : G_A.capsCarrier ⊆ T6.Φ '' T6.W
  hGA_car_nK : Disjoint G_A.carrier (K_ext ∪ K_self)
  hGA_inter_S2 : G_A.bodyCarrier ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisA j').map
  hSB_inter_S2 : S_B.toThickened.thickening ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisB j').map
  hGA_disj_SB : Disjoint G_A.bodyCarrier S_B.toThickened.thickening
  hGA_caps_disj_S2 : Disjoint G_A.capsCarrier S₂'.toThickened.thickening
  hGA_openCaps_disj : Disjoint G_A.openCapsCarrier (S₂'.toThickened.thickening ∪ G_A.bodyCarrier)
  hGA_car_disj_r3 : Disjoint G_A.carrier (T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  hGA_car_disj_r2 : Disjoint G_A.carrier (T6.Φ '' (dec.r₂ i₁).surface.image)
  hGA_rot_avoid : UniDualRotAvoid G_A
    (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪ (K_ext ∪ K_self))
  hr3_band_sub_chart : ∀ z : ℂ, 1 - ε_far < ‖z‖ → ‖z‖ ≤ 1 →
    z ∈ (dec.r₃ i₁ i₂).surface.sites.puncturedDisk ∧
    (‖z‖ < 1 → z ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2)) ∧
    (dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion z) =
      (dec.r₂ i₁).surface.chart ((dec.r₂ i₁).surface.sites.outletChart i₂.1.1.1 i₂.1.2 1 (z, 0))
  hObf_eq : O_band_far = (dec.r₃ i₁ i₂).surface.sites.planeInclusion '' {z : ℂ | 1 - ε_far < ‖z‖ ∧ ‖z‖ < 1 + ε_far}
  hSep_r3far : Disjoint ((dec.r₃ i₁ i₂).surface.parametrization '' ((dec.r₃ i₁ i₂).surface.sites.surface \ O_band_far))
    ((dec.r₂ i₁).surface.chart '' ((dec.r₂ i₁).surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_r3far)))
  hVgd_eq : ∀ w ∈ V_gd, (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).attachingBoundary.chart w =
    ((dec.r₂ i₁).outletCircle (p1bStep3_dualStage2Outlet dec i₂)).chart w
  hVgd_thick : Metric.thickening ε_gd attachingCircle ⊆ V_gd
  hOut2d_eq : ((dec.r₂ i₁).outletCircle (p1bStep3_dualStage2Outlet dec i₂)).chart =
    (dec.r₂ i₁).surface.chart ∘ (dec.r₂ i₁).surface.sites.outletChart i₂.1.1.1 (p1bStep3_swapFactor i₂.1.2) 1
  hKhdin_split : ∀ x ∈ (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support,
    x ∈ K_hd_in ∨ ∃ z : ℂ, 1 - min (min (ε_gd / 2) (η₃d / 2)) (ρ_tube0 / 2) < ‖z‖ ∧ ‖z‖ ≤ 1 ∧
      x = (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).attachingBoundary.chart (z, 0)
  hSep_hdin : Disjoint K_hd_in ((dec.r₂ i₁).surface.chart ''
    ((dec.r₂ i₁).surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_hdin)))
  hρnK_sub : (dec.r₂ i₁).surface.chart ''
    (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ closedBall (0 : ℂ) ρ_nK) ⊆
    T6.W ∩ T6.Φ ⁻¹' (K_ext ∪ K_self)ᶜ

omit [SecondCountableTopology M] in
private theorem uniDual_swapAB_for_factor
    {obs : Set M} {b₂ : FramedDiskBoundary M obs}
    (S₂ : SmoothModelSurfaceStage4D b₂) (j : Fin S₂.toThickened.genus) (f : TorusFactor) :
    ∃ (b₂' : FramedDiskBoundary M obs) (S₂' : SmoothModelSurfaceStage4D b₂')
      (j' : Fin S₂'.toThickened.genus),
      S₂'.toThickened.thickening = S₂.toThickened.thickening ∧
      S₂'.torusMap j' '' modelPuncturedTorus4D = S₂.torusMap j '' modelPuncturedTorus4D ∧
      (∀ p : attachingRegion, (S₂'.toThickened.basisA j').map p =
        match f with | .first => (S₂.toThickened.basisB j).map p | .second => (S₂.toThickened.basisA j).map p) ∧
      (∀ p : attachingRegion, (S₂'.toThickened.basisB j').map p =
        match f with | .first => (S₂.toThickened.basisA j).map p | .second => (S₂.toThickened.basisB j).map p) ∧
      (∀ (side : Bool) (z : Euc4), 0 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 2 →
        S₂'.torusMap j' (extBasisModel4D side z) =
          S₂.torusMap j (extBasisModel4D (match f with | .first => !side | .second => side) z)) ∧
      (∀ z : Euc4, S₂'.torusMap j' z =
        match f with | .first => S₂.torusMap j (p1bStep3A_torusSwapInv z) | .second => S₂.torusMap j z) := by
  cases f
  · refine ⟨b₂.p1bStep3A_negV, S₂.p1bStep3A_swapAB, j, rfl, ?_, fun _ => rfl, fun _ => rfl,
      fun side z h1 h2 => S₂.p1bStep3A_swapAB_torusMap_extBasis j side h1 h2, fun _ => rfl⟩
    change (S₂.torusMap j ∘ p1bStep3A_torusSwapInv) '' modelPuncturedTorus4D = _
    rw [Set.image_comp, p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D]
  · exact ⟨b₂, S₂, j, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩

private lemma uniDual_stage2_r3_far_sep
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible)
    (hr₂_W : (dec.r₂ i₁).surface.image ⊆ T6.W)
    {V_gs : Set complexTwoSpace} {ε_gs η₃ ρ_tube2 : ℝ}
    (hεgs_pos : 0 < ε_gs) (hη₃_pos : 0 < η₃) (hρtube2_pos : 0 < ρ_tube2)
    (hη₃_sites : ∀ p ∈ (dec.r₃ i₁ i₂).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₃)
    (hVgs_eq : ∀ w ∈ V_gs, (dec.r₃ i₁ i₂).surface.attachingBoundary.chart w =
      ((dec.r₂ i₁).outletCircle i₂).chart w)
    (hVgs_thick : Metric.thickening ε_gs attachingCircle ⊆ V_gs) :
    ∃ (ε_far ρ_r3far : ℝ) (O_band_far : Set (dec.r₃ i₁ i₂).surface.sites.ambientSurface),
      0 < ε_far ∧ ε_far ≤ ε_gs / 2 ∧ ε_far ≤ η₃ / 2 ∧ ε_far ≤ ρ_tube2 / 2 ∧ ε_far ≤ 1 / 4 ∧
      0 < ρ_r3far ∧
      O_band_far = (dec.r₃ i₁ i₂).surface.sites.planeInclusion '' {z : ℂ | 1 - ε_far < ‖z‖ ∧ ‖z‖ < 1 + ε_far} ∧
      (∀ z : ℂ, 1 - ε_far < ‖z‖ → ‖z‖ ≤ 1 →
        z ∈ (dec.r₃ i₁ i₂).surface.sites.puncturedDisk ∧
        (‖z‖ < 1 → z ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2)) ∧
        (dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion z) =
          (dec.r₂ i₁).surface.chart ((dec.r₂ i₁).surface.sites.outletChart i₂.1.1.1 i₂.1.2 1 (z, 0))) ∧
      Disjoint ((dec.r₃ i₁ i₂).surface.parametrization '' ((dec.r₃ i₁ i₂).surface.sites.surface \ O_band_far))
        ((dec.r₂ i₁).surface.chart '' ((dec.r₂ i₁).surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_r3far))) := by
  let r₂ := dec.r₂ i₁; let r₃ := dec.r₃ i₁ i₂
  let ε_far : ℝ := min (ε_gs / 2) (min (η₃ / 2) (min (ρ_tube2 / 2) (1 / 4)))
  have hεfar_pos : 0 < ε_far := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hεfar_gs : ε_far ≤ ε_gs / 2 := min_le_left _ _
  have hεfar_η3 : ε_far ≤ η₃ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεfar_t2 : ε_far ≤ ρ_tube2 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεfar_4 : ε_far ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr3_band_sub_chart : ∀ z : ℂ, 1 - ε_far < ‖z‖ → ‖z‖ ≤ 1 →
      z ∈ r₃.surface.sites.puncturedDisk ∧
      (‖z‖ < 1 → z ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2)) ∧
      r₃.surface.parametrization (r₃.surface.sites.planeInclusion z) =
        r₂.surface.chart (r₂.surface.sites.outletChart i₂.1.1.1 i₂.1.2 1 (z, 0)) := by
    intro z hz_lo hz_hi
    have hz_rem : ∀ (rad : ℝ), rad ≤ 2 → z ∈ r₃.surface.sites.remainingPlane (closedDisk rad) :=
      fun rad hrad => uniDual_norm_gt_mem_remainingPlane r₃.surface.sites hη₃_sites (by linarith) hrad
    have hz_pd : z ∈ r₃.surface.sites.puncturedDisk :=
      uniDual_norm_gt_mem_puncturedDisk r₃.surface.sites hη₃_sites (by linarith) hz_hi
    refine ⟨hz_pd, fun hlt => ⟨mem_ball_zero_iff.mpr hlt, hz_rem 2 le_rfl⟩, ?_⟩
    have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
    have hz_V : (z, (0 : ℂ)) ∈ V_gs := hVgs_thick (Metric.mem_thickening_iff.mpr
      ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
          rw [sub_smul, one_smul, scale_radialDirection z]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
        linarith⟩)
    have hEq := hVgs_eq (z, 0) hz_V
    rw [TowerStage.outletCircle, r₂.surface.outgoingBoundary_eq i₂.1, r₂.freeFactorUntwisted i₂.1 i₂.2] at hEq
    exact hEq
  let O_band_far : Set r₃.surface.sites.ambientSurface :=
    r₃.surface.sites.planeInclusion '' {z : ℂ | 1 - ε_far < ‖z‖ ∧ ‖z‖ < 1 + ε_far}
  have hObf_open : IsOpen O_band_far := by
    have hsub_ch : {z : ℂ | 1 - ε_far < ‖z‖ ∧ ‖z‖ < 1 + ε_far} ⊆ r₃.surface.sites.planeChartSource :=
      fun _ ⟨hz_lo, _⟩ => uniDual_norm_gt_mem_planeChartSource r₃.surface.sites hη₃_sites (by linarith)
    exact (r₃.surface.sites.diffeoOn_planeInclusion.mono hsub_ch).image
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  let R3_far_c : Set complexTwoSpace := r₃.surface.parametrization '' (r₃.surface.sites.surface \ O_band_far)
  have hR3far_cpt : IsCompact R3_far_c :=
    (r₃.surface.sites.isCompact_surface.diff hObf_open).image_of_continuousOn
      (r₃.surface.continuousOn_parametrization.mono sdiff_subset)
  have hR3far_disj_r2 : Disjoint R3_far_c r₂.surface.image := by
    rw [Set.disjoint_left]; rintro _ ⟨x, ⟨hx_s, hx_nO⟩, rfl⟩ hy2
    have hy_int : r₃.surface.parametrization x ∈ (dec.h₂ i₁ i₂).interiorSupport := by
      refine ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body ⟨x, hx_s, rfl⟩), fun hb => ?_⟩
      rw [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at hb
      rcases hb with ⟨w, hw, hEq⟩; rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
      have hpl : r₃.surface.parametrization (r₃.surface.sites.planeInclusion w.1) = r₃.surface.parametrization x := by
        have h0 : r₃.surface.chart (r₃.surface.sites.planeInclusion w.1, w.2) = r₃.surface.parametrization x := hEq
        rwa [hw2] at h0
      have hx_eq := r₃.surface.embeddingOn_parametrization.injOn
        (r₃.surface.sites.plane_mem_surface (hr3_band_sub_chart w.1 (by linarith) hw1.le).1) hx_s hpl
      exact hx_nO ⟨w.1, ⟨by linarith, by linarith⟩, hx_eq⟩
    exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) hy_int (r₂.body hy2)
  obtain ⟨ρ_r3far, hρr3far_pos, hSep_r3far⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hR3far_cpt hR3far_disj_r2
  exact ⟨ε_far, ρ_r3far, O_band_far, hεfar_pos, hεfar_gs, hεfar_η3, hεfar_t2, hεfar_4,
    hρr3far_pos, rfl, hr3_band_sub_chart, hSep_r3far⟩

private theorem uniDual_stage2_build_b2
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (r₂ : FramedSurface) (hr₂_W : r₂.image ⊆ T6.W)
    (hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt)
    {η₂ ρ_base C_η2 : ℝ} (hη₂_pos : 0 < η₂) (hη₂_half : η₂ < 1 / 2)
    (hρ0 : 0 < ρ_base) (hCη2_pos : 0 < C_η2)
    (hCη2_bd : ∀ t : ℝ, |deriv (p1bStep3_collarChi η₂) t| ≤ C_η2)
    (hρ_Cη2 : ρ_base * C_η2 ≤ 1 / 4) (hρ_rad2 : ρ_base < (1 - η₂ / 2) / 2)
    {e_b2 : OpenPartialHomeomorph complexTwoSpace complexTwoSpace}
    (hb2_eq : ⇑e_b2 = r₂.attachingBoundary.chart)
    (hb2_mem : ∀ p : attachingRegion,
      p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1) ∈ e_b2.source ∧
      r₂.attachingBoundary.chart (p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1)) ∈ T6.W) :
    ∃ b₂ : FramedDiskBoundary M OG.obstacleWExt,
      ∀ p : attachingRegion,
        b₂.map p = T6.Φ (r₂.attachingBoundary.chart (p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1))) := by
  have _ := hr₂_W
  obtain ⟨_, hpol2_cd, _, hpol2_inj⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hη₂_pos (by linarith) hρ0 (by norm_num : |(1 : ℝ)| = 1)
      hCη2_pos hCη2_bd hρ_Cη2 hρ_rad2
  let b2_fun : attachingRegion → M := fun p =>
    T6.Φ (r₂.attachingBoundary.chart (p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1)))
  have hb2_cont : Continuous b2_fun := by
    have hp_cont : Continuous (fun p : attachingRegion => p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1)) :=
      hpol2_cd.continuousOn.comp_continuous (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) fun p => by
        show |(euc4ToEuc2Prod (handleToEuc4 p.1)).2 1| < 3 / 2
        have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
        simpa [handleToEuc4] using lt_of_le_of_lt hle (by norm_num)
    have hc_cont : Continuous (fun p : attachingRegion =>
        r₂.attachingBoundary.chart (p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1))) :=
      (hb2_eq ▸ e_b2.continuousOn).comp_continuous hp_cont fun p => (hb2_mem p).1
    exact T6.smooth.continuousOn.comp_continuous hc_cont fun p => (hb2_mem p).2
  have hb2_inj : Function.Injective b2_fun := fun p₁ p₂ hEq => by
    have h1 := T6.injective (hb2_mem p₁).2 (hb2_mem p₂).2 hEq
    have h2 := e_b2.injOn (hb2_mem p₁).1 (hb2_mem p₂).1 (by rw [congrFun hb2_eq, congrFun hb2_eq]; exact h1)
    have hbd_v (p : attachingRegion) : |(euc4ToEuc2Prod (handleToEuc4 p.1)).2 1| ≤ 3 / 2 := by
      have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      simpa [handleToEuc4] using hle.trans (by norm_num)
    exact Subtype.ext (isEmbedding_handleToEuc4.injective (hpol2_inj (hbd_v p₁) (hbd_v p₂) h2))
  exact ⟨{
    map := b2_fun
    isEmbedding := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      let _ : CompactSpace attachingRegion :=
        isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
          (continuous_subtype_val.comp continuous_fst)).isCompact
      exact (hb2_cont.isClosedEmbedding hb2_inj).isEmbedding
    disjoint_obstacle := Set.disjoint_left.mpr fun _ ⟨p, hp⟩ hObs =>
      Set.disjoint_left.mp hW_obs ⟨_, (hb2_mem p).2, hp⟩ hObs }, fun _ => rfl⟩

omit [SecondCountableTopology M] in
private lemma uniDual_disj_subGropeRot_irrel
    {obs : Set M} {b : FramedDiskBoundary M obs} {d : ℕ} (G : SmoothModelGrope4D b (d + 1))
    {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32) {β ρ : ℝ} (hβ : |β| ≤ gropeShiftBound (d + 1))
    (hρ0 : 0 < ρ) (h1 h2 : ρ ≤ 1 / 32) {S : Set M}
    (h : Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρ0 h1).1.carrier S) :
    Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρ0 h2).1.carrier S :=
  (Subsingleton.elim h1 h2) ▸ h

set_option maxHeartbeats 2400000 in
private theorem uniDual_stage2_build_step5
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {K_ext K_self : Set M} (hKext_cl : IsClosed K_ext) (hKself_cl : IsClosed K_self)
    (hK_tor : Disjoint (K_ext ∪ K_self)
      (T6.Φ '' ((dec.r₂ i₁).surface.chart ''
        (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))))
    (hK_h2d_rest : Disjoint (T6.Φ '' ((dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support \
      ⋃ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
        (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet)
        (i₅ : (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet)
        (o : (dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅).Outlet),
        ((dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅).outletCircle o).support))
      (K_ext ∪ K_self))
    (hS6 : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet)
      (i₅ : (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet)
      (U₅ : Set complexTwoSpace),
      IsOpen U₅ → U₅ ⊆ T6.W →
      (dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅).interiorSupport ⊆ U₅ →
      Disjoint U₅ (dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅).surface.attachingBoundary.support →
      UniDualStage6AvoidSpec (K := OG.obstacleWExt)
        (dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅)
        (dec.h₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅) T6.W U₅ T6.Φ (K_ext ∪ K_self)) :
    Nonempty (UniDualStage2Step5Pkg T6 dec i₁ i₂ K_ext K_self) := by
  classical
  let i₂d : (dec.r₂ i₁).Outlet := p1bStep3_dualStage2Outlet dec i₂
  have hi₂_ne : i₂d ≠ i₂ := p1bStep3_dualStage2Outlet_ne dec i₂
  let K_caps : Set M := K_ext ∪ K_self
  have hKcaps_cl : IsClosed K_caps := hKext_cl.union hKself_cl
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  let r₃d := dec.r₃ i₁ i₂d
  have hr₂_W : r₂.surface.image ⊆ T6.W := (r₂.body.trans (Tower.stage (dec.h₂ i₁))).trans hs₂
  have hr₃_W : r₃.surface.image ⊆ T6.W :=
    r₃.body.trans ((dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂)).trans ((Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂))
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  -- Step 1: Side-separated child boxes for `r₂`, open `W_noK := T6.W ∩ T6.Φ ⁻¹' K_capsᶜ`, and tubes on `r₂`.
  obtain ⟨U_c0, ρ_side, hρside_pos, hUc0_o, hUc0_W, hUc0_int, hUc0_disj, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes ha₂ T6.openW hs₂ T6.openW (Tower.nostrict _ |>.trans hs₂)
  let W_noK : Set complexTwoSpace := T6.W ∩ T6.Φ ⁻¹' K_capsᶜ
  have hWnoK_o : IsOpen W_noK := T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hKcaps_cl.isOpen_compl
  have hgerm_d : SameBoundaryGerm (dec.h₂ i₁ i₂d).attachingBoundary.chart (r₂.outletCircle i₂d).chart := ha₂.entry i₂d
  have hgerm_s : SameBoundaryGerm r₃.surface.attachingBoundary.chart (r₂.outletCircle i₂).chart := by
    have h := ha₂.entry i₂; rwa [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at h
  obtain ⟨V_gd, hVgd_nhds, hVgd_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm_d
  obtain ⟨V_gd', hVgd'_o, hVgd'_sub, hVgd'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVgd_nhds
  obtain ⟨ε_gd, hεgd_pos, hεgd_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVgd'_o hVgd'_sub
  obtain ⟨V_gs, hVgs_nhds, hVgs_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm_s
  obtain ⟨V_gs', hVgs'_o, hVgs'_sub, hVgs'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVgs_nhds
  obtain ⟨ε_gs, hεgs_pos, hεgs_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVgs'_o hVgs'_sub
  obtain ⟨η₂0, hη₂0_pos, hη₂0_half, hη₂0_sites⟩ := p1bStep3_sites_exists_eta r₂.surface.sites
  let η₂ : ℝ := η₂0 / 2
  have hη₂_pos : 0 < η₂ := half_pos hη₂0_pos
  have hη₂_half : η₂ < 1 / 2 := by dsimp [η₂]; linarith
  have hη₂_sites : ∀ p ∈ r₂.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₂ :=
    fun p hp => by dsimp [η₂]; linarith [hη₂0_sites p hp]
  obtain ⟨η₃, hη₃_pos, hη₃_half, hη₃_sites⟩ := p1bStep3_sites_exists_eta r₃.surface.sites
  obtain ⟨η₃d, hη₃d_pos, hη₃d_half, hη₃d_sites⟩ := p1bStep3_sites_exists_eta r₃d.surface.sites
  obtain ⟨ρ_surf2, ρ_tube2, hρsurf2_pos, hρtube2_pos, hSurf2⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface (K := OG.obstacleWExt) r₂.surface
      (by obtain ⟨x⟩ := dec.ne₂ i₁; exact ⟨x.1, x.2⟩)
      T6.openW T6.smooth T6.regular T6.injective hr₂_W hW_obs hη₂_pos hη₂_half hη₂_sites
  obtain ⟨e_r2, U_surf2, _, _, ρ_tube0, _, _, he_eq2, _, hsurf2_sub, hρt0_pos, htube2_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₂.surface T6.openW hr₂_W
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  -- `K_caps`-clear tube around the handle torus `K_tor := torusInclusion i₂.1.1 '' puncturedTorus` of `r₂`!
  let K_tor : Set r₂.surface.sites.ambientSurface := r₂.surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus
  have hKtor_cpt : IsCompact K_tor :=
    isCompact_puncturedTorus.image_of_continuousOn
      ((r₂.surface.sites.diffeoOn_torusInclusion i₂.1.1.2).cont.mono puncturedTorus_subset_chart)
  have hKtor_sub : K_tor ⊆ r₂.surface.sites.surface := by
    rintro _ ⟨t, ht, rfl⟩; exact r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht
  have hKtor_WnoK : r₂.surface.chart '' (K_tor ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W_noK := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨hr₂_W ⟨s, hKtor_sub hs, rfl⟩, fun hK =>
      Set.disjoint_left.mp hK_tor hK ⟨_, ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, rfl⟩⟩
  obtain ⟨ρ_nK, hρnK_pos, hρnK_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₂.surface T6.openW hr₂_W hKtor_cpt hKtor_sub hWnoK_o hKtor_WnoK
  -- Boundary tube of `r₂` inside `T6.W`.
  obtain ⟨e_b2, hb2_src, _, hb2_eq⟩ :=
    r₂.surface.attachingBoundary.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  have hOb2_o : IsOpen (e_b2.source ∩ r₂.surface.attachingBoundary.chart ⁻¹' T6.W) :=
    (hb2_eq ▸ e_b2.continuousOn).isOpen_inter_preimage e_b2.open_source T6.openW
  have hOb2_sub : attachingCircle ⊆ e_b2.source ∩ r₂.surface.attachingBoundary.chart ⁻¹' T6.W :=
    fun w hw => ⟨hb2_src hw, hr₂_W (r₂.surface.attachingBoundary_subset_image ⟨w, hw, rfl⟩)⟩
  obtain ⟨ε_b2, hεb2_pos, hεb2_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hOb2_o hOb2_sub
  let ρ_b2w : ℝ := min (ε_b2 / 4) (1 / 4)
  have hρb2w_pos : 0 < ρ_b2w := lt_min (by positivity) (by norm_num)
  have hρb2w_mem : ∀ {ρ : ℝ}, 0 < ρ → ρ < ρ_b2w → ∀ p : attachingRegion,
      p1bStep3_polarCollarMap η₂ ρ 1 (handleToEuc4 p.1) ∈
        e_b2.source ∩ r₂.surface.attachingBoundary.chart ⁻¹' T6.W := by
    intro ρ hρ0' hρ_lt p
    have hρ_ε : ρ < ε_b2 / 4 := lt_of_lt_of_le hρ_lt (min_le_left _ _)
    have hρ_4 : ρ < 1 / 4 := lt_of_lt_of_le hρ_lt (min_le_right _ _)
    have hρ_rad : ρ < (1 - η₂ / 2) / 2 := by linarith
    have hu1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hv_le : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη₂_pos (by linarith) hρ0' (by norm_num : |(1 : ℝ)| = 1) hρ_rad hu1.le hv_le
    set w := p1bStep3_polarCollarMap η₂ ρ 1 (handleToEuc4 p.1)
    have h1 : |‖w.1‖ - 1| ≤ ρ := hbd.2.2 hu1
    have h2 : ‖w.2‖ ≤ 2 * ρ := hbd.2.1
    have hrad1 : ‖(radialDirection w.1).val‖ = 1 := unitSphere.unit _
    have hdist1 : dist w.1 (radialDirection w.1).val = |‖w.1‖ - 1| := by
      rw [dist_eq_norm]
      have hsc := scale_radialDirection w.1
      have hsub : w.1 - (radialDirection w.1).val = (‖w.1‖ - 1) • (radialDirection w.1).val := by
        rw [sub_smul, one_smul, hsc]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
    refine hεb2_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection w.1).val, 0),
      attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, hdist1, dist_zero_right, max_lt_iff]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨C_η2, hCη2_pos, hCη2_bd⟩ := p1bStep3_collarChi_deriv_bound hη₂_pos
  -- Uniform `η_c, δ_c, Λ_c` for `G_A` (height 3 on `dec.h₂ i₁ i₂d`) and `S_B` (on `r₃.surface`)!
  obtain ⟨η_c, hηc0, hηc_4, hηc_η3, hηc_η3d, hηc_tube2, hηc_tube0, hηc_side, hηc_nK, hηc_egd, hηc_egs⟩ :
      ∃ η_c : ℝ, 0 < η_c ∧ η_c ≤ 1 / 4 ∧ η_c ≤ η₃ / 2 ∧ η_c ≤ η₃d / 2 ∧
        η_c ≤ ρ_tube2 / 2 ∧ η_c ≤ ρ_tube0 / 2 ∧ η_c ≤ 4 * ρ_side ∧ η_c ≤ 4 * ρ_nK ∧
        η_c ≤ 2 * ε_gd ∧ η_c ≤ 2 * ε_gs := by
    let L : List ℝ := [1 / 4, η₃ / 2, η₃d / 2, ρ_tube2 / 2, ρ_tube0 / 2, 4 * ρ_side, 4 * ρ_nK, 2 * ε_gd, 2 * ε_gs]
    obtain ⟨r, hr0, hlt⟩ := uniDual_exists_pos_lt_list L fun x hx => by
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
    exact ⟨r, hr0, (hlt _ (by simp [L])).le, (hlt _ (by simp [L])).le, (hlt _ (by simp [L])).le,
      (hlt _ (by simp [L])).le, (hlt _ (by simp [L])).le, (hlt _ (by simp [L])).le,
      (hlt _ (by simp [L])).le, (hlt _ (by simp [L])).le, (hlt _ (by simp [L])).le⟩
  have hηc_sites3 : ∀ p ∈ r₃.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_c :=
    fun p hp => by linarith [hη₃_sites p hp]
  have hηc_sites3d : ∀ p ∈ r₃d.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_c :=
    fun p hp => by linarith [hη₃d_sites p hp]
  let δ_c : ℝ := η_c / 8
  have hδc0 : 0 < δ_c := by positivity
  have hδc_η : δ_c ≤ η_c / 8 := le_rfl
  have hδc8 : δ_c ≤ 1 / 8 := by dsimp [δ_c]; linarith
  let Λ_c : ℝ := 1 / 4
  have hΛc0 : 0 < Λ_c := by norm_num
  have hΛc2 : Λ_c ≤ 1 / 2 := by norm_num
  -- Step 2: Obtain full-support & `K_caps`-avoiding `G_A` builder (`UniDual_02A`) and `S_B` builder (`RouteB_03A`)!
  obtain ⟨ρ_d_max, K_bd, hρd_pos, hKbd_cpt, hKbd_sub, hKbd_disjK, hGA_build⟩ :=
    p1bStep3_uniDual_lift_stage2_child_extCollar_fullAvoid T6 dec i₁ i₂d
      (hUc0_o i₂d) (hUc0_W i₂d) (hUc0_int i₂d) hKcaps_cl hK_h2d_rest
      (fun i₃ i₄ i₅ U₅ hU₅_o hU₅_sub hU₅_int hU₅_disj =>
        hS6 i₃ i₄ i₅ U₅ hU₅_o (hU₅_sub.trans (hUc0_W i₂d)) hU₅_int hU₅_disj)
      hηc0 (by linarith) hηc_sites3d hδc0 hδc_η hΛc0 hΛc2
  obtain ⟨e_r3, U_surf3, ρ_s_max, ρ_tube3, he_eq3, hsurf3_sub, htube3_sub, hρs_pos, hρt3_pos, _, hSB_build⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar (K := OG.obstacleWExt) r₃.surface
      (by obtain ⟨x⟩ := dec.ne₃ i₁ i₂; exact ⟨x.1, x.2⟩)
      T6.openW T6.smooth T6.regular T6.injective hr₃_W hW_obs hηc0 (by linarith) hηc_sites3 hδc0 hδc_η hΛc0 hΛc2
  -- Compact inner cores separated from `r₂.surface`!
  obtain ⟨hKs3_cpt, hKs3_sub, hKs3_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r₃.surface hηc0 (by linarith) hηc_sites3
  let K_bs0 : Set complexTwoSpace := r₃.surface.chart ''
    ((r₃.surface.sites.planeInclusion '' (r₃.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η_c / 8)) ∪
      ⋃ p ∈ r₃.surface.sites.sites, r₃.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKbs0_cpt : IsCompact K_bs0 :=
    (hKs3_cpt.prod isCompact_singleton).image_of_continuousOn (r₃.surface.diffeoOn.cont.mono fun _ h => ⟨hKs3_sub h.1, h.2⟩)
  have hKbs0_Uc : K_bs0 ⊆ U_c0 i₂ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
    exact hUc0_int i₂ ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body ⟨s, hKs3_sub hs, rfl⟩), fun hb =>
      Set.disjoint_left.mp hKs3_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩ (by simpa [dec.eq₃ i₁ i₂] using hb)⟩
  obtain ⟨O_bs, hObs_o, hKbs0_Obs, hObs_cl_cpt, hObs_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKbs0_cpt (hUc0_o i₂) hKbs0_Uc
  obtain ⟨ρ_Obs, hρObs_pos, hρObs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₃.surface T6.openW hr₃_W hKs3_cpt hKs3_sub hObs_o hKbs0_Obs
  obtain ⟨ρ_sbd, hρsbd_pos, hSep_d⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hKbd_cpt
      ((hUc0_disj i₂d).mono hKbd_sub r₂.body)
  obtain ⟨ρ_sbs, hρsbs_pos, hSep_s⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hObs_cl_cpt
      ((hUc0_disj i₂).mono hObs_cl_sub r₂.body)
  obtain ⟨ε_far, ρ_r3far, O_band_far, hεfar_pos, hεfar_gs, hεfar_η3, hεfar_t2, hεfar_4,
      hρr3far_pos, hObf_eq, hr3_band_sub_chart, hSep_r3far⟩ :=
    uniDual_stage2_r3_far_sep T6 dec i₁ i₂ ha₂ hr₂_W hεgs_pos hη₃_pos hρtube2_pos hη₃_sites
      hVgs_eq (hεgs_thick.trans hVgs'_mem)
  -- Full-support split of `(dec.h₂ i₁ i₂d).support` (INCLUDING Stage 6!) away from `r₂.surface`!
  obtain ⟨K_hd_in, hKhdin_cpt, hKhdin_int, hKhdin_split⟩ :=
    uniDual_fullSupport_split (ha₂.sub i₂d)
      (lt_min (lt_min (by positivity : 0 < ε_gd / 2) (by positivity : 0 < η₃d / 2))
        (by positivity : 0 < ρ_tube0 / 2))
  have hKhdin_disj_r2 : Disjoint K_hd_in r₂.surface.image :=
    (ha₂.interior_disjoint i₂d).mono hKhdin_int r₂.body
  obtain ⟨ρ_hdin, hρhdin_pos, hSep_hdin⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hKhdin_cpt hKhdin_disj_r2
  -- Step 3: Choose `ρ_base > 0` below ALL thresholds (via `List`, zero `Finset.min'`!), build `b₂`, `S₂`, `S₂'`, `j'`.
  obtain ⟨ρ_base, hρ0, hρ_surf2, hρ_pi, hρ_pt, hρ_tube2, hρ_tube0, hρ_tube3, hρ_side, hρ_nK, hρ_b2w,
      hρ_Cη2, hρ_rad2, hρ_d_lt, hρ_s_lt, hρ_Obs_lt, hρ_sbd_lt, hρ_sbs_lt, hρ_r3far_lt, hρ_hdin_lt,
      hρ_far_lt, hρ_egd_lt, hρ_egs_lt⟩ :
      ∃ ρ_base : ℝ, 0 < ρ_base ∧ ρ_base < ρ_surf2 ∧ ρ_base < 1 / (2 * Real.pi) ∧ ρ_base < δ_pt ∧
        ρ_base < ρ_tube2 / 2 ∧ ρ_base < ρ_tube0 / 2 ∧ ρ_base < ρ_tube3 ∧ ρ_base < ρ_side ∧
        ρ_base < ρ_nK / 2 ∧ ρ_base < ρ_b2w ∧ ρ_base * C_η2 ≤ 1 / 4 ∧ ρ_base < (1 - η₂ / 2) / 2 ∧
        ρ_base < 8 * ρ_d_max ∧ ρ_base < 8 * ρ_s_max ∧ ρ_base < 4 * ρ_Obs ∧ ρ_base < ρ_sbd ∧
        ρ_base < ρ_sbs ∧ ρ_base < ρ_r3far ∧ ρ_base < ρ_hdin ∧ ρ_base < 2 * ε_far ∧
        ρ_base < ε_gd / 2 ∧ ρ_base < ε_gs / 2 := by
    let R_list : List ℝ :=
      [ρ_surf2, 1 / (2 * Real.pi), δ_pt, ρ_tube2 / 2, ρ_tube0 / 2, ρ_tube3, ρ_side, ρ_nK / 2, ρ_b2w,
       1 / (4 * C_η2), (1 - η₂ / 2) / 2, 8 * ρ_d_max, 8 * ρ_s_max, 4 * ρ_Obs,
       ρ_sbd, ρ_sbs, ρ_r3far, ρ_hdin, 2 * ε_far, ε_gd / 2, ε_gs / 2]
    obtain ⟨r, hr0, hlt⟩ := uniDual_exists_pos_lt_list R_list fun x hx => by
      simp only [R_list, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | positivity | linarith
    refine ⟨r, hr0, hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), ?_, hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list])⟩
    have h1 : r < 1 / (4 * C_η2) := hlt (1 / (4 * C_η2)) (by simp [R_list])
    have h2 : r * C_η2 < (1 / (4 * C_η2)) * C_η2 := mul_lt_mul_of_pos_right h1 hCη2_pos
    have h3 : (1 / (4 * C_η2)) * C_η2 = 1 / 4 := by field_simp [hCη2_pos.ne']
    linarith
  let ρ_tor : ℝ := ρ_base / 8
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hρtor_pos : 0 < ρ_tor := by positivity
  have hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi) := by
    dsimp only [ρ_tor]
    have h1 : (1 / (2 * Real.pi)) / 8 = 1 / (16 * Real.pi) := by ring
    linarith
  have hlam0 : 0 < lam_tor := by positivity
  have hlam1 : lam_tor < 1 := by
    dsimp only [lam_tor]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρtor_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  obtain ⟨b₂, hb2_eq_map⟩ :=
    uniDual_stage2_build_b2 T6 r₂.surface hr₂_W hW_obs hη₂_pos hη₂_half hρ0 hCη2_pos hCη2_bd
      hρ_Cη2 hρ_rad2 hb2_eq fun p => hρb2w_mem hρ0 hρ_b2w p
  obtain ⟨e₂, S₂, hG₂, hS2_W, hS2_tube, _, _, hS2_torNorm, hS2_basis, hS2_torEq, _, _⟩ :=
    hSurf2 ρ_base hρ0 hρ_surf2 (b := b₂) (TW := id) contDiff_id (fun _ => by rw [fderiv_id]; exact Function.bijective_id)
      Function.injective_id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (sgn := 1) (by norm_num) hb2_eq_map
  let _instS2 : Fintype r₂.surface.sites.sites := r₂.surface.sites.finite.fintype
  let j₀ : Fin (Fintype.card r₂.surface.sites.sites) := e₂.symm i₂.1.1
  let j : Fin S₂.toThickened.genus := j₀.cast hG₂.symm
  have hej : e₂ j₀ = i₂.1.1 := e₂.apply_symm_apply i₂.1.1
  obtain ⟨b₂', S₂', j', hS2'_thick, hS2'_tor_img, hS2'_bA_map, hS2'_bB_map, hS2'_tor_ext, hS2'_tor_eq⟩ :=
    uniDual_swapAB_for_factor S₂ j i₂.1.2
  have hS2'_tor_nK : Disjoint K_caps (S₂'.torusMap j' '' modelPuncturedTorus4D) := by
    rw [hS2'_tor_img, Set.disjoint_right]
    rintro _ ⟨z, hz, rfl⟩ hK
    rw [hS2_torEq j₀, hej] at hK
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, -⟩, rfl⟩
    set tw := p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 (torusThickMap θ.1 φ.1 v.1)
    have htw1 : tw.1 ∈ puncturedTorus := p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1.le hq v
    have htw2 : ‖tw.2‖ ≤ ρ_tor := by
      dsimp only [tw, p1bStep3_oaiTorusPinchedMapSigned]
      rw [p1bStep3_oaiTorusPinchedMap_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)]
      simp only [p1bStep3_normalSign, one_mul, Complex.eta]
      rw [norm_smul, Real.norm_of_nonneg hρtor_pos.le, LinearIsometryEquiv.norm_map]
      nlinarith only [mem_closedBall_zero_iff.mp v.2, hρtor_pos]
    exact (hρnK_sub ⟨(r₂.surface.sites.torusInclusion i₂.1.1.1 tw.1, tw.2),
      ⟨⟨tw.1, htw1, rfl⟩, mem_closedBall_zero_iff.mpr (by dsimp [ρ_tor] at htw2; linarith)⟩, rfl⟩).2 hK
  -- Step 4: Build `G_A : SmoothModelGrope4D (S₂'.basisA j') 3` and `S_B : SmoothModelSurfaceStage4D (S₂'.basisB j')`!
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1.le
  let TW_n : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
  obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
  have hOut2_eq (o : r₂.Outlet) :
      (r₂.outletCircle o).chart = r₂.surface.chart ∘ r₂.surface.sites.outletChart o.1.1.1 o.1.2 1 := by
    rw [TowerStage.outletCircle, r₂.surface.outgoingBoundary_eq, r₂.freeFactorUntwisted o.1 o.2]
  let sgn_d : ℝ := match i₂.1.2 with | .second => 1 | .first => -1
  let sgn_s : ℝ := match i₂.1.2 with | .second => -1 | .first => 1
  have hsgn_d : |sgn_d| = 1 := by cases hf : i₂.1.2 <;> simp [sgn_d, hf]
  have hsgn_s : |sgn_s| = 1 := by cases hf : i₂.1.2 <;> simp [sgn_s, hf]
  have hExtCol_props : ∀ (isSelf : Bool) (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o : r₂.Outlet := match isSelf with | true => i₂ | false => i₂d
      let sg : ℝ := match isSelf with | true => sgn_s | false => sgn_d
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sg (TW_n (handleToEuc4 p))
      let out := o.1.2.outletCoordinates w_pol
      ((match isSelf with | true => r₃.surface.attachingBoundary.chart w_pol | false => (dec.h₂ i₁ i₂d).attachingBoundary.chart w_pol) =
        r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2)) ∧
      out.1 ∈ puncturedTorus ∧
      ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube2 ∧ ‖out.2‖ < ρ_tube0 ∧
      (o.1.2 = .first → 0 < out.2.re) ∧ (o.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖out.2‖) := by
    intro isSelf p hge o sg w_pol out
    have hu_lo : 1 - η_c / 8 ≤ ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1‖ := by
      rw [hTWn_norm]; simpa [handleToEuc4] using hge
    have hu_hi : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1‖ ≤ 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv_le : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p))).2‖ ≤ 1 := by
      rw [hTWn_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hsg : |sg| = 1 := by cases isSelf <;> [exact hsgn_d; exact hsgn_s]
    have hp := uniDual_extPolarCollarMap_outlet_props hηc0 (by linarith) hδc0 hδc_η hρtor_pos hρtor_le
      hΛc0 hΛc2 hsg o.1.2 hu_lo hu_hi hv_le
    have hdist_ac : ∀ (ε_g : ℝ), η_c / 8 + 4 * ρ_tor < ε_g → w_pol ∈ Metric.thickening ε_g attachingCircle := by
      intro ε_g hlt
      have hrad1 : ‖(radialDirection w_pol.1).val‖ = 1 := unitSphere.unit _
      refine Metric.mem_thickening_iff.mpr ⟨((radialDirection w_pol.1).val, 0),
        attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
      have hsub : w_pol.1 - (radialDirection w_pol.1).val = (‖w_pol.1‖ - 1) • (radialDirection w_pol.1).val := by
        rw [sub_smul, one_smul, scale_radialDirection w_pol.1]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith [hp.2.2.2.2.1])]
      constructor <;> linarith [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1]
    have hgerm_eq : (match isSelf with | true => r₃.surface.attachingBoundary.chart w_pol | false => (dec.h₂ i₁ i₂d).attachingBoundary.chart w_pol) =
        r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2) := by
      cases isSelf
      · dsimp only [o, sg, w_pol, out]
        have hV := hVgd_eq w_pol (hVgd'_mem (hεgd_thick (hdist_ac ε_gd (by dsimp [ρ_tor]; linarith))))
        rw [hV, hOut2_eq i₂d]
        simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, i₂d, p1bStep3_dualStage2Outlet]; rfl
      · dsimp only [o, sg, w_pol, out]
        have hV := hVgs_eq w_pol (hVgs'_mem (hεgs_thick (hdist_ac ε_gs (by dsimp [ρ_tor]; linarith))))
        rw [hV, hOut2_eq i₂]
        simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one]; rfl
    refine ⟨hgerm_eq, hδpt o.1.2 _ _ (lt_of_le_of_lt hp.2.2.2.1 (by dsimp [ρ_tor]; linarith)),
      by dsimp [ρ_tor] at *; linarith [hp.2.2.1],
      by dsimp [ρ_tor] at *; linarith [hp.2.2.1],
      by dsimp [ρ_tor] at *; linarith [hp.2.2.1],
      hp.1, hp.2.1, fun hlt => hp.2.2.2.2.2.2.2 (by rw [hTWn_norm]; simpa [handleToEuc4] using hlt)⟩
  have hExtCol_d : ∀ (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p))
      let out := i₂d.1.2.outletCoordinates w_pol
      ((dec.h₂ i₁ i₂d).attachingBoundary.chart w_pol =
        r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2)) ∧
      out.1 ∈ puncturedTorus ∧
      ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube2 ∧ ‖out.2‖ < ρ_tube0 ∧
      (i₂d.1.2 = .first → 0 < out.2.re) ∧ (i₂d.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖out.2‖) := fun p hge => hExtCol_props false p hge
  have hExtCol_s : ∀ (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p))
      let out := i₂.1.2.outletCoordinates w_pol
      (r₃.surface.attachingBoundary.chart w_pol =
        r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2)) ∧
      out.1 ∈ puncturedTorus ∧
      ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube2 ∧ ‖out.2‖ < ρ_tube0 ∧
      (i₂.1.2 = .first → 0 < out.2.re) ∧ (i₂.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖out.2‖) := fun p hge => hExtCol_props true p hge
  have hbA_match : ∀ p : attachingRegion,
      (S₂'.toThickened.basisA j').map p =
        T6.Φ ((dec.h₂ i₁ i₂d).attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p.1)))) := fun p => by
    have hp1 : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p.1))).1‖ = 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1]
    have hEq_g := (hExtCol_d p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1] at hEq_g
    rw [hEq_g]; dsimp only [TW_n]; rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]
    rw [hS2'_bA_map p]
    cases hf : i₂.1.2
    · rw [(hS2_basis j₀ η_c hηc0 p).2, hej]; simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, sgn_d, HandleSites.outletChart, Prod.map, ρ_tor, lam_tor]
    · rw [(hS2_basis j₀ η_c hηc0 p).1, hej]; simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, sgn_d, HandleSites.outletChart, Prod.map, ρ_tor, lam_tor]
  have hbB_match : ∀ p : attachingRegion,
      (S₂'.toThickened.basisB j').map p =
        T6.Φ (r₃.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p.1)))) := fun p => by
    have hp1 : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p.1))).1‖ = 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1]
    have hEq_g := (hExtCol_s p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1] at hEq_g
    rw [hEq_g]; dsimp only [TW_n]; rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p, hS2'_bB_map p]
    cases hf : i₂.1.2
    · rw [(hS2_basis j₀ η_c hηc0 p).1, hej]; simp [hf, sgn_s, HandleSites.outletChart, Prod.map, ρ_tor, lam_tor]
    · rw [(hS2_basis j₀ η_c hηc0 p).2, hej]; simp [hf, sgn_s, HandleSites.outletChart, Prod.map, ρ_tor, lam_tor]
  obtain ⟨G_A, η_colA, hηcolA0, hηcolA_le, hGA_col_raw, hGA_W, hGA_car_nK, hGA_body, hGA_caps, _, hGA_rot_avoid⟩ :=
    hGA_build ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith) hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id hsgn_d hbA_match
  obtain ⟨_, _, S_B, _, _, _, hSB_twoZone, _, _, _, ⟨η_colB, hηcolB0, hηcolB_le, hSB_col_raw⟩, _, _⟩ :=
    hSB_build ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith) hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id hsgn_s hbB_match
  let δ_A : ℝ := 4 * η_colA
  let δ_B : ℝ := 4 * η_colB
  have hδA0 : 0 < δ_A := by dsimp [δ_A]; positivity
  have hδA8 : δ_A ≤ 1 / 8 := by dsimp [δ_A]; linarith
  have hδB0 : 0 < δ_B := by dsimp [δ_B]; positivity
  have hδB8 : δ_B ≤ 1 / 8 := by dsimp [δ_B]; linarith
  have hS2'_ext_match : ∀ (side : Bool) (p : StandardHandle), 1 - δ_c / 4 ≤ ‖(p.1 : Euc2)‖ →
      S₂'.torusMap j' (extBasisModel4D side (collarLinMap Λ_c (handleToEuc4 p))) =
        T6.Φ ((match side with | true => r₃.surface.attachingBoundary.chart | false => (dec.h₂ i₁ i₂d).attachingBoundary.chart)
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c (match side with | true => sgn_s | false => sgn_d) (TW_n (handleToEuc4 p)))) := by
    intro side p hge
    have hp_lo : 1 - δ_c / 4 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by simpa [handleToEuc4] using hge
    have hp_hi : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv0 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 0| ≤ 1 := by
      simpa [handleToEuc4] using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hv1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ 1 := by
      simpa [handleToEuc4] using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hp_le1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have h1m_le : 1 - ‖(p.1 : Euc2)‖ ≤ 1 / 32 := by linarith only [hge, hδc8]
    have h1m_nn : 0 ≤ 1 - ‖(p.1 : Euc2)‖ := by linarith only [hp_le1]
    have hcl_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ = 1 - Λ_c * (1 - ‖(p.1 : Euc2)‖) := by
      have hp1_pos : 0 < ‖(p.1 : Euc2)‖ := by linarith only [hge, hδc8]
      have h1mL_pos : 0 < 1 - Λ_c * (1 - ‖(p.1 : Euc2)‖) := by
        dsimp only [Λ_c]; linarith only [h1m_le, h1m_nn]
      rw [collarLinMap_norm_fst (by simpa [handleToEuc4] using hp1_pos)
        (by simpa [handleToEuc4] using h1mL_pos),
        handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcl_lo : 0 < ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ := by
      rw [hcl_norm]; dsimp only [Λ_c]; linarith only [h1m_le, h1m_nn]
    have hcl_hi : ‖(euc4ToEuc2Prod (collarLinMap Λ_c (handleToEuc4 p))).1‖ < 2 := by
      rw [hcl_norm]; dsimp only [Λ_c]; linarith only [h1m_le, h1m_nn]
    cases side
    · dsimp only
      rw [(hExtCol_d p (by dsimp [δ_c] at hge; linarith)).1, hS2'_tor_ext false _ hcl_lo hcl_hi]
      cases hf : i₂.1.2
      · rw [hS2_torEq j₀, hej,
          p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith) hδc0 hδc_η hδc8 hρtor_pos hρtor_le
            hΛc0 hΛc2 (by norm_num) _ hp_lo hp_hi hv0 hv1]
        simp [sgn_d, i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, TW_n, lam_tor, Prod.map]
      · rw [hS2_torEq j₀, hej,
          p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith) hδc0 hδc_η hδc8 hρtor_pos hρtor_le
            hΛc0 hΛc2 (by norm_num) _ hp_lo hp_hi hv0 hv1]
        simp [sgn_d, i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf, TW_n, lam_tor, Prod.map]
    · dsimp only
      rw [(hExtCol_s p (by dsimp [δ_c] at hge; linarith)).1, hS2'_tor_ext true _ hcl_lo hcl_hi]
      cases hf : i₂.1.2
      · rw [hS2_torEq j₀, hej,
          p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith) hδc0 hδc_η hδc8 hρtor_pos hρtor_le
            hΛc0 hΛc2 (by norm_num) _ hp_lo hp_hi hv0 hv1]
        simp [sgn_s, hf, TW_n, lam_tor, Prod.map]
      · rw [hS2_torEq j₀, hej,
          p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith) hδc0 hδc_η hδc8 hρtor_pos hρtor_le
            hΛc0 hΛc2 (by norm_num) _ hp_lo hp_hi hv0 hv1]
        simp [sgn_s, hf, TW_n, lam_tor, Prod.map]
  have hGA_col : ∀ p : StandardHandle, 1 - δ_A / 4 ≤ ‖(p.1 : Euc2)‖ →
      G_A.stage.baseMap (handleToEuc4 p) =
        S₂'.torusMap j' (extBasisModel4D false (collarLinMap Λ_c (handleToEuc4 p))) := fun p hge => by
    rw [hGA_col_raw p (by dsimp [δ_A] at hge; linarith), hS2'_ext_match false p (by dsimp [δ_A] at hge; linarith)]
  have hSB_col : ∀ p : StandardHandle, 1 - δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
      S_B.baseMap (handleToEuc4 p) =
        S₂'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (handleToEuc4 p))) := fun p hge => by
    rw [hSB_col_raw p (by dsimp [δ_B] at hge; linarith), hS2'_ext_match true p (by dsimp [δ_B] at hge; linarith)]
  -- Step 5: Verify `hGA_inter_S2`, `hSB_inter_S2`, `hGA_disj_SB`, `hGA_caps_disj_S2`, `hGA_openCaps_disj`, `hGA_car_disj_r3`!
  have hGA_inter_S2 : G_A.bodyCarrier ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisA j').map := by
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G_A) (S₂'.toThickened.basisA_subset j'))
    rintro y ⟨hy_b, hy_S⟩
    rw [hS2'_thick] at hy_S
    rcases hGA_body y hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbd)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS2_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hzx := T6.injective (hUc0_W i₂d (hKbd_sub hz)) hz'W hEq.symm
      exact Set.disjoint_left.mp hSep_d hz (hzx ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, ht2, _, _, _, hexit⟩ := hExtCol_d p hge
        rw [heq] at hy_S
        have hle := hS2_torNorm j₀ _ _ ht (by rw [hej]; exact hy_S) ht2
        dsimp only [ρ_tor] at hexit; linarith [hexit hlt]
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hbA_match ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hSB_twoZone_clean : ∀ y ∈ S_B.toThickened.thickening,
      y ∈ T6.Φ '' closure O_bs ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = T6.Φ (r₃.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p)))) := fun y hy => by
    rcases hSB_twoZone y hy with ⟨z, hz, rfl⟩ | hcol
    · left; refine ⟨z, subset_closure (hρObs_sub ?_), rfl⟩
      exact (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by dsimp [ρ_tor]; linarith)))) hz
    · exact Or.inr hcol
  have hSB_inter_S2 : S_B.toThickened.thickening ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisB j').map := by
    apply Subset.antisymm _ (subset_inter S_B.toThickened.bdry_subset (S₂'.toThickened.basisB_subset j'))
    rintro y ⟨hy_b, hy_S⟩
    rw [hS2'_thick] at hy_S
    rcases hSB_twoZone_clean y hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbs)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS2_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hzx := T6.injective (hUc0_W i₂ (hObs_cl_sub hz)) hz'W hEq.symm
      exact Set.disjoint_left.mp hSep_s hz (hzx ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, ht2, _, _, _, hexit⟩ := hExtCol_s p hge
        rw [heq] at hy_S
        have hle := hS2_torNorm j₀ _ _ ht (by rw [hej]; exact hy_S) ht2
        dsimp only [ρ_tor] at hexit; linarith [hexit hlt]
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hbB_match ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hGA_disj_SB : Disjoint G_A.bodyCarrier S_B.toThickened.thickening := by
    rw [Set.disjoint_left]; intro y hyA hyB
    rcases hGA_body y hyA with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, rfl⟩
    · rcases hSB_twoZone_clean _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · have hzx := T6.injective (hUc0_W i₂d (hKbd_sub hz₁)) (hUc0_W i₂ (hObs_cl_sub hz₂)) hEq.symm
        exact Set.disjoint_left.mp (hUc0_pw hi₂_ne) (hKbd_sub hz₁) (hzx ▸ hObs_cl_sub hz₂)
      · obtain ⟨heq, ht, hside, _, ht0, hpos, hneg, _⟩ := hExtCol_s p₂ hge₂
        have hz2W : r₃.surface.attachingBoundary.chart
            (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p₂))) ∈ T6.W := by
          rw [heq]; exact (htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
            ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).2
        have hzx := T6.injective (hUc0_W i₂d (hKbd_sub hz₁)) hz2W hEq
        rw [heq] at hzx
        exact hUc0_side i₂d i₂ hi₂_ne _ _ ht hside.le hpos hneg (hzx ▸ hKbd_sub hz₁)
    · rcases hSB_twoZone_clean _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · obtain ⟨heq, ht, hside, _, ht0, hpos, hneg, _⟩ := hExtCol_d p₁ hge₁
        have hz1W : (dec.h₂ i₁ i₂d).attachingBoundary.chart
            (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p₁))) ∈ T6.W := by
          rw [heq]; exact (htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
            ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).2
        have hzx := T6.injective hz1W (hUc0_W i₂ (hObs_cl_sub hz₂)) hEq.symm
        rw [heq] at hzx
        exact hUc0_side i₂ i₂d hi₂_ne.symm _ _ ht hside.le hpos hneg (hzx ▸ hObs_cl_sub hz₂)
      · obtain ⟨heq₁, ht₁, _, _, ht0₁, hpos₁, hneg₁, _⟩ := hExtCol_d p₁ hge₁
        obtain ⟨heq₂, ht₂, _, _, ht0₂, hpos₂, hneg₂, _⟩ := hExtCol_s p₂ hge₂
        have hs1 := htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
          ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht₁), mem_ball_zero_iff.mpr ht0₁⟩
        have hs2 := htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
          ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht₂), mem_ball_zero_iff.mpr ht0₂⟩
        have hzx := T6.injective (heq₁.symm ▸ hs1.2) (heq₂.symm ▸ hs2.2) hEq
        rw [heq₁, heq₂] at hzx
        have hpair := e_r2.injOn hs1.1 hs2.1 (by rw [congrFun he_eq2, congrFun he_eq2]; exact hzx)
        have hre := congrArg (fun q : r₂.surface.sites.ambientSurface × ℂ => q.2.re) hpair
        dsimp only at hre
        cases hf : i₂.1.2
        · have h1 := hneg₁ (by simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf])
          have h2 := hpos₂ hf
          linarith
        · have h1 := hpos₁ (by simp [i₂d, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, hf])
          have h2 := hneg₂ hf
          linarith
  have hGA_caps_disj_S2 : Disjoint G_A.capsCarrier S₂'.toThickened.thickening := by
    rw [hS2'_thick, Set.disjoint_left]; intro y hyC hyS
    rcases hGA_caps hyC with ⟨z, hz, rfl⟩
    have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
        r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbd)) :=
      image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
    rcases hS2_tube hyS with ⟨z', hz', hEq⟩
    have hz'W : z' ∈ T6.W := by
      rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
    have hzx := T6.injective (hUc0_W i₂d (hKbd_sub hz)) hz'W hEq.symm
    exact Set.disjoint_left.mp hSep_d hz (hzx ▸ hsub hz')
  have hGA_openCaps_disj : Disjoint G_A.openCapsCarrier (S₂'.toThickened.thickening ∪ G_A.bodyCarrier) :=
    Disjoint.union_right (hGA_caps_disj_S2.mono_left (uniDual_openCapsCarrier_subset_capsCarrier G_A))
      (Disjoint.union_left (disjoint_iUnion_left.mpr fun l => G_A.child_openCaps_disj_body (Sum.inl l))
        (disjoint_iUnion_left.mpr fun l => G_A.child_openCaps_disj_body (Sum.inr l)))
  have hGA_car_disj_r3 : Disjoint G_A.carrier (T6.Φ '' r₃.surface.image) := by
    have hr3_sub_h2 : r₃.surface.image ⊆ U_c0 i₂ ∪ r₂.surface.image := fun x hx => by
      by_cases hA : x ∈ (dec.h₂ i₁ i₂).attachingBoundary.support
      · rw [(ha₂.entry i₂).framedCircle_image_eq] at hA
        exact Or.inr (r₂.surface.outgoingBoundary_subset_interior i₂.1 hA).1
      · exact Or.inl (hUc0_int i₂ ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body hx), hA⟩)
    rw [Set.disjoint_left]; intro y hy ⟨x, hx, hEqx⟩
    have hy_case : y ∈ T6.Φ '' K_bd ∨ ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = T6.Φ ((dec.h₂ i₁ i₂d).attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p)))) := by
      rcases hy with hb | hc
      · exact hGA_body y hb
      · exact Or.inl (hGA_caps hc)
    rcases hy_case with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · have hzx := T6.injective (hUc0_W i₂d (hKbd_sub hz)) (hr₃_W hx) hEqx.symm
      rcases hr3_sub_h2 (hzx ▸ hx) with hU2 | hR2
      · exact Set.disjoint_left.mp (hUc0_pw hi₂_ne) (hKbd_sub hz) hU2
      · exact Set.disjoint_left.mp (hUc0_disj i₂d) (hKbd_sub hz) (r₂.body hR2)
    · obtain ⟨heq, ht, hside, _, ht0, hpos, hneg, _⟩ := hExtCol_d p hge
      have hs1 := htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
        ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩
      have hzx := T6.injective (heq.symm ▸ hs1.2) (hr₃_W hx) hEqx.symm
      rw [heq] at hzx
      rcases hr3_sub_h2 (hzx ▸ hx) with hU2 | ⟨s, hs, hEqs⟩
      · exact hUc0_side i₂ i₂d hi₂_ne.symm _ _ ht hside.le hpos hneg hU2
      · have hs2 := htube2_sub (a := (s, 0)) ⟨hsurf2_sub hs, mem_ball_self hρt0_pos⟩
        have hpair := e_r2.injOn hs1.1 hs2.1 (by rw [congrFun he_eq2, congrFun he_eq2]; exact hEqs.symm)
        have hw0 : (i₂d.1.2.outletCoordinates _).2 = 0 := congrArg Prod.snd hpair
        cases hf : i₂d.1.2
        · have := hpos hf; rw [hw0] at this; simp at this
        · have := hneg hf; rw [hw0] at this; simp at this
  have hGA_car_disj_r2 : Disjoint G_A.carrier (T6.Φ '' r₂.surface.image) := by
    rw [Set.disjoint_left]; intro y hy ⟨_, ⟨s, hs, rfl⟩, hEq_s⟩
    have hy_case : y ∈ T6.Φ '' K_bd ∨ ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = T6.Φ ((dec.h₂ i₁ i₂d).attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p)))) := by
      rcases hy with hb | hc'
      · exact hGA_body y hb
      · exact Or.inl (hGA_caps hc')
    rcases hy_case with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · have hzx := T6.injective (hUc0_W i₂d (hKbd_sub hz)) (hr₂_W ⟨s, hs, rfl⟩) hEq_s.symm
      exact Set.disjoint_left.mp (hUc0_disj i₂d) (hKbd_sub hz) (r₂.body (hzx ▸ ⟨s, hs, rfl⟩))
    · obtain ⟨heq, ht, _, _, ht0, hpos, hneg, _⟩ := hExtCol_d p hge
      have hs1 := htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
        ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩
      have hs2 := htube2_sub (a := (s, 0)) ⟨hsurf2_sub hs, mem_ball_self hρt0_pos⟩
      have h1 := T6.injective (heq.symm ▸ hs1.2) hs2.2 hEq_s.symm
      rw [heq] at h1
      have h2 := e_r2.injOn hs1.1 hs2.1 (by rw [congrFun he_eq2, congrFun he_eq2]; exact h1)
      have hw0 : (i₂d.1.2.outletCoordinates _).2 = 0 := congrArg Prod.snd h2
      cases hf : i₂d.1.2
      · have := hpos hf; rw [hw0] at this; simp at this
      · have := hneg hf; rw [hw0] at this; simp at this
  refine Nonempty.intro {
    b₂ := b₂, S₂ := S₂, j := j
    b₂' := b₂', S₂' := S₂', j' := j'
    G_A := G_A, S_B := S_B
    e_r2 := e_r2, U_surf2 := U_surf2, O_band_far := O_band_far
    V_gd := V_gd, K_hd_in := K_hd_in
    ρ_tube0 := ρ_tube0, ρ_base := ρ_base, ρ_tor := ρ_tor, lam_tor := lam_tor
    Λ_c := Λ_c, δ_A := δ_A, δ_B := δ_B
    ρ_tube2 := ρ_tube2, ρ_nK := ρ_nK, ρ_r3far := ρ_r3far, ρ_hdin := ρ_hdin
    ε_far := ε_far, ε_gd := ε_gd, η₃ := η₃, η₃d := η₃d
    he_eq2 := he_eq2, hsurf2_sub := hsurf2_sub, hρt0_pos := hρt0_pos, htube2_sub := htube2_sub
    hρ0 := hρ0, hρ_tube2 := hρ_tube2, hρ_tube0 := hρ_tube0, hρ_nK := hρ_nK
    hρ_r3far_lt := hρ_r3far_lt, hρ_hdin_lt := hρ_hdin_lt, hρ_far_lt := hρ_far_lt
    hρtor_pos := hρtor_pos, hρtor_le := hρtor_le, hρtor_eq := rfl
    hlam0 := hlam0, hlam1 := hlam1, hlam_eq := rfl
    hΛc0 := hΛc0, hΛc2 := hΛc2, hδA0 := hδA0, hδA8 := hδA8, hδB0 := hδB0, hδB8 := hδB8
    hεfar_pos := hεfar_pos, hεfar_η3 := hεfar_η3, hεfar_t2 := hεfar_t2, hεgd_pos := hεgd_pos
    hη₃_sites := hη₃_sites, hη₃d_sites := hη₃d_sites
    hS2_W := hS2_W, hS2_tube := hS2_tube
    hS2_torNorm := fun t w ht hy hw => by simpa [ρ_tor] using hS2_torNorm j₀ t w ht (by rw [hej]; exact hy) hw
    hS2_torEq := fun z => by dsimp only [j]; rw [hS2_torEq j₀, hej]
    hS2'_thick := hS2'_thick, hS2'_tor_ext := hS2'_tor_ext, hS2'_tor_eq := hS2'_tor_eq
    hS2'_tor_nK := hS2'_tor_nK
    hGA_col := hGA_col, hSB_col := hSB_col, hGA_W := hGA_W
    hGA_caps_W := fun _ hGA => by rcases hGA_caps hGA with ⟨z, hz, rfl⟩; exact ⟨z, hUc0_W i₂d (hKbd_sub hz), rfl⟩
    hGA_car_nK := hGA_car_nK
    hGA_inter_S2 := hGA_inter_S2, hSB_inter_S2 := hSB_inter_S2
    hGA_disj_SB := hGA_disj_SB, hGA_caps_disj_S2 := hGA_caps_disj_S2
    hGA_openCaps_disj := hGA_openCaps_disj
    hGA_car_disj_r3 := hGA_car_disj_r3, hGA_car_disj_r2 := hGA_car_disj_r2
    hGA_rot_avoid := fun {c} hc0 hc {β ρ_s} hβ0 hβ hρs0 hρs =>
      uniDual_disj_subGropeRot_irrel G_A hc0 hc hβ hρs0 _ _ (hGA_rot_avoid hc0 hc hβ0 hβ hρs0 hρs)
    hr3_band_sub_chart := hr3_band_sub_chart, hObf_eq := hObf_eq, hSep_r3far := hSep_r3far
    hVgd_eq := hVgd_eq, hVgd_thick := hεgd_thick.trans hVgd'_mem
    hOut2d_eq := by simpa [i₂d, p1bStep3_dualStage2Outlet] using hOut2_eq i₂d
    hKhdin_split := hKhdin_split, hSep_hdin := hSep_hdin
    hρnK_sub := (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))).trans hρnK_sub
  }

set_option maxHeartbeats 2400000 in
private theorem uniDual_stage2_build_preExt
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {K_ext K_self : Set M} (hKext_cl : IsClosed K_ext) (hKself_cl : IsClosed K_self)
    (hK_tor : Disjoint (K_ext ∪ K_self)
      (T6.Φ '' ((dec.r₂ i₁).surface.chart ''
        (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))))
    (hK_h2d_rest : Disjoint (T6.Φ '' ((dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support \
      ⋃ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
        (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet)
        (i₅ : (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet)
        (o : (dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅).Outlet),
        ((dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅).outletCircle o).support))
      (K_ext ∪ K_self))
    (hS6 : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet)
      (i₅ : (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet)
      (U₅ : Set complexTwoSpace),
      IsOpen U₅ → U₅ ⊆ T6.W →
      (dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅).interiorSupport ⊆ U₅ →
      Disjoint U₅ (dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅).surface.attachingBoundary.support →
      UniDualStage6AvoidSpec (K := OG.obstacleWExt)
        (dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅)
        (dec.h₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅) T6.W U₅ T6.Φ (K_ext ∪ K_self)) :
    Nonempty (UniDualStage2PreExtPkg T6 dec i₁ i₂ K_ext K_self) := by
  classical
  obtain ⟨P5⟩ := uniDual_stage2_build_step5 T6 dec i₁ i₂ hKext_cl hKself_cl hK_tor hK_h2d_rest hS6
  let i₂d : (dec.r₂ i₁).Outlet := p1bStep3_dualStage2Outlet dec i₂
  have hi₂_ne : i₂d ≠ i₂ := p1bStep3_dualStage2Outlet_ne dec i₂
  let K_caps : Set M := K_ext ∪ K_self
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
  -- Step 6: 3-piece partition of `T6.Φ '' r₃.surface.image` (`R3_in ∪ S₂'.thickening ∪ S_B.coreSurface`)!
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
      · dsimp only
        simp only [Bool.not_true]
        rw [← p1bStep3_sub1E_torusSwapAB4D_extBasisTrue_core P5.hΛc0 P5.hΛc2 (by linarith [P5.hδB8]) hu_hi, P5.hS2_torEq]
      · dsimp only
        rw [P5.hS2_torEq]
    rw [htor, P5.hlam_eq]
    cases hf : i₂.1.2
    · simp only [hf] at hcore ⊢
      rw [hcore]
      simp [HandleSites.outletChart, rotateNormal_one, z_u, P5.hlam_eq]; rfl
    · simp only [hf] at hcore ⊢
      rw [hcore]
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
      fun _ ⟨hz_lo, _⟩ => uniDual_norm_gt_mem_planeChartSource r₃.surface.sites P5.hη₃_sites (by linarith [P5.hεfar_η3])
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
    · rw [P5.hObf_eq] at hx_far
      rcases hx_far with ⟨z, ⟨hz_lo, _⟩, rfl⟩
      have hz_le1 : ‖z‖ ≤ 1 :=
        mem_closedUnitDisk_iff.mp ((r₃.surface.sites.planeInclusion_mem_surface_iff
          (uniDual_norm_gt_mem_planeChartSource r₃.surface.sites P5.hη₃_sites (by linarith [P5.hεfar_η3]))).mp hx_s)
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
          (uniDual_norm_gt_mem_planeChartSource r₃.surface.sites P5.hη₃_sites (by linarith [P5.hεfar_η3]))).mp hx_s)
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
          rw [P5.hlam_eq]
          simpa [dite_eq_right hu_ne_z, Complex.real_smul] using hu_eq
        rw [hzu] at hcol
        rw [← hcol, P5.S_B.coreSurface_eq]; left
        let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_hi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hp_punc : p_u ∈ puncturedDiscBase P5.S_B.toThickened.genus P5.S_B.genus_pos := fun l => by
          by_contra hlt; push Not at hlt
          have := punctureBall_norm_lt_quarter P5.S_B.genus_pos l hlt.le
          linarith [P5.hδB8]
        exact ⟨handleToEuc4 p_u, ⟨p_u, ⟨hp_punc, rfl⟩, rfl⟩, rfl⟩
    · left; left; exact ⟨_, ⟨x, ⟨hx_s, hx_in⟩, rfl⟩, rfl⟩
  -- Step 7: Build FULL `Z_core := T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ T6.Φ '' r₂.surface.image`!
  let Z_core : Set M := T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ T6.Φ '' r₂.surface.image
  let α_ext : ℝ := gropeShiftBound 3
  have hαext0 : 0 < α_ext := by dsimp [α_ext, gropeShiftBound]; positivity
  have hαext16 : α_ext ≤ 1 / 16 := (gropeShiftBound_le_200 3).trans (by norm_num)
  obtain ⟨ρ_ext, hρext0, hρext_sin, hρext32⟩ :
      ∃ ρ_ext : ℝ, 0 < ρ_ext ∧ ρ_ext ≤ Real.sin α_ext / 8 ∧ ρ_ext ≤ 1 / 32 := by
    have hα_lt_pi : α_ext < Real.pi := by linarith [Real.two_le_pi]
    exact ⟨min (Real.sin α_ext / 8) (1 / 32),
      lt_min (by have := Real.sin_pos_of_pos_of_lt_pi hαext0 hα_lt_pi; positivity) (by norm_num),
      min_le_left _ _, min_le_right _ _⟩
  have hZcore_disj_proj : Disjoint Z_core
      (P5.S₂'.torusMap P5.j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) :=
    uniDual_stage2_zcore_disj_proj T6 dec i₁ i₂ hr₂_W hh2d_W P5.he_eq2 P5.hsurf2_sub P5.hρt0_pos P5.htube2_sub
      P5.hρ_tube0 P5.hρ_hdin_lt P5.hρtor_pos P5.hρtor_le P5.hρtor_eq P5.hlam0 P5.hlam1 P5.hlam_eq
      hαext0 hαext16 hρext0 hρext_sin hρext32 P5.hη₃d_sites P5.hVgd_eq P5.hVgd_thick P5.hOut2d_eq
      P5.hKhdin_split P5.hSep_hdin P5.S₂ P5.S₂' P5.j P5.j' P5.hS2'_thick P5.hS2_tube P5.hS2_torEq P5.hS2'_tor_eq
  have hZcore_rot_disj : ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
      {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3)
      (hρs : ρ_ext ≤ |Real.sin β| / 8),
      have hρ32 : ρ_ext ≤ 1 / 32 := by
        have h1 : |Real.sin β| ≤ 1 / 200 := Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 3))
        linarith
      Disjoint ((P5.G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρext0 hρ32).1.carrier Z_core := by
    intro c hc0 hc β hβ0 hβ hρs hρ32
    exact Disjoint.union_right ((P5.hGA_rot_avoid hc0 hc hβ0 hβ hρext0 hρs).mono_right subset_union_left)
      (P5.hGA_car_disj_r2.mono_left (uniDual_shrinkOuterCollar_subGropeRot_sub P5.G_A hc0 hc hβ hρext0 hρ32))
  have hSB_core_clean_B : ∀ u : Euc2, 1 - P5.δ_B / 4 ≤ ‖u‖ → ‖u‖ < 1 →
      P5.S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W) \ (K_caps ∪ Z_core) := fun u hu_loB hu_hi => by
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
    have hpt_W : r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_u) ∈ T6.W :=
      hr₃_W ⟨r₃.surface.sites.planeInclusion z_u, r₃.surface.sites.plane_mem_surface hz_pd, rfl⟩
    refine ⟨⟨_, hpt_W, rfl⟩, fun hbad => ?_⟩
    rcases hbad with hK | hZ
    · have hch := (P5.hr3_band_sub_chart z_u hz_gt_far hz_lt1.le).2.2
      rw [hch, HandleSites.outletChart_base] at hK
      have hwn : ‖((i₂.1.2.signedDistance (1 - ‖z_u‖) : ℝ) : ℂ)‖ ≤ P5.ρ_nK := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have : |i₂.1.2.signedDistance (1 - ‖z_u‖)| = 1 - ‖z_u‖ := by
          cases i₂.1.2
          · simp [TorusFactor.signedDistance, abs_of_nonneg (by linarith : 0 ≤ 1 - ‖z_u‖)]
          · simp only [TorusFactor.signedDistance, neg_sub]
            rw [abs_of_nonpos (by linarith : ‖z_u‖ - 1 ≤ 0)]; ring
        rw [this, hz_norm]; nlinarith [P5.hρtor_eq, P5.hρ_nK, P5.hρtor_pos]
      exact (P5.hρnK_sub ⟨(r₂.surface.sites.generatingCircle i₂.1.1.1 i₂.1.2 (radialDirection z_u), _),
        ⟨⟨i₂.1.2.coordinateCircle (radialDirection z_u),
          axes_subset_puncturedTorus (coordinateCircle_axes _ _), rfl⟩, mem_closedBall_zero_iff.mpr hwn⟩, rfl⟩).2 hK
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
  exact ⟨{
    b₂' := P5.b₂', S₂' := P5.S₂', j' := P5.j', G_A := P5.G_A, S_B := P5.S_B
    Λ_c := P5.Λ_c, ρ_tor := P5.ρ_tor, lam_tor := P5.lam_tor, δ_A := P5.δ_A, δ_B := P5.δ_B
    α_ext := α_ext, ρ_ext := ρ_ext, R3_in := R3_in
    hΛc0 := P5.hΛc0, hΛc2 := P5.hΛc2
    hρtor0 := P5.hρtor_pos, hρtor4 := hρtor4
    hlam0 := P5.hlam0, hlam1 := P5.hlam1
    hδA0 := P5.hδA0, hδA8 := P5.hδA8, hδB0 := P5.hδB0, hδB8 := P5.hδB8
    hαext0 := hαext0, hαext_le := le_rfl
    hρext0 := hρext0, hρext_sin := hρext_sin, hρext32 := hρext32
    hR3in_cl := hR3in_cl, hR3in_disj_tor := hR3in_disj_tor, hr3_partition := hr3_partition
    hS2'_W := fun _ hy => P5.hS2_W (P5.hS2'_thick ▸ hy)
    hS2'_tor_nK := P5.hS2'_tor_nK
    hGA_col := P5.hGA_col, hSB_col := P5.hSB_col
    hGA_W := P5.hGA_W, hGA_caps_W := P5.hGA_caps_W
    hGA_car_nK := P5.hGA_car_nK
    hGA_inter_S2 := P5.hGA_inter_S2, hSB_inter_S2 := P5.hSB_inter_S2
    hGA_disj_SB := P5.hGA_disj_SB, hGA_caps_disj_S2 := P5.hGA_caps_disj_S2
    hGA_openCaps_disj := P5.hGA_openCaps_disj, hGA_car_disj_r3 := P5.hGA_car_disj_r3
    hZcore_disj_proj := hZcore_disj_proj, hZcore_rot_disj := @hZcore_rot_disj
    hSB_collar_r3 := hSB_collar_r3, hSB_core_clean_B := hSB_core_clean_B
    huInv_open := by rw [P5.hlam_eq]; exact huInv_open
  }⟩

set_option maxHeartbeats 2400000 in
private theorem uniDual_stage2_build_tMinus
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {K_ext K_self : Set M} (hKext_cl : IsClosed K_ext) (hKself_cl : IsClosed K_self)
    (hK_tor : Disjoint (K_ext ∪ K_self)
      (T6.Φ '' ((dec.r₂ i₁).surface.chart ''
        (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))))
    (hK_h2d_rest : Disjoint (T6.Φ '' ((dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support \
      ⋃ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
        (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet)
        (i₅ : (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet)
        (o : (dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅).Outlet),
        ((dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅).outletCircle o).support))
      (K_ext ∪ K_self))
    (hS6 : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet)
      (i₅ : (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet)
      (U₅ : Set complexTwoSpace),
      IsOpen U₅ → U₅ ⊆ T6.W →
      (dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅).interiorSupport ⊆ U₅ →
      Disjoint U₅ (dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅).surface.attachingBoundary.support →
      UniDualStage6AvoidSpec (K := OG.obstacleWExt)
        (dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅)
        (dec.h₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅) T6.W U₅ T6.Φ (K_ext ∪ K_self)) :
    Nonempty (UniDualStage2TMinusPkg T6 dec i₁ i₂ K_ext K_self) := by
  classical
  let i₂d : (dec.r₂ i₁).Outlet := p1bStep3_dualStage2Outlet dec i₂
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  let K_caps : Set M := K_ext ∪ K_self
  have hKcaps_cl : IsClosed K_caps := hKext_cl.union hKself_cl
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hr₂_W : r₂.surface.image ⊆ T6.W := (r₂.body.trans (Tower.stage (dec.h₂ i₁))).trans hs₂
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  let Z_core : Set M := T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ T6.Φ '' r₂.surface.image
  have hZcore_cl : IsClosed Z_core :=
    (((dec.h₂ i₁ i₂d).compact_support.image_of_continuousOn (T6.smooth.continuousOn.mono hh2d_W)).union
      (r₂.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₂_W))).isClosed
  obtain ⟨⟨b₂', S₂', j', G_A, S_B, Λ_c, ρ_tor, lam_tor, δ_A, δ_B, α_ext, ρ_ext, R3_in,
      hΛc0, hΛc2, hρtor0, hρtor4, hlam0, hlam1, hδA0, hδA8, hδB0, hδB8,
      hαext0, hαext_le, hρext0, hρext_sin, hρext32,
      hR3in_cl, hR3in_disj_tor, hr3_partition, hS2'_W, hS2'_tor_nK,
      hGA_col, hSB_col, hGA_W, hGA_caps_W, hGA_car_nK,
      hGA_inter_S2, hSB_inter_S2, hGA_disj_SB, hGA_caps_disj_S2, hGA_openCaps_disj, hGA_car_disj_r3,
      hZcore_disj_proj, hZcore_rot_disj, hSB_collar_r3, hSB_core_clean_B, huInv_open⟩⟩ :=
    uniDual_stage2_build_preExt T6 dec i₁ i₂ hKext_cl hKself_cl hK_tor hK_h2d_rest hS6
  let V_amb : Set M := (T6.Φ '' T6.W) \ (G_A.capsCarrier ∪ R3_in)
  have hVamb_o : IsOpen V_amb :=
    T6.openV.sdiff ((SmoothModelGrope4D.isCompact_capsCarrier G_A).isClosed.union hR3in_cl)
  have hVamb_tor : S₂'.torusMap j' '' modelPuncturedTorus4D ⊆ V_amb := fun y hy => by
    have hS : y ∈ S₂'.toThickened.thickening := by rw [S₂'.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j', hy⟩)
    refine ⟨hS2'_W hS, ?_⟩
    rintro (hGA | hR3)
    · exact Set.disjoint_left.mp hGA_caps_disj_S2 hGA hS
    · exact Set.disjoint_left.mp hR3in_disj_tor hR3 hy
  obtain ⟨ε_ext, δ_B', b_ext, T_ext, D_ext, hε0, _, _, hδB'0, hδB'4, hεΛ_half,
      hText_body_sub, hText_caps_sub, _, hText_body_Z, hText_caps_Z,
      hText_disj_S2, hText_disj_SB, hText_inter_D, hDext_injOn, hDext_sub, hDext_Z, _,
      hDext_formula, hDext_hits⟩ :=
    p1bStep3A_exterior_TMinus_coreAvoid (a := 2) S₂' j' G_A S_B
      hδA0 hδA8 hΛc0 hΛc2 hδB0 hδB8 hΛc0 hΛc2 hGA_col hSB_col
      hGA_inter_S2 hSB_inter_S2 hGA_disj_SB hGA_openCaps_disj
      (ε_max := 1 / 8) (by norm_num) hαext0 hαext_le hρext0 hρext_sin
      V_amb hVamb_o hVamb_tor (hW_obs.mono_left sdiff_subset)
      (Set.disjoint_left.mpr fun _ h ho => h.2 (Or.inl (uniDual_openCapsCarrier_subset_capsCarrier G_A ho)))
      K_caps hKcaps_cl hS2'_tor_nK Z_core hZcore_cl hZcore_disj_proj @hZcore_rot_disj
  let K_avoid : Set M := K_caps ∪ Z_core
  have hText_car_clean : T_ext.carrier ⊆ (T6.Φ '' T6.W) \ (K_avoid ∪ S₂'.toThickened.thickening ∪ T6.Φ '' r₃.surface.image) := by
    rintro y (hb | hc)
    · have hW : y ∈ T6.Φ '' T6.W := by
        rcases hText_body_sub hb with hGA | ⟨hV, _⟩
        · exact hGA_W hGA
        · exact hV.1
      have hnK : y ∉ K_caps := by
        rcases hText_body_sub hb with hGA | ⟨_, hnot⟩
        · exact Set.disjoint_left.mp hGA_car_nK (Or.inl hGA)
        · exact fun h => hnot (Or.inl (Or.inr h))
      have hnZ : y ∉ Z_core := Set.disjoint_left.mp hText_body_Z hb
      have hnS2 : y ∉ S₂'.toThickened.thickening := Set.disjoint_left.mp hText_disj_S2 hb
      have hnR3 : y ∉ T6.Φ '' r₃.surface.image := fun hr3 => by
        rcases hr3_partition hr3 with (hR3 | hS2) | hSB
        · rcases hText_body_sub hb with hGA | ⟨hV, _⟩
          · exact Set.disjoint_left.mp hGA_car_disj_r3 (Or.inl hGA) hr3
          · exact hV.2 (Or.inr hR3)
        · exact hnS2 hS2
        · exact Set.disjoint_left.mp hText_disj_SB hb (S_B.toThickened.coreSurface_subset hSB)
      exact ⟨hW, fun h => h.elim (fun h1 => h1.elim (fun h2 => h2.elim hnK hnZ) hnS2) hnR3⟩
    · have hGA := hText_caps_sub hc
      exact ⟨hGA_caps_W hGA, fun h => h.elim (fun h1 => h1.elim
        (fun h2 => h2.elim (Set.disjoint_left.mp hGA_car_nK (Or.inr hGA)) (Set.disjoint_left.mp hText_caps_Z hc))
        (Set.disjoint_left.mp hGA_caps_disj_S2 hGA))
        (Set.disjoint_left.mp hGA_car_disj_r3 (Or.inr hGA))⟩
  have hDext_clean : Set.range D_ext.disc.framing ⊆ (T6.Φ '' T6.W) \ (K_avoid ∪ S₂'.toThickened.thickening) := fun y hy => by
    have h1 := hDext_sub hy
    exact ⟨h1.1.1, fun h => h.elim (fun h2 => h2.elim (fun hK => h1.2 (Or.inl (Or.inr hK))) (Set.disjoint_left.mp hDext_Z hy))
      (fun hS => h1.2 (Or.inl (Or.inl hS)))⟩
  have hText_caps_disj_D : Disjoint T_ext.capsCarrier (Set.range D_ext.disc.framing) :=
    Set.disjoint_left.mpr fun _ hc hD => (hDext_sub hD).1.2 (Or.inl (hText_caps_sub hc))
  have hDext_r3_to_SB : ∀ y ∈ Set.range D_ext.disc.framing, y ∈ T6.Φ '' r₃.surface.image → y ∈ S_B.toThickened.coreSurface := by
    intro y hD hr3
    rcases hr3_partition hr3 with (hR3 | hS2) | hSB
    · exact ((hDext_sub hD).1.2 (Or.inr hR3)).elim
    · exact ((hDext_sub hD).2 (Or.inl (Or.inl hS2))).elim
    · exact hSB
  exact ⟨{
    b₂' := b₂', S₂' := S₂', j' := j', S_B := S_B
    Λ_c := Λ_c, ρ_tor := ρ_tor, lam_tor := lam_tor, α_ext := α_ext, ρ_ext := ρ_ext
    δ_B := δ_B, ε_ext := ε_ext, δ_B' := δ_B'
    b_ext := b_ext, T_ext := T_ext, D_ext := D_ext
    hΛc0 := hΛc0, hΛc2 := hΛc2
    hρtor0 := hρtor0, hρtor4 := hρtor4
    hlam0 := hlam0, hlam1 := hlam1
    hρext0 := hρext0, hρext32 := hρext32
    hδB0 := hδB0, hδB8 := hδB8
    hε0 := hε0, hδB'0 := hδB'0, hδB'4 := hδB'4, hεΛ := by linarith
    hText_car_clean := hText_car_clean, hText_inter_D := hText_inter_D
    hText_caps_disj_D := hText_caps_disj_D, hDext_injOn := hDext_injOn
    hDext_clean := hDext_clean, hDext_r3_to_SB := hDext_r3_to_SB
    hDext_formula := hDext_formula, hDext_hits := hDext_hits
    hSB_collar_r3 := hSB_collar_r3
    hSB_core_clean := fun u hu_lo hu_hi => hSB_core_clean_B u (by linarith) hu_hi
    huInv_open := huInv_open
  }⟩

set_option maxHeartbeats 4800000 in
/-- **Core Full-Support Stage-2 Dual-Sphere Factory (`p1bStep3_uniDual_stage2_dualFactory_of_stage6Spec`)**:
Given any `T6`, `dec`, `(i₁, i₂)` (with dual `i₂d := p1bStep3_dualStage2Outlet dec i₂`), closed
`K_ext` and `K_self` whose union avoids handle `i₂.1.1` of `r₂` and `(dec.h₂ i₁ i₂d).support \ B₆d`,
and any Stage-6 `UniDualStage6AvoidSpec` family `hS6` on `dec.h₂ i₁ i₂d` avoiding `K_ext ∪ K_self`,
builds a complete `P1BStep3Stage3DualSpheres` packet on `(dec.r₃ i₁ i₂).surface` whose dual spheres
are **100% disjoint from `K_ext ∪ K_self ∪ T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ T6.Φ '' (dec.r₂ i₁).surface.image`**
(including EVERY Stage-6 surface and `.first` cap inside `dec.h₂ i₁ i₂d`!) with exact unique
4D-transverse hits on `F_patch ⊆ (dec.r₃ i₁ i₂).surface`! -/
theorem p1bStep3_uniDual_stage2_dualFactory_of_stage6Spec
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {K_ext K_self : Set M} (hKext_cl : IsClosed K_ext) (hKself_cl : IsClosed K_self)
    (hK_tor : Disjoint (K_ext ∪ K_self)
      (T6.Φ '' ((dec.r₂ i₁).surface.chart ''
        (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))))
    (hK_h2d_rest : Disjoint (T6.Φ '' ((dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support \
      ⋃ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
        (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet)
        (i₅ : (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet)
        (o : (dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅).Outlet),
        ((dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅).outletCircle o).support))
      (K_ext ∪ K_self))
    (hS6 : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet)
      (i₅ : (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet)
      (U₅ : Set complexTwoSpace),
      IsOpen U₅ → U₅ ⊆ T6.W →
      (dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅).interiorSupport ⊆ U₅ →
      Disjoint U₅ (dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅).surface.attachingBoundary.support →
      UniDualStage6AvoidSpec (K := OG.obstacleWExt)
        (dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅)
        (dec.h₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄ i₅) T6.W U₅ T6.Φ (K_ext ∪ K_self))
    (N : ℕ) :
    Nonempty (P1BStep3Stage3DualSpheres T6 dec i₁ i₂
      (K_ext ∪ T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
        T6.Φ '' (dec.r₂ i₁).surface.image) K_self N) := by
  classical
  let i₂d : (dec.r₂ i₁).Outlet := p1bStep3_dualStage2Outlet dec i₂
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  let K_caps : Set M := K_ext ∪ K_self
  have hKcaps_cl : IsClosed K_caps := hKext_cl.union hKself_cl
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hr₂_W : r₂.surface.image ⊆ T6.W := (r₂.body.trans (Tower.stage (dec.h₂ i₁))).trans hs₂
  have hr₃_W : r₃.surface.image ⊆ T6.W :=
    r₃.body.trans ((dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂)).trans ((Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂))
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  let Z_core : Set M := T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ T6.Φ '' r₂.surface.image
  have hZcore_cl : IsClosed Z_core :=
    ((dec.h₂ i₁ i₂d).compact_support.image_of_continuousOn (T6.smooth.continuousOn.mono hh2d_W)).isClosed.union
      (r₂.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₂_W)).isClosed
  let K_avoid : Set M := K_caps ∪ Z_core
  have hKavoid_cl : IsClosed K_avoid := hKcaps_cl.union hZcore_cl
  have hr3_cl : IsClosed (T6.Φ '' r₃.surface.image) :=
    (r₃.surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₃_W)).isClosed
  obtain ⟨⟨b₂', S₂', j', S_B, Λ_c, ρ_tor, lam_tor, α_ext, ρ_ext, δ_B, ε_ext, δ_B',
      b_ext, T_ext, D_ext, hΛc0, hΛc2, hρtor_pos, hρtor4, hlam0, hlam1, hρext0, hρext32,
      hδB0, hδB8, hε0, hδB'0, hδB'4, hεΛ, hText_car_clean, hText_inter_D, hText_caps_disj_D,
      hDext_injOn, hDext_clean, hDext_r3_to_SB, hDext_formula, hDext_hits,
      hSB_collar_r3, hSB_core_clean, huInv_open⟩⟩ :=
    uniDual_stage2_build_tMinus T6 dec i₁ i₂ hKext_cl hKself_cl hK_tor hK_h2d_rest hS6
  let U_32 : Set M := (T6.Φ '' T6.W) \ (K_avoid ∪ S₂'.toThickened.thickening ∪ T6.Φ '' r₃.surface.image ∪ Set.range D_ext.disc.framing)
  have hU32_o : IsOpen U_32 :=
    T6.openV.sdiff (((hKavoid_cl.union S₂'.toThickened.isCompact_thickening.isClosed).union hr3_cl).union
      (isCompact_range D_ext.disc.framing.continuous).isClosed)
  have hText_U32 : T_ext.carrier \ Set.range b_ext.map ⊆ U_32 := by
    rintro y ⟨hy, hnb⟩
    have hc := hText_car_clean hy
    refine ⟨hc.1, fun hbad => ?_⟩
    rcases hbad with h1 | hD
    · exact hc.2 h1
    · rcases hy with hb | hc'
      · exact hnb (hText_inter_D ▸ ⟨hb, hD⟩)
      · exact Set.disjoint_left.mp hText_caps_disj_D hc' hD
  obtain ⟨T_ext2, _, _, _, hT2_open_sub, _, hT2_car_sub, _, _, _, _⟩ :=
    p1bStep3_symContract_height3_to_height2_pushOff P.orient T_ext U_32 hU32_o
      (hW_obs.mono_left sdiff_subset) hText_U32
      (m := 0) (K_D := fun t : Fin 0 => Fin.elim0 t) (b_D := fun t : Fin 0 => Fin.elim0 t) (fun t : Fin 0 => Fin.elim0 t)
      (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
  have hT2_car_clean : T_ext2.carrier ⊆ (T6.Φ '' T6.W) \ (K_avoid ∪ S₂'.toThickened.thickening ∪ T6.Φ '' r₃.surface.image) := by
    intro y hy
    rcases hT2_car_sub hy with hU | hb
    · exact ⟨hU.1, fun h => hU.2 (Or.inl h)⟩
    · exact hText_car_clean (Or.inl (SmoothModelGrope4D.bdry_subset_bodyCarrier T_ext hb))
  have hDext_inj : Function.Injective D_ext.disc.framing := fun p₁ p₂ h => hDext_injOn (mem_univ _) (mem_univ _) h
  have hDext_open_disj_T2 : Disjoint (D_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) T_ext2.carrier := by
    rw [Set.disjoint_left]; rintro y ⟨p, hp, rfl⟩ hy
    rcases hT2_car_sub hy with hU | hb
    · exact hU.2 (Or.inr ⟨p, rfl⟩)
    · exact Set.disjoint_left.mp D_ext.open_disj_bdy ⟨p, hp, rfl⟩ hb
  have hT2_open_disj_Dext : Disjoint T_ext2.openCapsCarrier (Set.range D_ext.disc.framing) :=
    Set.disjoint_left.mpr fun _ ho hD => (hT2_open_sub ho).1.2 (Or.inr hD)
  obtain ⟨α_sp, ρ_sp, hα_sp, hρsp0, hρsp32, Δ0, M0_raw, hΔ_UZ, hM_UZ, hM_inj, hM_core,
      hΔ_open_M, hSp_pw, hΔ_sign, hΔ_fin, hΔ_nt, hΔ_bal⟩ :=
    p1bStep3A_lemma18_2_split_height0_avoid_ZT P.orient T_ext2 D_ext hDext_inj
      hDext_open_disj_T2 hT2_open_disj_Dext (T6.Φ '' T6.W) T6.openV hW_obs
      (K_avoid ∪ S₂'.toThickened.thickening) (hKavoid_cl.union S₂'.toThickened.isCompact_thickening.isClosed)
      (T6.Φ '' r₃.surface.image) hr3_cl
      (fun y hy => ⟨(hT2_car_clean hy).1, fun h => h.elim (fun h1 => (hT2_car_clean hy).2 (Or.inl h1))
        (fun h2 => (hT2_car_clean hy).2 (Or.inr h2))⟩)
      hDext_clean N
  have hMraw_core_eq : ∀ (q : Fin N) (u : ClosedD2),
      let s_q : ℝ := Real.sin (α_sp q)
      have hs_q : |s_q| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans (hα_sp q)).trans (by norm_num)
      (M0_raw q).disc.core u = D_ext.disc.framing (u, ⟨WithLp.toLp 2 ![0, s_q],
        mem_closedBall_zero_iff.mpr (uniDual_norm_zero_s_le_one hs_q)⟩) := by
    intro q u s_q hs_q
    rw [hM_core q u]
    change (D_ext.subCap (hα_sp q) hρsp0 hρsp32).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← (D_ext.subCap (hα_sp q) hρsp0 hρsp32).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩),
      ← D_ext.disc.extMap_eq]
    change D_ext.disc.extMap _ = D_ext.disc.extMap _
    congr 1; ext i; fin_cases i <;>
      simp [handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, s_q]
  have hMraw_S_only : ∀ (q : Fin N) (w : ClosedD2),
      (M0_raw q).disc.core w ∈ T6.Φ '' r₃.surface.image → (w : Euc2) = 0 := fun q w hw => by
    have hs_q : |Real.sin (α_sp q)| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans (hα_sp q)).trans (by norm_num)
    have hD_mem : (M0_raw q).disc.core w ∈ Set.range D_ext.disc.framing :=
      (hM_UZ q ((M0_raw q).disc.range_core_subset (mem_range_self w))).1
    have hSB_mem : (M0_raw q).disc.core w ∈ S_B.toThickened.coreSurface := hDext_r3_to_SB _ hD_mem hw
    have hHit := (hDext_hits (Real.sin (α_sp q)) hs_q).2.2.2.1 w ((M0_raw q).disc.core w) hSB_mem (hMraw_core_eq q w).symm
    exact congrArg Subtype.val hHit.1
  -- Step 9: Build flat patch `F_patch` (`r_c = ε_ext / (6 * Λ_c)`!), `z_patch`, `x_end`, `x_safe`, `r_z`, `r_hit`!
  let u_c : Euc2 := (1 - ε_ext / (2 * Λ_c)) • torusAntiE0
  let r_c : ℝ := ε_ext / (6 * Λ_c)
  have hrc0 : 0 < r_c := by dsimp [r_c]; positivity
  have hBall_bounds : ∀ u ∈ closedBall u_c (2 * r_c), 1 - δ_B' < ‖u‖ ∧ ‖u‖ < 1 := fun u hu => by
    have hεΛ_pos : 0 < ε_ext / Λ_c := div_pos hε0 hΛc0
    have hhalf : ε_ext / (2 * Λ_c) = (1 / 2 : ℝ) * (ε_ext / Λ_c) := by ring
    have huc_pos : 0 < 1 - ε_ext / (2 * Λ_c) := by linarith
    have huc_norm : ‖u_c‖ = 1 - ε_ext / (2 * Λ_c) := by
      dsimp only [u_c]; rw [norm_smul, Real.norm_of_nonneg huc_pos.le, norm_torusAntiE0, mul_one]
    have hdist : ‖u - u_c‖ ≤ 2 * r_c := by rwa [mem_closedBall, dist_eq_norm] at hu
    have h2rc : 2 * r_c = ε_ext / (3 * Λ_c) := by dsimp [r_c]; ring
    have hlo1 : ‖u_c‖ - ‖u - u_c‖ ≤ ‖u‖ := by
      have := norm_sub_norm_le u_c (u_c - u); rw [sub_sub_cancel, norm_sub_rev] at this; linarith
    have hhi1 : ‖u‖ ≤ ‖u_c‖ + ‖u - u_c‖ := by
      have := norm_add_le u_c (u - u_c); rwa [add_sub_cancel] at this
    have hfrac1 : ε_ext / (2 * Λ_c) + ε_ext / (3 * Λ_c) = (5 / 6 : ℝ) * (ε_ext / Λ_c) := by ring
    have hfrac2 : ε_ext / (2 * Λ_c) - ε_ext / (3 * Λ_c) = (1 / 6 : ℝ) * (ε_ext / Λ_c) := by ring
    constructor <;> linarith
  have hBall_lo : ∀ u ∈ closedBall u_c (2 * r_c), 1 / 2 < ‖u‖ := fun u hu => by
    have := (hBall_bounds u hu).1; linarith
  have hBall_hi : ∀ u ∈ closedBall u_c (2 * r_c), ‖u‖ < 1 := fun u hu => (hBall_bounds u hu).2
  have hCore_in : ∀ u ∈ closedBall u_c (2 * r_c),
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ (T6.Φ '' T6.W) \ K_avoid := fun u hu =>
    hSB_core_clean u (hBall_bounds u hu).1 (hBall_bounds u hu).2
  obtain ⟨b_F, F_patch, _, _, _, hF_inj, hF_bij, hF_rng_sub, _, hF_cm, hF_core⟩ :=
    p1bStep3_sub1E_build_flatPatch_on_collar S_B hrc0 hBall_lo hBall_hi
      (T6.Φ '' T6.W) T6.openV hW_obs K_avoid hKavoid_cl hCore_in
  let zOf : Euc2 → ℂ := fun u =>
    if hu : ‖u‖ = 0 then 0 else
    let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)), inv_mul_cancel₀ hu]
    (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
  let z_patch : ClosedD2 → ℂ := fun x => zOf (u_c + r_c • x.1)
  have hu_in_ball : ∀ x : ClosedD2, u_c + r_c • x.1 ∈ closedBall u_c (2 * r_c) := fun x => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrc0.le]
    nlinarith [mem_closedBall_zero_iff.mp x.2]
  have hz_props2 : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) ∧
      F_patch.core x = T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion (z_patch x))) := fun x => by
    obtain ⟨hu_lo, hu_hi⟩ := hBall_bounds (u_c + r_c • x.1) (hu_in_ball x)
    have hu_ne : ‖u_c + r_c • x.1‖ ≠ 0 := by linarith
    have hcol := hSB_collar_r3 (u_c + r_c • x.1) (by linarith) hu_hi.le
    have hzp_eq : z_patch x = (1 - ρ_tor * (1 + Λ_c * (1 - ‖u_c + r_c • x.1‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ hu_ne])⟩)).val := by
      dsimp only [z_patch, zOf]; rw [dite_eq_right hu_ne]
    rw [hzp_eq, hF_core x]
    exact ⟨hcol.2.1 hu_hi, hcol.2.2⟩
  have hrem2_sub_34 : r₃.surface.sites.remainingPlane (closedDisk 2) ⊆
      r₃.surface.sites.remainingPlane (closedDisk (3 / 4)) := by
    intro z hz
    rw [r₃.surface.sites.remainingPlane_iff] at hz ⊢
    intro p hp hmem
    exact hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))
  have hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4)) ∧
      F_patch.core x = T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion (z_patch x))) :=
    fun x => ⟨⟨(hz_props2 x).1.1, hrem2_sub_34 (hz_props2 x).1.2⟩, (hz_props2 x).2⟩
  have hz_cont : Continuous z_patch := by
    have hsub_ne : ∀ x : ClosedD2, ‖u_c + r_c • x.1‖ ≠ 0 := fun x => by linarith [hBall_lo _ (hu_in_ball x)]
    have haff : Continuous (fun x : ClosedD2 => u_c + r_c • x.1) :=
      continuous_const.add ((continuous_subtype_val : Continuous fun x : ClosedD2 => (x : Euc2)).const_smul r_c)
    have hdir_c : Continuous (fun x : ClosedD2 =>
        (⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hBall_lo _ (hu_in_ball x)]),
            inv_mul_cancel₀ (hsub_ne x)])⟩ : BoundaryS1)) :=
      ((haff.norm.inv₀ hsub_ne).smul haff).subtype_mk _
    have hEq : z_patch = fun x : ClosedD2 =>
        (1 - ρ_tor * (1 + Λ_c * (1 - ‖u_c + r_c • x.1‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hBall_lo _ (hu_in_ball x)]),
              inv_mul_cancel₀ (hsub_ne x)])⟩)).val := by
      funext x; dsimp only [z_patch, zOf]; rw [dite_eq_right (hsub_ne x)]
    rw [hEq]
    exact (continuous_const.sub (continuous_const.mul (continuous_const.add
      (continuous_const.mul (continuous_const.sub haff.norm))))).smul
      (continuous_subtype_val.comp ((uniDual_pinchBridgeCircle_continuous hlam0 hlam1.le).comp
        (unitCircleEquivBoundaryS1_A9.symm.continuous.comp hdir_c)))
  have hz_inj : Function.Injective z_patch := fun x₁ x₂ hEq => by
    have h1 : F_patch.core x₁ = F_patch.core x₂ := by rw [(hz_props x₁).2, (hz_props x₂).2, hEq]
    have h2 : (x₁, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) = (x₂, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      hF_inj h1
    exact (Prod.mk.inj h2).1
  have hz_open_sub : ∀ (O : Set Euc2), IsOpen O → O ⊆ OpenD2 →
      IsOpen (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ O}) := fun O hOo hOsub => by
    have hEq : z_patch '' {u : ClosedD2 | (u : Euc2) ∈ O} = zOf '' ((fun x : Euc2 => u_c + r_c • x) '' O) := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨u_c + r_c • x.1, ⟨x.1, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟨x, ball_subset_closedBall (hOsub hx)⟩, hx, rfl⟩
    rw [hEq]
    have hAff_open : IsOpen ((fun x : Euc2 => u_c + r_c • x) '' O) := by
      have hEq2 : (fun x : Euc2 => u_c + r_c • x) '' O = (fun u : Euc2 => r_c⁻¹ • (u - u_c)) ⁻¹' O := by
        ext u; constructor
        · rintro ⟨x, hx, rfl⟩
          change r_c⁻¹ • ((u_c + r_c • x) - u_c) ∈ O
          rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hrc0.ne', one_smul]
        · intro hu
          exact ⟨r_c⁻¹ • (u - u_c), hu, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hrc0.ne', one_smul, add_sub_cancel]⟩
      rw [hEq2]
      exact hOo.preimage ((continuous_id.sub continuous_const : Continuous fun u : Euc2 => u - u_c).const_smul r_c⁻¹)
    refine huInv_open _ hAff_open ?_
    rintro _ ⟨x, hx, rfl⟩
    have hm : u_c + r_c • x ∈ closedBall u_c (2 * r_c) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrc0.le]
      nlinarith [mem_ball_zero_iff.mp (hOsub hx)]
    exact ⟨by linarith [(hBall_bounds _ hm).1], (hBall_bounds _ hm).2⟩
  have hz_open_img : IsOpen (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) :=
    hz_open_sub OpenD2 isOpen_ball Subset.rfl
  -- Hit points `x_end q`, safe point `x_safe`, and radii `r_z, r_hit`!
  let x_end : Fin N → Euc2 := fun q => r_c⁻¹ • (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)) - u_c)
  have hxend_norm_lt : ∀ q : Fin N, ‖x_end q‖ < 1 / 16 := fun q => by
    have hs_q : |Real.sin (α_sp q)| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans (hα_sp q)).trans (by norm_num)
    have hdiff : extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)) - u_c =
        ((ε_ext / (2 * Λ_c)) * ((1 / 2 : ℝ) * ρ_ext * Real.sin (α_sp q))) • torusAntiE0 := by
      dsimp only [extMeridHitPt, extMeridHitRadius, u_c]; rw [← sub_smul]; congr 1; ring
    dsimp only [x_end]; rw [hdiff, smul_smul, norm_smul, norm_torusAntiE0, mul_one, Real.norm_eq_abs]
    have hcalc : r_c⁻¹ * ((ε_ext / (2 * Λ_c)) * ((1 / 2 : ℝ) * ρ_ext * Real.sin (α_sp q))) =
        (3 / 2 : ℝ) * ρ_ext * Real.sin (α_sp q) := by
      dsimp only [r_c]; field_simp [hε0.ne', hΛc0.ne']; ring
    rw [hcalc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos hρext0]
    nlinarith [hρext32, abs_nonneg (Real.sin (α_sp q))]
  have hxend_open0 : ∀ q : Fin N, x_end q ∈ OpenD2 := fun q =>
    mem_ball_zero_iff.mpr ((hxend_norm_lt q).trans (by norm_num))
  have hxend_eq_uh : ∀ q : Fin N, u_c + r_c • x_end q = extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)) := fun q => by
    dsimp only [x_end]; rw [smul_smul, mul_inv_cancel₀ hrc0.ne', one_smul, add_sub_cancel]
  have hxend_inj : Function.Injective x_end := fun q₁ q₂ hEq => by
    by_contra hne
    have h1 : extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q₁)) =
        extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q₂)) := by rw [← hxend_eq_uh q₁, ← hxend_eq_uh q₂, hEq]
    have h2 := congrArg (fun v : Euc2 => v 0) h1
    simp only [extMeridHitPt, extMeridHitRadius, PiLp.smul_apply, smul_eq_mul, torusAntiE0, Matrix.cons_val_zero, mul_neg, mul_one] at h2
    have hsin_eq : Real.sin (α_sp q₁) = Real.sin (α_sp q₂) := by
      have hcoef : (ε_ext / (2 * Λ_c)) * ((1 / 2 : ℝ) * ρ_ext) ≠ 0 := by positivity
      have hsub : ((ε_ext / (2 * Λ_c)) * ((1 / 2 : ℝ) * ρ_ext)) * (Real.sin (α_sp q₁) - Real.sin (α_sp q₂)) = 0 := by linarith
      linarith [(mul_eq_zero.mp hsub).resolve_left hcoef]
    have hα_eq : α_sp q₁ = α_sp q₂ := Real.strictMonoOn_sin.injOn
      ⟨by linarith [(abs_le.mp (hα_sp q₁)).1, Real.two_le_pi], by linarith [(abs_le.mp (hα_sp q₁)).2, Real.two_le_pi]⟩
      ⟨by linarith [(abs_le.mp (hα_sp q₂)).1, Real.two_le_pi], by linarith [(abs_le.mp (hα_sp q₂)).2, Real.two_le_pi]⟩ hsin_eq
    have hdisj := hSp_pw hne
    have hpt : (M0_raw q₁).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
        (M0_raw q₂).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ := by
      rw [hMraw_core_eq q₁, hMraw_core_eq q₂]; simp only [hα_eq]
    exact Set.disjoint_left.mp hdisj (Or.inr ((M0_raw q₁).disc.range_core_subset ⟨_, rfl⟩))
      (Or.inr ((M0_raw q₂).disc.range_core_subset ⟨_, hpt.symm⟩))
  let x_safe : Euc2 := WithLp.toLp 2 ![1 / 2, 0]
  have hx_safe_norm : ‖x_safe‖ = 1 / 2 := by
    have hsq : ‖x_safe‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [x_safe]
    nlinarith [norm_nonneg x_safe]
  have hx_safe_open : x_safe ∈ OpenD2 := mem_ball_zero_iff.mpr (by rw [hx_safe_norm]; norm_num)
  let x_endC (q : Fin N) : ClosedD2 := ⟨x_end q, ball_subset_closedBall (hxend_open0 q)⟩
  let x_safeC : ClosedD2 := ⟨x_safe, ball_subset_closedBall hx_safe_open⟩
  have hz_end_inj : Function.Injective (fun q : Fin N => z_patch (x_endC q)) := fun q₁ q₂ h =>
    hxend_inj (congrArg Subtype.val (hz_inj h))
  have hz_safe_ne : ∀ q : Fin N, z_patch x_safeC ≠ z_patch (x_endC q) := fun q h => by
    have hEq : x_safe = x_end q := congrArg Subtype.val (hz_inj h)
    have h1 := hxend_norm_lt q
    rw [← hEq, hx_safe_norm] at h1; linarith
  obtain ⟨r_z_pw, hrzpw_pos, hrz_pw⟩ := uniDual_fin_positive_radius (fun q => z_patch (x_endC q)) hz_end_inj
  have hz_in_open : ∀ q : Fin N, ∃ r_q : ℝ, 0 < r_q ∧
      closedBall (z_patch (x_endC q)) r_q ⊆ z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} := fun q => by
    obtain ⟨r0, hr0, hsub⟩ := Metric.isOpen_iff.mp hz_open_img (z_patch (x_endC q)) ⟨x_endC q, hxend_open0 q, rfl⟩
    exact ⟨r0 / 2, half_pos hr0, (closedBall_subset_ball (by linarith)).trans hsub⟩
  choose r_z_in hrzin_pos hrz_in using hz_in_open
  obtain ⟨r_z, hr_z, hrz_le_pw, hrz_le_in, hrz_lt_safe⟩ :
      ∃ r_z : ℝ, 0 < r_z ∧ r_z ≤ r_z_pw ∧ (∀ q : Fin N, r_z ≤ r_z_in q) ∧
        (∀ q : Fin N, r_z < dist (z_patch x_safeC) (z_patch (x_endC q))) := by
    let Rz_set : Finset ℝ :=
      insert r_z_pw ((Finset.univ.image r_z_in) ∪
        (Finset.univ.image fun q : Fin N => dist (z_patch x_safeC) (z_patch (x_endC q)) / 2))
    refine ⟨Rz_set.min' (Finset.insert_nonempty _ _), ?_,
      Finset.min'_le Rz_set _ (by simp [Rz_set]),
      fun q => Finset.min'_le Rz_set _ (by
        simp only [Rz_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inl ⟨q, rfl⟩)),
      fun q => by
        have hle : Rz_set.min' (Finset.insert_nonempty _ _) ≤ dist (z_patch x_safeC) (z_patch (x_endC q)) / 2 :=
          Finset.min'_le Rz_set _ (by
            simp only [Rz_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            exact Or.inr (Or.inr ⟨q, rfl⟩))
        linarith [dist_pos.mpr (hz_safe_ne q)]⟩
    rw [Finset.lt_min'_iff]; intro v hv
    simp only [Rz_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact hrzpw_pos
    · exact hrzin_pos q
    · exact div_pos (dist_pos.mpr (hz_safe_ne q)) (by norm_num)
  have hz_ball_in_open : ∀ q : Fin N,
      closedBall (z_patch (x_endC q)) r_z ⊆ z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} :=
    fun q => (closedBall_subset_closedBall (hrz_le_in q)).trans (hrz_in q)
  obtain ⟨r_h_pw, hrhpw_pos, hrh_pw⟩ := uniDual_fin_positive_radius x_end hxend_inj
  have hz_cov_each : ∀ q : Fin N, ∃ r_q : ℝ, 0 < r_q ∧
      ∀ u : ClosedD2, (u : Euc2) ∈ ball (x_end q) r_q → z_patch u ∈ ball (z_patch (x_endC q)) r_z := fun q => by
    obtain ⟨δ_q, hδq0, hδq⟩ := Metric.continuousAt_iff.mp (hz_cont.continuousAt (x := x_endC q)) r_z hr_z
    exact ⟨δ_q, hδq0, fun u hu => mem_ball.mpr (hδq (by simpa [Subtype.dist_eq] using mem_ball.mp hu))⟩
  choose r_h_cov hrhcov_pos hrh_cov using hz_cov_each
  obtain ⟨r_hit, hr_hit, hrh_le_4, hrh_le_pw, hrh_le_cov⟩ :
      ∃ r_hit : ℝ, 0 < r_hit ∧ r_hit ≤ 1 / 4 ∧ r_hit ≤ r_h_pw ∧ (∀ q : Fin N, r_hit ≤ r_h_cov q) := by
    let Rh_set : Finset ℝ := insert (1 / 4 : ℝ) (insert r_h_pw (Finset.univ.image r_h_cov))
    refine ⟨Rh_set.min' (Finset.insert_nonempty _ _), ?_,
      Finset.min'_le Rh_set _ (by simp [Rh_set]),
      Finset.min'_le Rh_set _ (by simp [Rh_set]),
      fun q => Finset.min'_le Rh_set _ (by
        simp only [Rh_set, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨q, rfl⟩))⟩
    rw [Finset.lt_min'_iff]; intro v hv
    simp only [Rh_set, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with rfl | rfl | ⟨q, rfl⟩
    · norm_num
    · exact hrhpw_pos
    · exact hrhcov_pos q
  have hx_end_ball_open : ∀ q : Fin N, closedBall (x_end q) r_hit ⊆ OpenD2 := fun q u hu => by
    rw [mem_closedBall, dist_eq_norm] at hu
    have h1 := norm_add_le (u - x_end q) (x_end q)
    rw [sub_add_cancel] at h1
    rw [mem_ball_zero_iff]; linarith [hxend_norm_lt q]
  -- Step 10: Two-step normal thinning of `M0_raw q` for BOTH `M_r3_loc` AND `M_col_disj_r3`!
  let O_hit (q : Fin N) : Set r₃.surface.sites.ambientSurface :=
    r₃.surface.sites.planeInclusion '' (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ ball (x_end q) r_hit})
  have hOhit_open : ∀ q : Fin N, IsOpen (O_hit q) := fun q => by
    have hsub : z_patch '' {u : ClosedD2 | (u : Euc2) ∈ ball (x_end q) r_hit} ⊆ r₃.surface.sites.planeChartSource := by
      rintro _ ⟨u, _, rfl⟩
      have hz2 := (hz_props2 u).1.2
      rw [HandleSites.planeChartSource, r₃.surface.sites.remainingPlane_iff]
      rw [r₃.surface.sites.remainingPlane_iff] at hz2
      intro p hp hmem
      exact hz2 p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))
    exact (r₃.surface.sites.diffeoOn_planeInclusion.mono hsub).image
      (hz_open_sub (ball (x_end q) r_hit) isOpen_ball (ball_subset_closedBall.trans (hx_end_ball_open q)))
  let K_r3_out (q : Fin N) : Set M :=
    T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.surface \ O_hit q))
  have hKr3out_cl : ∀ q : Fin N, IsClosed (K_r3_out q) := fun q =>
    (((r₃.surface.sites.isCompact_surface.diff (hOhit_open q)).image_of_continuousOn
      (r₃.surface.continuousOn_parametrization.mono sdiff_subset)).image_of_continuousOn
      (T6.smooth.continuousOn.mono (by rintro _ ⟨s, hs, rfl⟩; exact hr₃_W ⟨s, hs.1, rfl⟩))).isClosed
  have hM0_ex : ∀ q : Fin N, ∃ M0 : SmoothCap4D (b_ext.subDisc (hα_sp q) hρsp0 hρsp32),
      Function.Injective M0.disc.framing ∧
      Set.range M0.disc.framing ⊆ Set.range (M0_raw q).disc.framing ∧
      M0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (M0_raw q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, M0.disc.core u = (M0_raw q).disc.core u) ∧
      discCoreMap4D M0.disc = discCoreMap4D (M0_raw q).disc ∧
      Disjoint (Set.range M0.disc.framing) (K_r3_out q) ∧
      Disjoint (M0.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) (T6.Φ '' r₃.surface.image) := fun q => by
    have hBdy_disj_r3 : Disjoint (Set.range (b_ext.subDisc (hα_sp q) hρsp0 hρsp32).map) (T6.Φ '' r₃.surface.image) :=
      Set.disjoint_left.mpr fun _ ⟨p, hp⟩ hr3 => (hΔ_UZ q ⟨p.1, ((Δ0 q).disc.agrees_boundary p).trans hp⟩).2 (Or.inr hr3)
    have hKr3out_sub : K_r3_out q ⊆ T6.Φ '' r₃.surface.image := by
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨_, ⟨s, hs.1, rfl⟩, rfl⟩
    refine uniDual_thinCap_avoid_all_and_col (M0_raw q) (hM_inj q) (hKr3out_cl q) hr3_cl ?_
      (hBdy_disj_r3.mono_right hKr3out_sub) ?_ hBdy_disj_r3
    · intro u hu_out
      have hu0 : (u : Euc2) = 0 := hMraw_S_only q u (hKr3out_sub hu_out)
      have hu_eq : u = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hu0
      rw [hu_eq] at hu_out
      have hs_q : |Real.sin (α_sp q)| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans (hα_sp q)).trans (by norm_num)
      have hHit_eq : (M0_raw q).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = F_patch.core (x_endC q) := by
        rw [hMraw_core_eq q, (hDext_hits (Real.sin (α_sp q)) hs_q).2.2.1, hF_core (x_endC q), hxend_eq_uh q]
      rw [hHit_eq, (hz_props (x_endC q)).2] at hu_out
      rcases hu_out with ⟨_, ⟨s, ⟨hs_s, hs_nO⟩, rfl⟩, hEq⟩
      have hpl_s : r₃.surface.sites.planeInclusion (z_patch (x_endC q)) ∈ r₃.surface.sites.surface :=
        r₃.surface.sites.plane_mem_surface ⟨mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hz_props (x_endC q)).1.1).le, by
          rw [HandleSites.puncturedPlane]; have hz2 := (hz_props2 (x_endC q)).1.2
          rw [r₃.surface.sites.remainingPlane_iff] at hz2 ⊢; intro p hp hmem
          exact hz2 p hp (closedDisk_mem.mpr ((mem_ball_zero_iff.mp hmem).le.trans (by norm_num)))⟩
      have h1 := T6.injective (hr₃_W ⟨s, hs_s, rfl⟩) (hr₃_W ⟨_, hpl_s, rfl⟩) hEq
      have h2 := r₃.surface.embeddingOn_parametrization.injOn hs_s hpl_s h1
      exact hs_nO ⟨z_patch (x_endC q), ⟨x_endC q,
        show (x_endC q : Euc2) ∈ ball (x_end q) r_hit from mem_ball_self hr_hit, rfl⟩, h2.symm⟩
    · intro u hu23 hr3
      have h0 := hMraw_S_only q u hr3; rw [h0, norm_zero] at hu23; linarith
  choose M0 hM0_inj hM0_rng hM0_open hM0_core hM0_cm hM0_disj_out hM0_col_disj using hM0_ex
  -- Pairwise-disjoint open seam rooms `V_seam q`!
  let K_pkg (q : Fin N) : Set M := Set.range (Δ0 q).disc.framing ∪ Set.range (M0 q).disc.framing
  have hKpkg_cpt : ∀ q, IsCompact (K_pkg q) := fun q =>
    (isCompact_range (Δ0 q).disc.framing.continuous).union (isCompact_range (M0 q).disc.framing.continuous)
  have hKpkg_pw : Pairwise (fun q₁ q₂ : Fin N => Disjoint (K_pkg q₁) (K_pkg q₂)) := fun q₁ q₂ hne =>
    (hSp_pw hne).mono (union_subset_union Subset.rfl (hM0_rng q₁)) (union_subset_union Subset.rfl (hM0_rng q₂))
  obtain ⟨O_q, hOq_o, hKpkg_Oq, hOq_pw⟩ :=
    p1bStep3_lf_compact_disjoint_open_nbhds K_pkg hKpkg_cpt hKpkg_pw (locallyFinite_of_finite _)
  let V_seam (q : Fin N) : Set M := O_q q ∩ ((T6.Φ '' T6.W) \ (K_avoid ∪ T6.Φ '' r₃.surface.image))
  have hVseam_o : ∀ q, IsOpen (V_seam q) := fun q => (hOq_o q).inter (T6.openV.sdiff (hKavoid_cl.union hr3_cl))
  have hKother_sub_avoid :
      (K_ext ∪ T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ T6.Φ '' r₂.surface.image) ∪ K_self = K_avoid := by
    ext y; simp only [K_avoid, K_caps, Z_core, mem_union]; tauto
  -- Package `P1BStep3Stage3DualSpheres`!
  refine ⟨{
    b_F := b_F
    F_patch := F_patch
    z_patch := z_patch
    b_m := fun q => b_ext.subDisc (hα_sp q) hρsp0 hρsp32
    Δ0 := Δ0
    M0 := M0
    V_seam := V_seam
    x_end := x_end
    r_hit := r_hit
    r_z := r_z
    F_inj := hF_inj
    F_bij := hF_bij
    F_range_sub := fun y hy => ⟨(hF_rng_sub hy).1, fun hK => (hF_rng_sub hy).2 (hKother_sub_avoid ▸ Or.inl hK)⟩
    z_cont := hz_cont
    z_inj := hz_inj
    z_open_img := hz_open_img
    z_props := hz_props
    sp_sub := fun q => by
      rw [hKother_sub_avoid]
      exact union_subset (union_subset
        (fun y hy => ⟨(hΔ_UZ q hy).1, fun hK => (hΔ_UZ q hy).2 (Or.inl (Or.inl hK))⟩)
        (fun y hy => ⟨(hM_UZ q (hM0_rng q hy)).2.1, fun hK => (hM_UZ q (hM0_rng q hy)).2.2 (Or.inl hK)⟩))
        (fun y hy => ⟨hy.2.1, fun hK => hy.2.2 (Or.inl hK)⟩)
    V_seam_props := fun q => ⟨hVseam_o q, fun y hy => by
      have hΔ : y ∈ Set.range (Δ0 q).disc.framing := by rcases hy with ⟨p, rfl⟩; exact ⟨p.1, (Δ0 q).disc.agrees_boundary p⟩
      exact ⟨hKpkg_Oq q (Or.inl hΔ), (hΔ_UZ q hΔ).1, fun h => h.elim (fun hK => (hΔ_UZ q hΔ).2 (Or.inl (Or.inl hK)))
        (fun hr3 => (hΔ_UZ q hΔ).2 (Or.inr hr3))⟩,
      hW_obs.mono_left (inter_subset_right.trans sdiff_subset)⟩
    sp_pw := fun q₁ q₂ hne => (hOq_pw hne).mono
      (union_subset (hKpkg_Oq q₁) inter_subset_left) (union_subset (hKpkg_Oq q₂) inter_subset_left)
    M0_inj := hM0_inj
    Δ_open_disj_M := fun q => (hΔ_open_M q).mono_right (hM0_open q)
    Δ_sign := hΔ_sign
    Δ_fin := hΔ_fin
    Δ_nt := hΔ_nt
    Δ_bal := hΔ_bal
    Δ_V_disj_r3 := fun q => Disjoint.union_left
      (Set.disjoint_left.mpr fun _ hy hr3 => (hΔ_UZ q hy).2 (Or.inr hr3))
      (Set.disjoint_left.mpr fun _ hy hr3 => hy.2.2 (Or.inr hr3))
    M_col_disj_r3 := hM0_col_disj
    hr_hit := hr_hit
    hr_z := hr_z
    x_end_inj := hxend_inj
    x_end_open := fun q => ⟨hxend_open0 q, hx_end_ball_open q⟩
    x_end_pw := fun q₁ q₂ hne => (hrh_pw hne).mono (closedBall_subset_closedBall hrh_le_pw) (closedBall_subset_closedBall hrh_le_pw)
    M_hit_eq := fun q => by
      have hs_q : |Real.sin (α_sp q)| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans (hα_sp q)).trans (by norm_num)
      rw [discCoreMap4D_eq_core (M0 q).disc ⟨0, mem_closedBall_self zero_le_one⟩, hM0_core q,
        hMraw_core_eq q, (hDext_hits (Real.sin (α_sp q)) hs_q).2.2.1,
        hF_cm (x_end q) ((mem_ball_zero_iff.mp (hxend_open0 q)).trans (by norm_num)), hxend_eq_uh q]
    M_hit_transv := fun q => by
      have hs_q : |Real.sin (α_sp q)| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans (hα_sp q)).trans (by norm_num)
      have hEq_hit : discCoreMap4D F_patch (x_end q) = discCoreMap4D (M0 q).disc 0 := by
        rw [discCoreMap4D_eq_core (M0 q).disc ⟨0, mem_closedBall_self zero_le_one⟩, hM0_core q,
          hMraw_core_eq q, (hDext_hits (Real.sin (α_sp q)) hs_q).2.2.1,
          hF_cm (x_end q) ((mem_ball_zero_iff.mp (hxend_open0 q)).trans (by norm_num)), hxend_eq_uh q]
      refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_hit).mpr ?_
      intro _
      have htr := (hDext_hits (Real.sin (α_sp q)) hs_q).2.2.2.2
      have hHit_eq_M : S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
          (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, Real.sin (α_sp q)])))) =
          S_B.baseMap (euc2ProdToEuc4 (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)), 0)) := by
        change S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
          (extAffMerid (handleToEuc4 (⟨0, mem_closedBall_self zero_le_one⟩,
            ⟨WithLp.toLp 2 ![0, Real.sin (α_sp q)], mem_closedBall_zero_iff.mpr (uniDual_norm_zero_s_le_one hs_q)⟩)))) = _
        rw [← hDext_formula (⟨0, mem_closedBall_self zero_le_one⟩,
          ⟨WithLp.toLp 2 ![0, Real.sin (α_sp q)], mem_closedBall_zero_iff.mpr (uniDual_norm_zero_s_le_one hs_q)⟩)]
        exact (hDext_hits (Real.sin (α_sp q)) hs_q).2.2.1
      have hspan := htr hHit_eq_M
      have hEvM : discCoreMap4D (M0 q).disc =ᶠ[𝓝 (0 : Euc2)]
          fun x : Euc2 => S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
            (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, Real.sin (α_sp q)])))) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with x hx
        let xC : ClosedD2 := ⟨x, ball_subset_closedBall hx⟩
        rw [discCoreMap4D_eq_core (M0 q).disc xC, hM0_core q xC, hMraw_core_eq q xC, hDext_formula]; rfl
      let g_aff : Euc2 → Euc2 := fun u => u_c + r_c • u
      have hEvF : discCoreMap4D F_patch =ᶠ[𝓝 (x_end q)] (fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) ∘ g_aff := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          ((mem_ball_zero_iff.mp (hxend_open0 q)).trans (by norm_num : (1 : ℝ) < 6 / 5))] with u hu
        exact hF_cm u hu
      have hpt_eq : discCoreMap4D F_patch (x_end q) =
          S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
            (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, Real.sin (α_sp q)])))) := by
        rw [hEq_hit, hEvM.self_of_nhds]
      have hF_fd : LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ discCoreMap4D F_patch) (x_end q)).toLinearMap =
          LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘
            fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)))).toLinearMap := by
        have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
            (chartAt Euc4 (discCoreMap4D F_patch (x_end q)))
            (S_B.baseMap (euc2ProdToEuc4 (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)), 0))) := by
          rw [← hHit_eq_M, ← hpt_eq]
          exact contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
        have hSB_dom : euc2ProdToEuc4 (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)), 0) ∈ S_B.baseOpenDom := by
          have hb := hBall_bounds (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)))
            (hxend_eq_uh q ▸ hu_in_ball (x_endC q))
          let p_h : StandardHandle := (⟨extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)), mem_closedBall_zero_iff.mpr hb.2.le⟩,
            ⟨0, mem_closedBall_self zero_le_one⟩)
          exact S_B.base_subset_dom ⟨p_h, fun l => by
            by_contra hlt; push Not at hlt
            have := punctureBall_norm_lt_quarter S_B.genus_pos l hlt.le
            linarith, rfl⟩
        have hSB_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0)))
            (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q))) :=
          ContMDiffAt.comp (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)))
            (S_B.contMDiffOn_baseMap.contMDiffAt (S_B.isOpen_baseOpenDom.mem_nhds hSB_dom))
            ((contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt)
        have hdiff_SB : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘
            fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q))) :=
          (contMDiffAt_iff_contDiffAt.mp
            (hch.comp (extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q))) hSB_at)).differentiableAt (by simp)
        have hg_der : HasFDerivAt g_aff (r_c • ContinuousLinearMap.id ℝ Euc2) (x_end q) := by
          have h1 : HasFDerivAt (fun _ : Euc2 => u_c) (0 : Euc2 →L[ℝ] Euc2) (x_end q) :=
            hasFDerivAt_const u_c (x_end q)
          have h2 : HasFDerivAt (fun u : Euc2 => r_c • u) (r_c • ContinuousLinearMap.id ℝ Euc2) (x_end q) :=
            (hasFDerivAt_id (𝕜 := ℝ) (x_end q)).const_smul r_c
          have h12 := h1.add h2
          rw [zero_add] at h12
          exact h12
        have hgx : g_aff (x_end q) = extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin (α_sp q)) := hxend_eq_uh q
        have hcomp_eq : (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ discCoreMap4D F_patch) =ᶠ[𝓝 (x_end q)]
            (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) ∘ g_aff :=
          hEvF.fun_comp _
        rw [hcomp_eq.fderiv_eq, fderiv_comp (x_end q) (hgx.symm ▸ hdiff_SB) hg_der.differentiableAt,
          hg_der.fderiv, hgx]
        ext v; constructor
        · rintro ⟨w, rfl⟩; exact ⟨r_c • w, rfl⟩
        · rintro ⟨w, rfl⟩; exact ⟨r_c⁻¹ • w, by simp [smul_smul, inv_mul_cancel₀ hrc0.ne']⟩
      have hM_fd : fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ discCoreMap4D (M0 q).disc) 0 =
          fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ fun x => S₂'.torusMap j'
            (extLinkingAnnulus4D ε_ext α_ext ρ_ext (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, Real.sin (α_sp q)]))))) 0 :=
        (hEvM.fun_comp _).fderiv_eq
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ discCoreMap4D F_patch) (x_end q)).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ discCoreMap4D (M0 q).disc) 0).toLinearMap = ⊤
      rw [hF_fd, hM_fd, hpt_eq, sup_comm]
      exact hspan
    M_hit_uniq := fun q w u hEq => by
      have hs_q : |Real.sin (α_sp q)| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans (hα_sp q)).trans (by norm_num)
      have hFu_core : F_patch.core u ∈ S_B.toThickened.coreSurface := by
        rw [hF_core u, S_B.coreSurface_eq]; left
        have hb := hBall_bounds (u_c + r_c • u.1) (hu_in_ball u)
        let p_u : StandardHandle := (⟨u_c + r_c • u.1, mem_closedBall_zero_iff.mpr hb.2.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact ⟨handleToEuc4 p_u, ⟨p_u, ⟨fun l => by
          by_contra hlt; push Not at hlt
          have := punctureBall_norm_lt_quarter S_B.genus_pos l hlt.le
          linarith, rfl⟩, rfl⟩, rfl⟩
      rw [hM0_core q w, hMraw_core_eq q w] at hEq
      have hHit := (hDext_hits (Real.sin (α_sp q)) hs_q).2.2.2.1 w (F_patch.core u) hFu_core hEq
      refine ⟨congrArg Subtype.val hHit.1, ?_⟩
      have hFu_eq : F_patch.core u = F_patch.core (x_endC q) := by
        rw [hHit.2, hF_core (x_endC q), hxend_eq_uh q]
      have hpair := hF_inj hFu_eq
      exact congrArg Subtype.val (Prod.mk.inj hpair).1
    M_r3_loc := fun q p hp_r3 => by
      rcases hp_r3 with ⟨_, ⟨s, hs_s, rfl⟩, hEq⟩
      have hs_O : s ∈ O_hit q := by
        by_contra hs_nO
        exact Set.disjoint_left.mp (hM0_disj_out q) (mem_range_self p)
          ⟨_, ⟨s, ⟨hs_s, hs_nO⟩, rfl⟩, hEq⟩
      rcases hs_O with ⟨z, ⟨u, hu_b, rfl⟩, rfl⟩
      exact ⟨u, hu_b, (hz_props u).2.trans hEq⟩
    z_ball_sub := fun q z hz => by
      rcases hz_ball_in_open q hz with ⟨u, _, rfl⟩
      exact (hz_props u).1
    z_ball_pw := fun q₁ q₂ hne => (hrz_pw hne).mono (closedBall_subset_closedBall hrz_le_pw) (closedBall_subset_closedBall hrz_le_pw)
    z_ball_disj_Kself := fun q => by
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩ hKs
      rcases hz_ball_in_open q hz with ⟨u, _, rfl⟩
      rw [← (hz_props u).2] at hKs
      exact (hF_rng_sub (F_patch.range_core_subset (mem_range_self u))).2 (Or.inl (Or.inr hKs))
    z_ball_cover := fun q => by
      rintro _ ⟨u, hu, rfl⟩
      exact hrh_cov q u (Metric.ball_subset_ball (hrh_le_cov q) hu)
    x_safe := x_safe
    hx_safe_open := hx_safe_open
    hx_safe_out := fun q hm => by
      have hle : dist (z_patch x_safeC) (z_patch (x_endC q)) ≤ r_z := mem_closedBall.mp hm
      linarith [hrz_lt_safe q]
  }⟩

end CoreStage2DualFactory

/-! ## Section 3 — All-`baseCarrier ∪ K_caps`-Clear Stage-2 Dual-Sphere Factories (General, Mode-I, Mode-II) -/

section AllBaseClearFactories

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **All-`baseCarrier ∪ K_caps`-Clear Stage-2 Dual-Sphere Factory (Parametric over `UniDualStage6AvoidSpec`)**:
Emits `P1BStep3Stage3DualSpheres` **100% disjoint from EVERY `(C1.T6 m).baseCarrier`** (`m ≠ k`,
AND `(C1.T6 k).baseCarrier \ T6.Φ '' r₃.surface.image`, including ALL Stage-6 surfaces & `.first`
caps!) AND **100% disjoint from `K_prot ∪ K_self`**! -/
theorem p1bStep3_uniDual_stage2_dualFactory_allBaseClear_of_stage6Spec
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (dec : ∀ m, SixLevelTowerDecomp (C1.T6 m).tower)
    (k : OG.κ) (i₁ : (dec k).r₁.Outlet) (i₂ : ((dec k).r₂ i₁).Outlet)
    {K_prot K_self : Set M} (hKprot_cl : IsClosed K_prot) (hKself_cl : IsClosed K_self)
    (hK_tor : Disjoint (K_prot ∪ K_self)
      ((C1.T6 k).Φ '' (((dec k).r₂ i₁).surface.chart ''
        (((((dec k).r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus)) ×ˢ ({(0 : ℂ)} : Set ℂ)))))
    (hK_h2d_rest : Disjoint ((C1.T6 k).Φ '' (((dec k).h₂ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂)).support \
      ⋃ (i₃ : ((dec k).r₃ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂)).Outlet)
        (i₄ : ((dec k).r₄ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃).Outlet)
        (i₅ : ((dec k).r₅ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄).Outlet)
        (o : ((dec k).r₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅).Outlet),
        (((dec k).r₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅).outletCircle o).support))
      (K_prot ∪ K_self))
    (hS6 : ∀ (i₃ : ((dec k).r₃ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂)).Outlet)
      (i₄ : ((dec k).r₄ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃).Outlet)
      (i₅ : ((dec k).r₅ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄).Outlet)
      (U₅ : Set complexTwoSpace),
      IsOpen U₅ → U₅ ⊆ (C1.T6 k).W →
      ((dec k).r₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅).interiorSupport ⊆ U₅ →
      Disjoint U₅ ((dec k).r₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅).surface.attachingBoundary.support →
      UniDualStage6AvoidSpec (K := OG.obstacleWExt)
        ((dec k).r₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅)
        ((dec k).h₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅)
        (C1.T6 k).W U₅ (C1.T6 k).Φ ((uniDual_baseRest (C1.T6 k) (dec k) i₁ i₂ ∪ K_prot) ∪ K_self))
    (N : ℕ) :
    Nonempty (P1BStep3Stage3DualSpheres (C1.T6 k) (dec k) i₁ i₂
      ((⋃ (m : OG.κ) (_ : m ≠ k), (C1.T6 m).baseCarrier) ∪
        ((C1.T6 k).baseCarrier \ (C1.T6 k).Φ '' ((dec k).r₃ i₁ i₂).surface.image) ∪ K_prot)
      K_self N) := by
  let T6 := C1.T6 k
  let i₂d := p1bStep3_dualStage2Outlet (dec k) i₂
  let K_rest := uniDual_baseRest T6 (dec k) i₁ i₂
  obtain ⟨hKrest_cl, hKrest_tor, hKrest_h2d, hBase_cov⟩ :=
    uniDual_baseRest_props T6 (dec k) i₁ i₂ (hCol k (dec k) i₁)
  have hKext_cl : IsClosed (K_rest ∪ K_prot) := hKrest_cl.union hKprot_cl
  have hK_tor_all : Disjoint ((K_rest ∪ K_prot) ∪ K_self)
      (T6.Φ '' (((dec k).r₂ i₁).surface.chart ''
        ((((dec k).r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))) := by
    rw [union_assoc]
    exact Disjoint.union_left hKrest_tor hK_tor
  have hK_h2d_all : Disjoint (T6.Φ '' (((dec k).h₂ i₁ i₂d).support \
      ⋃ (i₃ : ((dec k).r₃ i₁ i₂d).Outlet) (i₄ : ((dec k).r₄ i₁ i₂d i₃).Outlet)
        (i₅ : ((dec k).r₅ i₁ i₂d i₃ i₄).Outlet) (o : ((dec k).r₆ i₁ i₂d i₃ i₄ i₅).Outlet),
        (((dec k).r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support))
      ((K_rest ∪ K_prot) ∪ K_self) := by
    rw [union_assoc]
    exact Disjoint.union_right (hKrest_h2d.symm.mono_left (image_mono sdiff_subset)) hK_h2d_rest
  obtain ⟨DS⟩ := p1bStep3_uniDual_stage2_dualFactory_of_stage6Spec T6 (dec k) i₁ i₂
    hKext_cl hKself_cl hK_tor_all hK_h2d_all hS6 N
  refine ⟨DS.mono_Kother ?_⟩
  rintro y ⟨hK2, hyW⟩
  rcases hK2 with (hFor | ⟨hOwn, hnr3⟩) | hP
  · exfalso
    rcases mem_iUnion₂.mp hFor with ⟨m, hmk, hym⟩
    rcases hym with (⟨z, hz, rfl⟩ | hcol)
    · exact Set.disjoint_left.mp (H5.U_pw hmk)
        ((C1.T6 m).image_sub ⟨z, (C1.T6 m).base_sub hz, rfl⟩) (T6.image_sub hyW)
    · have hxS1 : y ∈ (D.G_W m).stage1.toThickened.thickening := (C1.T6 m).collar_sub_stage1 hcol
      by_cases hxb : y ∈ range (OG.b_W m).map
      · obtain ⟨p, rfl⟩ := hxb
        refine H5.U_sub_ext k (T6.image_sub hyW) (Or.inr (mem_iUnion.mpr ⟨m, ?_⟩))
        let q : outerCollarAnnulus :=
          ⟨(⟨(1 / 2 : ℝ) • (p.1.1 : Euc2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
              mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2), by
            change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
            norm_num⟩
        exact ⟨q, by
          change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
          norm_num, (OG.outerCollar m).seam_eq p⟩
      · have hcar : y ∈ SmoothModelGrope4D.carrier (h := 5) (H5.G5 m) :=
          Or.inl (Or.inl (Or.inl (by rw [H5.stage1_eq m]; exact hxS1)))
        exact Set.disjoint_left.mp (H5.U_pw hmk) (H5.carrier_sdiff_sub m ⟨hcar, hxb⟩) (T6.image_sub hyW)
  · rcases hBase_cov hOwn with ((h1 | h2) | h3) | h4
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
    · exact (hnr3 h4).elim
  · exact Or.inl (Or.inl (Or.inr hP))

/-- **Headline Stage-2 Mode-I Dual Sphere Factory (`p1bStep3_uniDual_stage2_dualFactory_modeI_untwisted`)**:
Combines `UniDual_01` (`p1bStep3_uniDual_stage6_modeI_embedded_coreAvoid`) + `UniDual_02A` +
`RouteB_03B` to produce `N` pairwise-disjoint balanced Stage-2 Mode-I dual spheres
`P1BStep3Stage3DualSpheres`, **100% disjoint from ALL `(C1.T6 m).baseCarrier` (except the unique
transverse hit on `(dec k).r₃ i₁ i₂`) AND ALL of `K_prot ∪ K_self`**, under the sharp untwisted
Stage-6 `.first`-cap hypothesis `hFirstUntwisted`! -/
theorem p1bStep3_uniDual_stage2_dualFactory_modeI_untwisted
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (dec : ∀ m, SixLevelTowerDecomp (C1.T6 m).tower)
    (k : OG.κ) (i₁ : (dec k).r₁.Outlet) (i₂ : ((dec k).r₂ i₁).Outlet)
    (hFirstUntwisted : ∀ (i₃ : ((dec k).r₃ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂)).Outlet)
      (i₄ : ((dec k).r₄ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃).Outlet)
      (i₅ : ((dec k).r₅ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄).Outlet)
      (p : ((dec k).r₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅).surface.sites.sites),
      ((dec k).r₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅).surface.outletRotation (p, .first) = 1)
    {K_prot K_self : Set M} (hKprot_cl : IsClosed K_prot) (hKself_cl : IsClosed K_self)
    (hK_tor : Disjoint (K_prot ∪ K_self)
      ((C1.T6 k).Φ '' (((dec k).r₂ i₁).surface.chart ''
        (((((dec k).r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus)) ×ˢ ({(0 : ℂ)} : Set ℂ)))))
    (hK_h2d_rest : Disjoint ((C1.T6 k).Φ '' (((dec k).h₂ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂)).support \
      ⋃ (i₃ : ((dec k).r₃ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂)).Outlet)
        (i₄ : ((dec k).r₄ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃).Outlet)
        (i₅ : ((dec k).r₅ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄).Outlet)
        (o : ((dec k).r₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅).Outlet),
        (((dec k).r₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅).outletCircle o).support))
      (K_prot ∪ K_self))
    (hK_real : P1BStep3RealNormalNearStage6 (C1.T6 k) (dec k) i₁
      (p1bStep3_dualStage2Outlet (dec k) i₂) (K_prot ∪ K_self))
    (N : ℕ) :
    Nonempty (P1BStep3Stage3DualSpheres (C1.T6 k) (dec k) i₁ i₂
      ((⋃ (m : OG.κ) (_ : m ≠ k), (C1.T6 m).baseCarrier) ∪
        ((C1.T6 k).baseCarrier \ (C1.T6 k).Φ '' ((dec k).r₃ i₁ i₂).surface.image) ∪ K_prot)
      K_self N) := by
  let T6 := C1.T6 k
  let i₂d := p1bStep3_dualStage2Outlet (dec k) i₂
  let K_rest := uniDual_baseRest T6 (dec k) i₁ i₂
  obtain ⟨hKrest_cl, _, hKrest_h2d, _⟩ := uniDual_baseRest_props T6 (dec k) i₁ i₂ (hCol k (dec k) i₁)
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach (dec k).r₁ (dec k).h₁).Admissible := (dec k).eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach ((dec k).r₂ i₁) ((dec k).h₂ i₁)).Admissible := (dec k).eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach ((dec k).r₃ i₁ i₂d) ((dec k).h₃ i₁ i₂d)).Admissible := (dec k).eq₃ i₁ i₂d ▸ ha₂.sub i₂d
  have hs₁ : (Tower.attach (dec k).r₁ (dec k).h₁).support ⊆ T6.W := (dec k).eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach ((dec k).r₂ i₁) ((dec k).h₂ i₁)).support ⊆ T6.W :=
    (dec k).eq₂ i₁ ▸ (Tower.child_subset (dec k).h₁ i₁).trans hs₁
  have hh2d_W : ((dec k).h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset ((dec k).h₂ i₁) i₂d).trans hs₂
  refine p1bStep3_uniDual_stage2_dualFactory_allBaseClear_of_stage6Spec C1 hCol dec k i₁ i₂
    hKprot_cl hKself_cl hK_tor hK_h2d_rest ?_ N
  intro i₃ i₄ i₅ U₅ hU₅_o hU₅_W hU₅_int hU₅_disj
  have ha₄ : (Tower.attach ((dec k).r₄ i₁ i₂d i₃) ((dec k).h₄ i₁ i₂d i₃)).Admissible := (dec k).eq₄ i₁ i₂d i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach ((dec k).r₅ i₁ i₂d i₃ i₄) ((dec k).h₅ i₁ i₂d i₃ i₄)).Admissible := (dec k).eq₅ i₁ i₂d i₃ i₄ ▸ ha₄.sub i₄
  have hr6_sub_h2d : ((dec k).r₆ i₁ i₂d i₃ i₄ i₅).support ⊆ ((dec k).h₂ i₁ i₂d).support := by
    intro x hx
    rw [(dec k).eq₃ i₁ i₂d]
    refine Tower.child_subset ((dec k).h₃ i₁ i₂d) i₃ ?_
    rw [(dec k).eq₄ i₁ i₂d i₃]
    refine Tower.child_subset ((dec k).h₄ i₁ i₂d i₃) i₄ ?_
    rw [(dec k).eq₅ i₁ i₂d i₃ i₄]
    refine Tower.child_subset ((dec k).h₅ i₁ i₂d i₃ i₄) i₅ ?_
    rw [(dec k).eq₆ i₁ i₂d i₃ i₄ i₅]
    exact Tower.stage _ hx
  have hK_rest6 : Disjoint (T6.Φ '' (((dec k).r₆ i₁ i₂d i₃ i₄ i₅).support \
      ⋃ o : ((dec k).r₆ i₁ i₂d i₃ i₄ i₅).Outlet,
        (((dec k).r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support)) ((K_rest ∪ K_prot) ∪ K_self) := by
    rw [union_assoc]
    refine Disjoint.union_right (hKrest_h2d.symm.mono_left (image_mono (sdiff_subset.trans hr6_sub_h2d))) ?_
    refine hK_h2d_rest.mono_left (image_mono ?_)
    intro x ⟨hx6, hxnB6⟩
    refine ⟨hr6_sub_h2d hx6, fun hB => ?_⟩
    rcases mem_iUnion.mp hB with ⟨i₃', hB⟩
    rcases mem_iUnion.mp hB with ⟨i₄', hB⟩
    rcases mem_iUnion.mp hB with ⟨i₅', hB⟩
    rcases mem_iUnion.mp hB with ⟨o', ho'⟩
    have hChildInt : ∀ {m} {r_p : TowerStage m} {h_p : r_p.Outlet → Tower}
        (_hp : (Tower.attach r_p h_p).Admissible) (o : r_p.Outlet),
        (h_p o).interiorSupport ⊆ (Tower.attach r_p h_p).interiorSupport := by
      intro _ r_p h_p hp o z hz
      refine ⟨Tower.child_subset h_p o hz.1, fun hb =>
        hz.2 ((hp.contact o) ▸ ⟨subset_union_left (r_p.surface.attachingBoundary_subset_image hb), hz.1⟩)⟩
    have ha₄' : (Tower.attach ((dec k).r₄ i₁ i₂d i₃') ((dec k).h₄ i₁ i₂d i₃')).Admissible := (dec k).eq₄ i₁ i₂d i₃' ▸ ha₃.sub i₃'
    have ha₅' : (Tower.attach ((dec k).r₅ i₁ i₂d i₃' i₄') ((dec k).h₅ i₁ i₂d i₃' i₄')).Admissible := (dec k).eq₅ i₁ i₂d i₃' i₄' ▸ ha₄'.sub i₄'
    have ho'_int6 : x ∈ ((dec k).h₅ i₁ i₂d i₃' i₄' i₅').interiorSupport := by
      rw [(dec k).eq₆ i₁ i₂d i₃' i₄' i₅']
      exact Tower.stageInterior_subset _ (Or.inl (((dec k).r₆ i₁ i₂d i₃' i₄' i₅').surface.outgoingBoundary_subset_interior o'.1 ho'))
    by_cases h3 : i₃ = i₃'
    · subst h3
      by_cases h4 : i₄ = i₄'
      · subst h4
        by_cases h5 : i₅ = i₅'
        · subst h5; exact hxnB6 (mem_iUnion.mpr ⟨o', ho'⟩)
        · exact Set.disjoint_left.mp (ha₅.sibling_interior_disjoint (Ne.symm h5)) ho'_int6
            ((dec k).eq₆ i₁ i₂d i₃ i₄ i₅ ▸ Tower.stage _ hx6)
      · have hsub5' : ((dec k).h₅ i₁ i₂d i₃ i₄' i₅').interiorSupport ⊆ ((dec k).h₄ i₁ i₂d i₃ i₄').interiorSupport := by
          rw [(dec k).eq₅ i₁ i₂d i₃ i₄']; exact hChildInt ha₅' i₅'
        have hx4 : x ∈ ((dec k).h₄ i₁ i₂d i₃ i₄).support := by
          rw [(dec k).eq₅ i₁ i₂d i₃ i₄]
          exact Tower.child_subset _ i₅ ((dec k).eq₆ i₁ i₂d i₃ i₄ i₅ ▸ Tower.stage _ hx6)
        exact Set.disjoint_left.mp (ha₄.sibling_interior_disjoint (Ne.symm h4)) (hsub5' ho'_int6) hx4
    · have hsub5' : ((dec k).h₅ i₁ i₂d i₃' i₄' i₅').interiorSupport ⊆ ((dec k).h₄ i₁ i₂d i₃' i₄').interiorSupport := by
        rw [(dec k).eq₅ i₁ i₂d i₃' i₄']; exact hChildInt ha₅' i₅'
      have hsub4' : ((dec k).h₄ i₁ i₂d i₃' i₄').interiorSupport ⊆ ((dec k).h₃ i₁ i₂d i₃').interiorSupport := by
        rw [(dec k).eq₄ i₁ i₂d i₃']; exact hChildInt ha₄' i₄'
      have hx3 : x ∈ ((dec k).h₃ i₁ i₂d i₃).support := by
        rw [(dec k).eq₄ i₁ i₂d i₃]
        exact Tower.child_subset _ i₄ ((dec k).eq₅ i₁ i₂d i₃ i₄ ▸
          Tower.child_subset _ i₅ ((dec k).eq₆ i₁ i₂d i₃ i₄ i₅ ▸ Tower.stage _ hx6))
      exact Set.disjoint_left.mp (ha₃.sibling_interior_disjoint (Ne.symm h3)) (hsub4' (hsub5' ho'_int6)) hx3
  have hK_real_all : P1BStep3RealNormalNearStage6 T6 (dec k) i₁ i₂d ((K_rest ∪ K_prot) ∪ K_self) := by
    rw [union_assoc]
    refine p1bStep3_realNormalNearStage6_union ?_ hK_real
    intro i₃' i₄' i₅' o' ρ' _
    refine ⟨T6.W ∩ T6.Φ ⁻¹' K_restᶜ,
      T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hKrest_cl.isOpen_compl, ?_,
      fun _ hy hK => (hy.2 hK).elim⟩
    intro x hx
    have hx_h2d : x ∈ ((dec k).h₂ i₁ i₂d).support := by
      rw [(dec k).eq₃ i₁ i₂d]
      exact Tower.child_subset _ i₃' ((dec k).eq₄ i₁ i₂d i₃' ▸
        Tower.child_subset _ i₄' ((dec k).eq₅ i₁ i₂d i₃' i₄' ▸
          Tower.child_subset _ i₅' ((dec k).eq₆ i₁ i₂d i₃' i₄' i₅' ▸
            Tower.stage _ (subset_union_left (((dec k).r₆ i₁ i₂d i₃' i₄' i₅').surface.outgoingBoundary_subset_interior o'.1 hx).1))))
    exact ⟨hh2d_W hx_h2d, fun hKr => Set.disjoint_left.mp hKrest_h2d hKr ⟨x, hx_h2d, rfl⟩⟩
  exact p1bStep3_uniDual_stage6_modeI_embedded_coreAvoid
    ((dec k).r₆ i₁ i₂d i₃ i₄ i₅) ((dec k).h₆ i₁ i₂d i₃ i₄ i₅) (hFirstUntwisted i₃ i₄ i₅)
    T6.openW T6.smooth T6.regular T6.injective (hr6_sub_h2d.trans hh2d_W) hW_obs
    hU₅_o hU₅_W hU₅_int hU₅_disj ((hKrest_cl.union hKprot_cl).union hKself_cl)
    hK_rest6 (hK_real_all i₃ i₄ i₅)

/-- **Headline Stage-2 Mode-II Unconditional Dual Sphere Factory (`p1bStep3_uniDual_stage2_dualFactory_modeII`)**:
100% UNCONDITIONAL for ANY Stage-6 `r₆` (arbitrary twisted `.first` caps, ANY `k ∈ ℤ`!): given
pairwise-disjoint embedded `.second`-outlet auxiliary disks `D_aux` on `dec.h₂ i₁ i₂d` whose open
interiors avoid `r₆.support` and `K_caps`, emits `N` pairwise-disjoint balanced Stage-2 dual spheres
`P1BStep3Stage3DualSpheres`, **100% disjoint from ALL `(C1.T6 m).baseCarrier` (except the unique
transverse hit on `(dec k).r₃ i₁ i₂`) AND ALL of `K_prot ∪ K_self`**! -/
theorem p1bStep3_uniDual_stage2_dualFactory_modeII
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (dec : ∀ m, SixLevelTowerDecomp (C1.T6 m).tower)
    (k : OG.κ) (i₁ : (dec k).r₁.Outlet) (i₂ : ((dec k).r₂ i₁).Outlet)
    {K_prot K_self : Set M} (hKprot_cl : IsClosed K_prot) (hKself_cl : IsClosed K_self)
    (hK_tor : Disjoint (K_prot ∪ K_self)
      ((C1.T6 k).Φ '' (((dec k).r₂ i₁).surface.chart ''
        (((((dec k).r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus)) ×ˢ ({(0 : ℂ)} : Set ℂ)))))
    (hK_h2d_rest : Disjoint ((C1.T6 k).Φ '' (((dec k).h₂ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂)).support \
      ⋃ (i₃ : ((dec k).r₃ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂)).Outlet)
        (i₄ : ((dec k).r₄ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃).Outlet)
        (i₅ : ((dec k).r₅ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄).Outlet)
        (o : ((dec k).r₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅).Outlet),
        (((dec k).r₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅).outletCircle o).support))
      (K_prot ∪ K_self))
    (hK_real : P1BStep3RealNormalNearStage6 (C1.T6 k) (dec k) i₁
      (p1bStep3_dualStage2Outlet (dec k) i₂) (K_prot ∪ K_self))
    (hAux : ∀ (i₃ : ((dec k).r₃ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂)).Outlet)
      (i₄ : ((dec k).r₄ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃).Outlet)
      (i₅ : ((dec k).r₅ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄).Outlet)
      (U₅ : Set complexTwoSpace),
      IsOpen U₅ → U₅ ⊆ (C1.T6 k).W →
      ((dec k).r₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅).interiorSupport ⊆ U₅ →
      Disjoint U₅ ((dec k).r₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅).surface.attachingBoundary.support →
      ∃ D_aux : ((dec k).r₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅).Outlet → ambientSelfMap,
        (∀ o, DiffeoOn (D_aux o) (zeroSlice closedUnitDisk)) ∧
        (∀ o, SameBoundaryGerm (D_aux o)
          (((dec k).r₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅).outletCircle o).chart) ∧
        (∀ o, D_aux o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U₅) ∧
        (∀ o, Disjoint (D_aux o '' zeroSlice (ball (0 : ℂ) 1))
          ((dec k).r₆ i₁ (p1bStep3_dualStage2Outlet (dec k) i₂) i₃ i₄ i₅).support) ∧
        (∀ o, Disjoint ((C1.T6 k).Φ '' (D_aux o '' zeroSlice (ball (0 : ℂ) 1)))
          ((uniDual_baseRest (C1.T6 k) (dec k) i₁ i₂ ∪ K_prot) ∪ K_self)) ∧
        Pairwise fun o₁ o₂ =>
          Disjoint (D_aux o₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_aux o₂ '' zeroSlice (ball (0 : ℂ) 1)))
    (N : ℕ) :
    Nonempty (P1BStep3Stage3DualSpheres (C1.T6 k) (dec k) i₁ i₂
      ((⋃ (m : OG.κ) (_ : m ≠ k), (C1.T6 m).baseCarrier) ∪
        ((C1.T6 k).baseCarrier \ (C1.T6 k).Φ '' ((dec k).r₃ i₁ i₂).surface.image) ∪ K_prot)
      K_self N) := by
  let T6 := C1.T6 k
  let i₂d := p1bStep3_dualStage2Outlet (dec k) i₂
  let K_rest := uniDual_baseRest T6 (dec k) i₁ i₂
  obtain ⟨hKrest_cl, _, hKrest_h2d, _⟩ := uniDual_baseRest_props T6 (dec k) i₁ i₂ (hCol k (dec k) i₁)
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach (dec k).r₁ (dec k).h₁).Admissible := (dec k).eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach ((dec k).r₂ i₁) ((dec k).h₂ i₁)).Admissible := (dec k).eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach ((dec k).r₃ i₁ i₂d) ((dec k).h₃ i₁ i₂d)).Admissible := (dec k).eq₃ i₁ i₂d ▸ ha₂.sub i₂d
  have hs₁ : (Tower.attach (dec k).r₁ (dec k).h₁).support ⊆ T6.W := (dec k).eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach ((dec k).r₂ i₁) ((dec k).h₂ i₁)).support ⊆ T6.W :=
    (dec k).eq₂ i₁ ▸ (Tower.child_subset (dec k).h₁ i₁).trans hs₁
  have hh2d_W : ((dec k).h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset ((dec k).h₂ i₁) i₂d).trans hs₂
  refine p1bStep3_uniDual_stage2_dualFactory_allBaseClear_of_stage6Spec C1 hCol dec k i₁ i₂
    hKprot_cl hKself_cl hK_tor hK_h2d_rest ?_ N
  intro i₃ i₄ i₅ U₅ hU₅_o hU₅_W hU₅_int hU₅_disj
  have ha₄ : (Tower.attach ((dec k).r₄ i₁ i₂d i₃) ((dec k).h₄ i₁ i₂d i₃)).Admissible := (dec k).eq₄ i₁ i₂d i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach ((dec k).r₅ i₁ i₂d i₃ i₄) ((dec k).h₅ i₁ i₂d i₃ i₄)).Admissible := (dec k).eq₅ i₁ i₂d i₃ i₄ ▸ ha₄.sub i₄
  have hr6_sub_h2d : ((dec k).r₆ i₁ i₂d i₃ i₄ i₅).support ⊆ ((dec k).h₂ i₁ i₂d).support := by
    intro x hx
    rw [(dec k).eq₃ i₁ i₂d]
    refine Tower.child_subset ((dec k).h₃ i₁ i₂d) i₃ ?_
    rw [(dec k).eq₄ i₁ i₂d i₃]
    refine Tower.child_subset ((dec k).h₄ i₁ i₂d i₃) i₄ ?_
    rw [(dec k).eq₅ i₁ i₂d i₃ i₄]
    refine Tower.child_subset ((dec k).h₅ i₁ i₂d i₃ i₄) i₅ ?_
    rw [(dec k).eq₆ i₁ i₂d i₃ i₄ i₅]
    exact Tower.stage _ hx
  have hK_rest6 : Disjoint (T6.Φ '' (((dec k).r₆ i₁ i₂d i₃ i₄ i₅).support \
      ⋃ o : ((dec k).r₆ i₁ i₂d i₃ i₄ i₅).Outlet,
        (((dec k).r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support)) ((K_rest ∪ K_prot) ∪ K_self) := by
    rw [union_assoc]
    refine Disjoint.union_right (hKrest_h2d.symm.mono_left (image_mono (sdiff_subset.trans hr6_sub_h2d))) ?_
    refine hK_h2d_rest.mono_left (image_mono ?_)
    intro x ⟨hx6, hxnB6⟩
    refine ⟨hr6_sub_h2d hx6, fun hB => ?_⟩
    rcases mem_iUnion.mp hB with ⟨i₃', hB⟩
    rcases mem_iUnion.mp hB with ⟨i₄', hB⟩
    rcases mem_iUnion.mp hB with ⟨i₅', hB⟩
    rcases mem_iUnion.mp hB with ⟨o', ho'⟩
    have hChildInt : ∀ {m} {r_p : TowerStage m} {h_p : r_p.Outlet → Tower}
        (_hp : (Tower.attach r_p h_p).Admissible) (o : r_p.Outlet),
        (h_p o).interiorSupport ⊆ (Tower.attach r_p h_p).interiorSupport := by
      intro _ r_p h_p hp o z hz
      refine ⟨Tower.child_subset h_p o hz.1, fun hb =>
        hz.2 ((hp.contact o) ▸ ⟨subset_union_left (r_p.surface.attachingBoundary_subset_image hb), hz.1⟩)⟩
    have ha₄' : (Tower.attach ((dec k).r₄ i₁ i₂d i₃') ((dec k).h₄ i₁ i₂d i₃')).Admissible := (dec k).eq₄ i₁ i₂d i₃' ▸ ha₃.sub i₃'
    have ha₅' : (Tower.attach ((dec k).r₅ i₁ i₂d i₃' i₄') ((dec k).h₅ i₁ i₂d i₃' i₄')).Admissible := (dec k).eq₅ i₁ i₂d i₃' i₄' ▸ ha₄'.sub i₄'
    have ho'_int6 : x ∈ ((dec k).h₅ i₁ i₂d i₃' i₄' i₅').interiorSupport := by
      rw [(dec k).eq₆ i₁ i₂d i₃' i₄' i₅']
      exact Tower.stageInterior_subset _ (Or.inl (((dec k).r₆ i₁ i₂d i₃' i₄' i₅').surface.outgoingBoundary_subset_interior o'.1 ho'))
    by_cases h3 : i₃ = i₃'
    · subst h3
      by_cases h4 : i₄ = i₄'
      · subst h4
        by_cases h5 : i₅ = i₅'
        · subst h5; exact hxnB6 (mem_iUnion.mpr ⟨o', ho'⟩)
        · exact Set.disjoint_left.mp (ha₅.sibling_interior_disjoint (Ne.symm h5)) ho'_int6
            ((dec k).eq₆ i₁ i₂d i₃ i₄ i₅ ▸ Tower.stage _ hx6)
      · have hsub5' : ((dec k).h₅ i₁ i₂d i₃ i₄' i₅').interiorSupport ⊆ ((dec k).h₄ i₁ i₂d i₃ i₄').interiorSupport := by
          rw [(dec k).eq₅ i₁ i₂d i₃ i₄']; exact hChildInt ha₅' i₅'
        have hx4 : x ∈ ((dec k).h₄ i₁ i₂d i₃ i₄).support := by
          rw [(dec k).eq₅ i₁ i₂d i₃ i₄]
          exact Tower.child_subset _ i₅ ((dec k).eq₆ i₁ i₂d i₃ i₄ i₅ ▸ Tower.stage _ hx6)
        exact Set.disjoint_left.mp (ha₄.sibling_interior_disjoint (Ne.symm h4)) (hsub5' ho'_int6) hx4
    · have hsub5' : ((dec k).h₅ i₁ i₂d i₃' i₄' i₅').interiorSupport ⊆ ((dec k).h₄ i₁ i₂d i₃' i₄').interiorSupport := by
        rw [(dec k).eq₅ i₁ i₂d i₃' i₄']; exact hChildInt ha₅' i₅'
      have hsub4' : ((dec k).h₄ i₁ i₂d i₃' i₄').interiorSupport ⊆ ((dec k).h₃ i₁ i₂d i₃').interiorSupport := by
        rw [(dec k).eq₄ i₁ i₂d i₃']; exact hChildInt ha₄' i₄'
      have hx3 : x ∈ ((dec k).h₃ i₁ i₂d i₃).support := by
        rw [(dec k).eq₄ i₁ i₂d i₃]
        exact Tower.child_subset _ i₄ ((dec k).eq₅ i₁ i₂d i₃ i₄ ▸
          Tower.child_subset _ i₅ ((dec k).eq₆ i₁ i₂d i₃ i₄ i₅ ▸ Tower.stage _ hx6))
      exact Set.disjoint_left.mp (ha₃.sibling_interior_disjoint (Ne.symm h3)) (hsub4' (hsub5' ho'_int6)) hx3
  have hK_real_all : P1BStep3RealNormalNearStage6 T6 (dec k) i₁ i₂d ((K_rest ∪ K_prot) ∪ K_self) := by
    rw [union_assoc]
    refine p1bStep3_realNormalNearStage6_union ?_ hK_real
    intro i₃' i₄' i₅' o' ρ' _
    refine ⟨T6.W ∩ T6.Φ ⁻¹' K_restᶜ,
      T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hKrest_cl.isOpen_compl, ?_,
      fun _ hy hK => (hy.2 hK).elim⟩
    intro x hx
    have hx_h2d : x ∈ ((dec k).h₂ i₁ i₂d).support := by
      rw [(dec k).eq₃ i₁ i₂d]
      exact Tower.child_subset _ i₃' ((dec k).eq₄ i₁ i₂d i₃' ▸
        Tower.child_subset _ i₄' ((dec k).eq₅ i₁ i₂d i₃' i₄' ▸
          Tower.child_subset _ i₅' ((dec k).eq₆ i₁ i₂d i₃' i₄' i₅' ▸
            Tower.stage _ (subset_union_left (((dec k).r₆ i₁ i₂d i₃' i₄' i₅').surface.outgoingBoundary_subset_interior o'.1 hx).1))))
    exact ⟨hh2d_W hx_h2d, fun hKr => Set.disjoint_left.mp hKrest_h2d hKr ⟨x, hx_h2d, rfl⟩⟩
  obtain ⟨D_aux, hD_dif, hD_germ, hD_U5, hD_r6, hD_K, hD_pw⟩ :=
    hAux i₃ i₄ i₅ U₅ hU₅_o hU₅_W hU₅_int hU₅_disj
  exact p1bStep3_uniDual_stage6_modeII_embedded_coreAvoid
    ((dec k).r₆ i₁ i₂d i₃ i₄ i₅) ((dec k).h₆ i₁ i₂d i₃ i₄ i₅)
    T6.openW T6.smooth T6.regular T6.injective (hr6_sub_h2d.trans hh2d_W) hW_obs
    hU₅_o hU₅_W hU₅_int hU₅_disj ((hKrest_cl.union hKprot_cl).union hKself_cl)
    hK_rest6 (hK_real_all i₃ i₄ i₅) D_aux hD_dif hD_germ hD_U5 hD_r6 hD_K hD_pw

end AllBaseClearFactories

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDual_stage2_dualFactory_of_stage6Spec
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_stage2_dualFactory_allBaseClear_of_stage6Spec
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_stage2_dualFactory_modeI_untwisted
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_stage2_dualFactory_modeII
