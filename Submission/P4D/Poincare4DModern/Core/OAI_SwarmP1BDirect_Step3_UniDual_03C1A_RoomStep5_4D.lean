import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_02A_FullAvoidLift4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_02B_DualFactoryHelpers4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_02A_InductiveModeIILift4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03B_CoreAvoidExtTMinus4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — UniDual Part 3C1A: Room-Scoped Stage-3 Dual Spheres & Mode-II Step-5 Assembly
(`OAI_SwarmP1BDirect_Step3_UniDual_03C1A_RoomStep5_4D`)

Defines:
1. **`P1BStep3UniDualRoomDualSpheres`**: room-scoped Stage-3 dual sphere packet (generalizing
   `P1BStep3Stage3DualSpheres` from `T6.Φ '' T6.W` to any open room `U_room : Set M` disjoint from
   `OG.obstacleWExt`, so Mode-II dual spheres detouring through `(+)`-side height-2 gropes stay
   strictly inside `R.U_dual s`).
2. **`P1BStep3UniDualRoomStep5Pkg`** & **`p1bStep3_uniDual_03C1A_build_roomStep5`**:
   combines already-compiled `p1bStep3_p181_lift_h2_modeII_extCollar` (`UniDual_P181_02A`) with
   `p1bStep3A_oaiStage_to_smoothModelSurface_extCollar` (`RouteB_03A`) inside `U_room`, yielding
   `(S₂', G_A, S_B)` completely inside `U_room` and disjoint from
   `K_ext ∪ K_self ∪ ⋃ t, p1bStep3_p181_grope2_horizSlice (G_out t)`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section RoomDualDefs

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Room-Scoped Stage-3 Balanced Dual-Sphere & Embedded Flat-Patch Packet**:
Exact room-generalization of `P1BStep3Stage3DualSpheres` (`Sub1E_03D1`), localizing all `N`
pairwise-disjoint dual spheres `(Δ0 q, M0 q, V_seam q)` inside an arbitrary open room `U_room`
(avoiding `OG.obstacleWExt` and `K_other ∪ K_self`), while keeping `F_patch` inside
`(T6.Φ '' T6.W ∩ U_room) \ K_other`. -/
structure P1BStep3UniDualRoomDualSpheres
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (U_room K_other K_self : Set M) (N : ℕ) where
  b_F : FramedDiskBoundary M OG.obstacleWExt
  F_patch : CInfFramedDisc b_F
  z_patch : ClosedD2 → ℂ
  b_m : Fin N → FramedDiskBoundary M OG.obstacleWExt
  Δ0 : ∀ q : Fin N, SmoothCap4D (b_m q)
  M0 : ∀ q : Fin N, SmoothCap4D (b_m q)
  V_seam : Fin N → Set M
  x_end : Fin N → Euc2
  r_hit : ℝ
  r_z : ℝ
  F_inj : Function.Injective F_patch.framing
  F_bij : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p))
  F_range_sub : range F_patch.framing ⊆ (T6.Φ '' T6.W ∩ U_room) \ K_other
  z_cont : Continuous z_patch
  z_inj : Function.Injective z_patch
  z_open_img : IsOpen (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
  z_props : ∀ x : ClosedD2,
    z_patch x ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk (3 / 4)) ∧
    F_patch.core x =
      T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion (z_patch x)))
  sp_sub : ∀ q, range (Δ0 q).disc.framing ∪ range (M0 q).disc.framing ∪ V_seam q ⊆
    U_room \ (K_other ∪ K_self)
  V_seam_props : ∀ q, IsOpen (V_seam q) ∧ range (b_m q).map ⊆ V_seam q ∧ Disjoint (V_seam q) OG.obstacleWExt
  sp_pw : Pairwise (fun q₁ q₂ : Fin N =>
    Disjoint (range (Δ0 q₁).disc.framing ∪ range (M0 q₁).disc.framing ∪ V_seam q₁)
      (range (Δ0 q₂).disc.framing ∪ range (M0 q₂).disc.framing ∪ V_seam q₂))
  M0_inj : ∀ q, Function.Injective (M0 q).disc.framing
  Δ_open_disj_M : ∀ q, Disjoint ((Δ0 q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    ((M0 q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
  Δ_sign : ∀ q (x y : ClosedD2), x ≠ y → (Δ0 q).disc.core x = (Δ0 q).disc.core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (Δ0 q).disc) (discCoreMap4D (Δ0 q).disc) x.1 y.1 ≠ 0
  Δ_fin : ∀ q, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Δ0 q).disc.core p.1 = (Δ0 q).disc.core p.2}.Finite
  Δ_nt : ∀ q (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
    (Δ0 q).disc.core x = (Δ0 q).disc.core y → (Δ0 q).disc.core x ≠ (Δ0 q).disc.core z
  Δ_bal : ∀ q, discSelfInterSignSum P.orient (Δ0 q).disc = 0
  Δ_V_disj_r3 : ∀ q, Disjoint (range (Δ0 q).disc.framing ∪ V_seam q) (T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  M_col_disj_r3 : ∀ q, Disjoint ((M0 q).disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
    (T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  hr_hit : 0 < r_hit
  hr_z : 0 < r_z
  x_end_inj : Function.Injective x_end
  x_end_open : ∀ q, x_end q ∈ OpenD2 ∧ closedBall (x_end q) r_hit ⊆ OpenD2
  x_end_pw : Pairwise (fun q₁ q₂ : Fin N => Disjoint (closedBall (x_end q₁) r_hit) (closedBall (x_end q₂) r_hit))
  M_hit_eq : ∀ q, discCoreMap4D (M0 q).disc 0 = discCoreMap4D F_patch (x_end q)
  M_hit_transv : ∀ q, manifoldTransverseSign4D P.orient (discCoreMap4D F_patch) (discCoreMap4D (M0 q).disc) (x_end q) 0 ≠ 0
  M_hit_uniq : ∀ q (w u : ClosedD2), (M0 q).disc.core w = F_patch.core u → (w : Euc2) = 0 ∧ u.1 = x_end q
  M_r3_loc : ∀ q (p : StandardHandle), (M0 q).disc.framing p ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image →
    (M0 q).disc.framing p ∈ F_patch.core '' {u : ClosedD2 | (u : Euc2) ∈ ball (x_end q) r_hit}
  z_ball_sub : ∀ q, closedBall (z_patch ⟨x_end q, ball_subset_closedBall (x_end_open q).1⟩) r_z ⊆
    ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk (3 / 4))
  z_ball_pw : Pairwise (fun q₁ q₂ : Fin N =>
    Disjoint (closedBall (z_patch ⟨x_end q₁, ball_subset_closedBall (x_end_open q₁).1⟩) r_z)
      (closedBall (z_patch ⟨x_end q₂, ball_subset_closedBall (x_end_open q₂).1⟩) r_z))
  z_ball_disj_Kself : ∀ q, Disjoint
    (T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' ((dec.r₃ i₁ i₂).surface.sites.planeInclusion ''
      closedBall (z_patch ⟨x_end q, ball_subset_closedBall (x_end_open q).1⟩) r_z))) K_self
  z_ball_cover : ∀ q, z_patch '' {u : ClosedD2 | (u : Euc2) ∈ ball (x_end q) r_hit} ⊆
    ball (z_patch ⟨x_end q, ball_subset_closedBall (x_end_open q).1⟩) r_z
  x_safe : Euc2
  hx_safe_open : x_safe ∈ OpenD2
  hx_safe_out : ∀ q, z_patch ⟨x_safe, ball_subset_closedBall hx_safe_open⟩ ∉
    closedBall (z_patch ⟨x_end q, ball_subset_closedBall (x_end_open q).1⟩) r_z

/-- The rotated copies of a shrunken grope avoid `S`. Stated for an arbitrary grope, so that the kernel does not have to
compare the copies again for every package that has this as a field. -/
def RoomRotAvoid {obs : Set M} {b : FramedDiskBoundary M obs} (G : SmoothModelGrope4D b 3) (S : Set M) : Prop :=
  ∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
    {β ρ_s : ℝ} (_hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3)
    (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
    have hρ32 : ρ_s ≤ 1 / 32 := by
      have h1 : |Real.sin β| ≤ 1 / 200 := Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 3))
      linarith
    Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier S

/-- Step-5 geometric assembly packet inside `U_room`, feeding `UniDual_03C1B_RoomTMinus4D`. -/
structure P1BStep3UniDualRoomStep5Pkg
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (U_room K_avoid_tot K_body_avoid : Set M) where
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
  hεfar_t0 : ε_far ≤ ρ_tube0 / 2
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
  hS2'_tor_room : S₂'.torusMap j' '' modelPuncturedTorus4D ⊆ (T6.Φ '' T6.W ∩ U_room) \ K_avoid_tot
  hS2'_tor_disj_Kbody : Disjoint (S₂'.torusMap j' '' modelPuncturedTorus4D) K_body_avoid
  hGA_col : ∀ p : StandardHandle, 1 - δ_A / 4 ≤ ‖(p.1 : Euc2)‖ →
    G_A.stage.baseMap (handleToEuc4 p) =
      S₂'.torusMap j' (extBasisModel4D false (collarLinMap Λ_c (handleToEuc4 p)))
  hSB_col : ∀ p : StandardHandle, 1 - δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
    S_B.baseMap (handleToEuc4 p) =
      S₂'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (handleToEuc4 p)))
  hGA_room : G_A.carrier ⊆ U_room
  hGA_car_nK : Disjoint G_A.carrier K_avoid_tot
  hGA_body_disj_Kbody : Disjoint G_A.bodyCarrier K_body_avoid
  hGA_inter_S2 : G_A.bodyCarrier ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisA j').map
  hSB_inter_S2 : S_B.toThickened.thickening ∩ S₂'.toThickened.thickening = Set.range (S₂'.toThickened.basisB j').map
  hGA_disj_SB : Disjoint G_A.bodyCarrier S_B.toThickened.thickening
  hGA_caps_disj_S2 : Disjoint G_A.capsCarrier S₂'.toThickened.thickening
  hGA_openCaps_disj : Disjoint G_A.openCapsCarrier (S₂'.toThickened.thickening ∪ G_A.bodyCarrier)
  hGA_car_disj_r3 : Disjoint G_A.carrier (T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  hGA_car_disj_r2 : Disjoint G_A.carrier (T6.Φ '' (dec.r₂ i₁).surface.image)
  hGA_rot_avoid : RoomRotAvoid G_A
    (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support)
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
    T6.W ∩ T6.Φ ⁻¹' (U_room ∩ K_avoid_totᶜ)

/-! ## Compact Local Helpers -/

omit [SecondCountableTopology M] in
private lemma room_openCapsCarrier_subset_capsCarrier
    {obs : Set M} :
    ∀ {d : ℕ} {b : FramedDiskBoundary M obs} (G : SmoothModelGrope4D b d),
      SmoothModelGrope4D.openCapsCarrier G ⊆ SmoothModelGrope4D.capsCarrier G
  | 0, _, _ => image_subset_range _ _
  | _ + 1, _, G => union_subset_union
      (iUnion_mono fun j => room_openCapsCarrier_subset_capsCarrier (G.childA j))
      (iUnion_mono fun j => room_openCapsCarrier_subset_capsCarrier (G.childB j))

private lemma room_norm_gt_mem_remainingPlane (C : HandleSites) {η : ℝ}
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

private lemma room_norm_gt_mem_planeChartSource (C : HandleSites) {η : ℝ}
    (hη_sites : ∀ p ∈ C.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    {z : ℂ} (hz : 1 - η < ‖z‖) : z ∈ C.planeChartSource := by
  rw [HandleSites.planeChartSource]
  exact room_norm_gt_mem_remainingPlane C hη_sites hz (by norm_num)

private lemma room_norm_gt_mem_puncturedDisk (C : HandleSites) {η : ℝ}
    (hη_sites : ∀ p ∈ C.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    {z : ℂ} (hz_lo : 1 - η < ‖z‖) (hz_hi : ‖z‖ ≤ 1) : z ∈ C.puncturedDisk := by
  refine ⟨mem_closedUnitDisk_iff.mpr hz_hi, ?_⟩
  rw [HandleSites.puncturedPlane, C.remainingPlane_iff]
  intro p hp hmem
  exact C.remainingPlane_iff.mp (room_norm_gt_mem_remainingPlane C hη_sites hz_lo (by norm_num))
    p hp (closedDisk_mem.mpr (mem_ball_zero_iff.mp hmem).le)

private lemma room_exists_pos_lt_list : ∀ (L : List ℝ), (∀ x ∈ L, 0 < x) →
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ L, r < x
  | [], _ => ⟨1, one_pos, fun _ h => nomatch h⟩
  | a :: t, h => by
    obtain ⟨r, hr0, hrt⟩ := room_exists_pos_lt_list t fun x hx => h x (List.mem_cons_of_mem a hx)
    refine ⟨min (a / 2) r, lt_min (half_pos (h a (List.mem_cons_self ..))) hr0, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self (h x (List.mem_cons_self ..)))
    · exact lt_of_le_of_lt (min_le_right _ _) (hrt x hxt)

omit [SecondCountableTopology M] in
private lemma room_disj_subGropeRot_irrel {d : ℕ} {obs : Set M} {b : FramedDiskBoundary M obs}
    (G : SmoothModelGrope4D b (d + 1)) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
    {β ρ : ℝ} (hβ : |β| ≤ gropeShiftBound (d + 1)) (hρ0 : 0 < ρ)
    (h1 h2 : ρ ≤ 1 / 32) {S : Set M}
    (h : Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρ0 h1).1.carrier S) :
    Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρ0 h2).1.carrier S :=
  Subsingleton.elim h1 h2 ▸ h

omit [SecondCountableTopology M] in
private theorem room_swapAB_for_factor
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

private lemma room_stage2_r3_far_sep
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
      fun rad hrad => room_norm_gt_mem_remainingPlane r₃.surface.sites hη₃_sites (by linarith) hrad
    have hz_pd : z ∈ r₃.surface.sites.puncturedDisk :=
      room_norm_gt_mem_puncturedDisk r₃.surface.sites hη₃_sites (by linarith) hz_hi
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
      fun _ ⟨hz_lo, _⟩ => room_norm_gt_mem_planeChartSource r₃.surface.sites hη₃_sites (by linarith)
    exact (r₃.surface.sites.diffeoOn_planeInclusion.mono hsub_ch).image
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  let R3_far_c : Set complexTwoSpace := r₃.surface.parametrization '' (r₃.surface.sites.surface \ O_band_far)
  have hR3far_cpt : IsCompact R3_far_c :=
    (r₃.surface.sites.isCompact_surface.diff hObf_open).image_of_continuousOn
      (r₃.surface.continuousOn_parametrization.mono sdiff_subset)
  have hR3far_disj : Disjoint R3_far_c r₂.surface.image := by
    rw [Set.disjoint_left]; rintro _ ⟨x, ⟨hx_s, hx_nO⟩, rfl⟩ hx2
    have hx_int : r₃.surface.parametrization x ∈ (dec.h₂ i₁ i₂).interiorSupport := by
      refine ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body ⟨x, hx_s, rfl⟩), fun hb => ?_⟩
      rw [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at hb
      rcases hb with ⟨w, hw, hEq⟩; rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
      have hpl : r₃.surface.parametrization (r₃.surface.sites.planeInclusion w.1) = r₃.surface.parametrization x := by
        have h0 : r₃.surface.chart (r₃.surface.sites.planeInclusion w.1, w.2) = _ := hEq; rwa [hw2] at h0
      have hw_pd : w.1 ∈ r₃.surface.sites.puncturedDisk :=
        room_norm_gt_mem_puncturedDisk r₃.surface.sites hη₃_sites (by linarith) hw1.le
      have hx_eq := r₃.surface.embeddingOn_parametrization.injOn
        (r₃.surface.sites.plane_mem_surface hw_pd) hx_s hpl
      exact hx_nO ⟨w.1, ⟨by linarith, by linarith⟩, hx_eq⟩
    exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) hx_int (r₂.body hx2)
  obtain ⟨ρ_r3far, hρr3far_pos, hSep_r3far⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hR3far_cpt hR3far_disj
  exact ⟨ε_far, ρ_r3far, O_band_far, hεfar_pos, hεfar_gs, hεfar_η3, hεfar_t2, hεfar_4,
    hρr3far_pos, rfl, hr3_band_sub_chart, hSep_r3far⟩

private theorem room_stage2_build_b2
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
      ∀ p : attachingRegion, b₂.map p = T6.Φ (r₂.attachingBoundary.chart
        (p1bStep3_polarCollarMap η₂ ρ_base 1 (handleToEuc4 p.1))) := by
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

/-! ## Master Room-Scoped Mode-II Step-5 Assembly -/

set_option maxHeartbeats 2800000 in
/-- **Mode-II Room-Scoped Step-5 Assembly (`p1bStep3_uniDual_03C1A_build_roomStep5`)**:
Composes compiled `p1bStep3_p181_lift_h2_modeII_extCollar` (`UniDual_P181_02A`) with
`p1bStep3A_oaiStage_to_smoothModelSurface_extCollar` (`RouteB_03A`) inside an arbitrary open
room `U_room` (avoiding `OG.obstacleWExt`), producing `(S₂', G_A, S_B)` strictly inside `U_room`
and completely disjoint from `K_ext ∪ K_self ∪ ⋃ t, p1bStep3_p181_grope2_horizSlice (G_out t)`. -/
theorem p1bStep3_uniDual_03C1A_build_roomStep5
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {U_room K_ext K_self : Set M}
    (hUroom_o : IsOpen U_room)
    (_hUroom_r3 : T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆ U_room)
    (hUroom_h2d : T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ⊆ U_room)
    (hUroom_tor : T6.Φ '' ((dec.r₂ i₁).surface.chart ''
      (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))) ⊆ U_room)
    (hKext_cl : IsClosed K_ext) (hKself_cl : IsClosed K_self)
    (hK_tor : Disjoint (K_ext ∪ K_self)
      (T6.Φ '' ((dec.r₂ i₁).surface.chart ''
        (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))))
    (hK_h2d : Disjoint (K_ext ∪ K_self) (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support))
    {b_out : P1BStep3P181H2TermIdx dec i₁ (p1bStep3_dualStage2Outlet dec i₂) → FramedDiskBoundary M OG.obstacleWExt}
    (G_out : ∀ t, SmoothModelGrope4D (b_out t) 2)
    (hOut_collar : ∀ t,
      ((G_out t).stage.baseMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (T6.Φ ∘ ((dec.r₆ i₁ (p1bStep3_dualStage2Outlet dec i₂) t.1 t.2.1 t.2.2.1).outletCircle t.2.2.2).chart))
    (V_out : P1BStep3P181H2TermIdx dec i₁ (p1bStep3_dualStage2Outlet dec i₂) → Set M)
    (hVout_open : ∀ t, IsOpen (V_out t))
    (hVout_sub_room : ∀ t, V_out t ∪ SmoothModelGrope4D.openCapsCarrier (G_out t) ⊆ U_room)
    (hVout_K : ∀ t, Disjoint (V_out t) OG.obstacleWExt)
    (hVout_Z : ∀ t, Disjoint (V_out t) (K_ext ∪ K_self))
    (hVout_h2d : ∀ t, Disjoint (V_out t) (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support))
    (hVout_body : ∀ t, SmoothModelGrope4D.bodyCarrier (G_out t) \ Set.range (b_out t).map ⊆ V_out t)
    (hOpenCaps_disj : ∀ t, Disjoint (SmoothModelGrope4D.openCapsCarrier (G_out t))
      ((K_ext ∪ K_self) ∪ T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support))
    (hGout_pw : Pairwise fun t₁ t₂ =>
      Disjoint (V_out t₁ ∪ SmoothModelGrope4D.carrier (G_out t₁))
        (V_out t₂ ∪ SmoothModelGrope4D.carrier (G_out t₂)))
    (hCl_avoid_h2d : ∀ t,
      Disjoint (closure (V_out t ∪ SmoothModelGrope4D.openCapsCarrier (G_out t)))
        (T6.Φ '' ((dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).surface.image ∪
          (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) t.1).surface.image ∪
          (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) t.1 t.2.1).surface.image ∪
          (⋃ i₃' : {i₃' : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet // i₃' ≠ t.1},
            (dec.h₃ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃'.1).support) ∪
          (⋃ i₄' : {i₄' : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) t.1).Outlet // i₄' ≠ t.2.1},
            (dec.h₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) t.1 i₄'.1).support) ∪
          (⋃ i₅' : {i₅' : (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
            (dec.h₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) t.1 t.2.1 i₅'.1).support))))
    (hHoriz_disj_other : ∀ t,
      Disjoint (p1bStep3_p181_grope2_horizSlice (G_out t))
        (T6.Φ '' ((dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).surface.image ∪
          (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) t.1).surface.image ∪
          (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) t.1 t.2.1).surface.image ∪
          (⋃ i₃' : {i₃' : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet // i₃' ≠ t.1},
            (dec.h₃ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃'.1).support) ∪
          (⋃ i₄' : {i₄' : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) t.1).Outlet // i₄' ≠ t.2.1},
            (dec.h₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) t.1 i₄'.1).support) ∪
          (⋃ i₅' : {i₅' : (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
            (dec.h₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) t.1 t.2.1 i₅'.1).support))))
    (hVout_disj_r2 : ∀ t, Disjoint (V_out t ∪ SmoothModelGrope4D.openCapsCarrier (G_out t))
      (T6.Φ '' (dec.r₂ i₁).surface.image))
    (hVout_disj_r3 : ∀ t, Disjoint (V_out t ∪ SmoothModelGrope4D.openCapsCarrier (G_out t))
      (T6.Φ '' (dec.r₃ i₁ i₂).surface.image))
    (hHoriz_disj_r2 : ∀ t, Disjoint (p1bStep3_p181_grope2_horizSlice (G_out t))
      (T6.Φ '' (dec.r₂ i₁).surface.image))
    (hGout_caps_disj_r2 : ∀ t, Disjoint (SmoothModelGrope4D.capsCarrier (G_out t))
      (T6.Φ '' (dec.r₂ i₁).surface.image))
    (hGout_caps_disj_h2d : ∀ t, Disjoint (SmoothModelGrope4D.capsCarrier (G_out t))
      (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support)) :
    Nonempty (P1BStep3UniDualRoomStep5Pkg T6 dec i₁ i₂ U_room
      ((K_ext ∪ K_self) ∪ ⋃ t, p1bStep3_p181_grope2_horizSlice (G_out t))
      (⋃ t, SmoothModelGrope4D.capsCarrier (G_out t))) := by
  classical
  let i₂d : (dec.r₂ i₁).Outlet := p1bStep3_dualStage2Outlet dec i₂
  have hi₂_ne : i₂d ≠ i₂ := p1bStep3_dualStage2Outlet_ne dec i₂
  have : Finite (dec.r₃ i₁ i₂d).Outlet := inferInstance
  have : ∀ i₃, Finite (dec.r₄ i₁ i₂d i₃).Outlet := fun _ => inferInstance
  have : ∀ i₃ i₄, Finite (dec.r₅ i₁ i₂d i₃ i₄).Outlet := fun _ _ => inferInstance
  have : ∀ i₃ i₄ i₅, Finite (dec.r₆ i₁ i₂d i₃ i₄ i₅).Outlet := fun _ _ _ => inferInstance
  have : Finite (P1BStep3P181H2TermIdx dec i₁ i₂d) := inferInstance
  let _instT : Fintype (P1BStep3P181H2TermIdx dec i₁ i₂d) := Fintype.ofFinite _
  let K_caps : Set M := K_ext ∪ K_self
  have hKcaps_cl : IsClosed K_caps := hKext_cl.union hKself_cl
  let Z_horiz : Set M := ⋃ t, p1bStep3_p181_grope2_horizSlice (G_out t)
  have hZhoriz_cl : IsClosed Z_horiz :=
    (isCompact_iUnion fun t => p1bStep3_p181_isCompact_grope2_horizSlice (G_out t)).isClosed
  let K_tot : Set M := K_caps ∪ Z_horiz
  have hKtot_cl : IsClosed K_tot := hKcaps_cl.union hZhoriz_cl
  let K_caps_out : Set M := ⋃ t, SmoothModelGrope4D.capsCarrier (G_out t)
  have hKcapsout_cl : IsClosed K_caps_out :=
    (isCompact_iUnion fun t => SmoothModelGrope4D.isCompact_capsCarrier (G_out t)).isClosed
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
  -- Step 1: Side-separated child boxes, open `W_clean := T6.W ∩ T6.Φ ⁻¹' (U_room ∩ (K_tot ∪ K_caps_out)ᶜ)`, and tubes on `r₂`.
  obtain ⟨U_c0, ρ_side, hρside_pos, hUc0_o, hUc0_W, hUc0_int, hUc0_disj, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes ha₂ T6.openW hs₂ T6.openW (Tower.nostrict _ |>.trans hs₂)
  let U_box_d : Set complexTwoSpace := U_c0 i₂d ∩ T6.Φ ⁻¹' (U_room \ K_caps_out)
  have hUboxd_o : IsOpen U_box_d :=
    (T6.smooth.continuousOn.mono (hUc0_W i₂d)).isOpen_inter_preimage (hUc0_o i₂d) (hUroom_o.sdiff hKcapsout_cl)
  have hUboxd_sub : U_box_d ⊆ U_c0 i₂d := inter_subset_left
  have hUboxd_W : U_box_d ⊆ T6.W := hUboxd_sub.trans (hUc0_W i₂d)
  have hUboxd_int : (dec.h₂ i₁ i₂d).interiorSupport ⊆ U_box_d := fun x hx =>
    ⟨hUc0_int i₂d hx, hUroom_h2d ⟨x, hx.1, rfl⟩, fun hKc => by
      rcases mem_iUnion.mp hKc with ⟨t, ht⟩
      exact Set.disjoint_left.mp (hGout_caps_disj_h2d t) ht ⟨x, hx.1, rfl⟩⟩
  let W_clean : Set complexTwoSpace := T6.W ∩ T6.Φ ⁻¹' (U_room ∩ (K_tot ∪ K_caps_out)ᶜ)
  have hWclean_o : IsOpen W_clean :=
    T6.smooth.continuousOn.isOpen_inter_preimage T6.openW (hUroom_o.inter (hKtot_cl.union hKcapsout_cl).isOpen_compl)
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
  -- `U_room ∩ K_totᶜ`-clean tube around handle torus `K_tor` of `r₂`:
  let K_tor : Set r₂.surface.sites.ambientSurface := r₂.surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus
  have hKtor_cpt : IsCompact K_tor :=
    isCompact_puncturedTorus.image_of_continuousOn
      ((r₂.surface.sites.diffeoOn_torusInclusion i₂.1.1.2).cont.mono puncturedTorus_subset_chart)
  have hKtor_sub : K_tor ⊆ r₂.surface.sites.surface := by
    rintro _ ⟨t, ht, rfl⟩; exact r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht
  have hKtor_Wclean : r₂.surface.chart '' (K_tor ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W_clean := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨hr₂_W ⟨s, hKtor_sub hs, rfl⟩, hUroom_tor ⟨_, ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    rintro ((hK | hH) | hC)
    · exact Set.disjoint_left.mp hK_tor hK ⟨_, ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, rfl⟩
    · rcases mem_iUnion.mp hH with ⟨t, ht⟩
      exact Set.disjoint_left.mp (hHoriz_disj_r2 t) ht ⟨_, ⟨s, hKtor_sub hs, rfl⟩, rfl⟩
    · rcases mem_iUnion.mp hC with ⟨t, ht⟩
      exact Set.disjoint_left.mp (hGout_caps_disj_r2 t) ht ⟨_, ⟨s, hKtor_sub hs, rfl⟩, rfl⟩
  obtain ⟨ρ_nK, hρnK_pos, hρnK_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₂.surface T6.openW hr₂_W hKtor_cpt hKtor_sub hWclean_o hKtor_Wclean
  -- Boundary tube of `r₂` inside `T6.W` (direct thickening, zero metavariables!).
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
  -- Uniform `η_c, δ_c, Λ_c`:
  obtain ⟨η_c, hηc0, hηc_4, hηc_η3, hηc_η3d, hηc_tube2, hηc_tube0, hηc_side, hηc_nK, hηc_egd, hηc_egs⟩ :
      ∃ η_c : ℝ, 0 < η_c ∧ η_c ≤ 1 / 4 ∧ η_c ≤ η₃ / 2 ∧ η_c ≤ η₃d / 2 ∧
        η_c ≤ ρ_tube2 / 2 ∧ η_c ≤ ρ_tube0 / 2 ∧ η_c ≤ 4 * ρ_side ∧ η_c ≤ 4 * ρ_nK ∧
        η_c ≤ 2 * ε_gd ∧ η_c ≤ 2 * ε_gs := by
    let L : List ℝ := [1 / 4, η₃ / 2, η₃d / 2, ρ_tube2 / 2, ρ_tube0 / 2, 4 * ρ_side, 4 * ρ_nK, 2 * ε_gd, 2 * ε_gs]
    obtain ⟨r, hr0, hlt⟩ := room_exists_pos_lt_list L fun x hx => by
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
  -- Step 2: Obtain Mode-II `extCollar` builder (`UniDual_P181_02A`) and `S_B` builder (`RouteB_03A`)!
  obtain ⟨ρ_d_max, K_bd, K_ext_c, hρd_pos, hKbd_cpt, hKbd_sub, hKextc_cpt, hKextc_sub, hGA_build⟩ :=
    p1bStep3_p181_lift_h2_modeII_extCollar T6 dec i₁ i₂d
      hUboxd_o hUboxd_W hUboxd_int hKcaps_cl hK_h2d
      G_out hOut_collar V_out hVout_open hVout_K hVout_Z hVout_h2d hVout_body
      hOpenCaps_disj hGout_pw hCl_avoid_h2d hHoriz_disj_other
      hηc0 (by linarith) hηc_sites3d hδc0 hδc_η hΛc0 hΛc2
  have hKextc_disj_r2 : Disjoint K_ext_c (T6.Φ '' r₂.surface.image) :=
    Set.disjoint_left.mpr fun y hy hr2 => by
      rcases mem_iUnion.mp (hKextc_sub hy) with ⟨t, ht⟩
      exact Set.disjoint_left.mp (hVout_disj_r2 t) ht hr2
  have hKextc_disj_r3 : Disjoint K_ext_c (T6.Φ '' r₃.surface.image) :=
    Set.disjoint_left.mpr fun y hy hr3 => by
      rcases mem_iUnion.mp (hKextc_sub hy) with ⟨t, ht⟩
      exact Set.disjoint_left.mp (hVout_disj_r3 t) ht hr3
  have hKextc_room : K_ext_c ⊆ U_room :=
    hKextc_sub.trans (iUnion_subset fun t => hVout_sub_room t)
  -- Separate compact `K_ext_c` from a tube around ALL of `r₂.surface`:
  have hW_noKextc_o : IsOpen (T6.W ∩ T6.Φ ⁻¹' K_ext_cᶜ) :=
    T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hKextc_cpt.isClosed.isOpen_compl
  have hr2_noKextc : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆
      T6.W ∩ T6.Φ ⁻¹' K_ext_cᶜ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨hr₂_W ⟨s, hs, rfl⟩, fun hK => Set.disjoint_left.mp hKextc_disj_r2 hK ⟨_, ⟨s, hs, rfl⟩, rfl⟩⟩
  obtain ⟨ρ_extS2, hρextS2_pos, hρextS2_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₂.surface T6.openW hr₂_W
      r₂.surface.sites.isCompact_surface Subset.rfl hW_noKextc_o hr2_noKextc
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
      ((hUc0_disj i₂d).mono (hKbd_sub.trans hUboxd_sub) r₂.body)
  obtain ⟨ρ_sbs, hρsbs_pos, hSep_s⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hObs_cl_cpt
      ((hUc0_disj i₂).mono hObs_cl_sub r₂.body)
  obtain ⟨ε_far, ρ_r3far, O_band_far, hεfar_pos, hεfar_gs, hεfar_η3, hεfar_tm, hεfar_4,
      hρr3far_pos, hObf_eq, hr3_band_sub_chart, hSep_r3far⟩ :=
    room_stage2_r3_far_sep T6 dec i₁ i₂ ha₂ hr₂_W hεgs_pos hη₃_pos (lt_min hρtube2_pos hρt0_pos) hη₃_sites
      hVgs_eq (hεgs_thick.trans hVgs'_mem)
  have hεfar_t2 : ε_far ≤ ρ_tube2 / 2 := hεfar_tm.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hεfar_t0 : ε_far ≤ ρ_tube0 / 2 := hεfar_tm.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  obtain ⟨K_hd_in, hKhdin_cpt, hKhdin_int, hKhdin_split⟩ :=
    uniDual_fullSupport_split (ha₂.sub i₂d)
      (lt_min (lt_min (by positivity : 0 < ε_gd / 2) (by positivity : 0 < η₃d / 2))
        (by positivity : 0 < ρ_tube0 / 2))
  have hKhdin_disj_r2 : Disjoint K_hd_in r₂.surface.image :=
    (ha₂.interior_disjoint i₂d).mono hKhdin_int r₂.body
  obtain ⟨ρ_hdin, hρhdin_pos, hSep_hdin⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₂.surface T6.openW hr₂_W hKhdin_cpt hKhdin_disj_r2
  -- Step 3: Choose `ρ_base > 0` below all thresholds via `List ℝ`:
  obtain ⟨ρ_base, hρ0, hρ_surf2, hρ_pi, hρ_pt, hρ_tube2, hρ_tube0, hρ_tube3, hρ_side, hρ_nK, hρ_b2w,
      hρ_Cη2, hρ_rad2, hρ_d_lt, hρ_s_lt, hρ_Obs_lt, hρ_sbd_lt, hρ_sbs_lt, hρ_r3far_lt, hρ_hdin_lt,
      hρ_far_lt, hρ_egd_lt, hρ_egs_lt, hρ_extS2_lt⟩ :
      ∃ ρ_base : ℝ, 0 < ρ_base ∧ ρ_base < ρ_surf2 ∧ ρ_base < 1 / (2 * Real.pi) ∧ ρ_base < δ_pt ∧
        ρ_base < ρ_tube2 / 2 ∧ ρ_base < ρ_tube0 / 2 ∧ ρ_base < ρ_tube3 ∧ ρ_base < ρ_side ∧
        ρ_base < ρ_nK / 2 ∧ ρ_base < ρ_b2w ∧ ρ_base * C_η2 ≤ 1 / 4 ∧ ρ_base < (1 - η₂ / 2) / 2 ∧
        ρ_base < 8 * ρ_d_max ∧ ρ_base < 8 * ρ_s_max ∧ ρ_base < 4 * ρ_Obs ∧ ρ_base < ρ_sbd ∧
        ρ_base < ρ_sbs ∧ ρ_base < ρ_r3far ∧ ρ_base < ρ_hdin ∧ ρ_base < 2 * ε_far ∧
        ρ_base < ε_gd / 2 ∧ ρ_base < ε_gs / 2 ∧ ρ_base < ρ_extS2 / 2 := by
    let R_list : List ℝ :=
      [ρ_surf2, 1 / (2 * Real.pi), δ_pt, ρ_tube2 / 2, ρ_tube0 / 2, ρ_tube3, ρ_side, ρ_nK / 2, ρ_b2w,
       1 / (4 * C_η2), (1 - η₂ / 2) / 2, 8 * ρ_d_max, 8 * ρ_s_max, 4 * ρ_Obs,
       ρ_sbd, ρ_sbs, ρ_r3far, ρ_hdin, 2 * ε_far, ε_gd / 2, ε_gs / 2, ρ_extS2 / 2]
    obtain ⟨r, hr0, hlt⟩ := room_exists_pos_lt_list R_list fun x hx => by
      simp only [R_list, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | positivity | linarith
    refine ⟨r, hr0, hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), ?_, hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list]), hlt _ (by simp [R_list]), hlt _ (by simp [R_list]),
      hlt _ (by simp [R_list])⟩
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
    room_stage2_build_b2 T6 r₂.surface hr₂_W hW_obs hη₂_pos hη₂_half hρ0 hCη2_pos hCη2_bd
      hρ_Cη2 hρ_rad2 hb2_eq fun p => hρb2w_mem hρ0 hρ_b2w p
  obtain ⟨e₂, S₂, hG₂, hS2_W, hS2_tube, _, _, hS2_torNorm, hS2_basis, hS2_torEq, _, _⟩ :=
    hSurf2 ρ_base hρ0 hρ_surf2 (b := b₂) (TW := id) contDiff_id (fun _ => by rw [fderiv_id]; exact Function.bijective_id)
      Function.injective_id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (sgn := 1) (by norm_num) hb2_eq_map
  let _instS2 : Fintype r₂.surface.sites.sites := r₂.surface.sites.finite.fintype
  let j₀ : Fin (Fintype.card r₂.surface.sites.sites) := e₂.symm i₂.1.1
  let j : Fin S₂.toThickened.genus := j₀.cast hG₂.symm
  have hej : e₂ j₀ = i₂.1.1 := e₂.apply_symm_apply i₂.1.1
  obtain ⟨b₂', S₂', j', hS2'_thick, hS2'_tor_img, hS2'_bA_map, hS2'_bB_map, hS2'_tor_ext, hS2'_tor_eq⟩ :=
    room_swapAB_for_factor S₂ j i₂.1.2
  have hS2'_tor_clean : S₂'.torusMap j' '' modelPuncturedTorus4D ⊆ (T6.Φ '' T6.W ∩ U_room) \ (K_tot ∪ K_caps_out) := by
    rw [hS2'_tor_img]
    rintro _ ⟨z, hz, rfl⟩
    rw [hS2_torEq j₀, hej]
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
    have hm := hρnK_sub ⟨(r₂.surface.sites.torusInclusion i₂.1.1.1 tw.1, tw.2),
      ⟨⟨tw.1, htw1, rfl⟩, mem_closedBall_zero_iff.mpr (by dsimp [ρ_tor] at htw2; linarith)⟩, rfl⟩
    exact ⟨⟨⟨_, hm.1, rfl⟩, hm.2.1⟩, hm.2.2⟩
  have hS2'_tor_room : S₂'.torusMap j' '' modelPuncturedTorus4D ⊆ (T6.Φ '' T6.W ∩ U_room) \ K_tot :=
    fun _ hy => ⟨(hS2'_tor_clean hy).1, fun h => (hS2'_tor_clean hy).2 (Or.inl h)⟩
  have hS2'_tor_disj_Kbody : Disjoint (S₂'.torusMap j' '' modelPuncturedTorus4D) K_caps_out :=
    Set.disjoint_left.mpr fun _ hy hC => (hS2'_tor_clean hy).2 (Or.inr hC)
  -- Step 4: Build `G_A` (height 3 on `dec.h₂ i₁ i₂d` via Mode-II) and `S_B` (on `r₃.surface`)!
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
      ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube2 ∧ ‖out.2‖ < ρ_tube0 ∧ ‖out.2‖ ≤ ρ_nK ∧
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
      by dsimp [ρ_tor] at *; linarith [hp.2.2.1],
      hp.1, hp.2.1, fun hlt => hp.2.2.2.2.2.2.2 (by rw [hTWn_norm]; simpa [handleToEuc4] using hlt)⟩
  have hExtCol_d : ∀ (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p))
      let out := i₂d.1.2.outletCoordinates w_pol
      ((dec.h₂ i₁ i₂d).attachingBoundary.chart w_pol =
        r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2)) ∧
      out.1 ∈ puncturedTorus ∧
      ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube2 ∧ ‖out.2‖ < ρ_tube0 ∧ ‖out.2‖ ≤ ρ_nK ∧
      (i₂d.1.2 = .first → 0 < out.2.re) ∧ (i₂d.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖out.2‖) := fun p hge => hExtCol_props false p hge
  have hExtCol_s : ∀ (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p))
      let out := i₂.1.2.outletCoordinates w_pol
      (r₃.surface.attachingBoundary.chart w_pol =
        r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 out.1, out.2)) ∧
      out.1 ∈ puncturedTorus ∧
      ‖out.2‖ < ρ_side ∧ ‖out.2‖ < ρ_tube2 ∧ ‖out.2‖ < ρ_tube0 ∧ ‖out.2‖ ≤ ρ_nK ∧
      (i₂.1.2 = .first → 0 < out.2.re) ∧ (i₂.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖out.2‖) := fun p hge => hExtCol_props true p hge
  have hbA_match : ∀ p : attachingRegion,
      (S₂'.toThickened.basisA j').map p =
        T6.Φ ((dec.r₃ i₁ i₂d).surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p.1)))) := fun p => by
    have hch_eq : (dec.r₃ i₁ i₂d).surface.attachingBoundary.chart = (dec.h₂ i₁ i₂d).attachingBoundary.chart := by
      rw [dec.eq₃ i₁ i₂d, Tower.attachingBoundary]
    rw [hch_eq]
    have hp1 : ‖(euc4ToEuc2Prod (TW_n (handleToEuc4 p.1))).1‖ = 1 := by
      rw [hTWn_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1]
    have hEq_g := (hExtCol_d p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 hδc_η hδc8 hp1] at hEq_g
    rw [hEq_g]; dsimp only [TW_n]; rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p, hS2'_bA_map p]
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
  obtain ⟨G_A, η_colA, hηcolA0, hηcolA_le, hGA_col_raw, _, hGA_car_nK, hGA_body, hGA_caps, _, hGA_rot_avoid⟩ :=
    hGA_build ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith) hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id hsgn_d hbA_match
  obtain ⟨_, _, S_B, _, _, _, hSB_twoZone, _, _, _, ⟨η_colB, hηcolB0, hηcolB_le, hSB_col_raw⟩, _, _⟩ :=
    hSB_build ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith) hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id hsgn_s hbB_match
  have hch_d_eq : (dec.r₃ i₁ i₂d).surface.attachingBoundary.chart = (dec.h₂ i₁ i₂d).attachingBoundary.chart := by
    rw [dec.eq₃ i₁ i₂d, Tower.attachingBoundary]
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
        (by simpa [handleToEuc4] using h1mL_pos), handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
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
    rw [hGA_col_raw p (by dsimp [δ_A] at hge; linarith), hch_d_eq,
      hS2'_ext_match false p (by dsimp [δ_A] at hge; linarith)]
  have hSB_col : ∀ p : StandardHandle, 1 - δ_B / 4 ≤ ‖(p.1 : Euc2)‖ →
      S_B.baseMap (handleToEuc4 p) =
        S₂'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (handleToEuc4 p))) := fun p hge => by
    rw [hSB_col_raw p (by dsimp [δ_B] at hge; linarith),
      hS2'_ext_match true p (by dsimp [δ_B] at hge; linarith)]
  -- Step 5: Verify `G_A.carrier ⊆ U_room` and all disjointness properties!
  have hGA_room : G_A.carrier ⊆ U_room := by
    rintro y (hb | hc)
    · rcases hGA_body y hb with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · exact (hKbd_sub hz).2.1
      · rw [hch_d_eq]
        obtain ⟨heq, ht, _, _, _, hnK, _, _, _⟩ := hExtCol_d p hge
        rw [heq]
        exact (hρnK_sub ⟨(r₂.surface.sites.torusInclusion i₂.1.1.1 _, _),
          ⟨⟨_, ht, rfl⟩, mem_closedBall_zero_iff.mpr (by linarith [hnK, hρnK_pos])⟩, rfl⟩).2.1
    · rcases hGA_caps hc with ⟨z, hz, rfl⟩ | hKe
      · exact (hKbd_sub hz).2.1
      · exact hKextc_room hKe
  have hGA_body_disj_Kbody : Disjoint G_A.bodyCarrier K_caps_out := by
    rw [Set.disjoint_left]; intro y hy hC
    rcases hGA_body y hy with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exact (hKbd_sub hz).2.2 hC
    · rw [hch_d_eq] at hC
      obtain ⟨heq, ht, _, _, _, hnK, _, _, _⟩ := hExtCol_d p hge
      rw [heq] at hC
      exact (hρnK_sub ⟨(r₂.surface.sites.torusInclusion i₂.1.1.1 _, _),
        ⟨⟨_, ht, rfl⟩, mem_closedBall_zero_iff.mpr (by linarith [hnK, hρnK_pos])⟩, rfl⟩).2.2 (Or.inr hC)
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
      have hzx := T6.injective (hUboxd_W (hKbd_sub hz)) hz'W hEq.symm
      exact Set.disjoint_left.mp hSep_d hz (hzx ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        rw [hch_d_eq] at hy_S
        obtain ⟨heq, ht, _, ht2, _, _, _, _, hexit⟩ := hExtCol_d p hge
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
        obtain ⟨heq, ht, _, ht2, _, _, _, _, hexit⟩ := hExtCol_s p hge
        rw [heq] at hy_S
        have hle := hS2_torNorm j₀ _ _ ht (by rw [hej]; exact hy_S) ht2
        dsimp only [ρ_tor] at hexit; linarith [hexit hlt]
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hbB_match ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hGA_disj_SB : Disjoint G_A.bodyCarrier S_B.toThickened.thickening := by
    rw [Set.disjoint_left]; intro y hyA hyB
    rcases hGA_body y hyA with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, rfl⟩
    · rcases hSB_twoZone_clean _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · have hzx := T6.injective (hUboxd_W (hKbd_sub hz₁)) (hUc0_W i₂ (hObs_cl_sub hz₂)) hEq.symm
        exact Set.disjoint_left.mp (hUc0_pw hi₂_ne) (hUboxd_sub (hKbd_sub hz₁)) (hzx ▸ hObs_cl_sub hz₂)
      · obtain ⟨heq, ht, hside, _, ht0, _, hpos, hneg, _⟩ := hExtCol_s p₂ hge₂
        have hz2W : r₃.surface.attachingBoundary.chart
            (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_s (TW_n (handleToEuc4 p₂))) ∈ T6.W := by
          rw [heq]; exact (htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
            ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).2
        have hzx := T6.injective (hUboxd_W (hKbd_sub hz₁)) hz2W hEq
        rw [heq] at hzx
        exact hUc0_side i₂d i₂ hi₂_ne _ _ ht hside.le hpos hneg (hzx ▸ hUboxd_sub (hKbd_sub hz₁))
    · rw [hch_d_eq] at hyB
      rcases hSB_twoZone_clean _ hyB with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · obtain ⟨heq, ht, hside, _, ht0, _, hpos, hneg, _⟩ := hExtCol_d p₁ hge₁
        have hz1W : (dec.h₂ i₁ i₂d).attachingBoundary.chart
            (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p₁))) ∈ T6.W := by
          rw [heq]; exact (htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 _, _))
            ⟨hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).2
        have hzx := T6.injective hz1W (hUc0_W i₂ (hObs_cl_sub hz₂)) hEq.symm
        rw [heq] at hzx
        exact hUc0_side i₂ i₂d hi₂_ne.symm _ _ ht hside.le hpos hneg (hzx ▸ hObs_cl_sub hz₂)
      · obtain ⟨heq₁, ht₁, _, _, ht0₁, _, hpos₁, hneg₁, _⟩ := hExtCol_d p₁ hge₁
        obtain ⟨heq₂, ht₂, _, _, ht0₂, _, hpos₂, hneg₂, _⟩ := hExtCol_s p₂ hge₂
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
    rcases hGA_caps hyC with ⟨z, hz, rfl⟩ | hKe
    · have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sbd)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))
      rcases hS2_tube hyS with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hzx := T6.injective (hUboxd_W (hKbd_sub hz)) hz'W hEq.symm
      exact Set.disjoint_left.mp hSep_d hz (hzx ▸ hsub hz')
    · rcases hS2_tube hyS with ⟨z', ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, hEq⟩
      have hm := hρextS2_sub ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩, rfl⟩
      exact hm.2 (hEq ▸ hKe)
  have hGA_openCaps_disj : Disjoint G_A.openCapsCarrier (S₂'.toThickened.thickening ∪ G_A.bodyCarrier) :=
    Disjoint.union_right (hGA_caps_disj_S2.mono_left (room_openCapsCarrier_subset_capsCarrier G_A))
      (Disjoint.union_left (disjoint_iUnion_left.mpr fun l => G_A.child_openCaps_disj_body (Sum.inl l))
        (disjoint_iUnion_left.mpr fun l => G_A.child_openCaps_disj_body (Sum.inr l)))
  have hGA_car_disj_r3 : Disjoint G_A.carrier (T6.Φ '' r₃.surface.image) := by
    have hr3_sub_h2 : r₃.surface.image ⊆ U_c0 i₂ ∪ r₂.surface.image := fun x hx => by
      by_cases hA : x ∈ (dec.h₂ i₁ i₂).attachingBoundary.support
      · rw [(ha₂.entry i₂).framedCircle_image_eq] at hA
        exact Or.inr (r₂.surface.outgoingBoundary_subset_interior i₂.1 hA).1
      · exact Or.inl (hUc0_int i₂ ⟨(dec.eq₃ i₁ i₂ ▸ Tower.stage _) (r₃.body hx), hA⟩)
    rw [Set.disjoint_left]; intro y hy ⟨x, hx, hEqx⟩
    have hy_case : y ∈ T6.Φ '' K_bd ∨ y ∈ K_ext_c ∨ ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = T6.Φ ((dec.h₂ i₁ i₂d).attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p)))) := by
      rcases hy with hb | hc
      · rcases hGA_body y hb with h1 | ⟨p, hge, hpEq⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨p, hge, by rwa [← hch_d_eq]⟩)
      · rcases hGA_caps hc with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
    rcases hy_case with ⟨z, hz, rfl⟩ | hKe | ⟨p, hge, rfl⟩
    · have hzx := T6.injective (hUboxd_W (hKbd_sub hz)) (hr₃_W hx) hEqx.symm
      rcases hr3_sub_h2 (hzx ▸ hx) with hU2 | hR2
      · exact Set.disjoint_left.mp (hUc0_pw hi₂_ne) (hUboxd_sub (hKbd_sub hz)) hU2
      · exact Set.disjoint_left.mp (hUc0_disj i₂d) (hUboxd_sub (hKbd_sub hz)) (r₂.body hR2)
    · exact Set.disjoint_left.mp hKextc_disj_r3 hKe ⟨x, hx, hEqx⟩
    · obtain ⟨heq, ht, hside, _, ht0, _, hpos, hneg, _⟩ := hExtCol_d p hge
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
    have hy_case : y ∈ T6.Φ '' K_bd ∨ y ∈ K_ext_c ∨ ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = T6.Φ ((dec.h₂ i₁ i₂d).attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_d (TW_n (handleToEuc4 p)))) := by
      rcases hy with hb | hc'
      · rcases hGA_body y hb with h1 | ⟨p, hge, hpEq⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨p, hge, by rwa [← hch_d_eq]⟩)
      · rcases hGA_caps hc' with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
    rcases hy_case with ⟨z, hz, rfl⟩ | hKe | ⟨p, hge, rfl⟩
    · have hzx := T6.injective (hUboxd_W (hKbd_sub hz)) (hr₂_W ⟨s, hs, rfl⟩) hEq_s.symm
      exact Set.disjoint_left.mp (hUc0_disj i₂d) (hUboxd_sub (hKbd_sub hz)) (r₂.body (hzx ▸ ⟨s, hs, rfl⟩))
    · exact Set.disjoint_left.mp hKextc_disj_r2 hKe ⟨_, ⟨s, hs, rfl⟩, hEq_s⟩
    · obtain ⟨heq, ht, _, _, ht0, _, hpos, hneg, _⟩ := hExtCol_d p hge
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
    hεfar_pos := hεfar_pos, hεfar_η3 := hεfar_η3, hεfar_t2 := hεfar_t2, hεfar_t0 := hεfar_t0, hεgd_pos := hεgd_pos
    hη₃_sites := hη₃_sites, hη₃d_sites := hη₃d_sites
    hS2_W := hS2_W, hS2_tube := hS2_tube
    hS2_torNorm := fun t w ht hy hw => by simpa [ρ_tor] using hS2_torNorm j₀ t w ht (by rw [hej]; exact hy) hw
    hS2_torEq := fun z => by dsimp only [j]; rw [hS2_torEq j₀, hej]
    hS2'_thick := hS2'_thick, hS2'_tor_ext := hS2'_tor_ext, hS2'_tor_eq := hS2'_tor_eq
    hS2'_tor_room := hS2'_tor_room, hS2'_tor_disj_Kbody := hS2'_tor_disj_Kbody
    hGA_col := hGA_col, hSB_col := hSB_col, hGA_room := hGA_room
    hGA_car_nK := hGA_car_nK, hGA_body_disj_Kbody := hGA_body_disj_Kbody
    hGA_inter_S2 := hGA_inter_S2, hSB_inter_S2 := hSB_inter_S2
    hGA_disj_SB := hGA_disj_SB, hGA_caps_disj_S2 := hGA_caps_disj_S2
    hGA_openCaps_disj := hGA_openCaps_disj
    hGA_car_disj_r3 := hGA_car_disj_r3, hGA_car_disj_r2 := hGA_car_disj_r2
    hGA_rot_avoid := fun {c} hc0 hc {β ρ_s} hβ0 hβ hρs0 hρs =>
      room_disj_subGropeRot_irrel G_A hc0 hc hβ hρs0 _ _ (hGA_rot_avoid hc0 hc hβ0 hβ hρs0 hρs)
    hr3_band_sub_chart := hr3_band_sub_chart, hObf_eq := hObf_eq, hSep_r3far := hSep_r3far
    hVgd_eq := hVgd_eq, hVgd_thick := hεgd_thick.trans hVgd'_mem
    hOut2d_eq := by simpa [i₂d, p1bStep3_dualStage2Outlet] using hOut2_eq i₂d
    hKhdin_split := hKhdin_split, hSep_hdin := hSep_hdin
    hρnK_sub := fun x hx => by
      have hm := hρnK_sub ((image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith)))) hx)
      exact ⟨hm.1, hm.2.1, fun hK => hm.2.2 (Or.inl hK)⟩
  }

end RoomDualDefs

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDual_03C1A_build_roomStep5
