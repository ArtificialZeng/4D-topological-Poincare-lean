import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_02C2_SurfaceClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorSphere4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Single-Immersed-Dual-Sphere Surface Clearing & Kink-Twist Lift
(`OAI_SwarmP1BDirect_Step3_Sub1BCClose_04A_ImmersedSurfaceClear4D`)

Provides the interface-independent geometric engines for BKKPR Prop. 18.1 Step 2
(`P1BStep3Prop181_Step2_MinusFillsG7`):
1. **`P1BStep3SingleImmersedDualSphere`**: contracts just **ONE** single immersed balanced dual
   2-sphere `(F_patch, Δ0, M0, V_seam, x_end)` on ANY embedded OAI `FramedSurface S` (no `N`
   pairwise-disjoint copies required!).
2. **`p1bStep3_tube_one_surface_hit_immersed`**: wraps
   `OAI_SwarmSep_ExteriorSphere4D.disc_tube_along_guiding_arc_into_cap_4d` +
   `p1bStep3_restore_collar_germ` to eliminate a single transverse crossing on `F_patch` with
   **ZERO** `Disjoint (range D.disc.core) (range Δ0 ∪ range M0 ∪ V_seam)` hypothesis, strictly
   removing `y_D` from `{u | D.disc.core u ∈ Φ_emb '' S.image}` while preserving
   `P1BStep2GoodSurfaceHits` on all remaining hits, exact `b`, exact `𝓝ˢ attachingCircle` germ,
   `U_room`, and `K_keep`!
3. **`p1bStep3_clear_surface_hits_immersed_dual`**: slides ALL `n` finite simple transverse hits
   of a generic `C : SmoothCap4D b` on `S` onto `F_patch` (taking ONLY
   `Disjoint (closure Z_prot) (Φ_emb '' (S.parametrization '' S.sites.regularInterior))`, so
   `K_above = Φ_emb '' ⋃ i₂, h₂.support` goes directly into `K_keep ⊆ Z_prot`!) and iterates
   `p1bStep3_tube_one_surface_hit_immersed` `n` times to eliminate 100% of hits on `Φ_emb '' S.image`!
4. **`p1bStep3_kink_twist_angleLift_on_annulus`**: proves that for `‖u₀‖ < d`, the angle lift
   `z ↦ Complex.arg (1 - u₀ / z)` is `ContDiffOn ℝ ∞` on `{z : ℂ | d < ‖z‖}` and reconciles
   `OAIBridge.circlePow m (radialDirection (z - u₀))` with `OAIBridge.circlePow m (radialDirection z)`
   times an exact zero-winding `Complex.exp` factor!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Single Immersed Balanced Dual-Sphere Contract -/

section SingleImmersedDual

/-- **Single Immersed Balanced Dual-Sphere Packet (`P1BStep3SingleImmersedDualSphere`)**:
Contracts ONE embedded planar flat patch `F_patch` on ANY embedded OAI `FramedSurface S` together
with ONE immersed balanced dual 2-sphere `(Δ0, M0, V_seam)` crossing `F_patch` transversely at a
unique point `x_end`, all inside `U_dual \ K_avoid`. No `N` pairwise-disjoint copies are needed. -/
structure P1BStep3SingleImmersedDualSphere
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (K_obs : Set M)
    (S : FramedSurface) (Φ_emb : complexTwoSpace → M)
    (U_dual K_avoid : Set M) where
  b_F : FramedDiskBoundary M K_obs
  F_patch : CInfFramedDisc b_F
  z_patch : ClosedD2 → ℂ
  b_m : FramedDiskBoundary M K_obs
  Δ0 : SmoothCap4D b_m
  M0 : SmoothCap4D b_m
  V_seam : Set M
  x_end : Euc2
  F_inj : Function.Injective F_patch.framing
  F_bij : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p))
  F_range_sub : range F_patch.framing ⊆ U_dual \ K_avoid
  F_off_core_disj_S : Disjoint (range F_patch.framing \ range F_patch.core) (Φ_emb '' S.image)
  z_cont : Continuous z_patch
  z_inj : Function.Injective z_patch
  z_open_img : IsOpen (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
  z_props : ∀ x : ClosedD2,
    z_patch x ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)) ∧
    F_patch.core x = Φ_emb (S.parametrization (S.sites.planeInclusion (z_patch x)))
  F_transv_of_plane : ∀ (α : Euc2 → M) (y x : Euc2) (hx : x ∈ OpenD2),
    α y = discCoreMap4D F_patch x →
    manifoldTransverseSign4D orient α
      (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0)))
      y (complexToEuc2CLE_A8 (z_patch ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
    manifoldTransverseSign4D orient α (discCoreMap4D F_patch) y x ≠ 0
  sp_sub : range Δ0.disc.framing ∪ range M0.disc.framing ∪ V_seam ⊆ U_dual \ K_avoid
  V_seam_props : IsOpen V_seam ∧ range b_m.map ⊆ V_seam ∧ Disjoint V_seam K_obs
  M0_inj : Function.Injective M0.disc.framing
  Δ_open_disj_M : Disjoint (Δ0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (M0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
  Δ_sign : ∀ x y : ClosedD2, x ≠ y → Δ0.disc.core x = Δ0.disc.core y →
    manifoldTransverseSign4D orient (discCoreMap4D Δ0.disc) (discCoreMap4D Δ0.disc) x.1 y.1 ≠ 0
  Δ_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ0.disc.core p.1 = Δ0.disc.core p.2}.Finite
  Δ_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
    Δ0.disc.core x = Δ0.disc.core y → Δ0.disc.core x ≠ Δ0.disc.core z
  Δ_bal : discSelfInterSignSum orient Δ0.disc = 0
  Δ_V_disj_S : Disjoint (range Δ0.disc.framing ∪ V_seam) (Φ_emb '' S.image)
  M_col_disj_S : Disjoint (M0.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
    (Φ_emb '' S.image)
  M_core_S_only : ∀ w : ClosedD2, M0.disc.core w ∈ Φ_emb '' S.image → (w : Euc2) = 0
  x_end_open : x_end ∈ OpenD2
  M_hit_eq : discCoreMap4D M0.disc 0 = discCoreMap4D F_patch x_end
  M_hit_transv : manifoldTransverseSign4D orient (discCoreMap4D F_patch) (discCoreMap4D M0.disc) x_end 0 ≠ 0
  M_hit_uniq : ∀ w u : ClosedD2, M0.disc.core w = F_patch.core u → (w : Euc2) = 0 ∧ u.1 = x_end

end SingleImmersedDual

/-! ## Section 2 — Single-Hit Immersed Dual-Sphere Tubing & Complete `S`-Hit Clearing -/

section ImmersedSurfaceClearing

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma sub1BC04A_rem34_sub_chart (C : HandleSites) :
    C.remainingPlane (closedDisk (3 / 4)) ⊆ C.planeChartSource := by
  intro z hz
  rw [HandleSites.planeChartSource, C.remainingPlane_iff]
  intro p hp hmem
  exact C.remainingPlane_iff.mp hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))

private lemma sub1BC04A_plane_mem_regInt (S : FramedSurface) {z : ℂ}
    (hz_b : z ∈ ball (0 : ℂ) 1) (hz_r : z ∈ S.sites.remainingPlane (closedDisk (3 / 4))) :
    S.sites.planeInclusion z ∈ S.sites.regularInterior :=
  (S.sites.planeInclusion_regularInterior (sub1BC04A_rem34_sub_chart S.sites hz_r)).mpr
    (mem_ball_zero_iff.mp hz_b)

private lemma sub1BC04A_torus_mem_regInt (S : FramedSurface) {p : ScaledDisk} (hp : p ∈ S.sites.sites)
    {w : ℂ} (hw : w ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)) :
    S.sites.torusInclusion p (torusParam w) ∈ S.sites.regularInterior := by
  have htor_src : torusParam w ∈ torusChartSource := fun ⟨a, ha, haEq⟩ =>
    hw.2 ⟨a, ha, torusParam_eq_of_interior
      (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num))))
      hw.1 haEq⟩
  have hax : torusParam w ∉ axes := by
    have hav := torusParam_avoids_axes hw.1
    rintro (h1 | h2) <;> [exact hav.1 h1; exact hav.2 h2]
  exact (S.sites.torusInclusion_regularInterior hp htor_src).mpr hax

set_option maxHeartbeats 2400000 in
/-- **Single-Hit Immersed Dual-Sphere Tubing (`p1bStep3_tube_one_surface_hit_immersed`)**:
Eliminates ONE hit `y_D` (lying at `DS.F_patch.core x_start`, `x_start ≠ DS.x_end`) of ANY regular
`SmoothCap4D b` `D` (not colliding with `DS.F_patch.core DS.x_end`) using ONE single immersed
balanced dual sphere `DS`, with **ZERO** `Disjoint (range D.disc.core) (range DS.Δ0 ∪ range DS.M0 ∪ DS.V_seam)`
requirement! Preserves exact `b`, exact `𝓝ˢ attachingCircle` germ, `U_room`, `K_keep`-disjointness,
and `P1BStep2GoodSurfaceHits` on all remaining hits `u ≠ y_D` (with identical local germs!). -/
theorem p1bStep3_tube_one_surface_hit_immersed
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (D : SmoothCap4D b)
    (S : FramedSurface) {Φ_emb : complexTwoSpace → M}
    (hGood : P1BStep2GoodSurfaceHits orient D S Φ_emb)
    {U_dual U_room K_keep K_avoid : Set M}
    (hUroom_open : IsOpen U_room)
    (hD_open_U : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
    (hUdual_U : U_dual ⊆ U_room)
    (hKkeep_cpt : IsCompact K_keep)
    (hD_disj_Kkeep : Disjoint (range D.disc.core) K_keep)
    (hKkeep_avoid : K_keep ∪ range b.map ⊆ K_avoid)
    (DS : P1BStep3SingleImmersedDualSphere orient K_obs S Φ_emb U_dual K_avoid)
    {y_D : ClosedD2} {x_start : ClosedD2}
    (hy_open : y_D.1 ∈ OpenD2) (hxs_open : x_start.1 ∈ OpenD2)
    (hxs_ne : x_start.1 ≠ DS.x_end)
    (hHit_eq : D.disc.core y_D = DS.F_patch.core x_start)
    (hHit_tr : manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D DS.F_patch)
      y_D.1 x_start.1 ≠ 0)
    (hxe_nhit : ∀ u : ClosedD2, D.disc.core u ≠ discCoreMap4D DS.F_patch DS.x_end) :
    ∃ D_out : SmoothCap4D b,
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      range D_out.disc.core ⊆ range D.disc.core ∪ U_dual ∧
      ((D_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (D.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range D_out.disc.core) K_keep ∧
      {u : ClosedD2 | D_out.disc.core u ∈ Φ_emb '' S.image} =
        {u : ClosedD2 | D.disc.core u ∈ Φ_emb '' S.image} \ {y_D} ∧
      P1BStep2GoodSurfaceHits orient D_out S Φ_emb ∧
      (∀ u : ClosedD2, D.disc.core u ∈ Φ_emb '' S.image → u ≠ y_D →
        D_out.disc.core u = D.disc.core u ∧
        discCoreMap4D D_out.disc =ᶠ[𝓝 u.1] discCoreMap4D D.disc) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have hF_core_inj : Injective DS.F_patch.core := fun a b hEq => (Prod.mk.inj (DS.F_inj hEq)).1
  have hF_core_sub_S : range DS.F_patch.core ⊆ Φ_emb '' S.image := by
    rintro _ ⟨x, rfl⟩
    rw [(DS.z_props x).2]
    have hz := (DS.z_props x).1
    exact mem_image_of_mem _ (mem_image_of_mem _
      ((S.sites.planeInclusion_mem_surface_iff
        (sub1BC04A_rem34_sub_chart S.sites hz.2)).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
  have hy_in_S : D.disc.core y_D ∈ Φ_emb '' S.image := hHit_eq ▸ hF_core_sub_S (mem_range_self x_start)
  have hy_uniq : ∀ u : ClosedD2, D.disc.core u = D.disc.core y_D → u = y_D :=
    (hGood.2 y_D hy_in_S).2.1
  let OtherHits : Set ClosedD2 := {u : ClosedD2 | D.disc.core u ∈ Φ_emb '' S.image} \ {y_D}
  have hOther_fin : OtherHits.Finite := hGood.1.subset sdiff_subset
  let Z : Set Euc2 := (fun x : ClosedD2 => (x : Euc2)) '' (DS.F_patch.core ⁻¹' (D.disc.core '' OtherHits))
  have hZ_fin : Z.Finite := ((hOther_fin.image D.disc.core).preimage hF_core_inj.injOn).image _
  have hxs_nZ : x_start.1 ∉ Z := by
    rintro ⟨x, ⟨u, ⟨_, hune⟩, huEq⟩, hxEq⟩
    have hx_eq : x = x_start := Subtype.ext hxEq
    subst hx_eq
    exact hune (hy_uniq u (huEq.trans hHit_eq.symm))
  have hxe_nZ : DS.x_end ∉ Z := by
    rintro ⟨x, ⟨u, _, huEq⟩, hxEq⟩
    dsimp only at hxEq
    have hEq : D.disc.core u = discCoreMap4D DS.F_patch DS.x_end := by
      rw [huEq, ← discCoreMap4D_eq_core DS.F_patch x, hxEq]
    exact hxe_nhit u hEq
  -- Pick `ρ_cap > 0` separating `y_D` from all other hits `u ∈ OtherHits`.
  let S_oth : Set Euc2 := (fun u : ClosedD2 => (u : Euc2)) '' OtherHits
  have hSoth_fin : S_oth.Finite := hOther_fin.image _
  have hyD_noth : y_D.1 ∉ S_oth := by
    rintro ⟨u, ⟨_, hune⟩, huEq⟩; exact hune (Subtype.ext huEq)
  obtain ⟨r_sep, hr_sep_pos, hr_sep_sub⟩ :=
    Metric.isOpen_iff.mp hSoth_fin.isClosed.isOpen_compl y_D.1 hyD_noth
  let ρ_cap : ℝ := min (1 / 4) (r_sep / 2)
  have hρcap_pos : 0 < ρ_cap := lt_min (by norm_num) (half_pos hr_sep_pos)
  -- Compact obstacle `C_ext := K_keep ∪ (range F_patch.framing \ U_room) ∪ range b.map`.
  let C_room : Set M := range DS.F_patch.framing \ U_room
  have hCroom_cpt : IsCompact C_room := (isCompact_range DS.F_patch.framing.continuous).diff hUroom_open
  have hF_arc_sub_Fcore : discCoreMap4D DS.F_patch '' (OpenD2 \ Z) ⊆ range DS.F_patch.core := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, ball_subset_closedBall hx.1⟩, (discCoreMap4D_eq_core DS.F_patch _).symm⟩
  have hF_arc_sub_Udual : discCoreMap4D DS.F_patch '' (OpenD2 \ Z) ⊆ U_dual \ K_avoid :=
    (hF_arc_sub_Fcore.trans (by rintro _ ⟨x, rfl⟩; exact mem_range_self _)).trans DS.F_range_sub
  have hb_cpt : IsCompact (range b.map) := isCompact_range b.isEmbedding.continuous
  let C_ext : Set M := K_keep ∪ C_room ∪ range b.map
  have hCext_cpt : IsCompact C_ext := (hKkeep_cpt.union hCroom_cpt).union hb_cpt
  have hCext_disj_arc : Disjoint (discCoreMap4D DS.F_patch '' (OpenD2 \ Z)) C_ext := by
    rw [disjoint_left]; rintro y hy ((hK | hR) | hb)
    · exact (hF_arc_sub_Udual hy).2 (hKkeep_avoid (Or.inl hK))
    · exact hR.2 (hUdual_U (hF_arc_sub_Udual hy).1)
    · exact (hF_arc_sub_Udual hy).2 (hKkeep_avoid (Or.inr hb))
  have hBdy_sub_Udual : range DS.b_m.map ⊆ U_dual \ K_avoid :=
    DS.V_seam_props.2.1.trans (subset_union_right.trans DS.sp_sub)
  have hBdy_disj_Cext : Disjoint (range DS.b_m.map) C_ext := by
    rw [disjoint_left]; rintro y hy ((hK | hR) | hb)
    · exact (hBdy_sub_Udual hy).2 (hKkeep_avoid (Or.inl hK))
    · exact hR.2 (hUdual_U (hBdy_sub_Udual hy).1)
    · exact (hBdy_sub_Udual hy).2 (hKkeep_avoid (Or.inr hb))
  have hF_arc_inj : ∀ x₁ x₂ : Euc2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z →
      discCoreMap4D DS.F_patch x₁ = discCoreMap4D DS.F_patch x₂ → x₁ = x₂ := fun x₁ x₂ hx₁ hx₂ hEq => by
    have h1 : DS.F_patch.core ⟨x₁, ball_subset_closedBall hx₁.1⟩ =
        DS.F_patch.core ⟨x₂, ball_subset_closedBall hx₂.1⟩ := by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
    exact congrArg Subtype.val (hF_core_inj h1)
  have hF_no_self : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2,
      DS.F_patch.core x₂ = discCoreMap4D DS.F_patch x₁ → x₂.1 = x₁ := fun x₁ hx₁ x₂ hEq => by
    have h1 : DS.F_patch.core x₂ = DS.F_patch.core ⟨x₁, ball_subset_closedBall hx₁.1⟩ :=
      hEq.trans (discCoreMap4D_eq_core DS.F_patch ⟨x₁, ball_subset_closedBall hx₁.1⟩)
    exact congrArg Subtype.val (hF_core_inj h1)
  have hD_avoid_arc : ∀ x : ClosedD2, D.disc.core x ∈ discCoreMap4D DS.F_patch '' (OpenD2 \ Z) →
      x.1 = y_D.1 := fun x hx => by
    obtain ⟨u, hu, huEq⟩ := hx
    by_contra hne
    have hx_ne : x ≠ y_D := fun h => hne (congrArg Subtype.val h)
    have hxS : D.disc.core x ∈ Φ_emb '' S.image :=
      hF_core_sub_S (hF_arc_sub_Fcore ⟨u, hu, huEq⟩)
    refine hu.2 ⟨⟨u, ball_subset_closedBall hu.1⟩, ⟨x, ⟨hxS, hx_ne⟩, ?_⟩, rfl⟩
    exact huEq.symm.trans (discCoreMap4D_eq_core DS.F_patch ⟨u, ball_subset_closedBall hu.1⟩)
  have hM_only : ∀ w : ClosedD2, DS.M0.disc.core w ∈ discCoreMap4D DS.F_patch '' (OpenD2 \ Z) →
      w.1 = 0 := fun w hw => DS.M_core_S_only w (hF_core_sub_S (hF_arc_sub_Fcore hw))
  have hM_col_avoid_arc : Disjoint (DS.M0.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
      (discCoreMap4D DS.F_patch '' (OpenD2 \ Z)) :=
    DS.M_col_disj_S.mono_right (hF_arc_sub_Fcore.trans hF_core_sub_S)
  have hC_avoid_arc : Disjoint (range DS.Δ0.disc.core) (discCoreMap4D DS.F_patch '' (OpenD2 \ Z)) :=
    DS.Δ_V_disj_S.mono (by rintro _ ⟨u, rfl⟩; exact Or.inl (mem_range_self _))
      (hF_arc_sub_Fcore.trans hF_core_sub_S)
  have hBdy_avoid_arc : Disjoint (range DS.b_m.map) (discCoreMap4D DS.F_patch '' (OpenD2 \ Z)) :=
    DS.Δ_V_disj_S.mono (DS.V_seam_props.2.1.trans subset_union_right)
      (hF_arc_sub_Fcore.trans hF_core_sub_S)
  -- Execute compiled `OAI_SwarmSep_ExteriorSphere4D.disc_tube_along_guiding_arc_into_cap_4d`!
  obtain ⟨D', flip_b, D_cz, _, ρ₀, δ_s, _, r_out, K_arc, U_tube, V_s0,
      hρ₀_pos, hρ₀_le, _, hδs_pos, hδs_le, _, _, hr_out_le,
      _, hKarc_sub, _, _, hUtube_sub, hPipe_disj_Cext,
      _, hVs0_sub_Vseam, _, _, _,
      _, _, hDcz_core_rng, _, _, _, _,
      hD'_bij, hD'_out_core, hD'_out_ev, _,
      hD'_cz_core, _, hD'_vs0, hD'_mcol, hD'_mcore, _,
      _, _, _, hD'_tube_in, _, _, hD'_tube_disj_F,
      _, hD'_int, hR_col⟩ :=
    disc_tube_along_guiding_arc_into_cap_4d orient DS.F_patch DS.F_bij
      D DS.M0 DS.M0_inj DS.Δ0 DS.Δ_open_disj_M DS.Δ_sign DS.Δ_fin DS.Δ_nt DS.Δ_bal
      hxs_open DS.x_end_open hxs_ne hZ_fin hxs_nZ hxe_nZ hy_open
      (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hHit_eq) hHit_tr
      DS.M_hit_eq DS.M_hit_transv
      hF_arc_inj hF_no_self hD_avoid_arc hM_only hM_col_avoid_arc hC_avoid_arc
      DS.V_seam DS.V_seam_props.1 DS.V_seam_props.2.1 DS.V_seam_props.2.2 hBdy_avoid_arc
      hCext_cpt hCext_disj_arc hBdy_disj_Cext
      (show (0 : ℝ) < 1 by norm_num) hρcap_pos
  have hUtube_sub_F : U_tube ⊆ range DS.F_patch.framing := by
    intro y hy
    rcases hUtube_sub hy with ⟨_, ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩, rfl⟩
    have hxD : x ∈ ClosedD2 := ball_subset_closedBall (hKarc_sub hx).1
    have hwD : w ∈ ClosedD2 := mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp hw).le.trans (hr_out_le.trans (min_le_left _ _)))
    exact ⟨(⟨x, hxD⟩, ⟨w, hwD⟩), (DS.F_patch.extMap_eq _).symm⟩
  have hUtube_sub_Udual : U_tube ⊆ U_dual \ K_avoid := hUtube_sub_F.trans DS.F_range_sub
  have hD'_open_disj_b : Disjoint (D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b.map) := by
    refine (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
      (Disjoint.union_left D.open_disj_bdy ?_) ?_) ?_) ?_).mono_left hD'_int
    · exact disjoint_left.mpr fun _ hy hb => (hUtube_sub_Udual hy).2 (hKkeep_avoid (Or.inr hb))
    · exact disjoint_left.mpr fun _ hy hb =>
        (DS.sp_sub (Or.inl (Or.inl hy))).2 (hKkeep_avoid (Or.inr hb))
    · exact disjoint_left.mpr fun _ hy hb =>
        (DS.sp_sub (Or.inl (Or.inr hy))).2 (hKkeep_avoid (Or.inr hb))
    · exact disjoint_left.mpr fun _ hy hb =>
        (DS.sp_sub (Or.inr (hVs0_sub_Vseam hy))).2 (hKkeep_avoid (Or.inr hb))
  let D_raw : SmoothCap4D b := ⟨D', hD'_bij, hD'_open_disj_b⟩
  obtain ⟨R_col, hRcol_lt, hRcol_eq⟩ := hR_col
  -- Restore exact `𝓝ˢ attachingCircle` collar germ equal to `D`!
  obtain ⟨D_out, _, hDout_open_sub, hDout_core, hDout_cm, _, hDout_germ⟩ :=
    p1bStep3_restore_collar_germ D D_raw hRcol_lt hRcol_eq
  -- Classify all points of `D'.core` inside the surgery ball `{‖x - y_D‖ < ρ₀}`.
  have hInBall_clear : ∀ x : ClosedD2, ‖(x : Euc2) - y_D.1‖ < ρ₀ →
      D'.core x ∈ U_dual \ K_avoid ∧ D'.core x ∉ Φ_emb '' S.image := by
    intro x hx
    by_cases h1 : 1 / 2 * ρ₀ ≤ ‖(x : Euc2) - y_D.1‖
    · have htu : D'.core x ∈ U_tube := hD'_tube_in x h1 hx
      refine ⟨hUtube_sub_Udual htu, fun hS => ?_⟩
      exact disjoint_left.mp DS.F_off_core_disj_S
        ⟨hUtube_sub_F htu, by rintro ⟨u, huEq⟩; exact hD'_tube_disj_F x u h1 hx huEq.symm⟩ hS
    · push Not at h1
      by_cases h2 : 5 / 8 * ρ₀ ^ 2 ≤ ‖(x : Euc2) - y_D.1‖
      · let w_v : Euc2 := flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D.1)))
        have hpos_x : 0 < ‖(x : Euc2) - y_D.1‖ := lt_of_lt_of_le (by positivity) h2
        have hinv_pos : 0 < (ρ₀ / 2)⁻¹ := inv_pos.mpr (half_pos hρ₀_pos)
        have hnorm_sc : ‖(ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D.1)‖ = (ρ₀ / 2)⁻¹ * ‖(x : Euc2) - y_D.1‖ := by
          rw [norm_smul, Real.norm_of_nonneg hinv_pos.le]
        have hsc_pos : 0 < ‖(ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D.1)‖ := by
          rw [hnorm_sc]; positivity
        have hsc_ge : (5 / 4 : ℝ) * ρ₀ ≤ ‖(ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D.1)‖ := by
          rw [hnorm_sc, inv_mul_eq_div, le_div_iff₀ (half_pos hρ₀_pos)]; nlinarith
        have hwnorm : ‖w_v‖ = ρ₀ / ‖(ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D.1)‖ := by
          dsimp only [w_v]
          rw [flipEuc2_norm, norm_smul, Real.norm_of_nonneg hρ₀_pos.le,
            circleInv2D_norm (norm_ne_zero_iff.mp hsc_pos.ne'), ← div_eq_mul_inv]
        have hw_le1 : ‖w_v‖ ≤ 1 := by
          rw [hwnorm, div_le_one hsc_pos]; linarith
        have hw_ne0 : w_v ≠ 0 := by
          intro h0; have := hwnorm.symm.trans (by rw [h0, norm_zero])
          exact (div_pos hρ₀_pos hsc_pos).ne' this
        have hpt : D'.core x = DS.M0.disc.core ⟨w_v, mem_closedBall_zero_iff.mpr hw_le1⟩ :=
          (hD'_mcore x h2 h1).trans (discCoreMap4D_eq_core DS.M0.disc ⟨w_v, mem_closedBall_zero_iff.mpr hw_le1⟩)
        rw [hpt]
        refine ⟨DS.sp_sub (Or.inl (Or.inr (mem_range_self _))), fun hS => hw_ne0 (DS.M_core_S_only _ hS)⟩
      · push Not at h2
        by_cases h3 : 1 / 2 * ρ₀ ^ 2 ≤ ‖(x : Euc2) - y_D.1‖
        · have hm := hD'_mcol x h3 h2.le
          refine ⟨DS.sp_sub (Or.inl (Or.inr (image_subset_range _ _ hm))),
            fun hS => disjoint_left.mp DS.M_col_disj_S hm hS⟩
        · push Not at h3
          by_cases h4 : (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) ≤ ‖(x : Euc2) - y_D.1‖
          · have hv := hD'_vs0 x h4 h3.le
            refine ⟨DS.sp_sub (Or.inr (hVs0_sub_Vseam hv)),
              fun hS => disjoint_left.mp DS.Δ_V_disj_S (Or.inr (hVs0_sub_Vseam hv)) hS⟩
          · push Not at h4
            let w_c : Euc2 := ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D.1))
            have hwc_norm : ‖w_c‖ ≤ 1 := by
              dsimp only [w_c]
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ₀_pos.le),
                Real.norm_of_nonneg (inv_nonneg.mpr (half_pos hρ₀_pos).le)]
              have h1' : (ρ₀ / 2)⁻¹ * ‖(x : Euc2) - y_D.1‖ ≤ (1 - δ_s) * ρ₀ := by
                rw [inv_mul_eq_div, div_le_iff₀ (half_pos hρ₀_pos)]; nlinarith
              calc ρ₀⁻¹ * ((ρ₀ / 2)⁻¹ * ‖(x : Euc2) - y_D.1‖)
                  ≤ ρ₀⁻¹ * ((1 - δ_s) * ρ₀) := mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr hρ₀_pos.le)
                _ = 1 - δ_s := by field_simp [hρ₀_pos.ne']
                _ ≤ 1 := by linarith
            have hpt : D'.core x ∈ range DS.Δ0.disc.core := by
              rw [← hDcz_core_rng, hD'_cz_core x h4.le,
                discCoreMap4D_eq_core D_cz.disc ⟨w_c, mem_closedBall_zero_iff.mpr hwc_norm⟩]
              exact mem_range_self _
            have hfr : D'.core x ∈ range DS.Δ0.disc.framing := by
              rcases hpt with ⟨w, hw⟩; exact ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), hw⟩
            exact ⟨DS.sp_sub (Or.inl (Or.inl hfr)),
              fun hS => disjoint_left.mp DS.Δ_V_disj_S (Or.inl hfr) hS⟩
  have hDout_open_U : D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room := by
    refine hDout_open_sub.trans (hD'_int.trans ?_)
    refine union_subset (union_subset (union_subset (union_subset hD_open_U ?_) ?_) ?_) ?_
    · exact (hUtube_sub_Udual.trans sdiff_subset).trans hUdual_U
    · exact ((subset_union_left.trans subset_union_left).trans (DS.sp_sub.trans sdiff_subset)).trans hUdual_U
    · exact ((subset_union_right.trans subset_union_left).trans (DS.sp_sub.trans sdiff_subset)).trans hUdual_U
    · exact (hVs0_sub_Vseam.trans (subset_union_right.trans (DS.sp_sub.trans sdiff_subset))).trans hUdual_U
  have hDout_core_sub : range D_out.disc.core ⊆ range D.disc.core ∪ U_dual := by
    rintro _ ⟨x, rfl⟩
    rw [hDout_core x]
    by_cases hx : ‖(x : Euc2) - y_D.1‖ < ρ₀
    · exact Or.inr (hInBall_clear x hx).1.1
    · push Not at hx; rw [hD'_out_core x hx]; exact Or.inl (mem_range_self x)
  have hDout_disj_Kkeep : Disjoint (range D_out.disc.core) K_keep := by
    rw [disjoint_left]; rintro _ ⟨x, rfl⟩ hxK
    rw [hDout_core x] at hxK
    by_cases hx : ‖(x : Euc2) - y_D.1‖ < ρ₀
    · exact (hInBall_clear x hx).1.2 (hKkeep_avoid (Or.inl hxK))
    · push Not at hx; rw [hD'_out_core x hx] at hxK
      exact disjoint_left.mp hD_disj_Kkeep (mem_range_self x) hxK
  have hHitSet : {u : ClosedD2 | D_out.disc.core u ∈ Φ_emb '' S.image} =
      {u : ClosedD2 | D.disc.core u ∈ Φ_emb '' S.image} \ {y_D} := by
    ext u; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]
    rw [hDout_core u]
    constructor
    · intro huS
      by_cases hx : ‖(u : Euc2) - y_D.1‖ < ρ₀
      · exact ((hInBall_clear u hx).2 huS).elim
      · push Not at hx
        rw [hD'_out_core u hx] at huS
        refine ⟨huS, fun hEq => ?_⟩
        subst hEq; simp only [sub_self, norm_zero] at hx; linarith
    · rintro ⟨huS, hune⟩
      have hge : r_sep ≤ ‖(u : Euc2) - y_D.1‖ := by
        by_contra hlt; push Not at hlt
        exact hr_sep_sub (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hlt)) ⟨u, ⟨huS, hune⟩, rfl⟩
      have hx : ρ₀ ≤ ‖(u : Euc2) - y_D.1‖ :=
        (hρ₀_le.trans ((min_le_left _ _).trans (min_le_right _ _))).trans (by linarith)
      rw [hD'_out_core u hx]; exact huS
  have hRem_eq_germ : ∀ u : ClosedD2, D.disc.core u ∈ Φ_emb '' S.image → u ≠ y_D →
      D_out.disc.core u = D.disc.core u ∧ discCoreMap4D D_out.disc =ᶠ[𝓝 u.1] discCoreMap4D D.disc := by
    intro u huS hune
    have hge : r_sep ≤ ‖(u : Euc2) - y_D.1‖ := by
      by_contra hlt; push Not at hlt
      exact hr_sep_sub (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hlt)) ⟨u, ⟨huS, hune⟩, rfl⟩
    have hgt : ρ₀ < ‖(u : Euc2) - y_D.1‖ :=
      lt_of_le_of_lt (hρ₀_le.trans ((min_le_left _ _).trans (min_le_right _ _))) (by linarith)
    have hu_open : u.1 ∈ OpenD2 := (hGood.2 u huS).1
    refine ⟨(hDout_core u).trans (hD'_out_core u hgt.le), ?_⟩
    have hev1 : discCoreMap4D D_out.disc =ᶠ[𝓝 u.1] discCoreMap4D D_raw.disc :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hu_open) fun z hz => hDout_cm z hz
    exact hev1.trans (hD'_out_ev u.1 hu_open hgt)
  have hGood_out : P1BStep2GoodSurfaceHits orient D_out S Φ_emb := by
    refine ⟨hHitSet.symm ▸ hGood.1.subset sdiff_subset, fun u huS => ?_⟩
    have hu_old : D.disc.core u ∈ Φ_emb '' S.image ∧ u ≠ y_D := by
      change u ∈ {v : ClosedD2 | D_out.disc.core v ∈ Φ_emb '' S.image} at huS
      rw [hHitSet] at huS; exact huS
    obtain ⟨hu_open, hu_uniq, xu, hxu_reg, hxu_eq, hxu_sign⟩ := hGood.2 u hu_old.1
    obtain ⟨hu_eq, hu_germ⟩ := hRem_eq_germ u hu_old.1 hu_old.2
    refine ⟨hu_open, fun v hv => ?_, xu, hxu_reg, hxu_eq.trans hu_eq.symm, ?_⟩
    · rw [hDout_core v] at hv
      by_cases hvx : ‖(v : Euc2) - y_D.1‖ < ρ₀
      · exact ((hInBall_clear v hvx).2 (hv.symm ▸ huS)).elim
      · push Not at hvx
        rw [hD'_out_core v hvx] at hv
        exact hu_uniq v (hv.trans hu_eq)
    · rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient S Φ_emb _ hu_germ]; exact hxu_sign
  exact ⟨D_out, hDout_open_U, hDout_core_sub, hDout_germ, hDout_disj_Kkeep,
    hHitSet, hGood_out, hRem_eq_germ⟩

set_option maxHeartbeats 2800000 in
/-- **Complete Single-Immersed-Dual-Sphere Surface-Hit Clearing (`p1bStep3_clear_surface_hits_immersed_dual`)**:
Given ANY generic `C : SmoothCap4D b` with `P1BStep2GoodSurfaceHits` on an embedded OAI
`FramedSurface S`, protected set `Z_prot` avoiding ONLY the `regularInterior` of `S`
(so `K_above = Φ_emb '' ⋃ i₂, h₂.support` goes directly into `K_keep ⊆ Z_prot`!), and ONE single
immersed balanced dual sphere `DS : P1BStep3SingleImmersedDualSphere`, slides all `n` hits onto
`DS.F_patch` (with `N = 0` guard balls!) and eliminates ALL `n` hits on `Φ_emb '' S.image`! -/
theorem p1bStep3_clear_surface_hits_immersed_dual
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    (hGen : P1BStep2GenericCap orient C)
    (hGood : P1BStep2GoodSurfaceHits orient C S Φ_emb)
    {Ω_slide U_dual U_room Z_prot O_bdy K_keep K_avoid : Set M}
    (hΩ_open : IsOpen Ω_slide) (hImg_Ω : Φ_emb '' S.image ⊆ Ω_slide)
    (hUroom_open : IsOpen U_room)
    (hC_open_U : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
    (hΩ_U : Ω_slide ⊆ U_room) (hUdual_U : U_dual ⊆ U_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hZ_disj_reg : Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' S.sites.regularInterior)))
    (hKkeep_cpt : IsCompact K_keep) (hKkeep_Z : K_keep ⊆ Z_prot)
    (hC_disj_Kkeep : Disjoint (range C.disc.core) K_keep)
    (hKkeep_avoid : K_keep ∪ range b.map ⊆ K_avoid)
    (DS : P1BStep3SingleImmersedDualSphere orient K_obs S Φ_emb U_dual K_avoid) :
    ∃ D_out : SmoothCap4D b,
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      range D_out.disc.core ⊆ range C.disc.core ∪ Ω_slide ∪ U_dual ∧
      ((D_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range D_out.disc.core) (Φ_emb '' S.image) ∧
      Disjoint (range D_out.disc.core) K_keep := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  by_cases hZero : hGood.1.toFinset.card = 0
  · refine ⟨C, hC_open_U, subset_union_left.trans subset_union_left, EventuallyEq.rfl, ?_, hC_disj_Kkeep⟩
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ huS
    exact absurd (Finset.card_eq_zero.mp hZero ▸ hGood.1.mem_toFinset.mpr huS) (Finset.notMem_empty u)
  -- Enumerate the `n` hits of `C` on `S` and pick `n` distinct target points `x_t i ∈ OpenD2 \ {DS.x_end}` on `F_patch`!
  let n : ℕ := hGood.1.toFinset.card
  let eHits : Fin n ≃ hGood.1.toFinset := (Fintype.equivFinOfCardEq (by simp [n])).symm
  let y_hit : Fin n → ClosedD2 := fun i => (eHits i).1
  have hyhit_inj : Injective y_hit := fun i₁ i₂ hEq => eHits.injective (Subtype.ext hEq)
  have hyhit_mem : ∀ i : Fin n, C.disc.core (y_hit i) ∈ Φ_emb '' S.image := fun i =>
    hGood.1.mem_toFinset.mp (eHits i).2
  have hF_core_inj : Injective DS.F_patch.core := fun a b hEq => (Prod.mk.inj (DS.F_inj hEq)).1
  have hOpen_inf : ({u : ClosedD2 | (u : Euc2) ∈ OpenD2} : Set ClosedD2).Infinite := by
    let g_l : Ioo (0 : ℝ) 1 → ClosedD2 := fun t =>
      ⟨WithLp.toLp 2 ![t.1, (0 : ℝ)], mem_closedBall_zero_iff.mpr (by
        rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, Real.sqrt_sq t.2.1.le]; exact t.2.2.le)⟩
    have hgl_inj : Injective g_l := fun a b hEq => Subtype.ext (by
      have h1 := congrArg (fun u : ClosedD2 => (u.1 : Euc2) 0) hEq; simpa [g_l] using h1)
    have hgl_sub : range g_l ⊆ {u : ClosedD2 | (u : Euc2) ∈ OpenD2} := by
      rintro _ ⟨t, rfl⟩
      simp only [g_l, mem_ofPred_eq, mem_ball_zero_iff]
      rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, Real.sqrt_sq t.2.1.le]; exact t.2.2
    have _ : Infinite (Ioo (0 : ℝ) 1) := (Ioo_infinite zero_lt_one).to_subtype
    exact (Set.infinite_range_of_injective hgl_inj).mono hgl_sub
  let Bad_u : Set ClosedD2 :=
    {⟨DS.x_end, ball_subset_closedBall DS.x_end_open⟩} ∪
      DS.F_patch.core ⁻¹' (range C.disc.core ∩ Φ_emb '' S.image)
  have hBad_fin : Bad_u.Finite := (finite_singleton _).union
    ((hGood.1.image C.disc.core |>.subset (by
      rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).preimage hF_core_inj.injOn)
  obtain ⟨T_fin, hT_sub, hT_card⟩ := (hOpen_inf.sdiff hBad_fin).exists_subset_card_eq n
  let eT : Fin n ≃ T_fin := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
  let x_t : Fin n → ClosedD2 := fun i => (eT i).1
  have hxt_inj : Injective x_t := fun i₁ i₂ hEq => eT.injective (Subtype.ext hEq)
  have hxt_open : ∀ i : Fin n, (x_t i : Euc2) ∈ OpenD2 := fun i => (hT_sub (eT i).2).1
  have hxt_nend : ∀ i : Fin n, (x_t i : Euc2) ≠ DS.x_end := fun i hEq =>
    (hT_sub (eT i).2).2 (Or.inl (Subtype.ext hEq))
  have hxt_nC : ∀ i : Fin n, DS.F_patch.core (x_t i) ∉ range C.disc.core := fun i hC => by
    have hS : DS.F_patch.core (x_t i) ∈ Φ_emb '' S.image := by
      rw [(DS.z_props (x_t i)).2]; have hz := (DS.z_props (x_t i)).1
      exact mem_image_of_mem _ (mem_image_of_mem _
        ((S.sites.planeInclusion_mem_surface_iff
          (sub1BC04A_rem34_sub_chart S.sites hz.2)).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
    exact (hT_sub (eT i).2).2 (Or.inr ⟨hC, hS⟩)
  -- `hZ_disj_reg` implies BOTH `hZ_disj_pl` (`N = 0`) and `hZ_disj_tor`!
  have hZ_disj_pl : Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion ''
        ((ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))) \
          ⋃ q : Fin 0, closedBall (Fin.elim0 q) (1 : ℝ))))) :=
    hZ_disj_reg.mono_right (by
      rintro _ ⟨_, ⟨_, ⟨z, ⟨hz, _⟩, rfl⟩, rfl⟩, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ (sub1BC04A_plane_mem_regInt S hz.1 hz.2)))
  have hZ_disj_tor : ∀ p ∈ S.sites.sites, Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := fun p hp =>
    hZ_disj_reg.mono_right (by
      rintro _ ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ (sub1BC04A_torus_mem_regInt S hp hw)))
  -- Step 1: Slide all `n` hits onto `x_t i` (`N = 0` guard balls!).
  have hSlideLoop : ∀ k : ℕ, k ≤ n →
      ∃ (Φ_k : SmoothDiffeo4D M) (C_k : SmoothCap4D b),
        (∀ x ∉ Ω_slide, Φ_k x = x) ∧
        (∀ x ∈ Z_prot, Φ_k x = x) ∧
        range C_k.disc.framing = Φ_k '' range C.disc.framing ∧
        range C_k.disc.framing ⊆ range C.disc.framing ∪ Ω_slide ∧
        range C_k.disc.core = Φ_k '' range C.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_k.disc u = Φ_k (discCoreMap4D C.disc u)) ∧
        P1BStep2GenericCap orient C_k ∧
        ((C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        P1BStep2GoodSurfaceHits orient C_k S Φ_emb ∧
        {u : ClosedD2 | C_k.disc.core u ∈ Φ_emb '' S.image} = {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' S.image} ∧
        (∀ i : Fin n, i.1 < k → C_k.disc.core (y_hit i) = DS.F_patch.core (x_t i)) ∧
        (∀ i : Fin n, k ≤ i.1 → C_k.disc.core (y_hit i) = C.disc.core (y_hit i)) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨SmoothDiffeo4D.refl M, C, fun _ _ => rfl, fun _ _ => rfl,
        by change range C.disc.framing = id '' range C.disc.framing; simp, subset_union_left,
        by change range C.disc.core = id '' range C.disc.core; simp, fun _ => rfl,
        hGen, EventuallyEq.rfl, hGood, rfl, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
    | succ k ih =>
      intro hkle
      obtain ⟨Φ_k, C_k, hΦk_out, hΦk_Z, hFrk, hFrk_s, hCok, hCok_pt, hGenk, hgk, hGoodk, hSetk,
          hDonek, hRemk⟩ := ih (Nat.le_of_succ_le hkle)
      let idx : Fin n := ⟨k, hkle⟩
      have hC_idx_S : C_k.disc.core (y_hit idx) ∈ Φ_emb '' S.image := by
        rw [hRemk idx le_rfl]; exact hyhit_mem idx
      obtain ⟨hy_open, hy_uniq, x₀, hx₀_reg, hx₀_eq, hx₀_sign⟩ := hGoodk.2 (y_hit idx) hC_idx_S
      let q_tgt : M := DS.F_patch.core (x_t idx)
      let z_tgt : ℂ := DS.z_patch (x_t idx)
      have hqtgt_eq : q_tgt = Φ_emb (S.parametrization (S.sites.planeInclusion z_tgt)) := (DS.z_props (x_t idx)).2
      let X_forb : Set M := (range C_k.disc.core ∩ Φ_emb '' S.image) \ {C_k.disc.core (y_hit idx)}
      have hXf_fin : X_forb.Finite := (hGoodk.1.image C_k.disc.core |>.subset (by
        rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).subset sdiff_subset
      have hp_nX : Φ_emb (S.parametrization x₀) ∉ X_forb := fun h => h.2 hx₀_eq
      have hq_nX : q_tgt ∉ X_forb := by
        rintro ⟨⟨⟨u, huEq⟩, huS⟩, _⟩
        have hu_mem : u ∈ hGood.1.toFinset := by
          rw [hGood.1.mem_toFinset]
          have h1 : u ∈ {v : ClosedD2 | C_k.disc.core v ∈ Φ_emb '' S.image} := by
            change C_k.disc.core u ∈ Φ_emb '' S.image; rw [huEq]; exact huS
          rwa [hSetk] at h1
        let j : Fin n := eHits.symm ⟨u, hu_mem⟩
        have hj_u : y_hit j = u := congrArg Subtype.val (eHits.apply_symm_apply ⟨u, hu_mem⟩)
        have hqt_u : C_k.disc.core (y_hit j) = q_tgt := hj_u ▸ huEq
        by_cases hjk : j.1 < k
        · rw [hDonek j hjk] at hqt_u
          exact (Nat.ne_of_lt hjk) (congrArg Fin.val (hxt_inj (hF_core_inj hqt_u)))
        · rw [hRemk j (not_lt.mp hjk)] at hqt_u
          exact hxt_nC idx ⟨y_hit j, hqt_u⟩
      have hStep : ∃ (Φ_s : SmoothDiffeo4D M) (C_s : SmoothCap4D b) (O_X : Set M),
          IsOpen O_X ∧ X_forb ⊆ O_X ∧
          (∀ x ∉ Ω_slide, Φ_s x = x) ∧ (∀ x ∈ Z_prot, Φ_s x = x) ∧ (∀ x ∈ O_X, Φ_s x = x) ∧
          Φ_s (Φ_emb (S.parametrization x₀)) = q_tgt ∧
          range C_s.disc.framing = Φ_s '' range C_k.disc.framing ∧
          range C_s.disc.framing ⊆ range C_k.disc.framing ∪ Ω_slide ∧
          range C_s.disc.core = Φ_s '' range C_k.disc.core ∧
          (∀ u : Euc2, discCoreMap4D C_s.disc u = Φ_s (discCoreMap4D C_k.disc u)) ∧
          range C_s.disc.core ∩ Φ_emb '' S.image = ((range C_k.disc.core ∩ Φ_emb '' S.image) \ {Φ_emb (S.parametrization x₀)}) ∪ {q_tgt} ∧
          P1BStep2GenericCap orient C_s ∧
          ((C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
            (C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
          (∀ u₀ ∈ ClosedD2, discCoreMap4D C_k.disc u₀ = Φ_emb (S.parametrization x₀) →
            p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C_s.disc) u₀ (S.sites.planeInclusion z_tgt) =
              p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C_k.disc) u₀ x₀) := by
        by_cases hpl : ∃ z₀ ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)),
            S.sites.planeInclusion z₀ = x₀
        · obtain ⟨z₀, ⟨hz₀_b, hz₀_r⟩, rfl⟩ := hpl
          obtain ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hΦsp, hFrs, hFrs_s, hCos, hCos_pt,
              hHits, hGens, _, hgs, hsgns⟩ :=
            p1bStep3_slide_plane_avoiding_balls orient C_k S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
              Fin.elim0 zero_lt_one (fun q => Fin.elim0 q) (fun q => Fin.elim0 q)
              hz₀_b (DS.z_props (x_t idx)).1.1 hz₀_r
              (DS.z_props (x_t idx)).1.2
              (fun q => Fin.elim0 q) (fun q => Fin.elim0 q)
              hΩ_open hImg_Ω hO_open hO_bdy hO_Z hK_Z
              hXf_fin hZ_disj_pl (hx₀_eq ▸ ⟨mem_range_self _, hC_idx_S⟩)
              (hx₀_eq ▸ Subset.rfl) hp_nX (hqtgt_eq ▸ hq_nX) hGenk
          exact ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hqtgt_eq.symm ▸ hΦsp,
            hFrs, hFrs_s, hCos, hCos_pt, hqtgt_eq.symm ▸ hHits, hGens, hgs, hsgns⟩
        · have htor : ∃ p ∈ S.sites.sites, ∃ w₀ ∈ openUnitSquare \ punctureDisk.openDisk,
              S.sites.torusInclusion p (torusParam w₀) = x₀ := by
            rcases S.sites.mem_surface_iff.mp hx₀_reg.1.1 with ⟨z, hz, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
            · exfalso
              have hz_lt : ‖z‖ < 1 := (S.sites.planeInclusion_mem_interior_iff (S.sites.puncturedDisk_subset_chart hz)).mp hx₀_reg.1
              have hz_rem : z ∈ S.sites.remainingPlane (closedDisk (3 / 4)) := by
                rw [S.sites.remainingPlane_iff]; intro q hq hm
                linarith [S.sites.mem_puncturedPlane_iff.mp hz.2 q hq, closedDisk_mem.mp hm]
              exact hpl ⟨z, ⟨mem_ball_zero_iff.mpr hz_lt, hz_rem⟩, rfl⟩
            · have ht_nax : t ∉ axes :=
                (S.sites.torusInclusion_axisCircles hp (puncturedTorus_subset_chart ht)).not.mp hx₀_reg.2
              have ht_mem : t ∈ torusParam '' (openUnitSquare \ punctureDisk.openDisk) := by
                rw [puncturedTorus_openUnitSquare]; exact ⟨ht, ht_nax⟩
              obtain ⟨w₀, hw₀, rfl⟩ := ht_mem
              exact ⟨p, hp, w₀, hw₀, rfl⟩
          obtain ⟨p, hp, w₀, hw₀, rfl⟩ := htor
          have hOpenSq_conv : Convex ℝ openUnitSquare := by
            intro x hx y hy a b ha hb hab
            simp only [openUnitSquare, mem_ofPred_eq, mem_Ioo, Complex.add_re, Complex.add_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, add_zero] at hx hy ⊢
            refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [lt_min hx.1.1 hy.1.1, max_lt hx.1.2 hy.1.2,
              lt_min hx.2.1 hy.2.1, max_lt hx.2.2 hy.2.2, min_le_left x.re y.re, min_le_right x.re y.re,
              le_max_left x.re y.re, le_max_right x.re y.re, min_le_left x.im y.im, min_le_right x.im y.im,
              le_max_left x.im y.im, le_max_right x.im y.im]
          have hSeam_sq : punctureDisk.parametrize '' unitCircleSet ⊆ openUnitSquare := by
            rintro _ ⟨θ, hθ, rfl⟩
            exact punctureDisk_mem_openUnitSquare ((mem_unitCircleSet.mp hθ).le.trans (by norm_num))
          have hpq_ne : Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀))) ≠ q_tgt := fun hEq =>
            hxt_nC idx ⟨y_hit idx, (hRemk idx le_rfl).symm.trans (hx₀_eq.symm.trans hEq)⟩
          obtain ⟨θ₀, Φ₁, C₁, O_X1, hθ₀_unit, hmid_nX1, hOX1_o, hX1_OX1, hΦ₁_out, hΦ₁_Z, hΦ₁_OX1, hΦ₁p,
              hFr₁, hFr₁_s, hCo₁, hCo₁_pt, hHit₁, hdp₁, htr₁, hnt₁, _, hgerm₁, hsign₁⟩ :=
            p1bStep2_slide_torus_to_seam orient C_k S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hp
              ((isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im))
              hOpenSq_conv Subset.rfl hSeam_sq hw₀.1 hw₀.2
              hΩ_open hImg_Ω hO_open hO_bdy hO_Z hK_Z
              (hXf_fin.union (finite_singleton q_tgt)) (hZ_disj_tor p hp)
              (hx₀_eq ▸ ⟨mem_range_self _, hC_idx_S⟩) (hx₀_eq ▸ subset_union_left)
              (fun h => h.elim hp_nX hpq_ne) hGenk.dp_open hGenk.transverse hGenk.no_triple
          have hdp_fin₁ : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ C₁.disc.core q.1 = C₁.disc.core q.2}.Finite := by
            refine hGenk.dp_fin.subset fun q ⟨hne, hEq⟩ => ⟨hne, ?_⟩
            have hpt (u : ClosedD2) : C₁.disc.core u = Φ₁ (C_k.disc.core u) := by
              rw [← discCoreMap4D_eq_core C₁.disc u, hCo₁_pt u.1, discCoreMap4D_eq_core C_k.disc u]
            rw [hpt q.1, hpt q.2] at hEq; exact Φ₁.injective hEq
          let z_mid : ℂ := p.parametrize θ₀
          have hzmid_b : z_mid ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
            (S.sites.norm_parametrize_lt_one hp (openSeamAnnulus_closedSeamAnnulus (unitCircle_subset_openSeamAnnulus hθ₀_unit)))
          have hzmid_r : z_mid ∈ S.sites.remainingPlane (closedDisk (3 / 4)) := by
            have hpd := S.sites.circle_mem_puncturedDisk hp hθ₀_unit
            rw [S.sites.remainingPlane_iff]; intro q hq hm
            linarith [S.sites.mem_puncturedPlane_iff.mp hpd.2 q hq, closedDisk_mem.mp hm]
          let mid_pt : M := Φ_emb (S.parametrization (S.sites.planeInclusion z_mid))
          have hOther₁ : (range C₁.disc.core ∩ Φ_emb '' S.image) \ {mid_pt} ⊆ X_forb := by
            rw [hHit₁]; rintro y ⟨(hy | rfl), hne⟩
            · change y ∈ (range C_k.disc.core ∩ Φ_emb '' S.image) \ {C_k.disc.core (y_hit idx)}
              rw [← hx₀_eq]; exact hy
            · exact (hne rfl).elim
          obtain ⟨Φ₂, C₂, O_X2, hOX2_o, hX_OX2, hΦ₂_out, hΦ₂_Z, hΦ₂_OX2, hΦ₂p, hFr₂, hFr₂_s, hCo₂, hCo₂_pt,
              hHit₂, hGen₂, _, hgerm₂, hsign₂⟩ :=
            p1bStep3_slide_plane_avoiding_balls orient C₁ S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
              Fin.elim0 zero_lt_one (fun q => Fin.elim0 q) (fun q => Fin.elim0 q)
              hzmid_b (DS.z_props (x_t idx)).1.1 hzmid_r
              (DS.z_props (x_t idx)).1.2
              (fun q => Fin.elim0 q) (fun q => Fin.elim0 q)
              hΩ_open hImg_Ω hO_open hO_bdy hO_Z hK_Z
              hXf_fin hZ_disj_pl (by rw [hHit₁]; exact Or.inr rfl) hOther₁
              (fun h => hmid_nX1 (Or.inl h)) (hqtgt_eq ▸ hq_nX) ⟨hdp₁, htr₁, hnt₁, hdp_fin₁⟩
          refine ⟨Φ₁.trans Φ₂, C₂, O_X1 ∩ O_X2, hOX1_o.inter hOX2_o,
            subset_inter (subset_union_left.trans hX1_OX1) hX_OX2,
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΦ₂_Z x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX1 x hx.1, hΦ₂_OX2 x hx.2],
            by change Φ₂ (Φ₁ _) = q_tgt; rw [hΦ₁p, hΦ₂p, hqtgt_eq],
            by rw [hFr₂, hFr₁, ← image_comp]; rfl,
            hFr₂_s.trans (union_subset hFr₁_s subset_union_right),
            by rw [hCo₂, hCo₁, ← image_comp]; rfl,
            fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C_k.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
            ?_, hGen₂, hgerm₂.trans hgerm₁, fun u₀ hu₀ hCu₀ => ?_⟩
          · rw [hHit₂, hHit₁, ← hqtgt_eq]; ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
            constructor
            · rintro (⟨(⟨hy, hnp⟩ | rfl), hnm⟩ | rfl)
              · exact Or.inl ⟨hy, hnp⟩
              · exact (hnm rfl).elim
              · exact Or.inr rfl
            · rintro (⟨hy, hnp⟩ | rfl)
              · refine Or.inl ⟨Or.inl ⟨hy, hnp⟩, fun h => hmid_nX1 (Or.inl (by
                  change mid_pt ∈ (range C_k.disc.core ∩ Φ_emb '' S.image) \ {C_k.disc.core (y_hit idx)}
                  dsimp only [mid_pt]; rw [← hx₀_eq, ← h]; exact ⟨hy, hnp⟩))⟩
              · exact Or.inr rfl
          · have hC₁u₀ : discCoreMap4D C₁.disc u₀ = mid_pt := by rw [hCo₁_pt u₀, hCu₀, hΦ₁p]
            exact (hsign₂ u₀ hu₀ hC₁u₀).trans (hsign₁ u₀ hu₀ hCu₀)
      obtain ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hΦsp, hFrs, hFrs_s, hCos, hCos_pt,
          hHits, hGens, hgs, hsgns⟩ := hStep
      have hCore_s (u : ClosedD2) : C_s.disc.core u = Φ_s (C_k.disc.core u) := by
        rw [← discCoreMap4D_eq_core C_s.disc u, hCos_pt u.1, discCoreMap4D_eq_core C_k.disc u]
      have hSet_s : {u : ClosedD2 | C_s.disc.core u ∈ Φ_emb '' S.image} =
          {u : ClosedD2 | C_k.disc.core u ∈ Φ_emb '' S.image} := by
        ext u; simp only [mem_ofPred_eq]; constructor
        · intro huS
          have hmem : C_s.disc.core u ∈ range C_s.disc.core ∩ Φ_emb '' S.image := ⟨mem_range_self u, huS⟩
          rw [hHits] at hmem
          rcases hmem with ⟨⟨hCk, hS⟩, hne⟩ | hEq
          · have hfix := hΦs_OX _ (hX_OX ⟨⟨hCk, hS⟩, hx₀_eq ▸ hne⟩)
            exact (Φ_s.injective ((hCore_s u).symm.trans hfix.symm)).symm ▸ hS
          · exact (Φ_s.injective ((hCore_s u).symm.trans (hEq.trans hΦsp.symm))).symm ▸ (hx₀_eq ▸ hC_idx_S)
        · intro huS
          by_cases hu_eq : u = y_hit idx
          · subst hu_eq; rw [hCore_s, ← hx₀_eq, hΦsp, hqtgt_eq]
            have hz := (DS.z_props (x_t idx)).1
            exact mem_image_of_mem _ (mem_image_of_mem _
              ((S.sites.planeInclusion_mem_surface_iff
                (sub1BC04A_rem34_sub_chart S.sites hz.2)).mpr
                (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
          · have hne : C_k.disc.core u ≠ Φ_emb (S.parametrization x₀) := fun h => hu_eq (hy_uniq u (h.trans hx₀_eq))
            rw [hCore_s, hΦs_OX _ (hX_OX ⟨⟨mem_range_self u, huS⟩, hx₀_eq ▸ hne⟩)]; exact huS
      have hGood_s : P1BStep2GoodSurfaceHits orient C_s S Φ_emb := by
        refine ⟨hSet_s.symm ▸ hGoodk.1, fun u huS => ?_⟩
        have huSk : C_k.disc.core u ∈ Φ_emb '' S.image := by
          change u ∈ {v : ClosedD2 | C_k.disc.core v ∈ Φ_emb '' S.image}; rw [← hSet_s]; exact huS
        obtain ⟨hu_open, hu_uniq, xu, hxu_reg, hxu_eq, hxu_sign⟩ := hGoodk.2 u huSk
        have hu_uniq_s : ∀ v : ClosedD2, C_s.disc.core v = C_s.disc.core u → v = u := fun v hv =>
          hu_uniq v (Φ_s.injective ((hCore_s v).symm.trans (hv.trans (hCore_s u))))
        by_cases hu_eq : u = y_hit idx
        · subst hu_eq
          have hz := (DS.z_props (x_t idx)).1
          refine ⟨hu_open, hu_uniq_s, S.sites.planeInclusion z_tgt,
            sub1BC04A_plane_mem_regInt S hz.1 hz.2,
            hqtgt_eq.symm.trans (hΦsp.symm.trans (by rw [hx₀_eq, hCore_s])), ?_⟩
          rw [hsgns (y_hit idx).1 (y_hit idx).2 (by rw [discCoreMap4D_eq_core C_k.disc, hx₀_eq])]
          exact hx₀_sign
        · have hne : C_k.disc.core u ≠ C_k.disc.core (y_hit idx) := fun h => hu_eq (hy_uniq u h)
          have hmemO : C_k.disc.core u ∈ O_X := hX_OX ⟨⟨mem_range_self u, huSk⟩, hne⟩
          have hfix : C_s.disc.core u = C_k.disc.core u := (hCore_s u).trans (hΦs_OX _ hmemO)
          have hev : discCoreMap4D C_s.disc =ᶠ[𝓝 u.1] discCoreMap4D C_k.disc := by
            have hcont : ContinuousAt (discCoreMap4D C_k.disc) u.1 :=
              (C_k.disc.contMDiff_extMap.continuous.comp
                (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))).continuousAt
            filter_upwards [hcont.eventually (hOX_o.mem_nhds (discCoreMap4D_eq_core C_k.disc u ▸ hmemO))] with v hv
            rw [hCos_pt v, hΦs_OX _ hv]
          refine ⟨hu_open, hu_uniq_s, xu, hxu_reg, hxu_eq.trans hfix.symm, ?_⟩
          rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient S Φ_emb _ hev]; exact hxu_sign
      refine ⟨Φ_k.trans Φ_s, C_s,
        fun x hx => by change Φ_s (Φ_k x) = x; rw [hΦk_out x hx, hΦs_out x hx],
        fun x hx => by change Φ_s (Φ_k x) = x; rw [hΦk_Z x hx, hΦs_Z x hx],
        by rw [hFrs, hFrk, ← image_comp]; rfl,
        hFrs_s.trans (union_subset hFrk_s subset_union_right),
        by rw [hCos, hCok, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_s.disc u = Φ_s (Φ_k (discCoreMap4D C.disc u)); rw [hCos_pt u, hCok_pt u],
        hGens, hgs.trans hgk, hGood_s, hSet_s.trans hSetk, ?_, ?_⟩
      · intro i hi
        by_cases hik : i.1 < k
        · have hne : C_k.disc.core (y_hit i) ≠ C_k.disc.core (y_hit idx) := fun h =>
            (Nat.ne_of_lt hik) (congrArg Fin.val (hyhit_inj (hy_uniq (y_hit i) h)))
          have hiS : C_k.disc.core (y_hit i) ∈ Φ_emb '' S.image := by
            change y_hit i ∈ {v : ClosedD2 | C_k.disc.core v ∈ Φ_emb '' S.image}; rw [hSetk]; exact hyhit_mem i
          rw [hCore_s, hΦs_OX _ (hX_OX ⟨⟨mem_range_self _, hiS⟩, hne⟩), hDonek i hik]
        · have hi_eq : i = idx := Fin.ext (show i.1 = k by omega)
          subst hi_eq; rw [hCore_s, ← hx₀_eq, hΦsp]
      · intro i hi
        have hne_i : i ≠ idx := fun h => by have hv := congrArg Fin.val h; dsimp [idx] at hv; omega
        have hne : C_k.disc.core (y_hit i) ≠ C_k.disc.core (y_hit idx) := fun h =>
          hne_i (hyhit_inj (hy_uniq (y_hit i) h))
        have hiS : C_k.disc.core (y_hit i) ∈ Φ_emb '' S.image := by
          change y_hit i ∈ {v : ClosedD2 | C_k.disc.core v ∈ Φ_emb '' S.image}; rw [hSetk]; exact hyhit_mem i
        rw [hCore_s, hΦs_OX _ (hX_OX ⟨⟨mem_range_self _, hiS⟩, hne⟩), hRemk i (Nat.le_of_succ_le hi)]
  obtain ⟨Φ_sl, C_sl, hΦsl_out, hΦsl_Z, hFrsl, _, hCosl, hCosl_pt, _, hgsl, hGoodsl,
      hSetsl, hDonesl, _⟩ := hSlideLoop n le_rfl
  have hCsl_open_U : C_sl.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hΩ : C_sl.disc.framing p ∈ Ω_slide
    · exact hΩ_U hΩ
    · obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hFrsl ▸ mem_range_self p
      by_cases hqΩ : C.disc.framing q ∈ Ω_slide
      · exfalso; refine hΩ (hq ▸ ?_); by_contra hnot
        exact hnot ((Φ_sl.injective (hΦsl_out _ hnot)).symm ▸ hqΩ)
      · have hfix' : C_sl.disc.framing p = C.disc.framing q := hq.symm.trans (hΦsl_out _ hqΩ)
        by_cases hqo : (q.1 : Euc2) ∈ OpenD2
        · rw [hfix']; exact hC_open_U ⟨q, hqo, rfl⟩
        · exfalso
          have hq1 : ‖(q.1 : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
          exact disjoint_left.mp C_sl.open_disj_bdy ⟨p, hp, rfl⟩
            (hfix'.symm ▸ ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩, (C.disc.agrees_boundary _).symm⟩)
  have hCsl_core_sub : range C_sl.disc.core ⊆ range C.disc.core ∪ Ω_slide := by
    rintro y ⟨u, rfl⟩
    have hpt : C_sl.disc.core u = Φ_sl (C.disc.core u) := by
      rw [← discCoreMap4D_eq_core C_sl.disc u, hCosl_pt u.1, discCoreMap4D_eq_core C.disc u]
    rw [hpt]
    by_cases hCu : C.disc.core u ∈ Ω_slide
    · right; by_contra hnot; exact hnot ((Φ_sl.injective (hΦsl_out _ hnot)).symm ▸ hCu)
    · left; rw [hΦsl_out _ hCu]; exact mem_range_self u
  have hCsl_disj_Kkeep : Disjoint (range C_sl.disc.core) K_keep := by
    rw [hCosl, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyK
    exact disjoint_left.mp hC_disj_Kkeep hyC ((Φ_sl.injective (hΦsl_Z _ (hKkeep_Z hyK)).symm) ▸ hyK)
  have hCsl_hit_S : ∀ i : Fin n, C_sl.disc.core (y_hit i) ∈ Φ_emb '' S.image := fun i => by
    change y_hit i ∈ {u : ClosedD2 | C_sl.disc.core u ∈ Φ_emb '' S.image}; rw [hSetsl]; exact hyhit_mem i
  have hCsl_transv_F : ∀ i : Fin n,
      manifoldTransverseSign4D orient (discCoreMap4D C_sl.disc) (discCoreMap4D DS.F_patch)
        (y_hit i).1 (x_t i).1 ≠ 0 := by
    intro i
    obtain ⟨_, _, xi, hxi_reg, hxi_eq, hxi_sign⟩ := hGoodsl.2 (y_hit i) (hCsl_hit_S i)
    have hz := (DS.z_props (x_t i)).1
    have hz_src := sub1BC04A_rem34_sub_chart S.sites hz.2
    have hz_s : S.sites.planeInclusion (DS.z_patch (x_t i)) ∈ S.sites.surface :=
      (S.sites.planeInclusion_mem_surface_iff hz_src).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
    have hxi_eq_z : xi = S.sites.planeInclusion (DS.z_patch (x_t i)) :=
      S.embeddingOn_parametrization.injOn hxi_reg.1.1 hz_s
        (hΦ_inj (hImg_sub (mem_image_of_mem _ hxi_reg.1.1)) (hImg_sub (mem_image_of_mem _ hz_s))
          (hxi_eq.trans ((hDonesl i i.2).trans (DS.z_props (x_t i)).2)))
    rw [hxi_eq_z, p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb _ _ hz_src] at hxi_sign
    have hEq_pt : discCoreMap4D C_sl.disc (y_hit i).1 = discCoreMap4D DS.F_patch (x_t i).1 := by
      rw [discCoreMap4D_eq_core C_sl.disc, discCoreMap4D_eq_core DS.F_patch]; exact hDonesl i i.2
    exact DS.F_transv_of_plane (discCoreMap4D C_sl.disc) (y_hit i).1 (x_t i).1 (hxt_open i) hEq_pt hxi_sign
  -- Step 2: Eliminate all `n` hits on `F_patch` one by one using `p1bStep3_tube_one_surface_hit_immersed`!
  have hElimLoop : ∀ k : ℕ, k ≤ n →
      ∃ D_k : SmoothCap4D b,
        D_k.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
        range D_k.disc.core ⊆ range C_sl.disc.core ∪ U_dual ∧
        ((D_k.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C_sl.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range D_k.disc.core) K_keep ∧
        P1BStep2GoodSurfaceHits orient D_k S Φ_emb ∧
        {u : ClosedD2 | D_k.disc.core u ∈ Φ_emb '' S.image} =
          {u : ClosedD2 | ∃ i : Fin n, k ≤ i.1 ∧ u = y_hit i} ∧
        (∀ i : Fin n, k ≤ i.1 → D_k.disc.core (y_hit i) = DS.F_patch.core (x_t i) ∧
          manifoldTransverseSign4D orient (discCoreMap4D D_k.disc) (discCoreMap4D DS.F_patch)
            (y_hit i).1 (x_t i).1 ≠ 0) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨C_sl, hCsl_open_U, subset_union_left, EventuallyEq.rfl, hCsl_disj_Kkeep, hGoodsl, ?_,
        fun i _ => ⟨hDonesl i i.2, hCsl_transv_F i⟩⟩
      ext u; simp only [mem_ofPred_eq, Nat.zero_le, true_and]
      rw [show (C_sl.disc.core u ∈ Φ_emb '' S.image) ↔ (u ∈ {v | C_sl.disc.core v ∈ Φ_emb '' S.image}) from Iff.rfl,
        hSetsl]
      constructor
      · intro huS
        have hm : u ∈ hGood.1.toFinset := hGood.1.mem_toFinset.mpr huS
        exact ⟨eHits.symm ⟨u, hm⟩, (congrArg Subtype.val (eHits.apply_symm_apply ⟨u, hm⟩)).symm⟩
      · rintro ⟨i, rfl⟩; exact hyhit_mem i
    | succ k ih =>
      intro hkle
      obtain ⟨D_k, hDk_U, hDk_sub, hDk_germ, hDk_K, hDk_good, hDk_hits, hDk_rem⟩ :=
        ih (Nat.le_of_succ_le hkle)
      let idx : Fin n := ⟨k, hkle⟩
      have hidx_hit : D_k.disc.core (y_hit idx) ∈ Φ_emb '' S.image := by
        change y_hit idx ∈ {u | D_k.disc.core u ∈ Φ_emb '' S.image}
        rw [hDk_hits]; exact ⟨idx, le_rfl, rfl⟩
      have hxe_nhit : ∀ u : ClosedD2, D_k.disc.core u ≠ discCoreMap4D DS.F_patch DS.x_end := by
        intro u hEq
        have huS : D_k.disc.core u ∈ Φ_emb '' S.image := by
          rw [hEq, discCoreMap4D_eq_core DS.F_patch ⟨DS.x_end, ball_subset_closedBall DS.x_end_open⟩,
            (DS.z_props _).2]
          have hz := (DS.z_props ⟨DS.x_end, ball_subset_closedBall DS.x_end_open⟩).1
          exact mem_image_of_mem _ (mem_image_of_mem _
            ((S.sites.planeInclusion_mem_surface_iff
              (sub1BC04A_rem34_sub_chart S.sites hz.2)).mpr
              (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
        have hu_mem : u ∈ {v : ClosedD2 | D_k.disc.core v ∈ Φ_emb '' S.image} := huS
        rw [hDk_hits] at hu_mem
        obtain ⟨i, hi, rfl⟩ := hu_mem
        rw [(hDk_rem i hi).1, discCoreMap4D_eq_core DS.F_patch ⟨DS.x_end, ball_subset_closedBall DS.x_end_open⟩] at hEq
        exact hxt_nend i (congrArg Subtype.val (hF_core_inj hEq))
      obtain ⟨D_next, hDn_U, hDn_sub, hDn_germ, hDn_K, hDn_hits, hDn_good, hDn_rem⟩ :=
        p1bStep3_tube_one_surface_hit_immersed orient D_k S hDk_good hUroom_open hDk_U hUdual_U
          hKkeep_cpt hDk_K hKkeep_avoid DS (hDk_good.2 (y_hit idx) hidx_hit).1
          (hxt_open idx) (hxt_nend idx) (hDk_rem idx le_rfl).1 (hDk_rem idx le_rfl).2 hxe_nhit
      refine ⟨D_next, hDn_U, hDn_sub.trans (union_subset hDk_sub subset_union_right),
        hDn_germ.trans hDk_germ, hDn_K, hDn_good, ?_, fun i hi => ?_⟩
      · rw [hDn_hits, hDk_hits]; ext u; simp only [Set.mem_sdiff, mem_singleton_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨i, hi, rfl⟩, hne⟩
          exact ⟨i, by by_contra hlt; push Not at hlt; exact hne (congrArg y_hit (Fin.ext (by dsimp [idx]; omega))), rfl⟩
        · rintro ⟨i, hi, rfl⟩
          refine ⟨⟨i, Nat.le_of_succ_le hi, rfl⟩, fun hEq => ?_⟩
          have hv := congrArg Fin.val (hyhit_inj hEq); dsimp [idx] at hv; omega
      · have hi_ge : k ≤ i.1 := Nat.le_of_succ_le hi
        have hne_i : y_hit i ≠ y_hit idx := fun hEq => by
          have hv := congrArg Fin.val (hyhit_inj hEq); dsimp [idx] at hv; omega
        have hiS : D_k.disc.core (y_hit i) ∈ Φ_emb '' S.image := by
          change y_hit i ∈ {u | D_k.disc.core u ∈ Φ_emb '' S.image}; rw [hDk_hits]; exact ⟨i, hi_ge, rfl⟩
        obtain ⟨hEq_i, hGerm_i⟩ := hDn_rem (y_hit i) hiS hne_i
        refine ⟨hEq_i.trans (hDk_rem i hi_ge).1, ?_⟩
        rw [p1bStep2_manifoldTransverseSign4D_congr_nhds orient hGerm_i EventuallyEq.rfl]
        exact (hDk_rem i hi_ge).2
  obtain ⟨D_fin, hDf_U, hDf_sub, hDf_germ, hDf_K, _, hDf_hits, _⟩ := hElimLoop n le_rfl
  refine ⟨D_fin, hDf_U, hDf_sub.trans (union_subset (hCsl_core_sub.trans subset_union_left) subset_union_right),
    hDf_germ.trans hgsl, ?_, hDf_K⟩
  rw [disjoint_left]; rintro _ ⟨u, rfl⟩ huS
  have hm : u ∈ {v : ClosedD2 | D_fin.disc.core v ∈ Φ_emb '' S.image} := huS
  rw [hDf_hits] at hm
  obtain ⟨i, hi, _⟩ := hm
  exact Nat.not_lt.mpr hi i.2

end ImmersedSurfaceClearing

/-! ## Section 3 — Smooth Zero-Winding Angle Lift for Interior Kink Twist on an Annulus -/

section KinkTwistAngleLift

/-- For `‖u₀‖ < d`, the ratio `1 - u₀ / z` lies in the open right half-plane (`0 < Re`) on
`{z : ℂ | d < ‖z‖}`, so `z ↦ Complex.arg (1 - u₀ / z)` is `ContDiffOn ℝ ∞` on `{d < ‖z‖}` and
relates `OAIBridge.circlePow m (radialDirection (z - u₀))` to
`OAIBridge.circlePow m (radialDirection z)` by an explicit zero-winding `Complex.exp` factor! -/
theorem p1bStep3_kink_twist_angleLift_on_annulus
    {u₀ : ℂ} {d : ℝ} (hd_gt : ‖u₀‖ < d) (m : ℤ) :
    let φ : ℂ → ℝ := fun z => (m : ℝ) * Real.arctan ((1 - u₀ / z).im / (1 - u₀ / z).re)
    ContDiffOn ℝ ∞ φ {z : ℂ | d < ‖z‖} ∧
    ∀ z : ℂ, d < ‖z‖ →
      (OAIBridge.circlePow m (radialDirection (z - u₀))).val =
        Complex.exp ((φ z : ℂ) * Complex.I) * (OAIBridge.circlePow m (radialDirection z)).val := by
  intro φ
  have hd_pos : 0 < d := lt_of_le_of_lt (norm_nonneg u₀) hd_gt
  have hz_ne0 : ∀ z : ℂ, d < ‖z‖ → z ≠ 0 := fun z hz h0 => by rw [h0, norm_zero] at hz; linarith
  have hre_pos : ∀ z : ℂ, d < ‖z‖ → 0 < (1 - u₀ / z).re := fun z hz => by
    have hnorm_lt : ‖u₀ / z‖ < 1 := by
      rw [norm_div, div_lt_one (hd_pos.trans hz)]; exact hd_gt.trans hz
    have hle : (u₀ / z).re ≤ ‖u₀ / z‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hq_cd : ContDiffOn ℝ ∞ (fun w : ℂ => 1 - u₀ / w) {z : ℂ | d < ‖z‖} := fun z hz =>
    (contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id (hz_ne0 z hz))).restrict_scalars ℝ
      |>.contDiffWithinAt
  have hφ_cd : ContDiffOn ℝ ∞ φ {z : ℂ | d < ‖z‖} := by
    have hre_cd : ContDiffOn ℝ ∞ (fun w : ℂ => (1 - u₀ / w).re) {z : ℂ | d < ‖z‖} :=
      Complex.reCLM.contDiff.comp_contDiffOn hq_cd
    have him_cd : ContDiffOn ℝ ∞ (fun w : ℂ => (1 - u₀ / w).im) {z : ℂ | d < ‖z‖} :=
      Complex.imCLM.contDiff.comp_contDiffOn hq_cd
    exact contDiffOn_const.mul
      (Real.contDiff_arctan.comp_contDiffOn (him_cd.div hre_cd fun z hz => (hre_pos z hz).ne'))
  refine ⟨hφ_cd, fun z hz => ?_⟩
  have hzn : z ≠ 0 := hz_ne0 z hz
  have h1m_ne : 1 - u₀ / z ≠ 0 := fun h0 => by
    have hre := hre_pos z hz; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hzz₀_eq : z - u₀ = z * (1 - u₀ / z) := by field_simp [hzn]
  have hrad_of (w : ℂ) (hw : w ≠ 0) : (radialDirection w).val = ‖w‖⁻¹ • w := by
    have hsc := OAI.DifferentialTopology.scale_radialDirection w
    calc (radialDirection w).val
        = ‖w‖⁻¹ • (‖w‖ • (radialDirection w).val) := by
          rw [inv_smul_smul₀ (norm_ne_zero_iff.mpr hw)]
      _ = ‖w‖⁻¹ • w := by rw [hsc]
  have hrad_mul : (radialDirection (z - u₀)).val =
      (radialDirection (1 - u₀ / z)).val * (radialDirection z).val := by
    rw [hrad_of (z - u₀) (by rw [hzz₀_eq]; exact mul_ne_zero hzn h1m_ne),
      hrad_of (1 - u₀ / z) h1m_ne, hrad_of z hzn, hzz₀_eq, norm_mul, mul_inv]
    simp only [Complex.real_smul, Complex.ofReal_mul]; ring
  have hrad_exp : (radialDirection (1 - u₀ / z)).val =
      Complex.exp ((Real.arctan ((1 - u₀ / z).im / (1 - u₀ / z).re) : ℂ) * Complex.I) := by
    set w : ℂ := 1 - u₀ / z
    have hre : 0 < w.re := hre_pos z hz
    have hsq : Real.sqrt (1 + (w.im / w.re) ^ 2) = ‖w‖ / w.re := by
      have h1 : 1 + (w.im / w.re) ^ 2 = (w.re * w.re + w.im * w.im) / (w.re ^ 2) := by
        field_simp [hre.ne']
      rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq hre.le, Complex.norm_def, Complex.normSq_apply]
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr h1m_ne
    rw [hrad_of w h1m_ne, Complex.exp_mul_I]
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re,
        mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, add_zero, Real.cos_arctan, hsq]
      field_simp [hre.ne', hnw.ne']
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.I_im,
        mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, zero_add, Real.sin_arctan, hsq]
      field_simp [hre.ne', hnw.ne']
  rw [OAIBridge.circlePow_val, OAIBridge.circlePow_val, hrad_mul, mul_zpow,
    hrad_exp, ← Complex.exp_int_mul]
  congr 1
  apply congrArg Complex.exp
  dsimp only [φ]
  push_cast
  ring

end KinkTwistAngleLift

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_tube_one_surface_hit_immersed
#print axioms Poincare4DModern.Core.p1bStep3_clear_surface_hits_immersed_dual
#print axioms Poincare4DModern.Core.p1bStep3_kink_twist_angleLift_on_annulus
