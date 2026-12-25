import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_03A_BdyCompressAndR6Push4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_01_Unified3PassInterface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_02_CapSeamPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Sub1BC Close Part 3B: Push-Off + Push-Down Driver (`C → C₂`)
(`OAI_SwarmP1BDirect_Step3_Sub1BCClose_03B_PushOffAndDownToStage34D`)

Implements the complete Case-A + Case-B unified **Push-Off + Push-Down Driver (`C → C₂`)**
for `P1BStep3ClearCapOffSideCapEngine`:
1. **Step 0 (`O_bdy` + boundary normal compression)**: constructs an open neighborhood `O_bdy` of
   `B_excl := (C1.T6 k).Φ '' ((C1.T6 k).tower.terminalBoundary t).support` whose closure avoids
   `range G.core`, the Stage-6 planar band `K_pl6_cpt`, every Stage-6 torus handle `q ≠ p_t`
   (`K_tor6_other`), and `r₅ ∪ r₄ ∪ r₃`, then compresses `C.b` into `O_bdy` via
   `p1bStep3_outletDisk_compressNormal_bdy_into_open` (`03A`).
2. **Step 1 (`G → r₆`)**: iterates `p1bStep3_pushOff_outletDisk_to_stage6_single` (`Sub1E_02`) inside
   `Ω_sub1E := Ω_room ∩ K_ptᶜ` over all finite crossings of `C ∩ G`, clearing `range G.core`
   completely and landing finite simple transverse regular-interior hits on `r₆.surface \ (B_excl ∪ K_pt)`.
3. **Step 2 (`r₆ → r₅`)**: iterates `p1bStep3_pushOff_childFramedSurface_to_parent_sdiff` (`03A`)
   over all interior crossings on `r₆.surface \ B_excl`, clearing `r₆.surface \ B_excl` onto
   `r₅.surface` (yielding `P1BStep2GoodSurfaceHits` on `r₅.surface`) while fixing `range G.core`.
4. **Steps 3–4 (`r₅ → r₄ → r₃`)**: calls compiled `p1bStep2_clear_childSurface_to_parent` twice
   (`r₅ → r₄` then `r₄ → r₃`), landing all hits cleanly on `((dec l).r₃ i₁ i₂).surface` with
   `P1BStep2GoodSurfaceHits`, open-core avoidance of `(C1.T6 k).baseCarrier \ Φ '' r₃.surface.image`,
   foreign-base avoidance, `OG.obstacleWExt` avoidance, exact `K_prot` & `O_X ⊇ X_keep` invariance,
   exact `collar` and `balanced = 0`, `dp_fin`, and `P1BStep3RealNormalNearStage6` on `(i₁, dual i₂)`.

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

/-! ## Section 1 — Outlet-Disk Retagging, Boundary-Excluding Good Hits & Six-Level Chain Helpers -/

section ChainHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- The boundary circle image `D.disc.disc.core '' {u | ‖u‖ = 1}` equals `ψ '' g.support`. -/
lemma p1bStep3_outletDisk_core_bdy_eq
    {orient : SmoothOrientation4D M} {K : Set M} {g : FramedCircle} {ψ : complexTwoSpace → M}
    {D_o : ambientSelfMap} {U_mod : Set complexTwoSpace}
    (D : SwarmLevel4OutletDisk orient K g ψ D_o U_mod) :
    D.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1} = ψ '' g.support := by
  ext y; constructor
  · rintro ⟨u, hu1, rfl⟩
    let z : ℂ := complexToEuc2CLE_A8.symm u.1
    have hz_att : (z, (0 : ℂ)) ∈ attachingCircle :=
      attachingCircle_iff.mpr ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact hu1, rfl⟩
    have hcol := D.collar.self_of_nhdsSet hz_att
    have h2 : complexTwoToEuc4CLE_A8 (z, 0) =
        handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [z, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    change ψ (g.chart (z, 0)) = D.disc.disc.extMap (complexTwoToEuc4CLE_A8 (z, 0)) at hcol
    rw [h2, D.disc.disc.extMap_eq] at hcol
    exact ⟨g.chart (z, 0), ⟨(z, 0), hz_att, rfl⟩, hcol⟩
  · rintro ⟨_, ⟨⟨z, w⟩, hzw, rfl⟩, rfl⟩
    obtain ⟨hz1, hw0⟩ := attachingCircle_iff.mp hzw
    subst hw0
    let u : ClosedD2 := ⟨complexToEuc2CLE_A8 z,
      mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm]; exact hz1.le)⟩
    have hcol := D.collar.self_of_nhdsSet hzw
    have h2 : complexTwoToEuc4CLE_A8 (z, 0) =
        handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [u, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    change ψ (g.chart (z, 0)) = D.disc.disc.extMap (complexTwoToEuc4CLE_A8 (z, 0)) at hcol
    rw [h2, D.disc.disc.extMap_eq] at hcol
    exact ⟨u, by simp [u, complexToEuc2CLE_A8_norm, hz1], hcol.symm⟩

/-- Retag a `SwarmLevel4OutletDisk` across `SameBoundaryGerm g.chart g'.chart`, keeping `.disc` definitionally equal. -/
def p1bStep3_outletDisk_retag_germ
    {orient : SmoothOrientation4D M} {K : Set M} {g g' : FramedCircle} {ψ : complexTwoSpace → M}
    {D_o : ambientSelfMap} {U_mod : Set complexTwoSpace}
    (hGerm : SameBoundaryGerm g.chart g'.chart)
    (D : SwarmLevel4OutletDisk orient K g ψ D_o U_mod) :
    SwarmLevel4OutletDisk orient K g' ψ D_o U_mod where
  b := D.b
  disc := D.disc
  dp_open := D.dp_open
  transverse := D.transverse
  no_triple := D.no_triple
  balanced := D.balanced
  collar := (hGerm.symm.fun_comp ψ).trans D.collar
  D_diffeo := D.D_diffeo
  D_germ := D.D_germ.trans hGerm
  model_open := D.model_open
  model_disk := D.model_disk

/-- Boundary-excluding finite simple transverse regular-interior hits on `Φ_emb '' S.image \ B_excl`,
additionally avoiding a forbidden handle set `K_pt`. -/
def P1BStep3GoodSurfaceHitsSdiff (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b) (S : FramedSurface)
    (Φ_emb : complexTwoSpace → M) (B_excl K_pt : Set M) : Prop :=
  {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' S.image \ B_excl}.Finite ∧
  ∀ u : ClosedD2, C.disc.core u ∈ Φ_emb '' S.image \ B_excl →
    u.1 ∈ OpenD2 ∧
    (∀ v : ClosedD2, C.disc.core v = C.disc.core u → v = u) ∧
    C.disc.core u ∉ K_pt ∧
    ∃ x ∈ S.sites.regularInterior,
      Φ_emb (S.parametrization x) = C.disc.core u ∧
      p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C.disc) u.1 x ≠ 0

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Every point of `C.torusInclusion q '' torusChartSource` lies either in `C.torusInclusion q '' puncturedTorus`
or in `C.planeInclusion '' (closedUnitDisk ∩ C.remainingPlane (ball (0 : ℂ) (3 / 4)))`. -/
lemma p1bStep3_torusChartSource_sub_pt_union_pl
    (C : HandleSites) {q : ScaledDisk} (hq : q ∈ C.sites) :
    C.torusInclusion q '' torusChartSource ⊆
      C.torusInclusion q '' puncturedTorus ∪
        C.planeInclusion '' (closedUnitDisk ∩ C.remainingPlane (ball (0 : ℂ) (3 / 4))) := by
  rintro _ ⟨t, ht, rfl⟩
  rcases puncturedTorus_compactOpenNhds t ht with hpt | ⟨x, hxlo, hxhi, rfl⟩
  · exact Or.inl ⟨t, hpt, rfl⟩
  · right
    have hx_open : x ∈ openSeamAnnulus := ⟨hxlo, lt_trans hxhi (by norm_num)⟩
    let y : ℂ := sphereInversion x
    have hy_open : y ∈ openSeamAnnulus := inversion_mem_openSeamAnnulus hx_open
    have hy_norm : 1 < ‖y‖ := by
      have h1 : ‖y‖ = ‖x‖⁻¹ := norm_inversion x
      rw [h1]; exact one_lt_inv₀ (by linarith) |>.mpr hxhi
    have heq : C.planeInclusion (q.parametrize y) = C.torusInclusion q (diskInTorus x) := by
      have h := C.seam_identification hq hy_open
      simpa [y, inversion_inversion] using h
    refine ⟨q.parametrize y, ⟨?_, ?_⟩, heq⟩
    · exact mem_closedUnitDisk_iff.mpr
        (C.norm_lt_one_on_doubleDisk hq (q.parametrize_mem_doubleDisk hy_open.2.le)).le
    · have hp : q.parametrize y ∈ C.puncturedPlane :=
        (C.mem_puncturedPlane_iff_of_disk hq hy_open.2.le).mpr hy_norm.le
      rw [C.remainingPlane_iff]
      intro p hp_s hmem
      have h1 := C.mem_puncturedPlane_iff.mp hp p hp_s
      have h2 := mem_ball_zero_iff.mp hmem
      linarith

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- `closedUnitDisk ∩ C.remainingPlane (ball 0 (3 / 4))` is compact and contained in `C.planeChartSource`. -/
lemma p1bStep3_plBand_compact_and_sub (C : HandleSites) :
    IsCompact (closedUnitDisk ∩ C.remainingPlane (ball (0 : ℂ) (3 / 4))) ∧
    (closedUnitDisk ∩ C.remainingPlane (ball (0 : ℂ) (3 / 4))) ⊆ C.planeChartSource ∧
    (ball (0 : ℂ) 1 ∩ C.remainingPlane (closedDisk (3 / 4))) ⊆
      (closedUnitDisk ∩ C.remainingPlane (ball (0 : ℂ) (3 / 4))) := by
  have hcl : IsClosed (C.remainingPlane (ball (0 : ℂ) (3 / 4))) :=
    (isOpen_biUnion fun p _ => (p.diffeoOn _).image isOpen_ball).isClosed_compl
  refine ⟨isCompact_closedUnitDisk.inter_right hcl, ?_, ?_⟩
  · intro z hz
    rw [HandleSites.planeChartSource, C.remainingPlane_iff]
    intro p hp hcd
    exact C.remainingPlane_iff.mp hz.2 p hp (mem_ball_zero_iff.mpr (lt_of_le_of_lt (closedDisk_mem.mp hcd) (by norm_num)))
  · intro z hz
    refine ⟨mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le, ?_⟩
    rw [C.remainingPlane_iff]
    intro p hp hb
    exact C.remainingPlane_iff.mp hz.2 p hp (closedDisk_mem.mpr (mem_ball_zero_iff.mp hb).le)

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- `torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2))` lies in `torusChartSource`
and avoids `axes`. -/
lemma p1bStep3_openUnitSquare_sub_torusChartSource
    {w : ℂ} (hw : w ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)) :
    torusParam w ∈ torusChartSource ∧ torusParam w ∉ axes := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, hEq⟩
    have hx2 : ‖x‖ ≤ 2 := (closedDisk_mem.mp hx).trans (by norm_num)
    have hwx : punctureDisk.parametrize x = w :=
      torusParam_eq_of_interior (openUnitSquare_subset (punctureDisk_mem_openUnitSquare hx2)) hw.1 hEq
    exact hw.2 ⟨x, hx, hwx⟩
  · rintro (h1 | h2)
    · exact (torusParam_avoids_axes hw.1).1 h1
    · exact (torusParam_avoids_axes hw.1).2 h2

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Helper: for any admissible `Tower.attach r h` and child `i : r.Outlet` where `h i = Tower.attach r_i h_i`,
we have `r.surface.image ∩ r_i.surface.image = r_i.surface.attachingBoundary.support` and
`SameBoundaryGerm r_i.surface.attachingBoundary.chart (r.surface.outgoingBoundary i.1).chart`. -/
lemma p1bStep3_attach_child_inter_and_germ
    {m m_i : StageType} {r : TowerStage m} {h : r.Outlet → Tower}
    (hAdm : (Tower.attach r h).Admissible) (i : r.Outlet)
    {r_i : TowerStage m_i} {h_i : r_i.Outlet → Tower} (hhi : h i = Tower.attach r_i h_i) :
    r.surface.image ∩ r_i.surface.image = r_i.surface.attachingBoundary.support ∧
    SameBoundaryGerm r_i.surface.attachingBoundary.chart (r.surface.outgoingBoundary i.1).chart := by
  have hGerm : SameBoundaryGerm r_i.surface.attachingBoundary.chart (r.surface.outgoingBoundary i.1).chart := by
    have := hAdm.entry i; rw [hhi] at this; exact this
  refine ⟨?_, hGerm⟩
  have hAtt : r_i.surface.attachingBoundary.support = (h i).attachingBoundary.support := by rw [hhi]; rfl
  have hCont := hAdm.contact i
  apply Subset.antisymm
  · intro z ⟨hzR, hzRi⟩
    rw [hAtt, ← hCont]
    exact ⟨r.body hzR, hhi.symm ▸ Tower.stage h_i (r_i.body hzRi)⟩
  · intro z hz
    refine ⟨?_, r_i.surface.attachingBoundary_subset_image hz⟩
    have hEntry : z ∈ (r.outletCircle i).support := by
      rw [← (hAdm.entry i).framedCircle_image_eq]; exact hAtt ▸ hz
    exact (r.surface.outgoingBoundary_subset_interior i.1 hEntry).1

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Helper: for any `r₆ : TowerStage .partiallyCapped` and `h₆` with all leaves `Tower.terminal`,
`(Tower.attach r₆ h₆).support = r₆.surface.image ∪ ⋃ p ∈ r₆.surface.sites.sites, (r₆.cap p).image`. -/
lemma p1bStep3_stage6_support_eq
    {r₆ : TowerStage .partiallyCapped} {h₆ : r₆.Outlet → Tower}
    (hAdm : (Tower.attach r₆ h₆).Admissible)
    (hLeaf : ∀ o : r₆.Outlet, h₆ o = Tower.terminal (h₆ o).attachingBoundary) :
    (Tower.attach r₆ h₆).support =
      r₆.surface.image ∪ ⋃ p ∈ r₆.surface.sites.sites, (r₆.cap p).image := by
  apply Subset.antisymm
  · rw [Tower.support, r₆.support_eq_caps_union rfl]
    refine union_subset Subset.rfl (iUnion_subset fun o => ?_)
    have hs : (h₆ o).support = (r₆.outletCircle o).support := by
      rw [hLeaf o, Tower.support]
      exact (hAdm.entry o).framedCircle_image_eq
    rw [hs]
    exact (r₆.surface.outgoingBoundary_subset_interior o.1).trans
      (sdiff_subset.trans subset_union_left)
  · rw [Tower.support, r₆.support_eq_caps_union rfl]
    exact subset_union_left

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Helper: a `.uncapped` stage `Tower.attach r h` splits its support cleanly along any chosen outlet `i`. -/
lemma p1bStep3_uncapped_support_split
    {r : TowerStage .uncapped} {h : r.Outlet → Tower} [DecidableEq r.Outlet] (i : r.Outlet) :
    (Tower.attach r h).support =
      r.surface.image ∪ (⋃ j : r.Outlet, if j ≠ i then (h j).support else ∅) ∪ (h i).support := by
  rw [Tower.support, r.support_of_single_sheet (by decide)]
  ext x; simp only [mem_union, mem_iUnion]
  constructor
  · rintro (hr | ⟨j, hj⟩)
    · exact Or.inl (Or.inl hr)
    · by_cases hji : j = i
      · exact Or.inr (hji ▸ hj)
      · exact Or.inl (Or.inr ⟨j, by simp [hji, hj]⟩)
  · rintro ((hr | ⟨j, hj⟩) | hi)
    · exact Or.inl hr
    · split_ifs at hj with hji
      · exact Or.inr ⟨j, hj⟩
      · exact hj.elim
    · exact Or.inr ⟨i, hi⟩

end ChainHelpers

/-! ## Section 2 — Step 1 Iteration: Clear ALL Crossings `C ∩ G` off `G` onto `r₆.surface \ (B_excl ∪ K_pt)` -/

section ClearOutletCrossings

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 3200000 in
/-- **Iterated `G → r₆` Crossing Clearing (`p1bStep3_clear_outletDisk_crossings_to_stage6`)**:
Clears ALL finite simple transverse interior crossings of a generic `SmoothCap4D` `C` against an
external `SwarmLevel4OutletDisk` `G` (attached at an untwisted `.second` outlet `o` of `parent`),
working inside open `Ω_sub1E` (`range G.core ⊆ Ω_sub1E`, `Disjoint Ω_sub1E K_pt`), fixing `Z_prot`
and an open neighborhood `O_X ⊇ X_keep`, and landing finite simple transverse regular-interior
crossings on `Φ_emb '' parent.image \ B_excl` that ALL avoid `K_pt`! -/
theorem p1bStep3_clear_outletDisk_crossings_to_stage6
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (parent : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hPar_sub : parent.image ⊆ W_amb)
    (o : parent.Outlet) (hrot : parent.outletRotation o = 1)
    {D_o : ambientSelfMap} {U_mod : Set complexTwoSpace}
    (G : SwarmLevel4OutletDisk orient K_obs (parent.outgoingBoundary o) Φ_emb D_o U_mod)
    (hG_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ G.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hG_open_par : ∀ u : Euc2, ‖u‖ < 1 →
      G.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ Φ_emb '' parent.image)
    {B_excl K_pt Ω_sub1E Z_prot O_bdy X_keep : Set M}
    (hB_Z : B_excl ⊆ Z_prot)
    (hKpt_out : Disjoint Ω_sub1E K_pt)
    (hΩ_open : IsOpen Ω_sub1E) (hG_Ω : range G.disc.disc.core ⊆ Ω_sub1E)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hGZ_fin : {u : ClosedD2 | G.disc.disc.core u ∈ closure Z_prot}.Finite)
    (hqSeam_nclZ : Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI)) ∉ closure Z_prot)
    (hqSeam_nC : Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI)) ∉ range C.disc.core)
    (hqSeam_nX : Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI)) ∉ X_keep)
    (hX_fin : X_keep.Finite)
    (hX_disj_G : Disjoint X_keep (range G.disc.disc.core))
    (hCG_fin : {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hCG_transv : ∀ x y : ClosedD2, C.disc.core x = G.disc.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D G.disc.disc) x.1 y.1 ≠ 0)
    (hCG_simple_C : ∀ x y : ClosedD2, C.disc.core x = G.disc.disc.core y →
      ∀ v : ClosedD2, C.disc.core v = C.disc.core x → v = x)
    (hCG_simple_G : ∀ x y : ClosedD2, C.disc.core x = G.disc.disc.core y →
      ∀ w : ClosedD2, G.disc.disc.core w = G.disc.disc.core y → w = y)
    (hCG_nclZ : Disjoint (range C.disc.core ∩ range G.disc.disc.core) (closure Z_prot))
    (hC_init_par : Disjoint (range C.disc.core) (Φ_emb '' parent.image \ B_excl))
    (hGen : P1BStep2GenericCap orient C) :
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M),
      IsOpen O_X ∧ X_keep ⊆ O_X ∧
      (∀ x ∉ Ω_sub1E, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_sub1E ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) (range G.disc.disc.core) ∧
      P1BStep3GoodSurfaceHitsSdiff orient C' parent Φ_emb B_excl K_pt := by
  classical
  let q_seam : M := Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI))
  have hqSeam_in_G : q_seam ∈ range G.disc.disc.core := by
    have hmem : q_seam ∈ Φ_emb '' (parent.outgoingBoundary o).support := by
      rw [(parent.outgoingBoundary o).image_eq_range_circle]
      exact ⟨_, ⟨p1bStep2_unitI, (parent.circle_outgoingBoundary o).symm ▸ rfl⟩, rfl⟩
    rw [← p1bStep3_outletDisk_core_bdy_eq G] at hmem
    rcases hmem with ⟨u, _, hEq⟩
    exact ⟨u, hEq⟩
  suffices hInd : ∀ (n : ℕ) (C_cur : SmoothCap4D b)
      (hCG_cur : {p : ClosedD2 × ClosedD2 | C_cur.disc.core p.1 = G.disc.disc.core p.2}.Finite),
      hCG_cur.toFinset.card = n →
      q_seam ∉ range C_cur.disc.core →
      (∀ x y : ClosedD2, C_cur.disc.core x = G.disc.disc.core y →
        ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
        manifoldTransverseSign4D orient (discCoreMap4D C_cur.disc) (discCoreMap4D G.disc.disc) x.1 y.1 ≠ 0) →
      (∀ x y : ClosedD2, C_cur.disc.core x = G.disc.disc.core y →
        ∀ v : ClosedD2, C_cur.disc.core v = C_cur.disc.core x → v = x) →
      (∀ x y : ClosedD2, C_cur.disc.core x = G.disc.disc.core y →
        ∀ w : ClosedD2, G.disc.disc.core w = G.disc.disc.core y → w = y) →
      Disjoint (range C_cur.disc.core ∩ range G.disc.disc.core) (closure Z_prot) →
      P1BStep2GenericCap orient C_cur →
      P1BStep3GoodSurfaceHitsSdiff orient C_cur parent Φ_emb B_excl K_pt →
      ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M),
        IsOpen O_X ∧
        X_keep ∪ (range C_cur.disc.core ∩ (Φ_emb '' parent.image \ B_excl)) ⊆ O_X ∧
        (∀ x ∉ Ω_sub1E, Φ x = x) ∧
        (∀ x ∈ Z_prot, Φ x = x) ∧
        (∀ x ∈ O_X, Φ x = x) ∧
        range C'.disc.framing = Φ '' range C_cur.disc.framing ∧
        range C'.disc.framing ⊆ range C_cur.disc.framing ∪ Ω_sub1E ∧
        range C'.disc.core = Φ '' range C_cur.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C_cur.disc u)) ∧
        P1BStep2GenericCap orient C' ∧
        discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C_cur.disc ∧
        ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C_cur.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C'.disc.core) (range G.disc.disc.core) ∧
        P1BStep3GoodSurfaceHitsSdiff orient C' parent Φ_emb B_excl K_pt by
    have hInit_good : P1BStep3GoodSurfaceHitsSdiff orient C parent Φ_emb B_excl K_pt :=
      ⟨Set.finite_empty.subset fun u hu => (disjoint_left.mp hC_init_par (mem_range_self u) hu).elim,
       fun u hu => (disjoint_left.mp hC_init_par (mem_range_self u) hu).elim⟩
    obtain ⟨Φ, C', O_X, hOX_o, hOX_sub, hrest⟩ :=
      hInd hCG_fin.toFinset.card C hCG_fin rfl hqSeam_nC hCG_transv hCG_simple_C hCG_simple_G
        hCG_nclZ hGen hInit_good
    exact ⟨Φ, C', O_X, hOX_o, subset_union_left.trans hOX_sub, hrest⟩
  intro n; induction n with
  | zero =>
    intro C_cur hCG_cur hcard _ _ _ _ _ hGen_cur hGood_cur
    have hDisj : Disjoint (range C_cur.disc.core) (range G.disc.disc.core) := by
      rw [disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have h0 := Finset.card_eq_zero.mp hcard
      exact Finset.notMem_empty (x, y) (h0 ▸ hCG_cur.mem_toFinset.mpr hy.symm)
    refine ⟨SmoothDiffeo4D.refl M, C_cur, univ, isOpen_univ, subset_univ _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      by change range C_cur.disc.framing = id '' range C_cur.disc.framing; simp, subset_union_left,
      by change range C_cur.disc.core = id '' range C_cur.disc.core; simp, fun _ => rfl,
      hGen_cur, rfl, EventuallyEq.rfl, hDisj, hGood_cur⟩
  | succ n ih =>
    intro C_cur hCG_cur hcard hqSeam_nCur hCG_tr hCG_sC hCG_sG hCG_nZ hGen_cur hGood_cur
    have hne : hCG_cur.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨y₀, u₀⟩, hyu_fs⟩ := hne
    have hy₀_eq : C_cur.disc.core y₀ = G.disc.disc.core u₀ := hCG_cur.mem_toFinset.mp hyu_fs
    obtain ⟨hy₀_lt1, hu₀_lt1, hy₀_sign⟩ := hCG_tr y₀ u₀ hy₀_eq
    have hy₀_open : y₀.1 ∈ OpenD2 := mem_ball_zero_iff.mpr hy₀_lt1
    have hu₀_open : u₀.1 ∈ OpenD2 := mem_ball_zero_iff.mpr hu₀_lt1
    have hy₀_uniq := hCG_sC y₀ u₀ hy₀_eq
    have hu₀_uniq := hCG_sG y₀ u₀ hy₀_eq
    have hu₀_nclZ : G.disc.disc.core u₀ ∉ closure Z_prot := fun hZ =>
      disjoint_left.mp hCG_nZ ⟨hy₀_eq ▸ mem_range_self y₀, mem_range_self u₀⟩ hZ
    let X_G_other : Set M := (range C_cur.disc.core ∩ range G.disc.disc.core) \ {C_cur.disc.core y₀}
    let X_par_cur : Set M := range C_cur.disc.core ∩ (Φ_emb '' parent.image \ B_excl)
    let X_forbid : Set M := X_G_other ∪ X_par_cur ∪ X_keep
    have hXG_fin : (range C_cur.disc.core ∩ range G.disc.disc.core).Finite :=
      (hCG_cur.image (fun p : ClosedD2 × ClosedD2 => C_cur.disc.core p.1)).subset
        (by rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩; exact ⟨(x, y), hy.symm, rfl⟩)
    have hXpar_fin : X_par_cur.Finite :=
      (hGood_cur.1.image C_cur.disc.core).subset (by rintro _ ⟨⟨u, rfl⟩, hu⟩; exact ⟨u, hu, rfl⟩)
    have hXforb_fin : X_forbid.Finite := ((hXG_fin.subset sdiff_subset).union hXpar_fin).union hX_fin
    have hqSeam_nXforb : q_seam ∉ X_forbid := by
      rintro ((⟨⟨hC, _⟩, _⟩ | ⟨hC, _⟩) | hK)
      · exact hqSeam_nCur hC
      · exact hqSeam_nCur hC
      · exact hqSeam_nX hK
    have hp_nXforb : C_cur.disc.core y₀ ∉ X_forbid := by
      rintro ((⟨_, hne_pt⟩ | ⟨_, hp_par, _⟩) | hK)
      · exact hne_pt rfl
      · have hcore : G.disc.disc.core u₀ = G.disc.disc.extMap (euc2ProdToEuc4 (u₀.1, 0)) :=
          (G.disc.disc.extMap_eq (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hG_open_par u₀.1 hu₀_lt1 (hcore ▸ hy₀_eq ▸ hp_par)
      · exact disjoint_left.mp hX_disj_G hK (hy₀_eq ▸ mem_range_self u₀)
    obtain ⟨Φ₁, C₁, O_X1, y_pos, y_neg, x_pos, x_neg, hOX1_o, hX_OX1, hΦ₁_out, hΦ₁_Z, hΦ₁_OX1,
        hFr₁, hFr₁_s, hCo₁, hCo₁_pt, hGen₁, hsi₁, hgerm₁, hG_hit₁,
        hypos_o, hyneg_o, hy_ne, hxpos_reg, hxneg_reg, hypos_eq, hyneg_eq, hq_ne,
        hqp_nPar, hqn_nPar, huniq_pos, huniq_neg, hPar₁, hsgn_pos_ne, hsgn_neg_eq⟩ :=
      p1bStep3_pushOff_outletDisk_to_stage6_single orient C_cur parent hW_open hΦ_cd hΦ_inj hΦ_reg
        hPar_sub o hrot G hG_fin hG_open_par hΩ_open hG_Ω hO_open hO_bdy hO_Z hK_Z
        hXforb_fin hGZ_fin hqSeam_nclZ hqSeam_nCur hqSeam_nXforb hy₀_open hu₀_open hy₀_eq
        hy₀_uniq hu₀_uniq hu₀_nclZ hy₀_sign (subset_union_left.trans subset_union_left)
        hp_nXforb hGen_cur
    have hC₁_core (u : ClosedD2) : C₁.disc.core u = Φ₁ (C_cur.disc.core u) := by
      rw [← discCoreMap4D_eq_core C₁.disc u, hCo₁_pt u.1, discCoreMap4D_eq_core C_cur.disc u]
    have hCG₁_set : {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = G.disc.disc.core p.2} =
        {p : ClosedD2 × ClosedD2 | C_cur.disc.core p.1 = G.disc.disc.core p.2} \ {(y₀, u₀)} := by
      ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, Prod.mk.injEq]
      constructor
      · intro hEq
        have hm : C₁.disc.core x ∈ X_G_other := by
          dsimp only [X_G_other]; rw [← hG_hit₁]; exact ⟨mem_range_self x, hEq ▸ mem_range_self y⟩
        have hfx : C_cur.disc.core x = C₁.disc.core x :=
          Φ₁.injective ((hC₁_core x).symm.trans (hΦ₁_OX1 _ (hX_OX1 (Or.inl (Or.inl hm)))).symm)
        refine ⟨hfx.trans hEq, fun ⟨hx, _⟩ => hm.2 (hfx.symm.trans (congrArg C_cur.disc.core hx))⟩
      · rintro ⟨hEq, hne_p⟩
        have hne_pt : C_cur.disc.core x ≠ C_cur.disc.core y₀ := fun h =>
          hne_p ⟨hy₀_uniq x h, hu₀_uniq y (hEq.symm.trans (h.trans hy₀_eq))⟩
        have hm : C_cur.disc.core x ∈ X_G_other := ⟨⟨mem_range_self x, hEq ▸ mem_range_self y⟩, hne_pt⟩
        rw [hC₁_core x, hΦ₁_OX1 _ (hX_OX1 (Or.inl (Or.inl hm)))]; exact hEq
    have hCG₁_fin : {p : ClosedD2 × ClosedD2 | C₁.disc.core p.1 = G.disc.disc.core p.2}.Finite :=
      hCG₁_set ▸ hCG_cur.subset sdiff_subset
    have hcard₁ : hCG₁_fin.toFinset.card = n := by
      have hfs : hCG₁_fin.toFinset = hCG_cur.toFinset.erase (y₀, u₀) := by
        ext p; simp only [Set.Finite.mem_toFinset, Finset.mem_erase, Set.mem_ofPred_eq]
        rw [show (C₁.disc.core p.1 = G.disc.disc.core p.2) ↔
            p ∈ {q : ClosedD2 × ClosedD2 | C_cur.disc.core q.1 = G.disc.disc.core q.2} \ {(y₀, u₀)} by
          exact Set.ext_iff.mp hCG₁_set p]
        simp [and_comm]
      rw [hfs, Finset.card_erase_of_mem hyu_fs, hcard]; omega
    have hqSeam_nC₁ : q_seam ∉ range C₁.disc.core := fun h => by
      have hm : q_seam ∈ range C₁.disc.core ∩ range G.disc.disc.core := ⟨h, hqSeam_in_G⟩
      rw [hG_hit₁] at hm; exact hqSeam_nCur hm.1.1
    have hCG₁_tr : ∀ x y : ClosedD2, C₁.disc.core x = G.disc.disc.core y →
        ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
        manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D G.disc.disc) x.1 y.1 ≠ 0 := by
      intro x y hEq
      have hmem : (x, y) ∈ {p : ClosedD2 × ClosedD2 | C_cur.disc.core p.1 = G.disc.disc.core p.2} \ {(y₀, u₀)} :=
        hCG₁_set ▸ hEq
      have hne_pt : C_cur.disc.core x ≠ C_cur.disc.core y₀ := fun h =>
        hmem.2 (Prod.ext (hy₀_uniq x h) (hu₀_uniq y (hmem.1.symm.trans (h.trans hy₀_eq))))
      have hOX : C_cur.disc.core x ∈ O_X1 :=
        hX_OX1 (Or.inl (Or.inl ⟨⟨mem_range_self x, hmem.1 ▸ mem_range_self y⟩, hne_pt⟩))
      have hev : discCoreMap4D C₁.disc =ᶠ[𝓝 x.1] discCoreMap4D C_cur.disc :=
        (Filter.EventuallyEq.of_eq (funext hCo₁_pt)).trans (p1bStep2_diffeo_ev_eq_at C_cur Φ₁ hOX1_o hΦ₁_OX1 hOX)
      obtain ⟨hx1, hy1, hsgn⟩ := hCG_tr x y hmem.1
      refine ⟨hx1, hy1, ?_⟩
      rw [p1bStep2_manifoldTransverseSign4D_congr_nhds orient hev EventuallyEq.rfl]; exact hsgn
    have hCG₁_sC : ∀ x y : ClosedD2, C₁.disc.core x = G.disc.disc.core y →
        ∀ v : ClosedD2, C₁.disc.core v = C₁.disc.core x → v = x := by
      intro x y hEq v hv
      have hmem : (x, y) ∈ {p : ClosedD2 × ClosedD2 | C_cur.disc.core p.1 = G.disc.disc.core p.2} \ {(y₀, u₀)} :=
        hCG₁_set ▸ hEq
      exact hCG_sC x y hmem.1 v (Φ₁.injective ((hC₁_core v).symm.trans (hv.trans (hC₁_core x))))
    have hCG₁_sG : ∀ x y : ClosedD2, C₁.disc.core x = G.disc.disc.core y →
        ∀ w : ClosedD2, G.disc.disc.core w = G.disc.disc.core y → w = y := by
      intro x y hEq w hw
      have hmem : (x, y) ∈ {p : ClosedD2 × ClosedD2 | C_cur.disc.core p.1 = G.disc.disc.core p.2} \ {(y₀, u₀)} :=
        hCG₁_set ▸ hEq
      exact hCG_sG x y hmem.1 w hw
    have hCG₁_nZ : Disjoint (range C₁.disc.core ∩ range G.disc.disc.core) (closure Z_prot) := by
      rw [hG_hit₁]; exact hCG_nZ.mono_left sdiff_subset
    have hpos_nB : C₁.disc.core y_pos ∉ B_excl := fun hB => by
      have hfix := hΦ₁_Z _ (hB_Z hB)
      have hCcur : C_cur.disc.core y_pos = C₁.disc.core y_pos :=
        Φ₁.injective ((hC₁_core y_pos).symm.trans hfix.symm)
      exact hqp_nPar ⟨hCcur ▸ mem_range_self y_pos, hypos_eq ▸ mem_image_of_mem _ (mem_image_of_mem _ hxpos_reg.1.1)⟩
    have hneg_nB : C₁.disc.core y_neg ∉ B_excl := fun hB => by
      have hfix := hΦ₁_Z _ (hB_Z hB)
      have hCcur : C_cur.disc.core y_neg = C₁.disc.core y_neg :=
        Φ₁.injective ((hC₁_core y_neg).symm.trans hfix.symm)
      exact hqn_nPar ⟨hCcur ▸ mem_range_self y_neg, hyneg_eq ▸ mem_image_of_mem _ (mem_image_of_mem _ hxneg_reg.1.1)⟩
    have hPar₁_sdiff : range C₁.disc.core ∩ (Φ_emb '' parent.image \ B_excl) =
        X_par_cur ∪ {C₁.disc.core y_pos, C₁.disc.core y_neg} := by
      ext y; constructor
      · rintro ⟨hyC1, hyP, hy_nB⟩
        have hm : y ∈ range C₁.disc.core ∩ Φ_emb '' parent.image := ⟨hyC1, hyP⟩
        rw [hPar₁] at hm
        rcases hm with ⟨hyC, hyP'⟩ | (rfl | rfl)
        · exact Or.inl ⟨hyC, hyP', hy_nB⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (⟨hyC, hyP, hy_nB⟩ | (rfl | rfl))
        · have hOX := hX_OX1 (Or.inl (Or.inr ⟨hyC, hyP, hy_nB⟩))
          rcases hyC with ⟨u, rfl⟩
          exact ⟨⟨u, (hC₁_core u).trans (hΦ₁_OX1 _ hOX)⟩, hyP, hy_nB⟩
        · exact ⟨mem_range_self y_pos, hypos_eq ▸ mem_image_of_mem _ (mem_image_of_mem _ hxpos_reg.1.1), hpos_nB⟩
        · exact ⟨mem_range_self y_neg, hyneg_eq ▸ mem_image_of_mem _ (mem_image_of_mem _ hxneg_reg.1.1), hneg_nB⟩
    have hpos_nKpt : C₁.disc.core y_pos ∉ K_pt := fun hK => by
      have hfix := hΦ₁_out _ (disjoint_right.mp hKpt_out hK)
      have hCcur : C_cur.disc.core y_pos = C₁.disc.core y_pos :=
        Φ₁.injective ((hC₁_core y_pos).symm.trans hfix.symm)
      exact hqp_nPar ⟨hCcur ▸ mem_range_self y_pos, hypos_eq ▸ mem_image_of_mem _ (mem_image_of_mem _ hxpos_reg.1.1)⟩
    have hneg_nKpt : C₁.disc.core y_neg ∉ K_pt := fun hK => by
      have hfix := hΦ₁_out _ (disjoint_right.mp hKpt_out hK)
      have hCcur : C_cur.disc.core y_neg = C₁.disc.core y_neg :=
        Φ₁.injective ((hC₁_core y_neg).symm.trans hfix.symm)
      exact hqn_nPar ⟨hCcur ▸ mem_range_self y_neg, hyneg_eq ▸ mem_image_of_mem _ (mem_image_of_mem _ hxneg_reg.1.1)⟩
    have hPar₁_u : {u : ClosedD2 | C₁.disc.core u ∈ Φ_emb '' parent.image \ B_excl} =
        {u : ClosedD2 | C_cur.disc.core u ∈ Φ_emb '' parent.image \ B_excl} ∪ {y_pos, y_neg} := by
      ext u; simp only [Set.mem_ofPred_eq, mem_union, mem_insert_iff, mem_singleton_iff]
      constructor
      · intro hu
        have hm : C₁.disc.core u ∈ X_par_cur ∪ {C₁.disc.core y_pos, C₁.disc.core y_neg} := by
          rw [← hPar₁_sdiff]; exact ⟨mem_range_self u, hu⟩
        rcases hm with hOld | (hP | hN)
        · have hEq : C_cur.disc.core u = C₁.disc.core u :=
            Φ₁.injective ((hC₁_core u).symm.trans (hΦ₁_OX1 _ (hX_OX1 (Or.inl (Or.inr hOld)))).symm)
          exact Or.inl (hEq.symm ▸ hOld.2)
        · exact Or.inr (Or.inl (huniq_pos u hP))
        · exact Or.inr (Or.inr (huniq_neg u hN))
      · rintro (hu | (rfl | rfl))
        · rw [hC₁_core u, hΦ₁_OX1 _ (hX_OX1 (Or.inl (Or.inr ⟨mem_range_self u, hu⟩)))]; exact hu
        · exact ⟨hypos_eq ▸ mem_image_of_mem _ (mem_image_of_mem _ hxpos_reg.1.1), hpos_nB⟩
        · exact ⟨hyneg_eq ▸ mem_image_of_mem _ (mem_image_of_mem _ hxneg_reg.1.1), hneg_nB⟩
    have hGood₁ : P1BStep3GoodSurfaceHitsSdiff orient C₁ parent Φ_emb B_excl K_pt := by
      refine ⟨hPar₁_u ▸ hGood_cur.1.union ((finite_singleton y_neg).insert y_pos), fun u hu => ?_⟩
      have hu' : u ∈ {v : ClosedD2 | C_cur.disc.core v ∈ Φ_emb '' parent.image \ B_excl} ∪ {y_pos, y_neg} :=
        hPar₁_u ▸ hu
      rcases hu' with huC | (rfl | rfl)
      · have hOX : C_cur.disc.core u ∈ O_X1 := hX_OX1 (Or.inl (Or.inr ⟨mem_range_self u, huC⟩))
        have hEq : C₁.disc.core u = C_cur.disc.core u := (hC₁_core u).trans (hΦ₁_OX1 _ hOX)
        have hev : discCoreMap4D C₁.disc =ᶠ[𝓝 u.1] discCoreMap4D C_cur.disc :=
          (Filter.EventuallyEq.of_eq (funext hCo₁_pt)).trans (p1bStep2_diffeo_ev_eq_at C_cur Φ₁ hOX1_o hΦ₁_OX1 hOX)
        obtain ⟨hu_o, hu_u, hu_nK, x, hx_reg, hx_eq, hx_sgn⟩ := hGood_cur.2 u huC
        refine ⟨hu_o, fun v hv => hu_u v (Φ₁.injective ((hC₁_core v).symm.trans (hv.trans (hC₁_core u)))),
          hEq.symm ▸ hu_nK, x, hx_reg, hx_eq.trans hEq.symm, ?_⟩
        rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient parent Φ_emb x hev]; exact hx_sgn
      · exact ⟨hypos_o, huniq_pos, hpos_nKpt, x_pos, hxpos_reg, hypos_eq.symm, hsgn_pos_ne⟩
      · exact ⟨hyneg_o, huniq_neg, hneg_nKpt, x_neg, hxneg_reg, hyneg_eq.symm,
          by rw [hsgn_neg_eq]; exact neg_ne_zero.mpr hsgn_pos_ne⟩
    obtain ⟨Φ₂, C', O_X2, hOX2_o, hOX2_sub, hΦ₂_out, hΦ₂_Z, hΦ₂_OX2, hFr₂, hFr₂_s, hCo₂, hCo₂_pt,
        hGen', hsi₂, hgerm₂, hDisj', hGood'⟩ :=
      ih C₁ hCG₁_fin hcard₁ hqSeam_nC₁ hCG₁_tr hCG₁_sC hCG₁_sG hCG₁_nZ hGen₁ hGood₁
    refine ⟨Φ₁.trans Φ₂, C', O_X1 ∩ O_X2, hOX1_o.inter hOX2_o, ?_,
      fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
      fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΦ₂_Z x hx],
      fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX1 x hx.1, hΦ₂_OX2 x hx.2],
      by rw [hFr₂, hFr₁, ← image_comp]; rfl,
      hFr₂_s.trans (union_subset hFr₁_s subset_union_right),
      by rw [hCo₂, hCo₁, ← image_comp]; rfl,
      fun u => by change discCoreMap4D C'.disc u = Φ₂ (Φ₁ (discCoreMap4D C_cur.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
      hGen', hsi₂.trans hsi₁, hgerm₂.trans hgerm₁, hDisj', hGood'⟩
    refine subset_inter
      (union_subset (subset_union_right.trans hX_OX1) ((subset_union_right.trans subset_union_left).trans hX_OX1))
      (union_subset (subset_union_left.trans hOX2_sub) ?_)
    exact (hPar₁_sdiff ▸ subset_union_left : X_par_cur ⊆ _).trans (subset_union_right.trans hOX2_sub)

end ClearOutletCrossings

/-! ## Section 3 — Step 2 Iteration: Clear ALL Interior Crossings on `r₆.surface \ B_excl` onto `r₅.surface` -/

section ClearStage6Sdiff

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 3200000 in
/-- **Iterated Boundary-Excluding `r₆ → r₅` Clearing (`p1bStep3_clear_stage6_sdiff_to_stage5`)**:
Iterates `p1bStep3_pushOff_childFramedSurface_to_parent_sdiff` (`03A`) over all finite crossings of
`C` on `Φ_emb '' child.image \ B_excl` (all avoiding `K_pt`), clearing `Φ_emb '' child.image \ B_excl`
completely and landing `P1BStep2GoodSurfaceHits` on `parent`! -/
theorem p1bStep3_clear_stage6_sdiff_to_stage5
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (parent child : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hPar_sub : parent.image ⊆ W_amb) (hChi_sub : child.image ⊆ W_amb)
    (hPar_inter_chi : parent.image ∩ child.image = child.attachingBoundary.support)
    (o : parent.Outlet)
    (hGerm : SameBoundaryGerm child.attachingBoundary.chart (parent.outgoingBoundary o).chart)
    {B_excl K_pt Ω_room Z_prot O_bdy X_keep : Set M}
    (hB_cl : IsClosed B_excl)
    (hB_disj_pl : Disjoint B_excl
      (Φ_emb '' (child.parametrization '' (child.sites.planeInclusion ''
        (ball (0 : ℂ) 1 ∩ child.sites.remainingPlane (closedDisk (3 / 4)))))))
    (hB_nSeam : Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI)) ∉ B_excl)
    (hΩ_open : IsOpen Ω_room) (hChi_Ω : Φ_emb '' child.image ⊆ Ω_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hZ_disj_pl : Disjoint (closure Z_prot)
      (Φ_emb '' (child.parametrization '' (child.sites.planeInclusion ''
        (ball (0 : ℂ) 1 ∩ child.sites.remainingPlane (closedDisk (3 / 4)))))))
    (hqSeam_nclZ : Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI)) ∉ closure Z_prot)
    (hTor_ok : ∀ q ∈ child.sites.sites, ∀ t ∈ puncturedTorus,
      Φ_emb (child.parametrization (child.sites.torusInclusion q t)) ∉ K_pt →
      Disjoint B_excl (Φ_emb '' (child.parametrization '' (child.sites.torusInclusion q ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) ∧
      Disjoint (closure Z_prot) (Φ_emb '' (child.parametrization '' (child.sites.torusInclusion q ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))))
    (hXkeep_fin : X_keep.Finite)
    (hXkeep_disj_chi : Disjoint X_keep (Φ_emb '' child.image))
    (hGen : P1BStep2GenericCap orient C)
    (hGood_chi : P1BStep3GoodSurfaceHitsSdiff orient C child Φ_emb B_excl K_pt)
    (hGood_par : P1BStep2GoodSurfaceHits orient C parent Φ_emb) :
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_keep : Set M),
      IsOpen O_keep ∧
      X_keep ∪ (range C.disc.core ∩ Φ_emb '' parent.image) ⊆ O_keep ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_keep, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) (Φ_emb '' child.image \ B_excl) ∧
      P1BStep2GoodSurfaceHits orient C' parent Φ_emb := by
  classical
  let q_seam : M := Φ_emb (parent.parametrization (parent.sites.generatingCircle o.1.1 o.2 p1bStep2_unitI))
  have hqSeam_att : q_seam ∈ Φ_emb '' child.attachingBoundary.support := by
    rw [hGerm.framedCircle_image_eq, (parent.outgoingBoundary o).image_eq_range_circle]
    exact ⟨_, ⟨p1bStep2_unitI, (parent.circle_outgoingBoundary o).symm ▸ rfl⟩, rfl⟩
  suffices hInd : ∀ (n : ℕ) (C_cur : SmoothCap4D b),
      P1BStep2GenericCap orient C_cur →
      ∀ (hGood_cur : P1BStep3GoodSurfaceHitsSdiff orient C_cur child Φ_emb B_excl K_pt),
      hGood_cur.1.toFinset.card = n →
      P1BStep2GoodSurfaceHits orient C_cur parent Φ_emb →
      ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_keep : Set M),
        IsOpen O_keep ∧
        X_keep ∪ (range C_cur.disc.core ∩ Φ_emb '' parent.image) ⊆ O_keep ∧
        (∀ x ∉ Ω_room, Φ x = x) ∧
        (∀ x ∈ Z_prot, Φ x = x) ∧
        (∀ x ∈ O_keep, Φ x = x) ∧
        range C'.disc.framing = Φ '' range C_cur.disc.framing ∧
        range C'.disc.framing ⊆ range C_cur.disc.framing ∪ Ω_room ∧
        range C'.disc.core = Φ '' range C_cur.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C_cur.disc u)) ∧
        P1BStep2GenericCap orient C' ∧
        discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C_cur.disc ∧
        ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C_cur.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C'.disc.core) (Φ_emb '' child.image \ B_excl) ∧
        P1BStep2GoodSurfaceHits orient C' parent Φ_emb by
    exact hInd hGood_chi.1.toFinset.card C hGen hGood_chi rfl hGood_par
  intro n; induction n with
  | zero =>
    intro C_cur hGen_cur hGood_cur hcard hGood_par_cur
    have hDisj : Disjoint (range C_cur.disc.core) (Φ_emb '' child.image \ B_excl) := by
      rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hu
      have h0 := Finset.card_eq_zero.mp hcard
      exact Finset.notMem_empty u (h0 ▸ hGood_cur.1.mem_toFinset.mpr hu)
    refine ⟨SmoothDiffeo4D.refl M, C_cur, univ, isOpen_univ, subset_univ _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      by change range C_cur.disc.framing = id '' range C_cur.disc.framing; simp, subset_union_left,
      by change range C_cur.disc.core = id '' range C_cur.disc.core; simp, fun _ => rfl,
      hGen_cur, rfl, EventuallyEq.rfl, hDisj, hGood_par_cur⟩
  | succ n ih =>
    intro C_cur hGen_cur hGood_cur hcard hGood_par_cur
    have hne : hGood_cur.1.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y₀, hy₀_fs⟩ := hne
    have hy₀_chi : C_cur.disc.core y₀ ∈ Φ_emb '' child.image \ B_excl := hGood_cur.1.mem_toFinset.mp hy₀_fs
    obtain ⟨hy₀_open, hy₀_uniq, hy₀_nKpt, x₀, hx₀_reg, hx₀_eq, hx₀_sign⟩ := hGood_cur.2 y₀ hy₀_chi
    have hqSeam_nC : q_seam ∉ range C_cur.disc.core := by
      rintro ⟨u, huEq⟩
      have hu_mem : C_cur.disc.core u ∈ Φ_emb '' child.image \ B_excl :=
        ⟨huEq ▸ image_mono child.attachingBoundary_subset_image hqSeam_att, huEq ▸ hB_nSeam⟩
      obtain ⟨_, _, _, x, hx_reg, hx_eq, _⟩ := hGood_cur.2 u hu_mem
      rcases hqSeam_att with ⟨y, hy_att, hy_eq⟩
      have hy_chi := child.attachingBoundary_subset_image hy_att
      have h1 := hΦ_inj (hChi_sub (mem_image_of_mem _ hx_reg.1.1)) (hChi_sub hy_chi)
        (hx_eq.trans (huEq.trans hy_eq.symm))
      rw [← child.image_boundary_eq_support] at hy_att
      rcases hy_att with ⟨x', hx'_b, hx'_eq⟩
      exact hx_reg.1.2 ((child.embeddingOn_parametrization.injOn hx_reg.1.1
        (child.sites.boundary_subset_surface hx'_b) (h1.trans hx'_eq.symm)) ▸ hx'_b)
    let X_chi_other : Set M := (range C_cur.disc.core ∩ (Φ_emb '' child.image \ B_excl)) \ {C_cur.disc.core y₀}
    let X_par_cur : Set M := range C_cur.disc.core ∩ Φ_emb '' parent.image
    let X_forbid : Set M := X_chi_other ∪ X_par_cur ∪ X_keep
    have hXchi_fin : (range C_cur.disc.core ∩ (Φ_emb '' child.image \ B_excl)).Finite :=
      (hGood_cur.1.image C_cur.disc.core).subset (by rintro _ ⟨⟨u, rfl⟩, hu⟩; exact ⟨u, hu, rfl⟩)
    have hXforb_fin : X_forbid.Finite :=
      ((hXchi_fin.subset sdiff_subset).union (p1bStep2_goodSurfaceHits_finite_inter orient hGood_par_cur)).union
        hXkeep_fin
    have hqSeam_nX : q_seam ∉ X_forbid := by
      rintro ((⟨⟨hC, _⟩, _⟩ | ⟨hC, _⟩) | hK)
      · exact hqSeam_nC hC
      · exact hqSeam_nC hC
      · exact disjoint_left.mp hXkeep_disj_chi hK (image_mono child.attachingBoundary_subset_image hqSeam_att)
    have hp_nX : C_cur.disc.core y₀ ∉ X_forbid := by
      rintro ((⟨_, hne_pt⟩ | ⟨_, ⟨y, hyP, hEq⟩⟩) | hK)
      · exact hne_pt rfl
      · have h1 := hΦ_inj (hPar_sub hyP) (hChi_sub (mem_image_of_mem _ hx₀_reg.1.1)) (hEq.trans hx₀_eq.symm)
        have hmem : child.parametrization x₀ ∈ child.attachingBoundary.support :=
          hPar_inter_chi ▸ ⟨h1 ▸ hyP, mem_image_of_mem _ hx₀_reg.1.1⟩
        rw [← child.image_boundary_eq_support] at hmem
        rcases hmem with ⟨x', hx'_b, hx'_eq⟩
        exact hx₀_reg.1.2 ((child.embeddingOn_parametrization.injOn hx₀_reg.1.1
          (child.sites.boundary_subset_surface hx'_b) hx'_eq.symm) ▸ hx'_b)
      · exact disjoint_left.mp hXkeep_disj_chi hK hy₀_chi.1
    obtain ⟨Φ₁, C₁, O_X1, y_pos, y_neg, x_pos, x_neg, hOX1_o, hX_OX1, hΦ₁_out, hΦ₁_Z, hΦ₁_OX1,
        hFr₁, hFr₁_s, hCo₁, hCo₁_pt, hdp₁, htr₁, hnt₁, hsi₁, hgerm₁, hChi₁,
        hypos_o, hyneg_o, _, hxpos_reg, hxneg_reg, hypos_eq, hyneg_eq, _,
        _, _, huniq_pos, huniq_neg, hPar₁, hsgn_pos_ne, hsgn_neg_eq⟩ :=
      p1bStep3_pushOff_childFramedSurface_to_parent_sdiff orient C_cur parent child
        hW_open hΦ_cd hΦ_inj hΦ_reg hPar_sub hChi_sub hPar_inter_chi o hGerm
        hB_cl hB_disj_pl hB_nSeam hΩ_open hChi_Ω hO_open hO_bdy hO_Z hK_Z hXforb_fin
        hZ_disj_pl hqSeam_nclZ hqSeam_nC hqSeam_nX hy₀_open hx₀_reg
        (fun q hq t ht hqt => hTor_ok q hq t ht (by rw [hqt, hx₀_eq]; exact hy₀_nKpt))
        hx₀_eq.symm hy₀_chi.2 hy₀_uniq hx₀_sign
        (subset_union_left.trans subset_union_left) hp_nX
        hGen_cur.dp_open hGen_cur.transverse hGen_cur.no_triple
    have hC₁_core (u : ClosedD2) : C₁.disc.core u = Φ₁ (C_cur.disc.core u) := by
      rw [← discCoreMap4D_eq_core C₁.disc u, hCo₁_pt u.1, discCoreMap4D_eq_core C_cur.disc u]
    have hGen₁ : P1BStep2GenericCap orient C₁ :=
      ⟨hdp₁, htr₁, hnt₁, hGen_cur.dp_fin.subset fun p ⟨hne_p, hEq⟩ =>
        ⟨hne_p, Φ₁.injective ((hC₁_core p.1).symm.trans (hEq.trans (hC₁_core p.2)))⟩⟩
    have hChi₁_set : {u : ClosedD2 | C₁.disc.core u ∈ Φ_emb '' child.image \ B_excl} =
        {u : ClosedD2 | C_cur.disc.core u ∈ Φ_emb '' child.image \ B_excl} \ {y₀} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]
      constructor
      · intro hu
        have hm : C₁.disc.core u ∈ X_chi_other := by
          dsimp only [X_chi_other]; rw [← hChi₁]; exact ⟨mem_range_self u, hu⟩
        have hEq : C_cur.disc.core u = C₁.disc.core u :=
          Φ₁.injective ((hC₁_core u).symm.trans (hΦ₁_OX1 _ (hX_OX1 (Or.inl (Or.inl hm)))).symm)
        exact ⟨hEq.symm ▸ hm.1.2, fun heq => hm.2 (hEq.symm.trans (congrArg C_cur.disc.core heq))⟩
      · rintro ⟨hu, hne_u⟩
        have hm : C_cur.disc.core u ∈ X_chi_other := ⟨⟨mem_range_self u, hu⟩, fun h => hne_u (hy₀_uniq u h)⟩
        rw [hC₁_core u, hΦ₁_OX1 _ (hX_OX1 (Or.inl (Or.inl hm)))]; exact hu
    have hGood_chi₁ : P1BStep3GoodSurfaceHitsSdiff orient C₁ child Φ_emb B_excl K_pt := by
      refine ⟨hChi₁_set ▸ hGood_cur.1.subset sdiff_subset, fun u hu => ?_⟩
      have hu' : u ∈ {v : ClosedD2 | C_cur.disc.core v ∈ Φ_emb '' child.image \ B_excl} \ {y₀} := hChi₁_set ▸ hu
      have hm : C_cur.disc.core u ∈ X_chi_other := ⟨⟨mem_range_self u, hu'.1⟩, fun h => hu'.2 (hy₀_uniq u h)⟩
      have hOX : C_cur.disc.core u ∈ O_X1 := hX_OX1 (Or.inl (Or.inl hm))
      have hEq : C₁.disc.core u = C_cur.disc.core u := (hC₁_core u).trans (hΦ₁_OX1 _ hOX)
      have hev : discCoreMap4D C₁.disc =ᶠ[𝓝 u.1] discCoreMap4D C_cur.disc :=
        (Filter.EventuallyEq.of_eq (funext hCo₁_pt)).trans (p1bStep2_diffeo_ev_eq_at C_cur Φ₁ hOX1_o hΦ₁_OX1 hOX)
      obtain ⟨hu_o, hu_u, hu_nK, x, hx_reg, hx_eq, hx_sign⟩ := hGood_cur.2 u hu'.1
      refine ⟨hu_o, fun v hv => hu_u v (Φ₁.injective ((hC₁_core v).symm.trans (hv.trans (hC₁_core u)))),
        hEq.symm ▸ hu_nK, x, hx_reg, hx_eq.trans hEq.symm, ?_⟩
      rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient child Φ_emb x hev]; exact hx_sign
    have hcard₁ : hGood_chi₁.1.toFinset.card = n := by
      have hfs : hGood_chi₁.1.toFinset = hGood_cur.1.toFinset.erase y₀ := by
        ext u; simp only [Set.Finite.mem_toFinset, Finset.mem_erase, Set.mem_ofPred_eq]
        rw [show (C₁.disc.core u ∈ Φ_emb '' child.image \ B_excl) ↔
            u ∈ {v | C_cur.disc.core v ∈ Φ_emb '' child.image \ B_excl} \ {y₀} by
          exact Set.ext_iff.mp hChi₁_set u]
        simp [and_comm]
      rw [hfs, Finset.card_erase_of_mem hy₀_fs, hcard]; omega
    have hPar₁_set : {u : ClosedD2 | C₁.disc.core u ∈ Φ_emb '' parent.image} =
        {u : ClosedD2 | C_cur.disc.core u ∈ Φ_emb '' parent.image} ∪ {y_pos, y_neg} := by
      ext u; simp only [Set.mem_ofPred_eq, mem_union, mem_insert_iff, mem_singleton_iff]
      constructor
      · intro hu
        have hm : C₁.disc.core u ∈ X_par_cur ∪ {C₁.disc.core y_pos, C₁.disc.core y_neg} := by
          dsimp only [X_par_cur]; rw [← hPar₁]; exact ⟨mem_range_self u, hu⟩
        rcases hm with hOld | (hP | hN)
        · have hEq : C_cur.disc.core u = C₁.disc.core u :=
            Φ₁.injective ((hC₁_core u).symm.trans (hΦ₁_OX1 _ (hX_OX1 (Or.inl (Or.inr hOld)))).symm)
          exact Or.inl (hEq.symm ▸ hOld.2)
        · exact Or.inr (Or.inl (huniq_pos u hP))
        · exact Or.inr (Or.inr (huniq_neg u hN))
      · rintro (hu | (rfl | rfl))
        · rw [hC₁_core u, hΦ₁_OX1 _ (hX_OX1 (Or.inl (Or.inr ⟨mem_range_self u, hu⟩)))]; exact hu
        · rw [hypos_eq]; exact mem_image_of_mem _ (mem_image_of_mem _ hxpos_reg.1.1)
        · rw [hyneg_eq]; exact mem_image_of_mem _ (mem_image_of_mem _ hxneg_reg.1.1)
    have hGood_par₁ : P1BStep2GoodSurfaceHits orient C₁ parent Φ_emb := by
      refine ⟨hPar₁_set ▸ hGood_par_cur.1.union ((finite_singleton y_neg).insert y_pos), fun u hu => ?_⟩
      have hu' : u ∈ {v : ClosedD2 | C_cur.disc.core v ∈ Φ_emb '' parent.image} ∪ {y_pos, y_neg} := hPar₁_set ▸ hu
      rcases hu' with huC | (rfl | rfl)
      · have hOX : C_cur.disc.core u ∈ O_X1 := hX_OX1 (Or.inl (Or.inr ⟨mem_range_self u, huC⟩))
        have hEq : C₁.disc.core u = C_cur.disc.core u := (hC₁_core u).trans (hΦ₁_OX1 _ hOX)
        have hev : discCoreMap4D C₁.disc =ᶠ[𝓝 u.1] discCoreMap4D C_cur.disc :=
          (Filter.EventuallyEq.of_eq (funext hCo₁_pt)).trans (p1bStep2_diffeo_ev_eq_at C_cur Φ₁ hOX1_o hΦ₁_OX1 hOX)
        obtain ⟨hu_open, hu_uniq, x, hx_reg, hx_eq, hx_sign⟩ := hGood_par_cur.2 u huC
        refine ⟨hu_open, fun v hv => hu_uniq v (Φ₁.injective ((hC₁_core v).symm.trans (hv.trans (hC₁_core u)))),
          x, hx_reg, hx_eq.trans hEq.symm, ?_⟩
        rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient parent Φ_emb x hev]; exact hx_sign
      · exact ⟨hypos_o, huniq_pos, x_pos, hxpos_reg, hypos_eq.symm, hsgn_pos_ne⟩
      · exact ⟨hyneg_o, huniq_neg, x_neg, hxneg_reg, hyneg_eq.symm,
          by rw [hsgn_neg_eq]; exact neg_ne_zero.mpr hsgn_pos_ne⟩
    obtain ⟨Φ₂, C', O_k2, hOk2_o, hXk2_sub, hΦ₂_out, hΦ₂_Z, hΦ₂_Ok2,
        hFr₂, hFr₂_s, hCo₂, hCo₂_pt, hGen', hsi₂, hgerm₂, hChi_clear, hGood_par'⟩ :=
      ih C₁ hGen₁ hGood_chi₁ hcard₁ hGood_par₁
    have hXpar_C1 : X_par_cur ⊆ range C₁.disc.core ∩ Φ_emb '' parent.image := by rw [hPar₁]; exact subset_union_left
    refine ⟨Φ₁.trans Φ₂, C', O_X1 ∩ O_k2, hOX1_o.inter hOk2_o,
      subset_inter (union_subset (subset_union_right.trans hX_OX1) ((subset_union_right.trans subset_union_left).trans hX_OX1))
        (union_subset (subset_union_left.trans hXk2_sub) (hXpar_C1.trans (subset_union_right.trans hXk2_sub))),
      fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
      fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΦ₂_Z x hx],
      fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX1 x hx.1, hΦ₂_Ok2 x hx.2],
      by rw [hFr₂, hFr₁, ← image_comp]; rfl,
      hFr₂_s.trans (union_subset hFr₁_s subset_union_right),
      by rw [hCo₂, hCo₁, ← image_comp]; rfl,
      fun u => by change discCoreMap4D C'.disc u = Φ₂ (Φ₁ (discCoreMap4D C_cur.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
      hGen', hsi₂.trans hsi₁, hgerm₂.trans hgerm₁, hChi_clear, hGood_par'⟩

end ClearStage6Sdiff

/-! ## Section 4 — `P1BStep3RealNormalNearStage6` on the Dual Stage-2 Outlet & Master Driver (`C → C₂`) -/

section MasterDriver

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Real-Normal Stage-6 Condition on the Dual Stage-2 Branch (`p1bStep3_cap_off_r3_realNormalNearStage6_dual`)**:
Any `SwarmLevel4OutletDisk` `C₂` on `(C1.T6 k, t)` whose open core avoids
`(C1.T6 k).baseCarrier \ (C1.T6 l).Φ '' r₃.surface.image` and whose full core avoids foreign
`(C1.T6 m).baseCarrier \ (C1.T6 l).Φ '' r₃.surface.image` automatically satisfies
`P1BStep3RealNormalNearStage6 (C1.T6 l) (dec l) i₁ (p1bStep3_dualStage2Outlet (dec l) i₂) (range C₂.disc.disc.core)`! -/
lemma p1bStep3_cap_off_r3_realNormalNearStage6_dual
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (dec : ∀ m, SixLevelTowerDecomp (C1.T6 m).tower)
    {k : OG.κ} {t : (C1.T6 k).tower.Terminal}
    {l : OG.κ} (i₁ : (dec l).r₁.Outlet) (i₂ : ((dec l).r₂ i₁).Outlet)
    (C₂ : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
    (hC₂_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      C₂.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉
        (C1.T6 k).baseCarrier \ (C1.T6 l).Φ '' ((dec l).r₃ i₁ i₂).surface.image)
    (hC₂_foreign : ∀ m, m ≠ k →
      Disjoint (range C₂.disc.disc.core)
        ((C1.T6 m).baseCarrier \ (C1.T6 l).Φ '' ((dec l).r₃ i₁ i₂).surface.image)) :
    P1BStep3RealNormalNearStage6 (C1.T6 l) (dec l) i₁
      (p1bStep3_dualStage2Outlet (dec l) i₂) (range C₂.disc.disc.core) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let i₂' := p1bStep3_dualStage2Outlet (dec l) i₂
  have hi2_ne : i₂' ≠ i₂ := p1bStep3_dualStage2Outlet_ne (dec l) i₂
  have ha₁ : (Tower.attach (dec l).r₁ (dec l).h₁).Admissible := (dec l).eq₁ ▸ (C1.T6 l).admissible
  have ha₂ : (Tower.attach ((dec l).r₂ i₁) ((dec l).h₂ i₁)).Admissible := (dec l).eq₂ i₁ ▸ ha₁.sub i₁
  intro i₃ i₄ i₅ o ρ hρ
  let t_o : (C1.T6 l).tower.Terminal := (dec l).terminalToSigma.symm ⟨⟨i₁, i₂', i₃, i₄, i₅⟩, o⟩
  let r₆' := (dec l).r₆ i₁ i₂' i₃ i₄ i₅
  let g := r₆'.outletCircle o
  have ha₃' : (Tower.attach ((dec l).r₃ i₁ i₂') ((dec l).h₃ i₁ i₂')).Admissible := (dec l).eq₃ i₁ i₂' ▸ ha₂.sub i₂'
  have ha₄' : (Tower.attach ((dec l).r₄ i₁ i₂' i₃) ((dec l).h₄ i₁ i₂' i₃)).Admissible := (dec l).eq₄ i₁ i₂' i₃ ▸ ha₃'.sub i₃
  have ha₅' : (Tower.attach ((dec l).r₅ i₁ i₂' i₃ i₄) ((dec l).h₅ i₁ i₂' i₃ i₄)).Admissible := (dec l).eq₅ i₁ i₂' i₃ i₄ ▸ ha₄'.sub i₄
  have ha₆' : (Tower.attach r₆' ((dec l).h₆ i₁ i₂' i₃ i₄ i₅)).Admissible := (dec l).eq₆ i₁ i₂' i₃ i₄ i₅ ▸ ha₅'.sub i₅
  have htb_germ : SameBoundaryGerm ((C1.T6 l).tower.terminalBoundary t_o).chart g.chart := by
    rw [(dec l).terminalBoundary_symm ⟨i₁, i₂', i₃, i₄, i₅⟩ o]
    exact ha₆'.entry o
  have htb_supp : ((C1.T6 l).tower.terminalBoundary t_o).support = g.support :=
    htb_germ.framedCircle_image_eq
  -- `g.support` lies in `(h₂ i₁ i₂').interiorSupport`, hence is 100% disjoint from `r₃ i₁ i₂`!
  have hg_in_h2' : g.support ⊆ ((dec l).h₂ i₁ i₂').interiorSupport := by
    have h1 : g.support ⊆ r₆'.interiorSupport :=
      (r₆'.surface.outgoingBoundary_subset_interior o.1).trans subset_union_left
    have h2 : r₆'.interiorSupport ⊆ ((dec l).h₅ i₁ i₂' i₃ i₄ i₅).interiorSupport :=
      congrArg Tower.interiorSupport ((dec l).eq₆ i₁ i₂' i₃ i₄ i₅) ▸ Tower.stageInterior_subset _
    have h3 : ((dec l).h₅ i₁ i₂' i₃ i₄ i₅).interiorSupport ⊆ ((dec l).h₄ i₁ i₂' i₃ i₄).interiorSupport :=
      congrArg Tower.interiorSupport ((dec l).eq₅ i₁ i₂' i₃ i₄) ▸
        ((dec l).h₅ i₁ i₂' i₃ i₄ i₅).nostrict.trans (ha₅'.inside i₅)
    have h4 : ((dec l).h₄ i₁ i₂' i₃ i₄).interiorSupport ⊆ ((dec l).h₃ i₁ i₂' i₃).interiorSupport :=
      congrArg Tower.interiorSupport ((dec l).eq₄ i₁ i₂' i₃) ▸
        ((dec l).h₄ i₁ i₂' i₃ i₄).nostrict.trans (ha₄'.inside i₄)
    have h5 : ((dec l).h₃ i₁ i₂' i₃).interiorSupport ⊆ ((dec l).h₂ i₁ i₂').interiorSupport :=
      congrArg Tower.interiorSupport ((dec l).eq₃ i₁ i₂') ▸
        ((dec l).h₃ i₁ i₂' i₃).nostrict.trans (ha₃'.inside i₃)
    exact (((h1.trans h2).trans h3).trans h4).trans h5
  have hr3_in_h2 : ((dec l).r₃ i₁ i₂).surface.image ⊆ ((dec l).h₂ i₁ i₂).support :=
    congrArg Tower.support ((dec l).eq₃ i₁ i₂) ▸ (((dec l).r₃ i₁ i₂).body.trans (Tower.stage _))
  have hg_disj_r3 : Disjoint ((C1.T6 l).Φ '' g.support) ((C1.T6 l).Φ '' ((dec l).r₃ i₁ i₂).surface.image) := by
    rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hEq⟩
    have hzW : z ∈ (C1.T6 l).W :=
      (C1.T6 l).base_sub (Or.inl ((C1.T6 l).tower.outlet_subset t_o (htb_supp.symm ▸ hz)))
    have hz'W : z' ∈ (C1.T6 l).W :=
      (C1.T6 l).base_sub (Or.inl (congrArg Tower.support (dec l).eq₁ ▸
        Tower.child_subset _ i₁ (congrArg Tower.support ((dec l).eq₂ i₁) ▸
          Tower.child_subset _ i₂ (hr3_in_h2 hz'))))
    have hzz := (C1.T6 l).injective hzW hz'W hEq.symm
    exact disjoint_left.mp (ha₂.sibling_interior_disjoint hi2_ne) (hg_in_h2' hz) (hzz ▸ hr3_in_h2 hz')
  have hg_sub_diff : (C1.T6 l).Φ '' g.support ⊆
      (C1.T6 l).baseCarrier \ (C1.T6 l).Φ '' ((dec l).r₃ i₁ i₂).surface.image := fun y hy => by
    rcases hy with ⟨z, hz, rfl⟩
    exact ⟨Or.inl ⟨z, Or.inl ((C1.T6 l).tower.outlet_subset t_o (htb_supp.symm ▸ hz)), rfl⟩,
      fun hr => disjoint_left.mp hg_disj_r3 ⟨z, hz, rfl⟩ hr⟩
  by_cases hkl : k = l
  · subst hkl
    by_cases ht : t = t_o
    · subst ht
      have hcol : ((C1.T6 k).Φ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle]
          (C₂.disc.disc.extMap ∘ complexTwoToEuc4CLE_A8) :=
        (htb_germ.symm.fun_comp (C1.T6 k).Φ).trans C₂.collar
      obtain ⟨V_c, hVc_nhds, hVc_eq⟩ := Filter.eventually_iff_exists_mem.mp hcol
      obtain ⟨V_c', hVc'_o, hatt_Vc', hVc'_sub⟩ := _root_.mem_nhdsSet_iff_exists.mp hVc_nhds
      obtain ⟨H_g, hHg_o, hatt_Hg, hHg_dif⟩ := g.diffeoOn.extends_to_open isCompact_attachingCircle
      have hg_W : g.support ⊆ (C1.T6 k).W :=
        (htb_supp ▸ (C1.T6 k).tower.outlet_subset t_o).trans (subset_union_left.trans (C1.T6 k).base_sub)
      let U_both : Set complexTwoSpace := V_c' ∩ (H_g ∩ g.chart ⁻¹' (C1.T6 k).W)
      have hUboth_o : IsOpen U_both :=
        hVc'_o.inter (hHg_dif.cont.isOpen_inter_preimage hHg_o (C1.T6 k).openW)
      have hatt_Uboth : attachingCircle ⊆ U_both := fun w hw =>
        ⟨hatt_Vc' hw, hatt_Hg hw, hg_W ⟨w, hw, rfl⟩⟩
      obtain ⟨δ_c, hδc0, hδc_th⟩ := isCompact_attachingCircle.exists_thickening_subset_open hUboth_o hatt_Uboth
      let δ : ℝ := min (min (δ_c / 2) (ρ / 2)) (1 / 2)
      have hδ0 : 0 < δ := lt_min (lt_min (half_pos hδc0) (half_pos hρ)) (by norm_num)
      have hδ_lt_ρ : δ < ρ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hρ)
      have hδ_lt_c : δ < δ_c := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδc0)
      let K_in : Set M := C₂.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 - δ}
      have hKin_cpt : IsCompact K_in :=
        (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image
          C₂.disc.disc.core.continuous
      have hKin_disj_g : Disjoint K_in ((C1.T6 k).Φ '' g.support) := by
        rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hy
        have hlt : ‖(u : Euc2)‖ < 1 := lt_of_le_of_lt hu (by linarith)
        have hcore : C₂.disc.disc.core u = C₂.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (C₂.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hC₂_open_own u.1 hlt (hcore ▸ hg_sub_diff hy)
      let V_o : Set complexTwoSpace := (C1.T6 k).W ∩ (C1.T6 k).Φ ⁻¹' K_inᶜ
      have hVo_o : IsOpen V_o := (C1.T6 k).smooth.continuousOn.isOpen_inter_preimage (C1.T6 k).openW
        hKin_cpt.isClosed.isOpen_compl
      refine ⟨V_o, hVo_o, fun y hy => ⟨hg_W hy, fun hK => disjoint_left.mp hKin_disj_g hK ⟨y, hy, rfl⟩⟩,
        fun y hy ⟨u, huEq⟩ => ?_⟩
      have hu_gt : 1 - δ < ‖(u : Euc2)‖ := by
        by_contra hle; push Not at hle; exact hy.2 ⟨u, hle, huEq⟩
      let z : ℂ := complexToEuc2CLE_A8.symm u.1
      have hz_norm : ‖z‖ = ‖(u : Euc2)‖ := complexToEuc2CLE_A8_symm_norm u.1
      have hz_le1 : ‖z‖ ≤ 1 := hz_norm.symm ▸ mem_closedBall_zero_iff.mp u.2
      have hz_gt : 1 - δ < ‖z‖ := hz_norm.symm ▸ hu_gt
      have hz_in : (z, (0 : ℂ)) ∈ U_both := hδc_th (Metric.mem_thickening_iff.mpr
        ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨unitSphere.unit _, rfl⟩, by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
          have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
            rw [sub_smul, one_smul, scale_radialDirection]
          rw [hsub, norm_smul, Real.norm_eq_abs, unitSphere.unit _, mul_one, abs_of_nonpos (by linarith)]
          linarith⟩)
      have hEq_col : C₂.disc.disc.core u = (C1.T6 k).Φ (g.chart (z, 0)) := by
        have h1 := hVc_eq (z, 0) (hVc'_sub hz_in.1)
        have h2 : complexTwoToEuc4CLE_A8 (z, 0) = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          simp [z, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
        change (C1.T6 k).Φ (g.chart (z, 0)) = C₂.disc.disc.extMap (complexTwoToEuc4CLE_A8 (z, 0)) at h1
        rw [h2, C₂.disc.disc.extMap_eq] at h1; exact h1.symm
      have hrot1 : r₆'.surface.outletRotation o.1 = 1 := r₆'.freeFactorUntwisted o.1 o.2
      have hch_eq : g.chart (z, 0) =
          r₆'.surface.chart (r₆'.surface.sites.generatingCircle o.1.1.1 o.1.2 (radialDirection z),
            ((o.1.2.signedDistance (1 - ‖z‖) : ℝ) : ℂ)) := by
        change (r₆'.surface.outgoingBoundary o.1).chart (z, 0) = _
        rw [FramedSurface.outgoingBoundary_eq, hrot1, Function.comp_apply, HandleSites.outletChart_base]
      have hy_eq : y = g.chart (z, 0) := (C1.T6 k).injective hy.1 hz_in.2.2 (huEq.symm.trans hEq_col)
      refine ⟨r₆'.surface.sites.generatingCircle o.1.1.1 o.1.2 (radialDirection z),
        (r₆'.surface.sites.axisCircles_subset_interior
          (r₆'.surface.sites.generatingCircle_axisCircles o.1.1.2 o.1.2 _)).1,
        o.1.2.signedDistance (1 - ‖z‖), ?_, hy_eq.trans hch_eq⟩
      have hsd : |o.1.2.signedDistance (1 - ‖z‖)| = 1 - ‖z‖ := by
        cases h2 : o.1.2
        · simp [TorusFactor.signedDistance, abs_of_nonneg (by linarith : 0 ≤ 1 - ‖z‖)]
        · simp [TorusFactor.signedDistance, abs_of_nonpos (by linarith : ‖z‖ - 1 ≤ 0)]
      rw [hsd]; linarith
    · have hC_cl : IsClosed (range C₂.disc.disc.core) := (isCompact_range C₂.disc.disc.core.continuous).isClosed
      have hdisj : Disjoint (range C₂.disc.disc.core) ((C1.T6 k).Φ '' g.support) := by
        rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hy
        by_cases hu : ‖(u : Euc2)‖ < 1
        · have hcore : C₂.disc.disc.core u = C₂.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
            (C₂.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
          exact hC₂_open_own u.1 hu (hcore ▸ hg_sub_diff hy)
        · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
          have hmem : C₂.disc.disc.core u ∈ (C1.T6 k).Φ '' ((C1.T6 k).tower.terminalBoundary t).support :=
            (p1bStep3_outletDisk_core_bdy_eq C₂) ▸ ⟨u, hu1, rfl⟩
          rcases hmem with ⟨x, hx, hxEq⟩; rcases hy with ⟨y, hy_g, hyEq⟩
          have hxW : x ∈ (C1.T6 k).W := (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t hx))
          have hyW : y ∈ (C1.T6 k).W :=
            (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t_o (htb_supp.symm ▸ hy_g)))
          have hxy := (C1.T6 k).injective hxW hyW (hxEq.trans hyEq.symm)
          exact disjoint_left.mp
            (p1bStep3_terminalBoundary_pw (C1.T6 k).admissible (C1.T6 k).levels
              (C1.T6 k).uncapped_nonempty ht) hx (hxy ▸ htb_supp.symm ▸ hy_g)
      let V_o : Set complexTwoSpace := (C1.T6 k).W ∩ (C1.T6 k).Φ ⁻¹' (range C₂.disc.disc.core)ᶜ
      refine ⟨V_o, (C1.T6 k).smooth.continuousOn.isOpen_inter_preimage (C1.T6 k).openW hC_cl.isOpen_compl,
        fun y hy => ⟨(C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t_o (htb_supp.symm ▸ hy))),
          fun hmem => disjoint_left.mp hdisj hmem ⟨y, hy, rfl⟩⟩,
        fun _ hy hmem => (hy.2 hmem).elim⟩
  · have hC_cl : IsClosed (range C₂.disc.disc.core) := (isCompact_range C₂.disc.disc.core.continuous).isClosed
    have hdisj : Disjoint (range C₂.disc.disc.core) ((C1.T6 l).Φ '' g.support) :=
      (hC₂_foreign l (Ne.symm hkl)).mono_right hg_sub_diff
    let V_o : Set complexTwoSpace := (C1.T6 l).W ∩ (C1.T6 l).Φ ⁻¹' (range C₂.disc.disc.core)ᶜ
    refine ⟨V_o, (C1.T6 l).smooth.continuousOn.isOpen_inter_preimage (C1.T6 l).openW hC_cl.isOpen_compl,
      fun y hy => ⟨(C1.T6 l).base_sub (Or.inl ((C1.T6 l).tower.outlet_subset t_o (htb_supp.symm ▸ hy))),
        fun hmem => disjoint_left.mp hdisj hmem ⟨y, hy, rfl⟩⟩,
      fun _ hy hmem => (hy.2 hmem).elim⟩

set_option maxHeartbeats 6000000 in
/-- **Master Unified Case-A + Case-B Push-Off + Push-Down Driver (`C → C₂`)**:
Given ALL hypotheses of `P1BStep3ClearCapOffSideCapEngine`, pushes all finite simple transverse
crossings of `C` off `G` (`Sub1E_02`), clears Stage 6 `r₆ \ B_excl → r₅` (`03A`), and pushes
`r₅ → r₄ → r₃` (`Step2_PushDownChild4D`), emitting `(C₂, O_X)` ready for Stage-3 dual-sphere
clearing (`Sub1E_03D2`)! -/
theorem p1bStep3_pushOff_and_pushDown_to_stage3
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (dec : ∀ m, SixLevelTowerDecomp (C1.T6 m).tower)
    {k : OG.κ} {t : (C1.T6 k).tower.Terminal}
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.disc.core p.1 = C.disc.disc.core p.2}.Finite)
    (hC_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      C.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 k).baseCarrier)
    (hC_foreign : ∀ m, m ≠ k → Disjoint (range C.disc.disc.core) (C1.T6 m).baseCarrier)
    (hC_obs : Disjoint (range C.disc.disc.core) OG.obstacleWExt)
    {l : OG.κ} {s : (C1.T6 l).tower.Terminal}
    (G : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 l).tower.terminalBoundary s) (C1.T6 l).Φ ((C1.T6 l).D_o s) ((C1.T6 l).U_mod s))
    (hne : (⟨k, t⟩ : Σ m, (C1.T6 m).tower.Terminal) ≠ ⟨l, s⟩)
    (hG_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ G.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hG_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      G.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 l).baseCarrier)
    (hG_foreign : ∀ m, m ≠ l → Disjoint (range G.disc.disc.core) (C1.T6 m).baseCarrier)
    (hG_obs : Disjoint (range G.disc.disc.core) OG.obstacleWExt)
    (hCG_fin : {p : ClosedD2 × ClosedD2 | C.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hCG_transv : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient
        (discCoreMap4D C.disc.disc) (discCoreMap4D G.disc.disc) x.1 y.1 ≠ 0)
    (hCG_simple_C : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ∀ v : ClosedD2, C.disc.disc.core v = C.disc.disc.core x → v = x)
    (hCG_simple_G : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ∀ w : ClosedD2, G.disc.disc.core w = G.disc.disc.core y → w = y)
    {Ω_room K_prot X_keep : Set M}
    (hΩ_open : IsOpen Ω_room)
    (hG_Ω : range G.disc.disc.core ⊆ Ω_room)
    (hU_Ω : H5.U l ⊆ Ω_room)
    (hK_cl : IsClosed K_prot)
    (hK_base : Disjoint K_prot ((C1.T6 l).baseCarrier \
      (C1.T6 l).Φ '' (⋃ (u : (C1.T6 l).tower.Terminal) (_ : u ≠ s),
        ((C1.T6 l).tower.terminalBoundary u).support)))
    (hK_G_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_prot}.Finite)
    (hK_disj_CG : Disjoint (range C.disc.disc.core ∩ range G.disc.disc.core) K_prot)
    (hX_fin : X_keep.Finite)
    (hX_disj_G : Disjoint X_keep (range G.disc.disc.core))
    (hX_disj_base : Disjoint X_keep (C1.T6 l).baseCarrier) :
    let i₁ := ((dec l).terminalToSigma s).1.1
    let i₂ := ((dec l).terminalToSigma s).1.2.1
    let r₃ := (dec l).r₃ i₁ i₂
    ∃ (C₂ : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
      (O_X : Set M),
      Disjoint (range C₂.disc.disc.core) (range G.disc.disc.core) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C₂.disc.disc.core p.1 = C₂.disc.disc.core p.2}.Finite ∧
      P1BStep2GoodSurfaceHits P.orient C₂.disc r₃.surface (C1.T6 l).Φ ∧
      (∀ u : Euc2, ‖u‖ < 1 →
        C₂.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉
          (C1.T6 k).baseCarrier \ (C1.T6 l).Φ '' r₃.surface.image) ∧
      (∀ m, m ≠ k →
        Disjoint (range C₂.disc.disc.core)
          ((C1.T6 m).baseCarrier \ (C1.T6 l).Φ '' r₃.surface.image)) ∧
      Disjoint (range C₂.disc.disc.core) OG.obstacleWExt ∧
      range C₂.disc.disc.core ⊆
        range C.disc.disc.core ∪
          (Ω_room \ (K_prot ∪ ((⋃ m : OG.κ, (C1.T6 m).baseCarrier) \ (C1.T6 l).Φ '' r₃.surface.image) ∪ OG.obstacleWExt)) ∧
      range C₂.disc.disc.core ∩ K_prot = range C.disc.disc.core ∩ K_prot ∧
      (∀ u : ClosedD2, C₂.disc.disc.core u ∈ K_prot → C₂.disc.disc.core u = C.disc.disc.core u) ∧
      IsOpen O_X ∧ X_keep ⊆ O_X ∧
      (∀ u : ClosedD2, (C.disc.disc.core u ∈ O_X ∨ C₂.disc.disc.core u ∈ O_X) →
        C₂.disc.disc.core u = C.disc.disc.core u) ∧
      (∀ u : ClosedD2, C.disc.disc.core u ∈ O_X →
        discCoreMap4D C₂.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc) ∧
      P1BStep3RealNormalNearStage6 (C1.T6 l) (dec l) i₁
        (p1bStep3_dualStage2Outlet (dec l) i₂) (range C₂.disc.disc.core) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T6 := C1.T6 l
  let decL := dec l
  let σ_s := decL.terminalToSigma s
  let i₁ := σ_s.1.1
  let i₂ := σ_s.1.2.1
  let i₃ := σ_s.1.2.2.1
  let i₄ := σ_s.1.2.2.2.1
  let i₅ := σ_s.1.2.2.2.2
  let o_s := σ_s.2
  let r₁ := decL.r₁
  let r₂ := decL.r₂ i₁
  let r₃ := decL.r₃ i₁ i₂
  let r₄ := decL.r₄ i₁ i₂ i₃
  let r₅ := decL.r₅ i₁ i₂ i₃ i₄
  let r₆ := decL.r₆ i₁ i₂ i₃ i₄ i₅
  -- Admissibility along the 6-level chain
  have ha₁ : (Tower.attach r₁ decL.h₁).Admissible := decL.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach r₂ (decL.h₂ i₁)).Admissible := decL.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach r₃ (decL.h₃ i₁ i₂)).Admissible := decL.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach r₄ (decL.h₄ i₁ i₂ i₃)).Admissible := decL.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach r₅ (decL.h₅ i₁ i₂ i₃ i₄)).Admissible := decL.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach r₆ (decL.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible := decL.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  -- Inclusion chain into `T6.tower.support` and `T6.W`
  have hsub_h1 : (decL.h₁ i₁).support ⊆ T6.tower.support :=
    congrArg Tower.support decL.eq₁ ▸ Tower.child_subset _ i₁
  have hsub_h2 : (decL.h₂ i₁ i₂).support ⊆ (decL.h₁ i₁).support :=
    congrArg Tower.support (decL.eq₂ i₁) ▸ Tower.child_subset _ i₂
  have hsub_h3 : (decL.h₃ i₁ i₂ i₃).support ⊆ (decL.h₂ i₁ i₂).support :=
    congrArg Tower.support (decL.eq₃ i₁ i₂) ▸ Tower.child_subset _ i₃
  have hsub_h4 : (decL.h₄ i₁ i₂ i₃ i₄).support ⊆ (decL.h₃ i₁ i₂ i₃).support :=
    congrArg Tower.support (decL.eq₄ i₁ i₂ i₃) ▸ Tower.child_subset _ i₄
  have hsub_h5 : (decL.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (decL.h₄ i₁ i₂ i₃ i₄).support :=
    congrArg Tower.support (decL.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.child_subset _ i₅
  have hR3_sub_h2 : r₃.surface.image ⊆ (decL.h₂ i₁ i₂).support :=
    congrArg Tower.support (decL.eq₃ i₁ i₂) ▸ (r₃.body.trans (Tower.stage _))
  have hR4_sub_h3 : r₄.surface.image ⊆ (decL.h₃ i₁ i₂ i₃).support :=
    congrArg Tower.support (decL.eq₄ i₁ i₂ i₃) ▸ (r₄.body.trans (Tower.stage _))
  have hR5_sub_h4 : r₅.surface.image ⊆ (decL.h₄ i₁ i₂ i₃ i₄).support :=
    congrArg Tower.support (decL.eq₅ i₁ i₂ i₃ i₄) ▸ (r₅.body.trans (Tower.stage _))
  have hR6_sub_h5 : r₆.surface.image ⊆ (decL.h₅ i₁ i₂ i₃ i₄ i₅).support :=
    congrArg Tower.support (decL.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ (r₆.body.trans (Tower.stage _))
  have hT_sub_W : T6.tower.support ⊆ T6.W := subset_union_left.trans T6.base_sub
  have hR3_W : r₃.surface.image ⊆ T6.W := ((hR3_sub_h2.trans hsub_h2).trans hsub_h1).trans hT_sub_W
  have hR4_W : r₄.surface.image ⊆ T6.W := (((hR4_sub_h3.trans hsub_h3).trans hsub_h2).trans hsub_h1).trans hT_sub_W
  have hR5_W : r₅.surface.image ⊆ T6.W := ((((hR5_sub_h4.trans hsub_h4).trans hsub_h3).trans hsub_h2).trans hsub_h1).trans hT_sub_W
  have hR6_W : r₆.surface.image ⊆ T6.W := (((((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3).trans hsub_h2).trans hsub_h1).trans hT_sub_W
  have hT_cont : ContinuousOn T6.Φ T6.tower.support := T6.smooth.continuousOn.mono hT_sub_W
  have hW_Ω : T6.Φ '' T6.W ⊆ Ω_room := T6.image_sub.trans hU_Ω
  have hW_disj_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx hO => H5.U_sub_ext l (T6.image_sub hx) hO
  -- Seam contacts & germs for `r₃↔r₄`, `r₄↔r₅`, `r₅↔r₆`, and `r₆↔s`
  obtain ⟨hR34_inter, hR34_germ⟩ := p1bStep3_attach_child_inter_and_germ ha₃ i₃ (decL.eq₄ i₁ i₂ i₃)
  obtain ⟨hR45_inter, hR45_germ⟩ := p1bStep3_attach_child_inter_and_germ ha₄ i₄ (decL.eq₅ i₁ i₂ i₃ i₄)
  obtain ⟨hR56_inter, hR56_germ⟩ := p1bStep3_attach_child_inter_and_germ ha₅ i₅ (decL.eq₆ i₁ i₂ i₃ i₄ i₅)
  have htb_germ_s : SameBoundaryGerm (T6.tower.terminalBoundary s).chart (r₆.surface.outgoingBoundary o_s.1).chart := by
    have hs_eq : s = decL.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o_s⟩ := (decL.terminalToSigma.symm_apply_apply s).symm
    rw [hs_eq, decL.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o_s]
    exact ha₆.entry o_s
  have htb_supp_s : (T6.tower.terminalBoundary s).support = (r₆.surface.outgoingBoundary o_s.1).support :=
    htb_germ_s.framedCircle_image_eq
  let G_r6 := p1bStep3_outletDisk_retag_germ htb_germ_s G
  have hrot_s : r₆.surface.outletRotation o_s.1 = 1 := r₆.freeFactorUntwisted o_s.1 o_s.2
  -- Explicit 9-piece compact decomposition of `T6.tower.support`
  let S_sib1 : Set complexTwoSpace := ⋃ j : r₁.Outlet, if j ≠ i₁ then (decL.h₁ j).support else ∅
  let S_sib2 : Set complexTwoSpace := ⋃ j : r₂.Outlet, if j ≠ i₂ then (decL.h₂ i₁ j).support else ∅
  let S_out3 : Set complexTwoSpace := r₁.surface.image ∪ S_sib1 ∪ r₂.surface.image ∪ S_sib2
  let S_sib3 : Set complexTwoSpace := ⋃ j : r₃.Outlet, if j ≠ i₃ then (decL.h₃ i₁ i₂ j).support else ∅
  let S_sib4 : Set complexTwoSpace := ⋃ j : r₄.Outlet, if j ≠ i₄ then (decL.h₄ i₁ i₂ i₃ j).support else ∅
  let S_sib5 : Set complexTwoSpace := ⋃ j : r₅.Outlet, if j ≠ i₅ then (decL.h₅ i₁ i₂ i₃ i₄ j).support else ∅
  let S_caps6 : Set complexTwoSpace := ⋃ p ∈ r₆.surface.sites.sites, (r₆.cap p).image
  have hS_h5_eq : (decL.h₅ i₁ i₂ i₃ i₄ i₅).support = r₆.surface.image ∪ S_caps6 := by
    rw [decL.eq₆ i₁ i₂ i₃ i₄ i₅]
    exact p1bStep3_stage6_support_eq ha₆ (decL.leaf₆ i₁ i₂ i₃ i₄ i₅)
  have hT_split : T6.tower.support =
      S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪
        r₅.surface.image ∪ S_sib5 ∪ r₆.surface.image ∪ S_caps6 := by
    have h1 : T6.tower.support = r₁.surface.image ∪ S_sib1 ∪ (decL.h₁ i₁).support :=
      congrArg Tower.support decL.eq₁ ▸ p1bStep3_uncapped_support_split i₁
    have h2 : (decL.h₁ i₁).support = r₂.surface.image ∪ S_sib2 ∪ (decL.h₂ i₁ i₂).support :=
      congrArg Tower.support (decL.eq₂ i₁) ▸ p1bStep3_uncapped_support_split i₂
    have h3 : (decL.h₂ i₁ i₂).support = r₃.surface.image ∪ S_sib3 ∪ (decL.h₃ i₁ i₂ i₃).support :=
      congrArg Tower.support (decL.eq₃ i₁ i₂) ▸ p1bStep3_uncapped_support_split i₃
    have h4 : (decL.h₃ i₁ i₂ i₃).support = r₄.surface.image ∪ S_sib4 ∪ (decL.h₄ i₁ i₂ i₃ i₄).support :=
      congrArg Tower.support (decL.eq₄ i₁ i₂ i₃) ▸ p1bStep3_uncapped_support_split i₄
    have h5 : (decL.h₄ i₁ i₂ i₃ i₄).support = r₅.surface.image ∪ S_sib5 ∪ (decL.h₅ i₁ i₂ i₃ i₄ i₅).support :=
      congrArg Tower.support (decL.eq₅ i₁ i₂ i₃ i₄) ▸ p1bStep3_uncapped_support_split i₅
    rw [h1, h2, h3, h4, h5, hS_h5_eq]
    simp only [S_out3, union_assoc]
  -- Compactness + `⊆ T6.tower.support` of every piece
  have hS_out3_sub : S_out3 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))))
  have hS_sib3_sub : S_sib3 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))
  have hS_sib4_sub : S_sib4 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  have hS_sib5_sub : S_sib5 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inl (Or.inl (Or.inr hx))
  have hS_caps6_sub : S_caps6 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inr hx
  have hR3_T : r₃.surface.image ⊆ T6.tower.support := (hR3_sub_h2.trans hsub_h2).trans hsub_h1
  have hR4_T : r₄.surface.image ⊆ T6.tower.support := ((hR4_sub_h3.trans hsub_h3).trans hsub_h2).trans hsub_h1
  have hR5_T : r₅.surface.image ⊆ T6.tower.support := (((hR5_sub_h4.trans hsub_h4).trans hsub_h3).trans hsub_h2).trans hsub_h1
  have hR6_T : r₆.surface.image ⊆ T6.tower.support := ((((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3).trans hsub_h2).trans hsub_h1
  have hS_out3_cpt : IsCompact S_out3 :=
    ((r₁.surface.isCompact_image.union
      (isCompact_iUnion fun j => by split_ifs; exact (decL.h₁ j).compact_support; exact isCompact_empty)).union
      r₂.surface.isCompact_image).union
      (isCompact_iUnion fun j => by split_ifs; exact (decL.h₂ i₁ j).compact_support; exact isCompact_empty)
  have hS_sib3_cpt : IsCompact S_sib3 :=
    isCompact_iUnion fun j => by split_ifs; exact (decL.h₃ i₁ i₂ j).compact_support; exact isCompact_empty
  have hS_sib4_cpt : IsCompact S_sib4 :=
    isCompact_iUnion fun j => by split_ifs; exact (decL.h₄ i₁ i₂ i₃ j).compact_support; exact isCompact_empty
  have hS_sib5_cpt : IsCompact S_sib5 :=
    isCompact_iUnion fun j => by split_ifs; exact (decL.h₅ i₁ i₂ i₃ i₄ j).compact_support; exact isCompact_empty
  have hS_caps6_cpt : IsCompact S_caps6 :=
    r₆.surface.sites.finite.isCompact_biUnion fun p _ => (r₆.cap p).isCompact_image
  -- Interior containment helpers for disjointness
  have hR6_int_sub_h5 : r₆.surface.interiorImage ⊆ (decL.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
    congrArg Tower.interiorSupport (decL.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hR5_int_sub_h4 : r₅.surface.interiorImage ⊆ (decL.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
    congrArg Tower.interiorSupport (decL.eq₅ i₁ i₂ i₃ i₄) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hR4_int_sub_h3 : r₄.surface.interiorImage ⊆ (decL.h₃ i₁ i₂ i₃).interiorSupport :=
    congrArg Tower.interiorSupport (decL.eq₄ i₁ i₂ i₃) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hR3_int_sub_h2 : r₃.surface.interiorImage ⊆ (decL.h₂ i₁ i₂).interiorSupport :=
    congrArg Tower.interiorSupport (decL.eq₃ i₁ i₂) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hh5_int_h4 : (decL.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport ⊆ (decL.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
    congrArg Tower.interiorSupport (decL.eq₅ i₁ i₂ i₃ i₄) ▸ ((decL.h₅ i₁ i₂ i₃ i₄ i₅).nostrict.trans (ha₅.inside i₅))
  have hh4_int_h3 : (decL.h₄ i₁ i₂ i₃ i₄).interiorSupport ⊆ (decL.h₃ i₁ i₂ i₃).interiorSupport :=
    congrArg Tower.interiorSupport (decL.eq₄ i₁ i₂ i₃) ▸ ((decL.h₄ i₁ i₂ i₃ i₄).nostrict.trans (ha₄.inside i₄))
  have hh3_int_h2 : (decL.h₃ i₁ i₂ i₃).interiorSupport ⊆ (decL.h₂ i₁ i₂).interiorSupport :=
    congrArg Tower.interiorSupport (decL.eq₃ i₁ i₂) ▸ ((decL.h₃ i₁ i₂ i₃).nostrict.trans (ha₃.inside i₃))
  have hh2_int_h1 : (decL.h₂ i₁ i₂).interiorSupport ⊆ (decL.h₁ i₁).interiorSupport :=
    congrArg Tower.interiorSupport (decL.eq₂ i₁) ▸ ((decL.h₂ i₁ i₂).nostrict.trans (ha₂.inside i₂))
  -- Disjointness of `S_out3` from `(decL.h₂ i₁ i₂).interiorSupport`, and of each ancestor/sibling layer
  have hSout3_disj_h2 : Disjoint S_out3 (decL.h₂ i₁ i₂).interiorSupport := by
    rw [disjoint_union_left, disjoint_union_left, disjoint_union_left]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact (ha₁.interior_disjoint i₁).symm.mono r₁.body hh2_int_h1
    · rw [disjoint_left]; intro x hx hx2
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      split_ifs at hj with hji
      · exact disjoint_left.mp (ha₁.sibling_interior_disjoint hji.symm) (hh2_int_h1 hx2) hj
      · exact hj
    · exact (ha₂.interior_disjoint i₂).symm.mono_left r₂.body
    · rw [disjoint_left]; intro x hx hx2
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      split_ifs at hj with hji
      · exact disjoint_left.mp (ha₂.sibling_interior_disjoint hji.symm) hx2 hj
      · exact hj
  have hS3_disj_h3 : Disjoint (S_out3 ∪ r₃.surface.image ∪ S_sib3) (decL.h₃ i₁ i₂ i₃).interiorSupport := by
    rw [disjoint_union_left, disjoint_union_left]
    refine ⟨⟨hSout3_disj_h2.mono_right hh3_int_h2, (ha₃.interior_disjoint i₃).symm.mono_left r₃.body⟩, ?_⟩
    rw [disjoint_left]; intro x hx hx3
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    split_ifs at hj with hji
    · exact disjoint_left.mp (ha₃.sibling_interior_disjoint hji.symm) hx3 hj
    · exact hj
  have hS4_disj_h4 : Disjoint (S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4)
      (decL.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
    rw [disjoint_union_left, disjoint_union_left]
    refine ⟨⟨hS3_disj_h3.mono_right hh4_int_h3, (ha₄.interior_disjoint i₄).symm.mono_left r₄.body⟩, ?_⟩
    rw [disjoint_left]; intro x hx hx4
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    split_ifs at hj with hji
    · exact disjoint_left.mp (ha₄.sibling_interior_disjoint hji.symm) hx4 hj
    · exact hj
  have hS5_disj_h5 : Disjoint (S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪
        r₅.surface.image ∪ S_sib5) (decL.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
    rw [disjoint_union_left, disjoint_union_left]
    refine ⟨⟨hS4_disj_h4.mono_right hh5_int_h4, (ha₅.interior_disjoint i₅).symm.mono_left r₅.body⟩, ?_⟩
    rw [disjoint_left]; intro x hx hx5
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    split_ifs at hj with hji
    · exact disjoint_left.mp (ha₅.sibling_interior_disjoint hji.symm) hx5 hj
    · exact hj
  -- Helper: any point of `r_m.parametrization '' r_m.sites.regularInterior` avoids its child/cap attachments!
  have hScaps6_disj_r6Reg : Disjoint S_caps6 (r₆.surface.parametrization '' r₆.surface.sites.regularInterior) := by
    rw [disjoint_left]; rintro _ hcap ⟨x, hx_reg, rfl⟩
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcap
    have hct : r₆.surface.parametrization x ∈ (r₆.cap p).attachingBoundary.support :=
      r₆.contact rfl hp ▸ ⟨mem_image_of_mem _ hx_reg.1.1, hzp⟩
    rw [(r₆.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq,
      (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle] at hct
    obtain ⟨v, hv⟩ := hct
    have hax : r₆.surface.parametrization x =
        r₆.surface.parametrization (r₆.surface.sites.generatingCircle p .first v) := by
      rw [← hv, r₆.surface.circle_outgoingBoundary (⟨p, hp⟩, .first)]; rfl
    have hxx := r₆.surface.embeddingOn_parametrization.injOn hx_reg.1.1
      (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles hp .first v)).1 hax
    exact hx_reg.2 (hxx ▸ r₆.surface.sites.generatingCircle_axisCircles hp .first v)
  have hHigher5_disj_r5Reg : Disjoint (S_sib5 ∪ r₆.surface.image ∪ S_caps6)
      (r₅.surface.parametrization '' r₅.surface.sites.regularInterior) := by
    rw [disjoint_left]; rintro _ hh ⟨x, hx_reg, rfl⟩
    have hmem_kid : ∃ j : r₅.Outlet, r₅.surface.parametrization x ∈ (decL.h₅ i₁ i₂ i₃ i₄ j).support := by
      rcases hh with (hs5 | hr6) | hc6
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hs5
        split_ifs at hj with hji
        · exact ⟨j, hj⟩
        · exact hj.elim
      · exact ⟨i₅, hR6_sub_h5 hr6⟩
      · exact ⟨i₅, hS_h5_eq.symm ▸ Or.inr hc6⟩
    obtain ⟨j, hj⟩ := hmem_kid
    have hct : r₅.surface.parametrization x ∈ (decL.h₅ i₁ i₂ i₃ i₄ j).attachingBoundary.support :=
      ha₅.contact j ▸ ⟨r₅.body (mem_image_of_mem _ hx_reg.1.1), hj⟩
    rw [(ha₅.entry j).framedCircle_image_eq, (r₅.outletCircle j).image_eq_range_circle] at hct
    obtain ⟨v, hv⟩ := hct
    have hax : r₅.surface.parametrization x =
        r₅.surface.parametrization (r₅.surface.sites.generatingCircle j.1.1.1 j.1.2 v) := by
      rw [← hv, TowerStage.outletCircle, r₅.surface.circle_outgoingBoundary j.1]; rfl
    have hxx := r₅.surface.embeddingOn_parametrization.injOn hx_reg.1.1
      (r₅.surface.sites.axisCircles_subset_interior (r₅.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)).1 hax
    exact hx_reg.2 (hxx ▸ r₅.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)
  have hHigher4_disj_r4Reg : Disjoint (S_sib4 ∪ r₅.surface.image ∪ S_sib5 ∪ r₆.surface.image ∪ S_caps6)
      (r₄.surface.parametrization '' r₄.surface.sites.regularInterior) := by
    rw [disjoint_left]; rintro _ hh ⟨x, hx_reg, rfl⟩
    have hmem_kid : ∃ j : r₄.Outlet, r₄.surface.parametrization x ∈ (decL.h₄ i₁ i₂ i₃ j).support := by
      rcases hh with (((hs4 | hr5) | hs5) | hr6) | hc6
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hs4
        split_ifs at hj with hji
        · exact ⟨j, hj⟩
        · exact hj.elim
      · exact ⟨i₄, hR5_sub_h4 hr5⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hs5
        split_ifs at hj with hji
        · exact ⟨i₄, congrArg Tower.support (decL.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.child_subset _ j hj⟩
        · exact hj.elim
      · exact ⟨i₄, hsub_h5 (hR6_sub_h5 hr6)⟩
      · exact ⟨i₄, hsub_h5 (hS_h5_eq.symm ▸ Or.inr hc6)⟩
    obtain ⟨j, hj⟩ := hmem_kid
    have hct : r₄.surface.parametrization x ∈ (decL.h₄ i₁ i₂ i₃ j).attachingBoundary.support :=
      ha₄.contact j ▸ ⟨r₄.body (mem_image_of_mem _ hx_reg.1.1), hj⟩
    rw [(ha₄.entry j).framedCircle_image_eq, (r₄.outletCircle j).image_eq_range_circle] at hct
    obtain ⟨v, hv⟩ := hct
    have hax : r₄.surface.parametrization x =
        r₄.surface.parametrization (r₄.surface.sites.generatingCircle j.1.1.1 j.1.2 v) := by
      rw [← hv, TowerStage.outletCircle, r₄.surface.circle_outgoingBoundary j.1]; rfl
    have hxx := r₄.surface.embeddingOn_parametrization.injOn hx_reg.1.1
      (r₄.surface.sites.axisCircles_subset_interior (r₄.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)).1 hax
    exact hx_reg.2 (hxx ▸ r₄.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)
  -- Closed global obstacles: `K_foreign_l` and `K_colL`
  let K_foreign_l : Set M := ⋃ m : {m : OG.κ // m ≠ l}, (C1.T6 m.1).baseCarrier
  have hKfor_cl : IsClosed K_foreign_l := by
    have hlf_all := p1bStep3_t6_baseCarrier_locallyFinite C1.T6
    have hlf : LocallyFinite (fun m : {m : OG.κ // m ≠ l} => (C1.T6 m.1).baseCarrier) := fun x => by
      obtain ⟨U, hUx, hfin⟩ := hlf_all x
      exact ⟨U, hUx, (hfin.preimage (Subtype.val_injective.injOn)).subset fun _ h => h⟩
    exact hlf.isClosed_iUnion fun m => (p1bStep3_t6_baseCarrier_isCompact (C1.T6 m.1)).isClosed
  have hKfor_disj_G : Disjoint K_foreign_l (range G.disc.disc.core) := by
    rw [disjoint_left]; rintro x hx hG
    obtain ⟨⟨m, hm⟩, hxm⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (hG_foreign m hm) hG hxm
  have hKfor_disj_T6 : Disjoint K_foreign_l T6.baseCarrier := by
    rw [disjoint_left]; rintro x hx hB
    obtain ⟨⟨m, hm⟩, hxm⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint C1.T6 hm) hxm hB
  let K_colL : Set M := range T6.collar.collarMap ∪ T6.Φ '' T6.L
  have hKcolL_cl : IsClosed K_colL := by
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
        IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
    exact ((isCompact_range T6.collar.isEmbedding.continuous).union
      (T6.compactL.image_of_continuousOn (T6.smooth.continuousOn.mono (subset_union_right.trans T6.base_sub)))).isClosed
  have hKcolL_disj_h1 : Disjoint K_colL (T6.Φ '' (decL.h₁ i₁).support) := hCol l decL i₁
  have hKcolL_disj_G : Disjoint K_colL (range G.disc.disc.core) := by
    rw [disjoint_left]; rintro _ hK ⟨u, rfl⟩
    by_cases hu : ‖(u : Euc2)‖ < 1
    · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      have hB : G.disc.disc.core u ∈ T6.baseCarrier := by
        rcases hK with hcol | ⟨y, hyL, hyEq⟩
        · exact Or.inr hcol
        · exact Or.inl ⟨y, Or.inr hyL, hyEq⟩
      exact hG_open_own u.1 hu (hcore ▸ hB)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hmem : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
        (p1bStep3_outletDisk_core_bdy_eq G) ▸ ⟨u, hu1, rfl⟩
      rw [htb_supp_s] at hmem
      have hsub_h1' : (r₆.surface.outgoingBoundary o_s.1).support ⊆ (decL.h₁ i₁).support :=
        (((r₆.surface.outgoingBoundary_subset_interior o_s.1).trans
          sdiff_subset).trans hR6_sub_h5).trans
            (((hsub_h5.trans hsub_h4).trans hsub_h3).trans hsub_h2)
      exact disjoint_left.mp hKcolL_disj_h1 hK (image_mono hsub_h1' hmem)
  -- `B_other_l` avoidance of `r₆.regularInterior`, `r₅`, `r₄`, `r₃`, and `s`'s outlet circle
  let B_other_l : Set complexTwoSpace :=
    ⋃ (u : T6.tower.Terminal) (_ : u ≠ s), (T6.tower.terminalBoundary u).support
  have hTerm_in_stage6 : ∀ u : T6.tower.Terminal,
      let σ := decL.terminalToSigma u
      (T6.tower.terminalBoundary u).support = ((decL.stage6 σ.1).outletCircle σ.2).support := by
    intro u; dsimp only
    have hu_eq : u = decL.terminalToSigma.symm (decL.terminalToSigma u) := (decL.terminalToSigma.symm_apply_apply u).symm
    conv_lhs => rw [hu_eq, decL.terminalBoundary_symm]
    rcases decL.terminalToSigma u with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
    have ha1' : (Tower.attach decL.r₁ decL.h₁).Admissible := ha₁
    have ha2' : (Tower.attach (decL.r₂ a₁) (decL.h₂ a₁)).Admissible := decL.eq₂ a₁ ▸ ha1'.sub a₁
    have ha3' : (Tower.attach (decL.r₃ a₁ a₂) (decL.h₃ a₁ a₂)).Admissible := decL.eq₃ a₁ a₂ ▸ ha2'.sub a₂
    have ha4' : (Tower.attach (decL.r₄ a₁ a₂ a₃) (decL.h₄ a₁ a₂ a₃)).Admissible := decL.eq₄ a₁ a₂ a₃ ▸ ha3'.sub a₃
    have ha5' : (Tower.attach (decL.r₅ a₁ a₂ a₃ a₄) (decL.h₅ a₁ a₂ a₃ a₄)).Admissible := decL.eq₅ a₁ a₂ a₃ a₄ ▸ ha4'.sub a₄
    have ha6' : (Tower.attach (decL.r₆ a₁ a₂ a₃ a₄ a₅) (decL.h₆ a₁ a₂ a₃ a₄ a₅)).Admissible := decL.eq₆ a₁ a₂ a₃ a₄ a₅ ▸ ha5'.sub a₅
    exact (ha6'.entry ao).framedCircle_image_eq
  have hTerm_disj_r345 : ∀ u : T6.tower.Terminal,
      Disjoint (T6.tower.terminalBoundary u).support (r₅.surface.image ∪ r₄.surface.image ∪ r₃.surface.image) := by
    intro u
    rw [hTerm_in_stage6 u]
    rcases decL.terminalToSigma u with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
    dsimp only [SixLevelTowerDecomp.stage6]
    have ha2' : (Tower.attach (decL.r₂ a₁) (decL.h₂ a₁)).Admissible := decL.eq₂ a₁ ▸ ha₁.sub a₁
    have ha3' : (Tower.attach (decL.r₃ a₁ a₂) (decL.h₃ a₁ a₂)).Admissible := decL.eq₃ a₁ a₂ ▸ ha2'.sub a₂
    have ha4' : (Tower.attach (decL.r₄ a₁ a₂ a₃) (decL.h₄ a₁ a₂ a₃)).Admissible := decL.eq₄ a₁ a₂ a₃ ▸ ha3'.sub a₃
    have ha5' : (Tower.attach (decL.r₅ a₁ a₂ a₃ a₄) (decL.h₅ a₁ a₂ a₃ a₄)).Admissible := decL.eq₅ a₁ a₂ a₃ a₄ ▸ ha4'.sub a₄
    have h_int5 : ((decL.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support ⊆ (decL.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport :=
      ((decL.r₆ a₁ a₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1).trans
        (subset_union_left.trans (congrArg Tower.interiorSupport (decL.eq₆ a₁ a₂ a₃ a₄ a₅) ▸ Tower.stageInterior_subset _))
    have h_int4 : (decL.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (decL.h₄ a₁ a₂ a₃ a₄).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₅ a₁ a₂ a₃ a₄) ▸ ((decL.h₅ a₁ a₂ a₃ a₄ a₅).nostrict.trans (ha5'.inside a₅))
    have h_int3 : (decL.h₄ a₁ a₂ a₃ a₄).interiorSupport ⊆ (decL.h₃ a₁ a₂ a₃).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₄ a₁ a₂ a₃) ▸ ((decL.h₄ a₁ a₂ a₃ a₄).nostrict.trans (ha4'.inside a₄))
    have h_int2 : (decL.h₃ a₁ a₂ a₃).interiorSupport ⊆ (decL.h₂ a₁ a₂).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₃ a₁ a₂) ▸ ((decL.h₃ a₁ a₂ a₃).nostrict.trans (ha3'.inside a₃))
    have h_int1 : (decL.h₂ a₁ a₂).interiorSupport ⊆ (decL.h₁ a₁).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₂ a₁) ▸ ((decL.h₂ a₁ a₂).nostrict.trans (ha2'.inside a₂))
    -- Disjointness from `r₅`, `r₄`, `r₃` by first diverging index!
    have hd_r3 : Disjoint ((decL.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support r₃.surface.image := by
      by_cases h1 : a₁ = i₁
      · subst h1
        by_cases h2 : a₂ = i₂
        · subst h2
          exact (ha₃.interior_disjoint a₃).mono ((h_int5.trans h_int4).trans h_int3) r₃.body
        · exact (ha₂.sibling_interior_disjoint h2).mono ((h_int5.trans h_int4).trans (h_int3.trans h_int2)) hR3_sub_h2
      · exact (ha₁.sibling_interior_disjoint h1).mono
          ((((h_int5.trans h_int4).trans h_int3).trans h_int2).trans h_int1) (hR3_sub_h2.trans hsub_h2)
    have hd_r4 : Disjoint ((decL.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support r₄.surface.image := by
      by_cases h1 : a₁ = i₁
      · subst h1
        by_cases h2 : a₂ = i₂
        · subst h2
          by_cases h3 : a₃ = i₃
          · subst h3; exact (ha₄.interior_disjoint a₄).mono (h_int5.trans h_int4) r₄.body
          · exact (ha₃.sibling_interior_disjoint h3).mono ((h_int5.trans h_int4).trans h_int3) hR4_sub_h3
        · exact (ha₂.sibling_interior_disjoint h2).mono ((h_int5.trans h_int4).trans (h_int3.trans h_int2)) (hR4_sub_h3.trans hsub_h3)
      · exact (ha₁.sibling_interior_disjoint h1).mono
          ((((h_int5.trans h_int4).trans h_int3).trans h_int2).trans h_int1) ((hR4_sub_h3.trans hsub_h3).trans hsub_h2)
    have hd_r5 : Disjoint ((decL.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support r₅.surface.image := by
      by_cases h1 : a₁ = i₁
      · subst h1
        by_cases h2 : a₂ = i₂
        · subst h2
          by_cases h3 : a₃ = i₃
          · subst h3
            by_cases h4 : a₄ = i₄
            · subst h4; exact (ha₅.interior_disjoint a₅).mono h_int5 r₅.body
            · exact (ha₄.sibling_interior_disjoint h4).mono (h_int5.trans h_int4) hR5_sub_h4
          · exact (ha₃.sibling_interior_disjoint h3).mono ((h_int5.trans h_int4).trans h_int3) (hR5_sub_h4.trans hsub_h4)
        · exact (ha₂.sibling_interior_disjoint h2).mono ((h_int5.trans h_int4).trans (h_int3.trans h_int2)) ((hR5_sub_h4.trans hsub_h4).trans hsub_h3)
      · exact (ha₁.sibling_interior_disjoint h1).mono
          ((((h_int5.trans h_int4).trans h_int3).trans h_int2).trans h_int1) (((hR5_sub_h4.trans hsub_h4).trans hsub_h3).trans hsub_h2)
    exact (hd_r5.union_right hd_r4).union_right hd_r3
  have hTerm_disj_r6Reg : ∀ u : T6.tower.Terminal,
      Disjoint (T6.tower.terminalBoundary u).support (r₆.surface.parametrization '' r₆.surface.sites.regularInterior) := by
    intro u
    rw [hTerm_in_stage6 u]
    rcases decL.terminalToSigma u with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
    dsimp only [SixLevelTowerDecomp.stage6]
    have ha2' : (Tower.attach (decL.r₂ a₁) (decL.h₂ a₁)).Admissible := decL.eq₂ a₁ ▸ ha₁.sub a₁
    have ha3' : (Tower.attach (decL.r₃ a₁ a₂) (decL.h₃ a₁ a₂)).Admissible := decL.eq₃ a₁ a₂ ▸ ha2'.sub a₂
    have ha4' : (Tower.attach (decL.r₄ a₁ a₂ a₃) (decL.h₄ a₁ a₂ a₃)).Admissible := decL.eq₄ a₁ a₂ a₃ ▸ ha3'.sub a₃
    have ha5' : (Tower.attach (decL.r₅ a₁ a₂ a₃ a₄) (decL.h₅ a₁ a₂ a₃ a₄)).Admissible := decL.eq₅ a₁ a₂ a₃ a₄ ▸ ha4'.sub a₄
    have h_int5 : ((decL.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support ⊆ (decL.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport :=
      ((decL.r₆ a₁ a₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1).trans
        (subset_union_left.trans (congrArg Tower.interiorSupport (decL.eq₆ a₁ a₂ a₃ a₄ a₅) ▸ Tower.stageInterior_subset _))
    have h_int4 : (decL.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (decL.h₄ a₁ a₂ a₃ a₄).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₅ a₁ a₂ a₃ a₄) ▸ ((decL.h₅ a₁ a₂ a₃ a₄ a₅).nostrict.trans (ha5'.inside a₅))
    have h_int3 : (decL.h₄ a₁ a₂ a₃ a₄).interiorSupport ⊆ (decL.h₃ a₁ a₂ a₃).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₄ a₁ a₂ a₃) ▸ ((decL.h₄ a₁ a₂ a₃ a₄).nostrict.trans (ha4'.inside a₄))
    have h_int2 : (decL.h₃ a₁ a₂ a₃).interiorSupport ⊆ (decL.h₂ a₁ a₂).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₃ a₁ a₂) ▸ ((decL.h₃ a₁ a₂ a₃).nostrict.trans (ha3'.inside a₃))
    have h_int1 : (decL.h₂ a₁ a₂).interiorSupport ⊆ (decL.h₁ a₁).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₂ a₁) ▸ ((decL.h₂ a₁ a₂).nostrict.trans (ha2'.inside a₂))
    have hReg_sub_img : r₆.surface.parametrization '' r₆.surface.sites.regularInterior ⊆ r₆.surface.image :=
      image_mono (by exact fun _ hx => hx.1.1)
    by_cases h1 : a₁ = i₁
    · subst h1
      by_cases h2 : a₂ = i₂
      · subst h2
        by_cases h3 : a₃ = i₃
        · subst h3
          by_cases h4 : a₄ = i₄
          · subst h4
            by_cases h5 : a₅ = i₅
            · subst h5
              rw [disjoint_left]; rintro _ hmem ⟨x, hx_reg, rfl⟩
              rw [TowerStage.outletCircle, (r₆.surface.outgoingBoundary ao.1).image_eq_range_circle] at hmem
              obtain ⟨v, hv⟩ := hmem
              rw [r₆.surface.circle_outgoingBoundary ao.1] at hv
              have hxx := r₆.surface.embeddingOn_parametrization.injOn hx_reg.1.1
                (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles ao.1.1.2 ao.1.2 v)).1 hv.symm
              exact hx_reg.2 (hxx ▸ r₆.surface.sites.generatingCircle_axisCircles ao.1.1.2 ao.1.2 v)
            · exact (ha₅.sibling_interior_disjoint h5).mono h_int5 (hReg_sub_img.trans hR6_sub_h5)
          · exact (ha₄.sibling_interior_disjoint h4).mono (h_int5.trans h_int4) (hReg_sub_img.trans (hR6_sub_h5.trans hsub_h5))
        · exact (ha₃.sibling_interior_disjoint h3).mono ((h_int5.trans h_int4).trans h_int3) (hReg_sub_img.trans ((hR6_sub_h5.trans hsub_h5).trans hsub_h4))
      · exact (ha₂.sibling_interior_disjoint h2).mono ((h_int5.trans h_int4).trans (h_int3.trans h_int2)) (hReg_sub_img.trans (((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3))
    · exact (ha₁.sibling_interior_disjoint h1).mono
        ((((h_int5.trans h_int4).trans h_int3).trans h_int2).trans h_int1)
        (hReg_sub_img.trans ((((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3).trans hsub_h2))
  -- Also: if `u : T6.tower.Terminal` has `(decL.terminalToSigma u).1 ≠ σ_s.1`, then `terminalBoundary u` is disjoint from ALL of `r₆.surface.image`!
  have hTerm_diff5_disj_r6 : ∀ u : T6.tower.Terminal,
      (decL.terminalToSigma u).1 ≠ σ_s.1 →
      Disjoint (T6.tower.terminalBoundary u).support r₆.surface.image := by
    intro u hne5
    rw [hTerm_in_stage6 u]
    rcases hσ : decL.terminalToSigma u with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
    dsimp only [SixLevelTowerDecomp.stage6]
    have ha2' : (Tower.attach (decL.r₂ a₁) (decL.h₂ a₁)).Admissible := decL.eq₂ a₁ ▸ ha₁.sub a₁
    have ha3' : (Tower.attach (decL.r₃ a₁ a₂) (decL.h₃ a₁ a₂)).Admissible := decL.eq₃ a₁ a₂ ▸ ha2'.sub a₂
    have ha4' : (Tower.attach (decL.r₄ a₁ a₂ a₃) (decL.h₄ a₁ a₂ a₃)).Admissible := decL.eq₄ a₁ a₂ a₃ ▸ ha3'.sub a₃
    have ha5' : (Tower.attach (decL.r₅ a₁ a₂ a₃ a₄) (decL.h₅ a₁ a₂ a₃ a₄)).Admissible := decL.eq₅ a₁ a₂ a₃ a₄ ▸ ha4'.sub a₄
    have h_int5 : ((decL.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support ⊆ (decL.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport :=
      ((decL.r₆ a₁ a₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1).trans
        (subset_union_left.trans (congrArg Tower.interiorSupport (decL.eq₆ a₁ a₂ a₃ a₄ a₅) ▸ Tower.stageInterior_subset _))
    have h_int4 : (decL.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (decL.h₄ a₁ a₂ a₃ a₄).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₅ a₁ a₂ a₃ a₄) ▸ ((decL.h₅ a₁ a₂ a₃ a₄ a₅).nostrict.trans (ha5'.inside a₅))
    have h_int3 : (decL.h₄ a₁ a₂ a₃ a₄).interiorSupport ⊆ (decL.h₃ a₁ a₂ a₃).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₄ a₁ a₂ a₃) ▸ ((decL.h₄ a₁ a₂ a₃ a₄).nostrict.trans (ha4'.inside a₄))
    have h_int2 : (decL.h₃ a₁ a₂ a₃).interiorSupport ⊆ (decL.h₂ a₁ a₂).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₃ a₁ a₂) ▸ ((decL.h₃ a₁ a₂ a₃).nostrict.trans (ha3'.inside a₃))
    have h_int1 : (decL.h₂ a₁ a₂).interiorSupport ⊆ (decL.h₁ a₁).interiorSupport :=
      congrArg Tower.interiorSupport (decL.eq₂ a₁) ▸ ((decL.h₂ a₁ a₂).nostrict.trans (ha2'.inside a₂))
    by_cases h1 : a₁ = i₁
    · subst h1
      by_cases h2 : a₂ = i₂
      · subst h2
        by_cases h3 : a₃ = i₃
        · subst h3
          by_cases h4 : a₄ = i₄
          · subst h4
            have h5 : a₅ ≠ i₅ := fun he => by cases he; exact hne5 (by rw [hσ])
            exact (ha₅.sibling_interior_disjoint h5).mono h_int5 hR6_sub_h5
          · exact (ha₄.sibling_interior_disjoint h4).mono (h_int5.trans h_int4) (hR6_sub_h5.trans hsub_h5)
        · exact (ha₃.sibling_interior_disjoint h3).mono ((h_int5.trans h_int4).trans h_int3) ((hR6_sub_h5.trans hsub_h5).trans hsub_h4)
      · exact (ha₂.sibling_interior_disjoint h2).mono ((h_int5.trans h_int4).trans (h_int3.trans h_int2)) (((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3)
    · exact (ha₁.sibling_interior_disjoint h1).mono
        ((((h_int5.trans h_int4).trans h_int3).trans h_int2).trans h_int1)
        ((((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3).trans hsub_h2)
  -- `K_prot` disjointness from `r₆.regularInterior`, `r₅`, `r₄`, `r₃`, and `s`'s outlet circle
  have hKprot_disj_r345 : Disjoint K_prot (T6.Φ '' (r₅.surface.image ∪ r₄.surface.image ∪ r₃.surface.image)) := by
    refine hK_base.mono_right ?_
    rintro _ ⟨z, hz, rfl⟩
    have hzT : z ∈ T6.tower.support := by
      rcases hz with (h5 | h4) | h3
      · exact (((hR5_sub_h4 h5 |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1
      · exact ((hR4_sub_h3 h4 |> hsub_h3) |> hsub_h2) |> hsub_h1
      · exact (hR3_sub_h2 h3 |> hsub_h2) |> hsub_h1
    refine ⟨Or.inl ⟨z, Or.inl hzT, rfl⟩, ?_⟩
    rintro ⟨z', hz', hEq⟩
    obtain ⟨u, _, hu⟩ := mem_iUnion₂.mp hz'
    have hzz := T6.injective (hT_sub_W hzT) (hT_sub_W (T6.tower.outlet_subset u hu)) hEq.symm
    exact disjoint_left.mp (hTerm_disj_r345 u) (hzz ▸ hu) hz
  have hKprot_disj_r6Reg : Disjoint K_prot (T6.Φ '' (r₆.surface.parametrization '' r₆.surface.sites.regularInterior)) := by
    refine hK_base.mono_right ?_
    rintro _ ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    have hzT : r₆.surface.parametrization x ∈ T6.tower.support :=
      ((((hR6_sub_h5 (mem_image_of_mem _ hx.1.1) |> hsub_h5) |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1
    refine ⟨Or.inl ⟨_, Or.inl hzT, rfl⟩, ?_⟩
    rintro ⟨z', hz', hEq⟩
    obtain ⟨u, _, hu⟩ := mem_iUnion₂.mp hz'
    have hzz := T6.injective (hT_sub_W hzT) (hT_sub_W (T6.tower.outlet_subset u hu)) hEq.symm
    exact disjoint_left.mp (hTerm_disj_r6Reg u) (hzz ▸ hu) ⟨x, hx, rfl⟩
  -- Define `B_excl`, `K_pt`, `K_pl6_cpt`, `K_tor6_other`, `K_bdy_avoid`, and open `O_bdy`!
  let B_excl : Set M := (C1.T6 k).Φ '' ((C1.T6 k).tower.terminalBoundary t).support
  have hBexcl_cpt : IsCompact B_excl :=
    (isCompact_attachingCircle.image_of_continuousOn ((C1.T6 k).tower.terminalBoundary t).diffeoOn.cont).image_of_continuousOn
      ((C1.T6 k).smooth.continuousOn.mono (((C1.T6 k).tower.outlet_subset t).trans (subset_union_left.trans (C1.T6 k).base_sub)))
  have hBexcl_eq_Cbdy : C.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1} = B_excl :=
    p1bStep3_outletDisk_core_bdy_eq C
  have hFree_second : ∀ {f : TorusFactor}, IsFreeFactor .partiallyCapped f → f = .second := by
    intro f hf; cases f
    · exfalso; simp [IsFreeFactor] at hf
    · rfl
  -- Predicate identifying Case B2 (`k = l` and `t` on the SAME Stage-6 surface `r₆` as `s`, at handle `q`)
  let isSameR6Handle (q : ScaledDisk) : Prop :=
    ∃ o_t : r₆.Outlet,
      (⟨k, t⟩ : Σ m, (C1.T6 m).tower.Terminal) =
        ⟨l, decL.terminalToSigma.symm ⟨σ_s.1, o_t⟩⟩ ∧
      o_t.1.1.1 = q
  let K_pt : Set M :=
    ⋃ q ∈ r₆.surface.sites.sites,
      if isSameR6Handle q then
        T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.torusInclusion q '' puncturedTorus))
      else ∅
  have hTor_cpt : ∀ q ∈ r₆.surface.sites.sites,
      IsCompact (T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.torusInclusion q '' puncturedTorus))) := fun q hq => by
    have h1 : IsCompact (r₆.surface.sites.torusInclusion q '' puncturedTorus) :=
      isCompact_puncturedTorus.image_of_continuousOn ((r₆.surface.sites.diffeoOn_torusInclusion hq).cont.mono puncturedTorus_subset_chart)
    have h2 : r₆.surface.sites.torusInclusion q '' puncturedTorus ⊆ r₆.surface.sites.surface :=
      image_subset_iff.mpr fun t_p ht => r₆.surface.sites.torus_mem_surface hq t_p ht
    have h3 : IsCompact (r₆.surface.parametrization '' (r₆.surface.sites.torusInclusion q '' puncturedTorus)) :=
      h1.image_of_continuousOn (r₆.surface.embeddingOn_parametrization.cont.mono h2)
    exact h3.image_of_continuousOn (T6.smooth.continuousOn.mono ((image_mono h2).trans hR6_W))
  have hKpt_cpt : IsCompact K_pt :=
    r₆.surface.sites.finite.isCompact_biUnion fun q hq => by split_ifs; exact hTor_cpt q hq; exact isCompact_empty
  have hKpt_disj_G : Disjoint (range G.disc.disc.core) K_pt := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hK
    obtain ⟨q, hq, hqK⟩ := mem_iUnion₂.mp hK
    split_ifs at hqK with hsame
    · obtain ⟨o_t, hkt_eq, hq_eq⟩ := hsame
      have hqt_ne_qs : q ≠ o_s.1.1.1 := by
        intro heq
        have ho_eq : o_t = o_s :=
          Subtype.ext (Prod.ext (Subtype.ext (hq_eq.trans heq))
            ((hFree_second o_t.2).trans (hFree_second o_s.2).symm))
        apply hne; rw [hkt_eq, ho_eq]
        exact Sigma.ext rfl (by simp [σ_s, o_s])
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        rcases hqK with ⟨_, ⟨_, ⟨t_p, ht_p, rfl⟩, rfl⟩, hEq⟩
        exact hG_open_own u.1 hu (hcore ▸ hEq ▸
          Or.inl ⟨_, Or.inl (hR6_T (mem_image_of_mem _ (r₆.surface.sites.torus_mem_surface hq t_p ht_p))), rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : G.disc.disc.core u ∈ T6.Φ '' (r₆.surface.outgoingBoundary o_s.1).support :=
          htb_supp_s ▸ (p1bStep3_outletDisk_core_bdy_eq G) ▸ ⟨u, hu1, rfl⟩
        rw [(r₆.surface.outgoingBoundary o_s.1).image_eq_range_circle] at hmem
        rcases hmem with ⟨_, ⟨v, rfl⟩, hEq1⟩
        rw [r₆.surface.circle_outgoingBoundary o_s.1] at hEq1
        rcases hqK with ⟨_, ⟨_, ⟨t_p, ht_p, rfl⟩, rfl⟩, hEq2⟩
        have h1 := T6.injective
          (hR6_W (mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 v)).1))
          (hR6_W (mem_image_of_mem _ (r₆.surface.sites.torus_mem_surface hq t_p ht_p)))
          (hEq1.trans hEq2.symm)
        have h2 := r₆.surface.embeddingOn_parametrization.injOn
          (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 v)).1
          (r₆.surface.sites.torus_mem_surface hq t_p ht_p) h1
        have h3 := (r₆.surface.sites.torusInclusion_eq o_s.1.1.2 hq
          (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes o_s.1.2 v)))
          (puncturedTorus_subset_chart ht_p) h2).1
        exact hqt_ne_qs h3.symm
    · exact hqK
  -- Build compact `K_pl6_cpt` and `K_tor6_other` and `K_bdy_avoid`
  let K_pl6_cpt : Set M :=
    T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.planeInclusion ''
      (closedUnitDisk ∩ r₆.surface.sites.remainingPlane (ball (0 : ℂ) (3 / 4)))))
  have hPl6_cpt : IsCompact K_pl6_cpt := by
    obtain ⟨hCpt, hSub, _⟩ := p1bStep3_plBand_compact_and_sub r₆.surface.sites
    have h1 : IsCompact (r₆.surface.sites.planeInclusion '' (closedUnitDisk ∩ r₆.surface.sites.remainingPlane (ball (0 : ℂ) (3 / 4)))) :=
      hCpt.image_of_continuousOn ((r₆.surface.sites.diffeoOn_planeInclusion).cont.mono hSub)
    have h2 : r₆.surface.sites.planeInclusion '' (closedUnitDisk ∩ r₆.surface.sites.remainingPlane (ball (0 : ℂ) (3 / 4))) ⊆ r₆.surface.sites.surface :=
      image_subset_iff.mpr fun z hz => (r₆.surface.sites.planeInclusion_mem_surface_iff (hSub hz)).mpr hz.1
    exact (h1.image_of_continuousOn (r₆.surface.embeddingOn_parametrization.cont.mono h2)).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((image_mono h2).trans hR6_W))
  let K_tor6_other : Set M :=
    ⋃ q ∈ r₆.surface.sites.sites,
      if isSameR6Handle q then ∅
      else T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.torusInclusion q '' puncturedTorus))
  have hTor6_other_cpt : IsCompact K_tor6_other :=
    r₆.surface.sites.finite.isCompact_biUnion fun q hq => by split_ifs; exact isCompact_empty; exact hTor_cpt q hq
  let K_r345 : Set M := T6.Φ '' (r₅.surface.image ∪ r₄.surface.image ∪ r₃.surface.image)
  have hKr345_cpt : IsCompact K_r345 :=
    ((r₅.surface.isCompact_image.union r₄.surface.isCompact_image).union r₃.surface.isCompact_image).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((union_subset (union_subset hR5_W hR4_W) hR3_W)))
  let K_bdy_avoid : Set M := range G.disc.disc.core ∪ K_pl6_cpt ∪ K_tor6_other ∪ K_r345
  have hKbdy_cpt : IsCompact K_bdy_avoid :=
    (((isCompact_range G.disc.disc.core.continuous).union hPl6_cpt).union hTor6_other_cpt).union hKr345_cpt
  have hBexcl_disj_Kbdy : Disjoint B_excl K_bdy_avoid := by
    rw [disjoint_union_right, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · -- `B_excl` vs `range G.core`
      rw [← hBexcl_eq_Cbdy, disjoint_left]; rintro _ ⟨u, hu1, rfl⟩ ⟨y, hy⟩
      have h1 : ‖u.1‖ = 1 := hu1
      have hlt := (hCG_transv u y hy.symm).1; linarith
    · -- `B_excl` vs `K_pl6_cpt`
      by_cases hkl : k = l
      · subst hkl
        by_cases h5 : (decL.terminalToSigma t).1 = σ_s.1
        · rw [disjoint_left]; rintro _ ⟨y, hy, rfl⟩ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hEq⟩
          have hSub_src := (p1bStep3_plBand_compact_and_sub r₆.surface.sites).2.1 hz
          rw [hTerm_in_stage6 t] at hy
          rcases hσt : decL.terminalToSigma t with ⟨j_t, o_t⟩
          rw [hσt] at h5 hy; dsimp only at h5 hy
          cases h5
          change y ∈ (r₆.surface.outgoingBoundary o_t.1).support at hy
          rw [(r₆.surface.outgoingBoundary o_t.1).image_eq_range_circle] at hy
          obtain ⟨v, rfl⟩ := hy
          rw [r₆.surface.circle_outgoingBoundary o_t.1] at hEq
          have h1 := T6.injective
            (hR6_W (mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_t.1.1.2 o_t.1.2 v)).1))
            (hR6_W (mem_image_of_mem _ ((r₆.surface.sites.planeInclusion_mem_surface_iff hSub_src).mpr hz.1))) hEq.symm
          have h2 := r₆.surface.embeddingOn_parametrization.injOn
            (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_t.1.1.2 o_t.1.2 v)).1
            ((r₆.surface.sites.planeInclusion_mem_surface_iff hSub_src).mpr hz.1) h1
          exact r₆.surface.sites.planeInclusion_not_mem_axisCircles hSub_src
            (h2 ▸ r₆.surface.sites.generatingCircle_axisCircles o_t.1.1.2 o_t.1.2 v)
        · rw [disjoint_left]; rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hEq⟩
          have hz_r6 : z ∈ r₆.surface.image := by
            rcases hz with ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            exact mem_image_of_mem _ ((r₆.surface.sites.planeInclusion_mem_surface_iff
              ((p1bStep3_plBand_compact_and_sub r₆.surface.sites).2.1 hw)).mpr hw.1)
          have hyz := T6.injective (hT_sub_W (T6.tower.outlet_subset t hy)) (hR6_W hz_r6) hEq.symm
          exact disjoint_left.mp (hTerm_diff5_disj_r6 t h5) hy (hyz ▸ hz_r6)
      · exact (hC_foreign l (Ne.symm hkl)).mono (hBexcl_eq_Cbdy ▸ image_subset_range _ _)
          (by rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
              have hS := (r₆.surface.sites.planeInclusion_mem_surface_iff
                ((p1bStep3_plBand_compact_and_sub r₆.surface.sites).2.1 hz)).mpr hz.1
              exact Or.inl ⟨_, Or.inl (hR6_T (mem_image_of_mem _ hS)), rfl⟩)
    · -- `B_excl` vs `K_tor6_other`
      by_cases hkl : k = l
      · subst hkl
        rw [disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hK
        obtain ⟨q, hq, hqK⟩ := mem_iUnion₂.mp hK
        split_ifs at hqK with hsame
        · exact hqK
        · rcases hqK with ⟨_, ⟨_, ⟨t_p, ht_p, rfl⟩, rfl⟩, hEq⟩
          by_cases h5 : (decL.terminalToSigma t).1 = σ_s.1
          · rw [hTerm_in_stage6 t] at hy
            rcases hσt : decL.terminalToSigma t with ⟨j_t, o_t⟩
            rw [hσt] at h5 hy; dsimp only at h5 hy
            cases h5
            have hq_ne : o_t.1.1.1 ≠ q := fun heq => hsame ⟨o_t, by
              have ht_eq : t = decL.terminalToSigma.symm ⟨σ_s.1, o_t⟩ := by
                rw [← hσt, decL.terminalToSigma.symm_apply_apply]
              exact Sigma.ext rfl (by simpa using ht_eq), heq⟩
            change y ∈ (r₆.surface.outgoingBoundary o_t.1).support at hy
            rw [(r₆.surface.outgoingBoundary o_t.1).image_eq_range_circle] at hy
            obtain ⟨v, rfl⟩ := hy
            rw [r₆.surface.circle_outgoingBoundary o_t.1] at hEq
            have h1 := T6.injective
              (hR6_W (mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_t.1.1.2 o_t.1.2 v)).1))
              (hR6_W (mem_image_of_mem _ (r₆.surface.sites.torus_mem_surface hq t_p ht_p))) hEq.symm
            have h2 := r₆.surface.embeddingOn_parametrization.injOn
              (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_t.1.1.2 o_t.1.2 v)).1
              (r₆.surface.sites.torus_mem_surface hq t_p ht_p) h1
            exact hq_ne (r₆.surface.sites.torusInclusion_eq o_t.1.1.2 hq
              (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes o_t.1.2 v)))
              (puncturedTorus_subset_chart ht_p) h2).1
          · have hz_r6 : r₆.surface.parametrization (r₆.surface.sites.torusInclusion q t_p) ∈ r₆.surface.image :=
              mem_image_of_mem _ (r₆.surface.sites.torus_mem_surface hq t_p ht_p)
            have hyz := T6.injective (hT_sub_W (T6.tower.outlet_subset t hy)) (hR6_W hz_r6) hEq.symm
            exact disjoint_left.mp (hTerm_diff5_disj_r6 t h5) hy (hyz ▸ hz_r6)
      · refine (hC_foreign l (Ne.symm hkl)).mono (hBexcl_eq_Cbdy ▸ image_subset_range _ _) ?_
        rintro _ hK; obtain ⟨q, hq, hqK⟩ := mem_iUnion₂.mp hK
        split_ifs at hqK
        · exact hqK.elim
        · rcases hqK with ⟨_, ⟨_, ⟨t_p, ht_p, rfl⟩, rfl⟩, rfl⟩
          exact Or.inl ⟨_, Or.inl (hR6_T (mem_image_of_mem _ (r₆.surface.sites.torus_mem_surface hq t_p ht_p))), rfl⟩
    · -- `B_excl` vs `K_r345`
      by_cases hkl : k = l
      · subst hkl
        rw [disjoint_left]; rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hEq⟩
        have hz_W : z ∈ T6.W := by rcases hz with (h5 | h4) | h3; exact hR5_W h5; exact hR4_W h4; exact hR3_W h3
        have hyz := T6.injective (hT_sub_W (T6.tower.outlet_subset t hy)) hz_W hEq.symm
        exact disjoint_left.mp (hTerm_disj_r345 t) hy (hyz ▸ hz)
      · refine (hC_foreign l (Ne.symm hkl)).mono (hBexcl_eq_Cbdy ▸ image_subset_range _ _) ?_
        rintro _ ⟨z, hz, rfl⟩
        have hzT : z ∈ T6.tower.support := by
          rcases hz with (h5 | h4) | h3
          · exact (((hR5_sub_h4 h5 |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1
          · exact ((hR4_sub_h3 h4 |> hsub_h3) |> hsub_h2) |> hsub_h1
          · exact (hR3_sub_h2 h3 |> hsub_h2) |> hsub_h1
        exact Or.inl ⟨z, Or.inl hzT, rfl⟩
  -- Construct open `O_bdy ⊇ B_excl` with `Disjoint (closure O_bdy) K_bdy_avoid`!
  obtain ⟨δ_bdy, hδbdy_pos, hδbdy_sub⟩ :=
    hBexcl_cpt.exists_cthickening_subset_open hKbdy_cpt.isClosed.isOpen_compl
      (fun x hx hK => disjoint_left.mp hBexcl_disj_Kbdy hx hK)
  let O_bdy : Set M := Metric.thickening δ_bdy B_excl
  have hObdy_o : IsOpen O_bdy := Metric.isOpen_thickening
  have hBexcl_Obdy : B_excl ⊆ O_bdy := Metric.self_subset_thickening hδbdy_pos B_excl
  have hclObdy_disj : Disjoint (closure O_bdy) K_bdy_avoid :=
    disjoint_left.mpr fun _ hx hK =>
      hδbdy_sub (Metric.closure_thickening_subset_cthickening δ_bdy B_excl hx) hK
  -- **Step 0**: Boundary-targeted normal compression of `C` so `range C₀.b.map ⊆ O_bdy`!
  obtain ⟨C₀, hC0_bdy, _, hC0_cm, hC0_core⟩ :=
    p1bStep3_outletDisk_compressNormal_bdy_into_open C hObdy_o (hBexcl_eq_Cbdy ▸ hBexcl_Obdy)
  have hC0_range : range C₀.disc.disc.core = range C.disc.disc.core := by
    ext y; simp [hC0_core]
  have hC0_gen : P1BStep2GenericCap P.orient C₀.disc :=
    ⟨C₀.dp_open, C₀.transverse, C₀.no_triple, by simpa only [hC0_core] using hC_fin⟩
  -- **Step 1**: Push ALL crossings of `C₀ ∩ G` off `G` onto `r₆.surface \ (B_excl ∪ K_pt)`!
  let Ω_sub1E : Set M := Ω_room ∩ K_ptᶜ
  have hΩ1E_o : IsOpen Ω_sub1E := hΩ_open.inter hKpt_cpt.isClosed.isOpen_compl
  have hG_Ω1E : range G.disc.disc.core ⊆ Ω_sub1E := fun x hx =>
    ⟨hG_Ω hx, disjoint_left.mp hKpt_disj_G hx⟩
  let S_rest1 : Set complexTwoSpace :=
    S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪ r₅.surface.image ∪ S_sib5 ∪ S_caps6
  have hSrest1_sub : S_rest1 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      hS_out3_sub hR3_T) hS_sib3_sub) hR4_T) hS_sib4_sub) hR5_T) hS_sib5_sub) hS_caps6_sub
  have hSrest1_cpt : IsCompact S_rest1 :=
    ((((((hS_out3_cpt.union r₃.surface.isCompact_image).union hS_sib3_cpt).union
      r₄.surface.isCompact_image).union hS_sib4_cpt).union r₅.surface.isCompact_image).union
      hS_sib5_cpt).union hS_caps6_cpt
  let K_rest1 : Set M := T6.Φ '' S_rest1
  have hKrest1_cl : IsClosed K_rest1 := (hSrest1_cpt.image_of_continuousOn (hT_cont.mono hSrest1_sub)).isClosed
  let Z_1 : Set M := OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ O_bdy ∪ K_colL ∪ K_rest1
  have hclZ1_eq : closure Z_1 = OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ closure O_bdy ∪ K_colL ∪ K_rest1 := by
    dsimp only [Z_1]
    simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hK_cl.closure_eq,
      hKfor_cl.closure_eq, hKcolL_cl.closure_eq, hKrest1_cl.closure_eq]
  have hG_Krest1_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_rest1}.Finite := by
    let u1 : ClosedD2 := ⟨complexToEuc2CLE_A8 (1 : ℂ),
      mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm, norm_one])⟩
    refine (finite_singleton u1).subset fun u hu => ?_
    rcases hu with ⟨z, hz, hEq⟩
    have hu1 : ‖(u : Euc2)‖ = 1 := by
      by_contra hne1
      have hlt : ‖(u : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) hne1
      have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hG_open_own u.1 hlt (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl (hSrest1_sub hz), rfl⟩)
    let w : ℂ := complexToEuc2CLE_A8.symm u.1
    have hw1 : ‖w‖ = 1 := (complexToEuc2CLE_A8_symm_norm u.1).trans hu1
    have hw_att : (w, (0 : ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨hw1, rfl⟩
    have hcol := G_r6.collar.self_of_nhdsSet hw_att
    have h2 : complexTwoToEuc4CLE_A8 (w, 0) = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [w, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    change T6.Φ ((r₆.surface.outgoingBoundary o_s.1).chart (w, 0)) =
      G.disc.disc.extMap (complexTwoToEuc4CLE_A8 (w, 0)) at hcol
    rw [h2, G.disc.disc.extMap_eq] at hcol
    let wu : unitCircle := ⟨w, mem_unitCircleSet.mpr hw1⟩
    have hchart_eq : (r₆.surface.outgoingBoundary o_s.1).chart (w, 0) =
        r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 wu) :=
      congrFun (r₆.surface.circle_outgoingBoundary o_s.1) wu
    have hz_eq : z = r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 wu) :=
      T6.injective (hT_sub_W (hSrest1_sub hz))
        (hR6_W (mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 wu)).1))
        (hEq.trans (hcol.symm.trans (congrArg T6.Φ hchart_eq)))
    rcases hz with hrest5 | hcap6
    · exfalso
      have hmem_int : z ∈ (decL.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
        rw [hz_eq]
        exact hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸
          mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 wu)))
      exact disjoint_left.mp hS5_disj_h5 hrest5 hmem_int
    · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcap6
      have hct : z ∈ (r₆.cap p).attachingBoundary.support :=
        r₆.contact rfl hp ▸ ⟨hz_eq ▸ mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
          (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 wu)).1, hzp⟩
      rw [(r₆.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq,
        (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle] at hct
      obtain ⟨v, hv⟩ := hct
      have hEq_ov : (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).circle v =
          (r₆.surface.outgoingBoundary o_s.1).circle wu := by
        rw [hv, hz_eq, r₆.surface.circle_outgoingBoundary o_s.1]; rfl
      obtain ⟨_, h2ov⟩ := FramedSurface.outlet_overlap hEq_ov
      rw [hFree_second o_s.2] at h2ov
      have hw_eq1 : w = 1 := congrArg Subtype.val (congrArg Prod.snd h2ov).symm
      rw [mem_singleton_iff]
      apply Subtype.ext
      change u.1 = complexToEuc2CLE_A8 (1 : ℂ)
      rw [← hw_eq1]; exact (complexToEuc2CLE_A8.apply_symm_apply u.1).symm
  have hGZ1_fin : {u : ClosedD2 | G_r6.disc.disc.core u ∈ closure Z_1}.Finite := by
    rw [hclZ1_eq]
    have hsub : {u : ClosedD2 | G.disc.disc.core u ∈
        OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ closure O_bdy ∪ K_colL ∪ K_rest1} ⊆
        {u : ClosedD2 | G.disc.disc.core u ∈ K_prot} ∪ {u : ClosedD2 | G.disc.disc.core u ∈ K_rest1} := by
      intro u hu
      rcases hu with (((((hO | hK) | hF) | hOb) | hCol') | hR)
      · exact (disjoint_left.mp hG_obs (mem_range_self u) hO).elim
      · exact Or.inl hK
      · exact (disjoint_left.mp hKfor_disj_G hF (mem_range_self u)).elim
      · exact (disjoint_left.mp hclObdy_disj hOb (Or.inl (Or.inl (Or.inl (mem_range_self u))))).elim
      · exact (disjoint_left.mp hKcolL_disj_G hCol' (mem_range_self u)).elim
      · exact Or.inr hR
    exact (hK_G_fin.union hG_Krest1_fin).subset hsub
  let q_seam_s : M := T6.Φ (r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 p1bStep2_unitI))
  have hqSeam_s_in_G : q_seam_s ∈ range G.disc.disc.core := by
    have hmem : q_seam_s ∈ T6.Φ '' (T6.tower.terminalBoundary s).support := by
      rw [htb_supp_s, (r₆.surface.outgoingBoundary o_s.1).image_eq_range_circle]
      exact ⟨_, ⟨p1bStep2_unitI, (r₆.surface.circle_outgoingBoundary o_s.1).symm ▸ rfl⟩, rfl⟩
    rw [← p1bStep3_outletDisk_core_bdy_eq G] at hmem
    rcases hmem with ⟨u, _, hEq⟩; exact ⟨u, hEq⟩
  have hqSeam_s_nclZ1 : q_seam_s ∉ closure Z_1 := by
    rw [hclZ1_eq]
    have hq_W : r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR6_W (mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
        (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI)).1)
    have hq_T : r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 p1bStep2_unitI) ∈ T6.tower.support :=
      ((((hR6_sub_h5 (mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
        (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI)).1) |> hsub_h5) |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1
    rintro (((((hO | hK) | hF) | hOb) | hCol') | hR)
    · exact disjoint_left.mp hW_disj_obs ⟨_, hq_W, rfl⟩ hO
    · apply disjoint_left.mp hK_base hK
      refine ⟨Or.inl ⟨_, Or.inl hq_T, rfl⟩, ?_⟩
      rintro ⟨z', hz', hEq⟩
      obtain ⟨u, hus, hu⟩ := mem_iUnion₂.mp hz'
      have hzz := T6.injective hq_W (hT_sub_W (T6.tower.outlet_subset u hu)) hEq.symm
      have hmem_s : r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 p1bStep2_unitI) ∈
          (T6.tower.terminalBoundary s).support := by
        rw [htb_supp_s, (r₆.surface.outgoingBoundary o_s.1).image_eq_range_circle]
        exact ⟨p1bStep2_unitI, (r₆.surface.circle_outgoingBoundary o_s.1).symm ▸ rfl⟩
      exact disjoint_left.mp (p1bStep3_terminalBoundary_pw T6.admissible T6.levels T6.uncapped_nonempty hus)
        (hzz ▸ hu) hmem_s
    · exact disjoint_left.mp hKfor_disj_T6 hF (Or.inl ⟨_, Or.inl hq_T, rfl⟩)
    · exact disjoint_left.mp hclObdy_disj hOb (Or.inl (Or.inl (Or.inl hqSeam_s_in_G)))
    · exact disjoint_left.mp hKcolL_disj_G hCol' hqSeam_s_in_G
    · rcases hR with ⟨z, hz, hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest1_sub hz)) hq_W hEq
      rcases hz with hrest5 | hcap6
      · exact disjoint_left.mp hS5_disj_h5 hrest5 (hzz ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸
          mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
            (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI))))
      · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcap6
        have hct : z ∈ (r₆.cap p).attachingBoundary.support :=
          r₆.contact rfl hp ▸ ⟨hzz ▸ mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
            (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI)).1, hzp⟩
        rw [(r₆.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq,
          (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle] at hct
        obtain ⟨v, hv⟩ := hct
        have hEq_ov : (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).circle v =
            (r₆.surface.outgoingBoundary o_s.1).circle p1bStep2_unitI := by
          rw [hv, hzz, r₆.surface.circle_outgoingBoundary o_s.1]; rfl
        obtain ⟨_, h2ov⟩ := FramedSurface.outlet_overlap hEq_ov
        rw [hFree_second o_s.2] at h2ov
        have hI1 : (Complex.I : ℂ) = 1 := congrArg Subtype.val (congrArg Prod.snd h2ov).symm
        have hre := congrArg Complex.re hI1; simp at hre
  have hqSeam_s_nC0 : q_seam_s ∉ range C₀.disc.disc.core := by
    rw [hC0_range]; rintro ⟨x, hxEq⟩
    have hmem : q_seam_s ∈ T6.Φ '' (T6.tower.terminalBoundary s).support := by
      rw [htb_supp_s, (r₆.surface.outgoingBoundary o_s.1).image_eq_range_circle]
      exact ⟨_, ⟨p1bStep2_unitI, (r₆.surface.circle_outgoingBoundary o_s.1).symm ▸ rfl⟩, rfl⟩
    rw [← p1bStep3_outletDisk_core_bdy_eq G] at hmem
    rcases hmem with ⟨y, hy1, hyEq⟩
    have h1 : ‖y.1‖ = 1 := hy1
    have hlt := (hCG_transv x y (hxEq.trans hyEq.symm)).2.1
    linarith
  have hCG_nclZ1 : Disjoint (range C₀.disc.disc.core ∩ range G_r6.disc.disc.core) (closure Z_1) := by
    rw [hC0_range, hclZ1_eq, disjoint_left]
    rintro y ⟨hyC, hyG⟩ hZ
    rcases hyG with ⟨u, rfl⟩
    rcases hyC with ⟨x, hxEq⟩
    have hu_lt1 := (hCG_transv x u hxEq).2.1
    have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
      (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    rcases hZ with (((((hO | hK) | hF) | hOb) | hCol') | hR)
    · exact disjoint_left.mp hG_obs (mem_range_self u) hO
    · exact disjoint_left.mp hK_disj_CG ⟨⟨x, hxEq⟩, mem_range_self u⟩ hK
    · exact disjoint_left.mp hKfor_disj_G hF (mem_range_self u)
    · exact disjoint_left.mp hclObdy_disj hOb (Or.inl (Or.inl (Or.inl (mem_range_self u))))
    · exact disjoint_left.mp hKcolL_disj_G hCol' (mem_range_self u)
    · rcases hR with ⟨z, hz, hEq⟩
      exact hG_open_own u.1 hu_lt1 (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl (hSrest1_sub hz), rfl⟩)
  have hC0_init_r6 : Disjoint (range C₀.disc.disc.core) (T6.Φ '' r₆.surface.image \ B_excl) := by
    rw [hC0_range, disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨⟨z, hz, hEq⟩, hnB⟩
    have hB : C.disc.disc.core u ∈ T6.baseCarrier :=
      hEq ▸ Or.inl ⟨z, Or.inl (((((hR6_sub_h5 hz |> hsub_h5) |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1), rfl⟩
    by_cases hkl : k = l
    · subst hkl
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hC_open_own u.1 hu (hcore ▸ hB)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        exact hnB (hBexcl_eq_Cbdy ▸ ⟨u, hu1, rfl⟩)
    · exact disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u) hB
  obtain ⟨Φ₁, C₁, O_X1, hOX1_o, hX_OX1, hΦ₁_out, hΦ₁_Z1, hΦ₁_OX1,
      _, _, hCo₁, hCo₁_pt, hGen₁, hsi₁, hgerm₁, hDisj_G1, hGood_r6⟩ :=
    p1bStep3_clear_outletDisk_crossings_to_stage6 P.orient C₀.disc r₆.surface
      T6.openW T6.smooth T6.injective T6.regular hR6_W o_s.1 hrot_s G_r6 hG_fin
      (fun u hu hP => by
        rcases hP with ⟨z, hz, hEq⟩
        exact hG_open_own u hu (hEq ▸ Or.inl ⟨z, Or.inl (((((hR6_sub_h5 hz |> hsub_h5) |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1), rfl⟩))
      (hBexcl_Obdy.trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))
      (disjoint_left.mpr (by exact fun _ hx => hx.2)) hΩ1E_o hG_Ω1E hObdy_o hC0_bdy
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      hGZ1_fin hqSeam_s_nclZ1 hqSeam_s_nC0
      (fun hX => disjoint_left.mp hX_disj_G hX hqSeam_s_in_G)
      hX_fin hX_disj_G
      (by change {p : ClosedD2 × ClosedD2 | C₀.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite; simpa only [hC0_core] using hCG_fin)
      (fun x y hEq => by
        rw [hC0_core x] at hEq; rw [hC0_cm]; exact hCG_transv x y hEq)
      (fun x y hEq v hv => by
        rw [hC0_core x] at hEq; rw [hC0_core v, hC0_core x] at hv; exact hCG_simple_C x y hEq v hv)
      (fun x y hEq w hw => by
        rw [hC0_core x] at hEq; exact hCG_simple_G x y hEq w hw)
      hCG_nclZ1 hC0_init_r6 hC0_gen
  -- **Step 2**: Clear ALL interior crossings on `r₆.surface \ B_excl` onto `r₅.surface`!
  let S_rest2 : Set complexTwoSpace :=
    S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪ S_sib5 ∪ S_caps6
  have hSrest2_sub : S_rest2 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      hS_out3_sub hR3_T) hS_sib3_sub) hR4_T) hS_sib4_sub) hS_sib5_sub) hS_caps6_sub
  have hSrest2_cpt : IsCompact S_rest2 :=
    (((((hS_out3_cpt.union r₃.surface.isCompact_image).union hS_sib3_cpt).union
      r₄.surface.isCompact_image).union hS_sib4_cpt).union hS_sib5_cpt).union hS_caps6_cpt
  let K_rest2 : Set M := T6.Φ '' S_rest2
  have hKrest2_cl : IsClosed K_rest2 := (hSrest2_cpt.image_of_continuousOn (hT_cont.mono hSrest2_sub)).isClosed
  let Z_2 : Set M := OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest2
  have hclZ2_eq : closure Z_2 =
      OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ closure O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest2 := by
    dsimp only [Z_2]
    simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hK_cl.closure_eq,
      hKfor_cl.closure_eq, (isCompact_range G.disc.disc.core.continuous).isClosed.closure_eq,
      hKcolL_cl.closure_eq, hKrest2_cl.closure_eq]
  have hZ2_no_r6Reg_base : Disjoint (OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest2)
      (T6.Φ '' (r₆.surface.parametrization '' r₆.surface.sites.regularInterior)) := by
    rw [disjoint_union_left, disjoint_union_left, disjoint_union_left, disjoint_union_left, disjoint_union_left]
    have hReg_W : r₆.surface.parametrization '' r₆.surface.sites.regularInterior ⊆ T6.W :=
      (image_mono (by exact fun _ hx => hx.1.1)).trans hR6_W
    have hReg_T : r₆.surface.parametrization '' r₆.surface.sites.regularInterior ⊆ T6.tower.support :=
      (image_mono (by exact fun _ hx => hx.1.1)).trans (((((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3).trans hsub_h2).trans hsub_h1)
    refine ⟨⟨⟨⟨⟨hW_disj_obs.symm.mono_right (image_mono hReg_W), hKprot_disj_r6Reg⟩,
      hKfor_disj_T6.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hReg_T hz), rfl⟩)⟩, ?_⟩,
      hKcolL_disj_h1.mono_right (image_mono ((image_mono (by exact fun _ hx => hx.1.1)).trans (((((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3).trans hsub_h2))))⟩, ?_⟩
    · rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hG_open_own u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl (hReg_T hz), rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
          (p1bStep3_outletDisk_core_bdy_eq G) ▸ ⟨u, hu1, rfl⟩
        rcases hmem with ⟨y, hy, hyEq⟩
        have hyz := T6.injective (hT_sub_W (T6.tower.outlet_subset s hy)) (hReg_W hz) (hyEq.trans hEq.symm)
        exact disjoint_left.mp (hTerm_disj_r6Reg s) hy (hyz ▸ hz)
    · rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest2_sub hz)) (hReg_W hz') hEq.symm
      rcases hz with hrest | hc6
      · have h5in : z ∈ S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪ r₅.surface.image ∪ S_sib5 := by
          rcases hrest with ((((a | b) | c) | d) | e) | f
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl a)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr b)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr c))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr d)))
          · exact Or.inl (Or.inl (Or.inr e))
          · exact Or.inr f
        rcases hz' with ⟨x, hx, rfl⟩
        exact disjoint_left.mp hS5_disj_h5 h5in (hzz ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hScaps6_disj_r6Reg hc6 (hzz ▸ hz')
  have hPl_sub_r6Reg : r₆.surface.parametrization '' (r₆.surface.sites.planeInclusion ''
      (ball (0 : ℂ) 1 ∩ r₆.surface.sites.remainingPlane (closedDisk (3 / 4)))) ⊆
      r₆.surface.parametrization '' r₆.surface.sites.regularInterior := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hSub := (p1bStep3_plBand_compact_and_sub r₆.surface.sites).2
    have hz_src := hSub.1 (hSub.2 hz)
    exact ⟨_, ⟨(r₆.surface.sites.planeInclusion_mem_interior_iff hz_src).mpr (mem_ball_zero_iff.mp hz.1),
      r₆.surface.sites.planeInclusion_not_mem_axisCircles hz_src⟩, rfl⟩
  have hBexcl_disj_pl6 : Disjoint B_excl
      (T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.planeInclusion ''
        (ball (0 : ℂ) 1 ∩ r₆.surface.sites.remainingPlane (closedDisk (3 / 4)))))) :=
    hBexcl_disj_Kbdy.mono_right (by
      rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact Or.inl (Or.inl (Or.inr ⟨_, ⟨_, ⟨z, (p1bStep3_plBand_compact_and_sub r₆.surface.sites).2.2 hz, rfl⟩, rfl⟩, rfl⟩)))
  have hZ2_disj_pl6 : Disjoint (closure Z_2)
      (T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.planeInclusion ''
        (ball (0 : ℂ) 1 ∩ r₆.surface.sites.remainingPlane (closedDisk (3 / 4)))))) := by
    rw [hclZ2_eq, disjoint_left]; rintro y hy hpl
    have hpl_reg := image_mono hPl_sub_r6Reg hpl
    rcases hy with (((((hO | hK) | hF) | hOb) | hG) | hCol') | hR
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hO))))) hpl_reg
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hK))))) hpl_reg
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inl (Or.inl (Or.inr hF)))) hpl_reg
    · rcases hpl with ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact disjoint_left.mp hclObdy_disj hOb
        (Or.inl (Or.inl (Or.inr ⟨_, ⟨_, ⟨z, (p1bStep3_plBand_compact_and_sub r₆.surface.sites).2.2 hz, rfl⟩, rfl⟩, rfl⟩)))
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inl (Or.inr hG))) hpl_reg
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inr hCol')) hpl_reg
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inr hR) hpl_reg
  let q_seam_r6 : M := T6.Φ (r₅.surface.parametrization (r₅.surface.sites.generatingCircle i₅.1.1.1 i₅.1.2 p1bStep2_unitI))
  have hqSeam_r6_in_r5 : q_seam_r6 ∈ T6.Φ '' r₅.surface.image :=
    ⟨_, mem_image_of_mem _ (r₅.surface.sites.axisCircles_subset_interior
      (r₅.surface.sites.generatingCircle_axisCircles i₅.1.1.2 i₅.1.2 p1bStep2_unitI)).1, rfl⟩
  have hqSeam_r6_nB : q_seam_r6 ∉ B_excl := fun hB =>
    disjoint_left.mp hBexcl_disj_Kbdy hB (Or.inr (image_mono (subset_union_left.trans subset_union_left) hqSeam_r6_in_r5))
  have hqSeam_r6_nclZ2 : q_seam_r6 ∉ closure Z_2 := by
    rw [hclZ2_eq]
    have hq_r5 := r₅.surface.sites.axisCircles_subset_interior
      (r₅.surface.sites.generatingCircle_axisCircles i₅.1.1.2 i₅.1.2 p1bStep2_unitI)
    have hq_W : r₅.surface.parametrization (r₅.surface.sites.generatingCircle i₅.1.1.1 i₅.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR5_W (mem_image_of_mem _ hq_r5.1)
    have hq_T : r₅.surface.parametrization (r₅.surface.sites.generatingCircle i₅.1.1.1 i₅.1.2 p1bStep2_unitI) ∈ T6.tower.support :=
      (((hR5_sub_h4 (mem_image_of_mem _ hq_r5.1) |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1
    rintro ((((((hO | hK) | hF) | hOb) | hG) | hCol') | hR)
    · exact disjoint_left.mp hW_disj_obs ⟨_, hq_W, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r345 hK (image_mono (subset_union_left.trans subset_union_left) hqSeam_r6_in_r5)
    · exact disjoint_left.mp hKfor_disj_T6 hF (Or.inl ⟨_, Or.inl hq_T, rfl⟩)
    · exact disjoint_left.mp hclObdy_disj hOb (Or.inr (image_mono (subset_union_left.trans subset_union_left) hqSeam_r6_in_r5))
    · rcases hG with ⟨u, huEq⟩
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hG_open_own u.1 hu (hcore ▸ huEq ▸ Or.inl ⟨_, Or.inl hq_T, rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
          (p1bStep3_outletDisk_core_bdy_eq G) ▸ ⟨u, hu1, rfl⟩
        rcases hmem with ⟨y, hy, hyEq⟩
        have hyz := T6.injective (hT_sub_W (T6.tower.outlet_subset s hy)) hq_W (hyEq.trans huEq)
        exact disjoint_left.mp (hTerm_disj_r345 s) hy (Or.inl (Or.inl (hyz ▸ mem_image_of_mem _ hq_r5.1)))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, (((hR5_sub_h4 (mem_image_of_mem _ hq_r5.1) |> hsub_h4) |> hsub_h3) |> hsub_h2), rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest2_sub hz)) hq_W hEq
      rcases hz with (h4rest | hsib5) | hcaps6
      · exact disjoint_left.mp hS4_disj_h4 h4rest
          (hzz ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hq_r5))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hsib5
        split_ifs at hj with hji
        · have hct : z ∈ (decL.h₅ i₁ i₂ i₃ i₄ j).attachingBoundary.support :=
            ha₅.contact j ▸ ⟨r₅.body (hzz ▸ mem_image_of_mem _ hq_r5.1), hj⟩
          rw [(ha₅.entry j).framedCircle_image_eq] at hct
          exact p1bStep2_generatingCircle_I_not_mem_other_outlet r₅.surface (fun h => hji (Subtype.ext h.symm)) (hzz ▸ hct)
        · exact hj
      · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcaps6
        have h1 : z ∈ r₆.interiorSupport := r₆.caps rfl hp hzp
        have h3 : z ∈ (decL.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
          congrArg Tower.interiorSupport (decL.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stageInterior_subset _ h1
        exact disjoint_left.mp (ha₅.interior_disjoint i₅) h3 (r₅.body (hzz ▸ mem_image_of_mem _ hq_r5.1))
  have hTor_ok_r6 : ∀ q ∈ r₆.surface.sites.sites, ∀ t_p ∈ puncturedTorus,
      T6.Φ (r₆.surface.parametrization (r₆.surface.sites.torusInclusion q t_p)) ∉ K_pt →
      Disjoint B_excl (T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.torusInclusion q ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) ∧
      Disjoint (closure Z_2) (T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.torusInclusion q ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := by
    intro q hq t_p ht_p hnotK
    have hnsame : ¬ isSameR6Handle q := fun hsame =>
      hnotK (mem_iUnion₂.mpr ⟨q, hq, by simp only [hsame, ↓reduceIte]; exact ⟨_, ⟨_, ⟨t_p, ht_p, rfl⟩, rfl⟩, rfl⟩⟩)
    have hSub_k : T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.torusInclusion q ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2))))) ⊆
        K_pl6_cpt ∪ K_tor6_other := by
      rintro _ ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      have hsrc := (p1bStep3_openUnitSquare_sub_torusChartSource hw).1
      rcases p1bStep3_torusChartSource_sub_pt_union_pl r₆.surface.sites hq ⟨torusParam w, hsrc, rfl⟩ with hpt | hpl
      · exact Or.inr (mem_iUnion₂.mpr ⟨q, hq, by simp only [hnsame, ↓reduceIte]; exact ⟨_, ⟨_, hpt, rfl⟩, rfl⟩⟩)
      · exact Or.inl ⟨_, ⟨_, hpl, rfl⟩, rfl⟩
    have hSub_reg : T6.Φ '' (r₆.surface.parametrization '' (r₆.surface.sites.torusInclusion q ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2))))) ⊆
        T6.Φ '' (r₆.surface.parametrization '' r₆.surface.sites.regularInterior) := by
      rintro _ ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨hsrc, hnax⟩ := p1bStep3_openUnitSquare_sub_torusChartSource hw
      exact ⟨_, ⟨_, ⟨r₆.surface.sites.torusInclusion_mem_interior hq hsrc,
        fun h => hnax ((r₆.surface.sites.torusInclusion_axisCircles hq hsrc).mp h)⟩, rfl⟩, rfl⟩
    refine ⟨hBexcl_disj_Kbdy.mono_right (hSub_k.trans fun _ hx => by rcases hx with h | h; exact Or.inl (Or.inl (Or.inr h)); exact Or.inl (Or.inr h)), ?_⟩
    rw [hclZ2_eq, disjoint_left]; rintro y hy htor
    rcases hy with (((((hO | hK) | hF) | hOb) | hG) | hCol') | hR
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hO))))) (hSub_reg htor)
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hK))))) (hSub_reg htor)
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inl (Or.inl (Or.inr hF)))) (hSub_reg htor)
    · exact disjoint_left.mp hclObdy_disj hOb (by rcases hSub_k htor with h | h; exact Or.inl (Or.inl (Or.inr h)); exact Or.inl (Or.inr h))
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inl (Or.inr hG))) (hSub_reg htor)
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inl (Or.inr hCol')) (hSub_reg htor)
    · exact disjoint_left.mp hZ2_no_r6Reg_base (Or.inr hR) (hSub_reg htor)
  -- `C₁` is initially disjoint from `r₅.surface.image` (since `T6.Φ '' r₅.surface.image ⊆ K_rest1 ⊆ Z_1`!)
  have hC1_disj_r5 : Disjoint (range C₁.disc.core) (T6.Φ '' r₅.surface.image) := by
    rw [hCo₁, disjoint_left]; rintro _ ⟨y, hyC0, rfl⟩ hR5
    have hfix := hΦ₁_Z1 _ (Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inr hz))) hR5))
    have hyR5 : y ∈ T6.Φ '' r₅.surface.image := Φ₁.injective hfix.symm ▸ hR5
    rw [hC0_range] at hyC0; rcases hyC0 with ⟨u, rfl⟩
    by_cases hkl : k = l
    · subst hkl
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        rcases hyR5 with ⟨z, hz, hEq⟩
        exact hC_open_own u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl ((((hR5_sub_h4 hz |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1), rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        exact disjoint_left.mp hBexcl_disj_Kbdy (hBexcl_eq_Cbdy ▸ ⟨u, hu1, rfl⟩)
          (Or.inr (image_mono (subset_union_left.trans subset_union_left) hyR5))
    · rcases hyR5 with ⟨z, hz, hEq⟩
      exact disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
        (hEq ▸ Or.inl ⟨z, Or.inl ((((hR5_sub_h4 hz |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1), rfl⟩)
  obtain ⟨Φ₂, C_5, O_X2, hOX2_o, hX_OX2, hΦ₂_out, hΦ₂_Z2, hΦ₂_OX2,
      _, _, hCo₂, hCo₂_pt, hGen₂, hsi₂, hgerm₂, hDisj_r6_sdiff, hGood_r5⟩ :=
    p1bStep3_clear_stage6_sdiff_to_stage5 P.orient C₁ r₅.surface r₆.surface
      T6.openW T6.smooth T6.injective T6.regular hR5_W hR6_W hR56_inter i₅.1 hR56_germ
      hBexcl_cpt.isClosed hBexcl_disj_pl6 hqSeam_r6_nB
      hΩ_open ((image_mono hR6_W).trans hW_Ω) hObdy_o hC0_bdy
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
      hZ2_disj_pl6 hqSeam_r6_nclZ2 hTor_ok_r6 hX_fin
      (hX_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hR6_T hz), rfl⟩))
      hGen₁ hGood_r6 (p1bStep2_goodSurfaceHits_of_disjoint P.orient hC1_disj_r5)
  -- **Step 3**: Clear `r₅ → r₄` via compiled `p1bStep2_clear_childSurface_to_parent`!
  let S_rest3 : Set complexTwoSpace :=
    S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ S_sib4 ∪ S_sib5 ∪ r₆.surface.image ∪ S_caps6
  have hSrest3_sub : S_rest3 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      hS_out3_sub hR3_T) hS_sib3_sub) hS_sib4_sub) hS_sib5_sub) hR6_T) hS_caps6_sub
  have hSrest3_cpt : IsCompact S_rest3 :=
    (((((hS_out3_cpt.union r₃.surface.isCompact_image).union hS_sib3_cpt).union
      hS_sib4_cpt).union hS_sib5_cpt).union r₆.surface.isCompact_image).union hS_caps6_cpt
  let K_rest3 : Set M := T6.Φ '' S_rest3
  have hKrest3_cl : IsClosed K_rest3 := (hSrest3_cpt.image_of_continuousOn (hT_cont.mono hSrest3_sub)).isClosed
  let Z_3 : Set M := OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest3
  have hclZ3_eq : closure Z_3 =
      OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ closure O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest3 := by
    dsimp only [Z_3]
    simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hK_cl.closure_eq,
      hKfor_cl.closure_eq, (isCompact_range G.disc.disc.core.continuous).isClosed.closure_eq,
      hKcolL_cl.closure_eq, hKrest3_cl.closure_eq]
  have hZ3_disj_r5Reg : Disjoint (closure Z_3)
      (T6.Φ '' (r₅.surface.parametrization '' r₅.surface.sites.regularInterior)) := by
    rw [hclZ3_eq, disjoint_left]; rintro y hy ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx_img : r₅.surface.parametrization x ∈ r₅.surface.image := mem_image_of_mem _ hx.1.1
    have hx_T : r₅.surface.parametrization x ∈ T6.tower.support :=
      (((hR5_sub_h4 hx_img |> hsub_h4) |> hsub_h3) |> hsub_h2) |> hsub_h1
    rcases hy with (((((hO | hK) | hF) | hOb) | hG) | hCol') | hR
    · exact disjoint_left.mp hW_disj_obs ⟨_, hR5_W hx_img, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r345 hK (Or.inl (Or.inl hx_img) |> mem_image_of_mem T6.Φ)
    · exact disjoint_left.mp hKfor_disj_T6 hF (Or.inl ⟨_, Or.inl hx_T, rfl⟩)
    · exact disjoint_left.mp hclObdy_disj hOb (Or.inr (mem_image_of_mem T6.Φ (Or.inl (Or.inl hx_img))))
    · rcases hG with ⟨u, huEq⟩
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hG_open_own u.1 hu (hcore ▸ huEq ▸ Or.inl ⟨_, Or.inl hx_T, rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
          (p1bStep3_outletDisk_core_bdy_eq G) ▸ ⟨u, hu1, rfl⟩
        rcases hmem with ⟨z, hz, hzEq⟩
        have hzx := T6.injective (hT_sub_W (T6.tower.outlet_subset s hz)) (hR5_W hx_img) (hzEq.trans huEq)
        exact disjoint_left.mp (hTerm_disj_r345 s) hz (Or.inl (Or.inl (hzx ▸ hx_img)))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, (((hR5_sub_h4 hx_img |> hsub_h4) |> hsub_h3) |> hsub_h2), rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzx := T6.injective (hT_sub_W (hSrest3_sub hz)) (hR5_W hx_img) hEq
      rcases hz with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · exact disjoint_left.mp hS4_disj_h4 (Or.inl (Or.inl (Or.inl (Or.inl h0))))
          (hzx ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS4_disj_h4 (Or.inl (Or.inl (Or.inl (Or.inr h1))))
          (hzx ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS4_disj_h4 (Or.inl (Or.inl (Or.inr h2)))
          (hzx ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS4_disj_h4 (Or.inr h3)
          (hzx ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hHigher5_disj_r5Reg (Or.inl (Or.inl h4)) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher5_disj_r5Reg (Or.inl (Or.inr h5)) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher5_disj_r5Reg (Or.inr h6) (hzx ▸ ⟨x, hx, rfl⟩)
  let q_seam_r5 : M := T6.Φ (r₄.surface.parametrization (r₄.surface.sites.generatingCircle i₄.1.1.1 i₄.1.2 p1bStep2_unitI))
  have hqSeam_r5_nclZ3 : q_seam_r5 ∉ closure Z_3 := by
    rw [hclZ3_eq]
    have hq_r4 := r₄.surface.sites.axisCircles_subset_interior
      (r₄.surface.sites.generatingCircle_axisCircles i₄.1.1.2 i₄.1.2 p1bStep2_unitI)
    have hq_W : r₄.surface.parametrization (r₄.surface.sites.generatingCircle i₄.1.1.1 i₄.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR4_W (mem_image_of_mem _ hq_r4.1)
    have hq_T : r₄.surface.parametrization (r₄.surface.sites.generatingCircle i₄.1.1.1 i₄.1.2 p1bStep2_unitI) ∈ T6.tower.support :=
      ((hR4_sub_h3 (mem_image_of_mem _ hq_r4.1) |> hsub_h3) |> hsub_h2) |> hsub_h1
    rintro ((((((hO | hK) | hF) | hOb) | hG) | hCol') | hR)
    · exact disjoint_left.mp hW_disj_obs ⟨_, hq_W, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r345 hK ⟨_, Or.inl (Or.inr (mem_image_of_mem _ hq_r4.1)), rfl⟩
    · exact disjoint_left.mp hKfor_disj_T6 hF (Or.inl ⟨_, Or.inl hq_T, rfl⟩)
    · exact disjoint_left.mp hclObdy_disj hOb (Or.inr ⟨_, Or.inl (Or.inr (mem_image_of_mem _ hq_r4.1)), rfl⟩)
    · rcases hG with ⟨u, huEq⟩
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hG_open_own u.1 hu (hcore ▸ huEq ▸ Or.inl ⟨_, Or.inl hq_T, rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
          (p1bStep3_outletDisk_core_bdy_eq G) ▸ ⟨u, hu1, rfl⟩
        rcases hmem with ⟨y, hy, hyEq⟩
        have hyz := T6.injective (hT_sub_W (T6.tower.outlet_subset s hy)) hq_W (hyEq.trans huEq)
        exact disjoint_left.mp (hTerm_disj_r345 s) hy (Or.inl (Or.inr (hyz ▸ mem_image_of_mem _ hq_r4.1)))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, ((hR4_sub_h3 (mem_image_of_mem _ hq_r4.1) |> hsub_h3) |> hsub_h2), rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest3_sub hz)) hq_W hEq
      rcases hz with (((h3rest | hsib4) | hsib5) | hr6) | hcaps6
      · exact disjoint_left.mp hS3_disj_h3 h3rest
          (hzz ▸ hR4_int_sub_h3 (r₄.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hq_r4))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hsib4
        split_ifs at hj with hji
        · have hct : z ∈ (decL.h₄ i₁ i₂ i₃ j).attachingBoundary.support :=
            ha₄.contact j ▸ ⟨r₄.body (hzz ▸ mem_image_of_mem _ hq_r4.1), hj⟩
          rw [(ha₄.entry j).framedCircle_image_eq] at hct
          exact p1bStep2_generatingCircle_I_not_mem_other_outlet r₄.surface (fun h => hji (Subtype.ext h.symm)) (hzz ▸ hct)
        · exact hj
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hsib5
        split_ifs at hj with hji
        · exact disjoint_left.mp (ha₄.interior_disjoint i₄)
            (congrArg Tower.interiorSupport (decL.eq₅ i₁ i₂ i₃ i₄) ▸ ha₅.inside j hj)
            (r₄.body (hzz ▸ mem_image_of_mem _ hq_r4.1))
        · exact hj
      · exact disjoint_left.mp (ha₄.interior_disjoint i₄)
          (congrArg Tower.interiorSupport (decL.eq₅ i₁ i₂ i₃ i₄) ▸ ha₅.inside i₅ (hR6_sub_h5 hr6))
          (r₄.body (hzz ▸ mem_image_of_mem _ hq_r4.1))
      · exact disjoint_left.mp (ha₄.interior_disjoint i₄)
          (congrArg Tower.interiorSupport (decL.eq₅ i₁ i₂ i₃ i₄) ▸ ha₅.inside i₅
            (show z ∈ (decL.h₅ i₁ i₂ i₃ i₄ i₅).support by rw [hS_h5_eq]; exact Or.inr hcaps6))
          (r₄.body (hzz ▸ mem_image_of_mem _ hq_r4.1))
  -- `C_5` is disjoint from `r₄.surface.image` and `r₃.surface.image` (both were in `Z_1` and `Z_2`!)
  have hC5_disj_r34 : Disjoint (range C_5.disc.core) (T6.Φ '' (r₄.surface.image ∪ r₃.surface.image)) := by
    rw [hCo₂, hCo₁, disjoint_left]; rintro _ ⟨_, ⟨y, hyC0, rfl⟩, rfl⟩ hR34
    have hZ2_mem : Φ₂ (Φ₁ y) ∈ Z_2 := Or.inr (by
      rcases hR34 with ⟨z, hz | hz, hEq⟩
      · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inr hz))), hEq⟩
      · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz))))), hEq⟩)
    have hZ1_mem : Φ₂ (Φ₁ y) ∈ Z_1 := Or.inr (by
      rcases hR34 with ⟨z, hz | hz, hEq⟩
      · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))), hEq⟩
      · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))))), hEq⟩)
    have hy_eq : y = Φ₂ (Φ₁ y) :=
      Φ₁.injective ((Φ₂.injective (hΦ₂_Z2 _ hZ2_mem).symm).trans (hΦ₁_Z1 _ hZ1_mem).symm)
    have hyR34 : y ∈ T6.Φ '' (r₄.surface.image ∪ r₃.surface.image) := hy_eq.symm ▸ hR34
    rw [hC0_range] at hyC0; rcases hyC0 with ⟨u, rfl⟩
    by_cases hkl : k = l
    · subst hkl
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        rcases hyR34 with ⟨z, h4 | h3, hEq⟩
        · exact hC_open_own u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl (((hR4_sub_h3 h4 |> hsub_h3) |> hsub_h2) |> hsub_h1), rfl⟩)
        · exact hC_open_own u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl ((hR3_sub_h2 h3 |> hsub_h2) |> hsub_h1), rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        rcases hyR34 with ⟨z, h4 | h3, hEq⟩
        · exact disjoint_left.mp hBexcl_disj_Kbdy (hBexcl_eq_Cbdy ▸ ⟨u, hu1, rfl⟩) (Or.inr ⟨z, Or.inl (Or.inr h4), hEq⟩)
        · exact disjoint_left.mp hBexcl_disj_Kbdy (hBexcl_eq_Cbdy ▸ ⟨u, hu1, rfl⟩) (Or.inr ⟨z, Or.inr h3, hEq⟩)
    · rcases hyR34 with ⟨z, h4 | h3, hEq⟩
      · exact disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
          (hEq ▸ Or.inl ⟨z, Or.inl (((hR4_sub_h3 h4 |> hsub_h3) |> hsub_h2) |> hsub_h1), rfl⟩)
      · exact disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
          (hEq ▸ Or.inl ⟨z, Or.inl ((hR3_sub_h2 h3 |> hsub_h2) |> hsub_h1), rfl⟩)
  obtain ⟨Φ₃, C_4, O_X3, _, hOX3_o, hX_OX3, hΦ₃_out, hΦ₃_Z3, hΦ₃_OX3,
      _, _, hCo₃, hCo₃_pt, hGen₃, hsi₃, hgerm₃, hDisj_r5, hGood_r4, _, _, _, _⟩ :=
    p1bStep2_clear_childSurface_to_parent P.orient C_5 r₄.surface r₅.surface
      T6.openW T6.smooth T6.injective T6.regular hR4_W hR5_W hR45_inter i₄.1 hR45_germ
      hΩ_open ((image_mono hR5_W).trans hW_Ω) hObdy_o hC0_bdy
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
      hZ3_disj_r5Reg hqSeam_r5_nclZ3 hX_fin
      (hX_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hR5_T hz), rfl⟩))
      hGen₂ hGood_r5 (p1bStep2_goodSurfaceHits_of_disjoint P.orient
        (hC5_disj_r34.mono_right (image_mono subset_union_left)))
  -- **Step 4**: Clear `r₄ → r₃` via compiled `p1bStep2_clear_childSurface_to_parent`!
  let S_rest4 : Set complexTwoSpace :=
    S_out3 ∪ S_sib3 ∪ S_sib4 ∪ r₅.surface.image ∪ S_sib5 ∪ r₆.surface.image ∪ S_caps6
  have hSrest4_sub : S_rest4 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      hS_out3_sub hS_sib3_sub) hS_sib4_sub) hR5_T) hS_sib5_sub) hR6_T) hS_caps6_sub
  have hSrest4_cpt : IsCompact S_rest4 :=
    (((((hS_out3_cpt.union hS_sib3_cpt).union hS_sib4_cpt).union
      r₅.surface.isCompact_image).union hS_sib5_cpt).union r₆.surface.isCompact_image).union hS_caps6_cpt
  let K_rest4 : Set M := T6.Φ '' S_rest4
  have hKrest4_cl : IsClosed K_rest4 := (hSrest4_cpt.image_of_continuousOn (hT_cont.mono hSrest4_sub)).isClosed
  let Z_4 : Set M := OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest4
  have hclZ4_eq : closure Z_4 =
      OG.obstacleWExt ∪ K_prot ∪ K_foreign_l ∪ closure O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest4 := by
    dsimp only [Z_4]
    simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hK_cl.closure_eq,
      hKfor_cl.closure_eq, (isCompact_range G.disc.disc.core.continuous).isClosed.closure_eq,
      hKcolL_cl.closure_eq, hKrest4_cl.closure_eq]
  have hZ4_disj_r4Reg : Disjoint (closure Z_4)
      (T6.Φ '' (r₄.surface.parametrization '' r₄.surface.sites.regularInterior)) := by
    rw [hclZ4_eq, disjoint_left]; rintro y hy ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx_img : r₄.surface.parametrization x ∈ r₄.surface.image := mem_image_of_mem _ hx.1.1
    have hx_T : r₄.surface.parametrization x ∈ T6.tower.support :=
      ((hR4_sub_h3 hx_img |> hsub_h3) |> hsub_h2) |> hsub_h1
    rcases hy with (((((hO | hK) | hF) | hOb) | hG) | hCol') | hR
    · exact disjoint_left.mp hW_disj_obs ⟨_, hR4_W hx_img, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r345 hK ⟨_, Or.inl (Or.inr hx_img), rfl⟩
    · exact disjoint_left.mp hKfor_disj_T6 hF (Or.inl ⟨_, Or.inl hx_T, rfl⟩)
    · exact disjoint_left.mp hclObdy_disj hOb (Or.inr ⟨_, Or.inl (Or.inr hx_img), rfl⟩)
    · rcases hG with ⟨u, huEq⟩
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hG_open_own u.1 hu (hcore ▸ huEq ▸ Or.inl ⟨_, Or.inl hx_T, rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
          (p1bStep3_outletDisk_core_bdy_eq G) ▸ ⟨u, hu1, rfl⟩
        rcases hmem with ⟨z, hz, hzEq⟩
        have hzx := T6.injective (hT_sub_W (T6.tower.outlet_subset s hz)) (hR4_W hx_img) (hzEq.trans huEq)
        exact disjoint_left.mp (hTerm_disj_r345 s) hz (Or.inl (Or.inr (hzx ▸ hx_img)))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, ((hR4_sub_h3 hx_img |> hsub_h3) |> hsub_h2), rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzx := T6.injective (hT_sub_W (hSrest4_sub hz)) (hR4_W hx_img) hEq
      rcases hz with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · exact disjoint_left.mp hS3_disj_h3 (Or.inl (Or.inl h0))
          (hzx ▸ hR4_int_sub_h3 (r₄.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS3_disj_h3 (Or.inr h1)
          (hzx ▸ hR4_int_sub_h3 (r₄.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inl (Or.inl (Or.inl (Or.inl h2)))) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inl (Or.inl (Or.inl (Or.inr h3)))) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inl (Or.inl (Or.inr h4))) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inl (Or.inr h5)) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inr h6) (hzx ▸ ⟨x, hx, rfl⟩)
  let q_seam_r4 : M := T6.Φ (r₃.surface.parametrization (r₃.surface.sites.generatingCircle i₃.1.1.1 i₃.1.2 p1bStep2_unitI))
  have hqSeam_r4_nclZ4 : q_seam_r4 ∉ closure Z_4 := by
    rw [hclZ4_eq]
    have hq_r3 := r₃.surface.sites.axisCircles_subset_interior
      (r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 p1bStep2_unitI)
    have hq_W : r₃.surface.parametrization (r₃.surface.sites.generatingCircle i₃.1.1.1 i₃.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR3_W (mem_image_of_mem _ hq_r3.1)
    have hq_T : r₃.surface.parametrization (r₃.surface.sites.generatingCircle i₃.1.1.1 i₃.1.2 p1bStep2_unitI) ∈ T6.tower.support :=
      (hR3_sub_h2 (mem_image_of_mem _ hq_r3.1) |> hsub_h2) |> hsub_h1
    rintro ((((((hO | hK) | hF) | hOb) | hG) | hCol') | hR)
    · exact disjoint_left.mp hW_disj_obs ⟨_, hq_W, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r345 hK ⟨_, Or.inr (mem_image_of_mem _ hq_r3.1), rfl⟩
    · exact disjoint_left.mp hKfor_disj_T6 hF (Or.inl ⟨_, Or.inl hq_T, rfl⟩)
    · exact disjoint_left.mp hclObdy_disj hOb (Or.inr ⟨_, Or.inr (mem_image_of_mem _ hq_r3.1), rfl⟩)
    · rcases hG with ⟨u, huEq⟩
      by_cases hu : ‖(u : Euc2)‖ < 1
      · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
          (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact hG_open_own u.1 hu (hcore ▸ huEq ▸ Or.inl ⟨_, Or.inl hq_T, rfl⟩)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hmem : G.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary s).support :=
          (p1bStep3_outletDisk_core_bdy_eq G) ▸ ⟨u, hu1, rfl⟩
        rcases hmem with ⟨y, hy, hyEq⟩
        have hyz := T6.injective (hT_sub_W (T6.tower.outlet_subset s hy)) hq_W (hyEq.trans huEq)
        exact disjoint_left.mp (hTerm_disj_r345 s) hy (Or.inr (hyz ▸ mem_image_of_mem _ hq_r3.1))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, (hR3_sub_h2 (mem_image_of_mem _ hq_r3.1) |> hsub_h2), rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest4_sub hz)) hq_W hEq
      rcases hz with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · exact disjoint_left.mp hSout3_disj_h2 h0
          (hzz ▸ hR3_int_sub_h2 (r₃.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hq_r3))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h1
        split_ifs at hj with hji
        · have hct : z ∈ (decL.h₃ i₁ i₂ j).attachingBoundary.support :=
            ha₃.contact j ▸ ⟨r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1), hj⟩
          rw [(ha₃.entry j).framedCircle_image_eq] at hct
          exact p1bStep2_generatingCircle_I_not_mem_other_outlet r₃.surface (fun h => hji (Subtype.ext h.symm)) (hzz ▸ hct)
        · exact hj
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h2
        split_ifs at hj with hji
        · exact disjoint_left.mp (ha₃.interior_disjoint i₃)
            (congrArg Tower.interiorSupport (decL.eq₄ i₁ i₂ i₃) ▸ ha₄.inside j hj)
            (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
        · exact hj
      · exact disjoint_left.mp (ha₃.interior_disjoint i₃)
          (congrArg Tower.interiorSupport (decL.eq₄ i₁ i₂ i₃) ▸ ha₄.inside i₄ (hR5_sub_h4 h3))
          (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h4
        split_ifs at hj with hji
        · exact disjoint_left.mp (ha₃.interior_disjoint i₃)
            (congrArg Tower.interiorSupport (decL.eq₄ i₁ i₂ i₃) ▸ ha₄.inside i₄
              (congrArg Tower.support (decL.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.child_subset _ j hj))
            (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
        · exact hj
      · exact disjoint_left.mp (ha₃.interior_disjoint i₃)
          (congrArg Tower.interiorSupport (decL.eq₄ i₁ i₂ i₃) ▸ ha₄.inside i₄ (hsub_h5 (hR6_sub_h5 h5)))
          (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
      · exact disjoint_left.mp (ha₃.interior_disjoint i₃)
          (congrArg Tower.interiorSupport (decL.eq₄ i₁ i₂ i₃) ▸ ha₄.inside i₄
            (hsub_h5 (show z ∈ (decL.h₅ i₁ i₂ i₃ i₄ i₅).support by rw [hS_h5_eq]; exact Or.inr h6)))
          (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
  have hC4_disj_r3 : Disjoint (range C_4.disc.core) (T6.Φ '' r₃.surface.image) := by
    rw [hCo₃, disjoint_left]; rintro _ ⟨y, hyC5, rfl⟩ hR3
    have hZ3_mem : Φ₃ y ∈ Z_3 := Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))))) hR3)
    have hyR3 : y ∈ T6.Φ '' r₃.surface.image := Φ₃.injective (hΦ₃_Z3 _ hZ3_mem).symm ▸ hR3
    exact disjoint_left.mp (hC5_disj_r34.mono_right (image_mono subset_union_right)) hyC5 hyR3
  obtain ⟨Φ₄, C₂_cap, O_X4, _, hOX4_o, hX_OX4, hΦ₄_out, hΦ₄_Z4, hΦ₄_OX4,
      _, _, hCo₄, hCo₄_pt, hGen₄, hsi₄, hgerm₄, hDisj_r4, hGood_r3, _, _, _, _⟩ :=
    p1bStep2_clear_childSurface_to_parent P.orient C_4 r₃.surface r₄.surface
      T6.openW T6.smooth T6.injective T6.regular hR3_W hR4_W hR34_inter i₃.1 hR34_germ
      hΩ_open ((image_mono hR4_W).trans hW_Ω) hObdy_o hC0_bdy
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
      hZ4_disj_r4Reg hqSeam_r4_nclZ4 hX_fin
      (hX_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hR4_T hz), rfl⟩))
      hGen₃ hGood_r4 (p1bStep2_goodSurfaceHits_of_disjoint P.orient hC4_disj_r3)
  -- **Step 5**: Compose `Φ_all := ((Φ₁.trans Φ₂).trans Φ₃).trans Φ₄`, package `C₂`, and verify ALL 13 invariants!
  let Φ_all : SmoothDiffeo4D M := ((Φ₁.trans Φ₂).trans Φ₃).trans Φ₄
  let O_X : Set M := O_X1 ∩ O_X2 ∩ O_X3 ∩ O_X4
  have hOX_o : IsOpen O_X := ((hOX1_o.inter hOX2_o).inter hOX3_o).inter hOX4_o
  have hX_OX : X_keep ⊆ O_X :=
    subset_inter (subset_inter (subset_inter hX_OX1 (subset_union_left.trans hX_OX2))
      (subset_union_left.trans hX_OX3)) (subset_union_left.trans hX_OX4)
  have hΦ_out : ∀ x ∉ Ω_room, Φ_all x = x := fun x hx => by
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_out x (fun h => hx h.1), hΦ₂_out x hx, hΦ₃_out x hx, hΦ₄_out x hx]
  have hΦ_OX : ∀ x ∈ O_X, Φ_all x = x := fun x hx => by
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_OX1 x hx.1.1.1, hΦ₂_OX2 x hx.1.1.2, hΦ₃_OX3 x hx.1.2, hΦ₄_OX4 x hx.2]
  have hΦ_Kprot : ∀ x ∈ K_prot, Φ_all x = x := fun x hx => by
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_Z1 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
      hΦ₂_Z2 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))),
      hΦ₃_Z3 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))),
      hΦ₄_Z4 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))]
  have hΦ_obs : ∀ x ∈ OG.obstacleWExt, Φ_all x = x := fun x hx => by
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_Z1 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
      hΦ₂_Z2 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))),
      hΦ₃_Z3 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))),
      hΦ₄_Z4 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))))]
  have hΦ_for : ∀ x ∈ K_foreign_l, Φ_all x = x := fun x hx => by
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_Z1 x (Or.inl (Or.inl (Or.inl (Or.inr hx)))),
      hΦ₂_Z2 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
      hΦ₃_Z3 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
      hΦ₄_Z4 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))]
  have hΦ_Obdy : ∀ x ∈ O_bdy, Φ_all x = x := fun x hx => by
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_Z1 x (Or.inl (Or.inl (Or.inr hx))),
      hΦ₂_Z2 x (Or.inl (Or.inl (Or.inl (Or.inr hx)))),
      hΦ₃_Z3 x (Or.inl (Or.inl (Or.inl (Or.inr hx)))),
      hΦ₄_Z4 x (Or.inl (Or.inl (Or.inl (Or.inr hx))))]
  have hΦ_colL : ∀ x ∈ K_colL, Φ_all x = x := fun x hx => by
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_Z1 x (Or.inl (Or.inr hx)),
      hΦ₂_Z2 x (Or.inl (Or.inr hx)),
      hΦ₃_Z3 x (Or.inl (Or.inr hx)),
      hΦ₄_Z4 x (Or.inl (Or.inr hx))]
  have hΦ_alwaysRest : ∀ x ∈ T6.Φ '' (S_out3 ∪ S_sib3 ∪ S_sib4 ∪ S_sib5 ∪ S_caps6), Φ_all x = x := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : z ∈ S_rest1 := by
      rcases hz with (((h | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have h2 : z ∈ S_rest2 := by
      rcases hz with (((h | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have h3 : z ∈ S_rest3 := by
      rcases hz with (((h | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
    have h4 : z ∈ S_rest4 := by
      rcases hz with (((h | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ (T6.Φ z)))) = T6.Φ z
    rw [hΦ₁_Z1 _ (Or.inr ⟨z, h1, rfl⟩), hΦ₂_Z2 _ (Or.inr ⟨z, h2, rfl⟩),
      hΦ₃_Z3 _ (Or.inr ⟨z, h3, rfl⟩), hΦ₄_Z4 _ (Or.inr ⟨z, h4, rfl⟩)]
  have hCo_all_pt : ∀ u : Euc2, discCoreMap4D C₂_cap.disc u = Φ_all (discCoreMap4D C.disc.disc u) := fun u => by
    change discCoreMap4D C₂_cap.disc u = Φ₄ (Φ₃ (Φ₂ (Φ₁ (discCoreMap4D C.disc.disc u))))
    rw [hCo₄_pt u, hCo₃_pt u, hCo₂_pt u, hCo₁_pt u, hC0_cm]
  have hC₂_core_pt : ∀ u : ClosedD2, C₂_cap.disc.core u = Φ_all (C.disc.disc.core u) := fun u => by
    rw [← discCoreMap4D_eq_core C₂_cap.disc u, hCo_all_pt u.1, discCoreMap4D_eq_core C.disc.disc u]
  have hC₂_range : range C₂_cap.disc.core = Φ_all '' range C.disc.disc.core := by
    ext y; constructor
    · rintro ⟨u, rfl⟩; exact ⟨C.disc.disc.core u, mem_range_self u, (hC₂_core_pt u).symm⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, hC₂_core_pt u⟩
  -- Wrap `C₂_cap` back into `SwarmLevel4OutletDisk`!
  let C₂ : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t) := {
    b := C₀.b
    disc := C₂_cap
    dp_open := hGen₄.dp_open
    transverse := hGen₄.transverse
    no_triple := hGen₄.no_triple
    balanced := hsi₄.trans (hsi₃.trans (hsi₂.trans (hsi₁.trans C₀.balanced)))
    collar := C₀.collar.trans (hgerm₁.symm.trans (hgerm₂.symm.trans (hgerm₃.symm.trans hgerm₄.symm)))
    D_diffeo := C₀.D_diffeo
    D_germ := C₀.D_germ
    model_open := C₀.model_open
    model_disk := C₀.model_disk
  }
  -- Check `C₂` core disjoint from `range G.core`, `r₆ \ B_excl`, `r₅`, `r₄`, `OG.obstacleWExt`!
  have hC₂_disj_G : Disjoint (range C₂.disc.disc.core) (range G.disc.disc.core) := by
    change Disjoint (range C₂_cap.disc.core) (range G.disc.disc.core)
    rw [hCo₄, hCo₃, hCo₂, disjoint_left]; rintro _ ⟨_, ⟨_, ⟨y, hyC1, rfl⟩, rfl⟩, rfl⟩ hG
    have hZ4 : Φ₄ (Φ₃ (Φ₂ y)) ∈ Z_4 := Or.inl (Or.inl (Or.inr hG))
    have hZ3 : Φ₄ (Φ₃ (Φ₂ y)) ∈ Z_3 := Or.inl (Or.inl (Or.inr hG))
    have hZ2 : Φ₄ (Φ₃ (Φ₂ y)) ∈ Z_2 := Or.inl (Or.inl (Or.inr hG))
    have hyG : y ∈ range G.disc.disc.core :=
      (Φ₂.injective (Φ₃.injective (Φ₄.injective (hΦ₄_Z4 _ hZ4).symm |> fun h => h.trans (hΦ₃_Z3 _ hZ3).symm) |>
        fun h => h.trans (hΦ₂_Z2 _ hZ2).symm)) ▸ hG
    exact disjoint_left.mp hDisj_G1 hyC1 hyG
  have hC₂_disj_r6_sdiff : Disjoint (range C₂.disc.disc.core) (T6.Φ '' r₆.surface.image \ B_excl) := by
    change Disjoint (range C₂_cap.disc.core) (T6.Φ '' r₆.surface.image \ B_excl)
    rw [hCo₄, hCo₃, disjoint_left]; rintro _ ⟨_, ⟨y, hyC5, rfl⟩, rfl⟩ ⟨hR6, hnB⟩
    have hZ4 : Φ₄ (Φ₃ y) ∈ Z_4 := Or.inr (image_mono (fun z hz => Or.inl (Or.inr hz)) hR6)
    have hZ3 : Φ₄ (Φ₃ y) ∈ Z_3 := Or.inr (image_mono (fun z hz => Or.inl (Or.inr hz)) hR6)
    have hy_eq : y = Φ₄ (Φ₃ y) := Φ₃.injective ((Φ₄.injective (hΦ₄_Z4 _ hZ4).symm).trans (hΦ₃_Z3 _ hZ3).symm)
    exact disjoint_left.mp hDisj_r6_sdiff hyC5 ⟨hy_eq.symm ▸ hR6, hy_eq.symm ▸ hnB⟩
  have hC₂_disj_r5 : Disjoint (range C₂.disc.disc.core) (T6.Φ '' r₅.surface.image) := by
    change Disjoint (range C₂_cap.disc.core) (T6.Φ '' r₅.surface.image)
    rw [hCo₄, disjoint_left]; rintro _ ⟨y, hyC4, rfl⟩ hR5
    have hZ4 : Φ₄ y ∈ Z_4 := Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inl (Or.inr hz)))) hR5)
    exact disjoint_left.mp hDisj_r5 hyC4 (Φ₄.injective (hΦ₄_Z4 _ hZ4).symm ▸ hR5)
  have hC₂_disj_obs : Disjoint (range C₂.disc.disc.core) OG.obstacleWExt := by
    change Disjoint (range C₂_cap.disc.core) OG.obstacleWExt
    rw [hC₂_range, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hO
    exact disjoint_left.mp hC_obs hyC (Φ_all.injective (hΦ_obs _ hO).symm ▸ hO)
  -- Helper: any `u : ClosedD2` with `C₂.core u ∈ T6.baseCarrier \ T6.Φ '' r₃.surface.image` MUST have `‖u‖ = 1` and `k = l`!
  have hC₂_T6_diff_implies_bdy : ∀ u : ClosedD2,
      C₂.disc.disc.core u ∈ T6.baseCarrier \ T6.Φ '' r₃.surface.image →
      C₂.disc.disc.core u ∈ B_excl ∧ k = l ∧ ‖(u : Euc2)‖ = 1 := by
    intro u ⟨huB, hu_nr3⟩
    have hu_in_Bexcl : C₂.disc.disc.core u ∈ B_excl := by
      rcases huB with ⟨z, hzT | hzL, hEq⟩ | hcol
      · rw [hT_split] at hzT
        rcases hzT with (((((((h_o3 | h_r3) | h_s3) | h_r4) | h_s4) | h_r5) | h_s5) | h_r6) | h_c6
        · -- `S_out3` fixed by `Φ_all`
          have hfix := hΦ_alwaysRest _ ⟨z, Or.inl (Or.inl (Or.inl (Or.inl h_o3))), rfl⟩
          have hCu : C.disc.disc.core u = T6.Φ z := Φ_all.injective ((hC₂_core_pt u).symm.trans (hEq.symm.trans hfix.symm))
          by_cases hkl : k = l
          · subst hkl
            by_cases hu1 : ‖(u : Euc2)‖ < 1
            · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
                (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
              exact (hC_open_own u.1 hu1 (hcore ▸ hCu ▸ Or.inl ⟨z, Or.inl (hS_out3_sub h_o3), rfl⟩)).elim
            · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
              have hB : C.disc.disc.core u ∈ B_excl := hBexcl_eq_Cbdy ▸ ⟨u, h1, rfl⟩
              rw [show C₂.disc.disc.core u = C.disc.disc.core u from (hC₂_core_pt u).trans (hΦ_Obdy _ (hBexcl_Obdy hB))]
              exact hB
          · exact (disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
              (hCu ▸ Or.inl ⟨z, Or.inl (hS_out3_sub h_o3), rfl⟩)).elim
        · exact (hu_nr3 ⟨z, h_r3, hEq⟩).elim
        · have hfix := hΦ_alwaysRest _ ⟨z, Or.inl (Or.inl (Or.inl (Or.inr h_s3))), rfl⟩
          have hCu : C.disc.disc.core u = T6.Φ z := Φ_all.injective ((hC₂_core_pt u).symm.trans (hEq.symm.trans hfix.symm))
          by_cases hkl : k = l
          · subst hkl
            by_cases hu1 : ‖(u : Euc2)‖ < 1
            · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
                (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
              exact (hC_open_own u.1 hu1 (hcore ▸ hCu ▸ Or.inl ⟨z, Or.inl (hS_sib3_sub h_s3), rfl⟩)).elim
            · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
              have hB : C.disc.disc.core u ∈ B_excl := hBexcl_eq_Cbdy ▸ ⟨u, h1, rfl⟩
              rw [show C₂.disc.disc.core u = C.disc.disc.core u from (hC₂_core_pt u).trans (hΦ_Obdy _ (hBexcl_Obdy hB))]
              exact hB
          · exact (disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
              (hCu ▸ Or.inl ⟨z, Or.inl (hS_sib3_sub h_s3), rfl⟩)).elim
        · exact (disjoint_left.mp hDisj_r4 (mem_range_self u) ⟨z, h_r4, hEq⟩).elim
        · have hfix := hΦ_alwaysRest _ ⟨z, Or.inl (Or.inl (Or.inr h_s4)), rfl⟩
          have hCu : C.disc.disc.core u = T6.Φ z := Φ_all.injective ((hC₂_core_pt u).symm.trans (hEq.symm.trans hfix.symm))
          by_cases hkl : k = l
          · subst hkl
            by_cases hu1 : ‖(u : Euc2)‖ < 1
            · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
                (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
              exact (hC_open_own u.1 hu1 (hcore ▸ hCu ▸ Or.inl ⟨z, Or.inl (hS_sib4_sub h_s4), rfl⟩)).elim
            · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
              have hB : C.disc.disc.core u ∈ B_excl := hBexcl_eq_Cbdy ▸ ⟨u, h1, rfl⟩
              rw [show C₂.disc.disc.core u = C.disc.disc.core u from (hC₂_core_pt u).trans (hΦ_Obdy _ (hBexcl_Obdy hB))]
              exact hB
          · exact (disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
              (hCu ▸ Or.inl ⟨z, Or.inl (hS_sib4_sub h_s4), rfl⟩)).elim
        · exact (disjoint_left.mp hC₂_disj_r5 (mem_range_self u) ⟨z, h_r5, hEq⟩).elim
        · have hfix := hΦ_alwaysRest _ ⟨z, Or.inl (Or.inr h_s5), rfl⟩
          have hCu : C.disc.disc.core u = T6.Φ z := Φ_all.injective ((hC₂_core_pt u).symm.trans (hEq.symm.trans hfix.symm))
          by_cases hkl : k = l
          · subst hkl
            by_cases hu1 : ‖(u : Euc2)‖ < 1
            · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
                (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
              exact (hC_open_own u.1 hu1 (hcore ▸ hCu ▸ Or.inl ⟨z, Or.inl (hS_sib5_sub h_s5), rfl⟩)).elim
            · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
              have hB : C.disc.disc.core u ∈ B_excl := hBexcl_eq_Cbdy ▸ ⟨u, h1, rfl⟩
              rw [show C₂.disc.disc.core u = C.disc.disc.core u from (hC₂_core_pt u).trans (hΦ_Obdy _ (hBexcl_Obdy hB))]
              exact hB
          · exact (disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
              (hCu ▸ Or.inl ⟨z, Or.inl (hS_sib5_sub h_s5), rfl⟩)).elim
        · by_contra hnB
          exact disjoint_left.mp hC₂_disj_r6_sdiff (mem_range_self u) ⟨⟨z, h_r6, hEq⟩, hnB⟩
        · have hfix := hΦ_alwaysRest _ ⟨z, Or.inr h_c6, rfl⟩
          have hCu : C.disc.disc.core u = T6.Φ z := Φ_all.injective ((hC₂_core_pt u).symm.trans (hEq.symm.trans hfix.symm))
          by_cases hkl : k = l
          · subst hkl
            by_cases hu1 : ‖(u : Euc2)‖ < 1
            · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
                (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
              exact (hC_open_own u.1 hu1 (hcore ▸ hCu ▸ Or.inl ⟨z, Or.inl (hS_caps6_sub h_c6), rfl⟩)).elim
            · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
              have hB : C.disc.disc.core u ∈ B_excl := hBexcl_eq_Cbdy ▸ ⟨u, h1, rfl⟩
              rw [show C₂.disc.disc.core u = C.disc.disc.core u from (hC₂_core_pt u).trans (hΦ_Obdy _ (hBexcl_Obdy hB))]
              exact hB
          · exact (disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
              (hCu ▸ Or.inl ⟨z, Or.inl (hS_caps6_sub h_c6), rfl⟩)).elim
      · have hfix := hΦ_colL _ (Or.inr ⟨z, hzL, rfl⟩)
        have hCu : C.disc.disc.core u = T6.Φ z := Φ_all.injective ((hC₂_core_pt u).symm.trans (hEq.symm.trans hfix.symm))
        by_cases hkl : k = l
        · subst hkl
          by_cases hu1 : ‖(u : Euc2)‖ < 1
          · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
              (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
            exact (hC_open_own u.1 hu1 (hcore ▸ hCu ▸ Or.inl ⟨z, Or.inr hzL, rfl⟩)).elim
          · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
            have hB : C.disc.disc.core u ∈ B_excl := hBexcl_eq_Cbdy ▸ ⟨u, h1, rfl⟩
            rw [show C₂.disc.disc.core u = C.disc.disc.core u from (hC₂_core_pt u).trans (hΦ_Obdy _ (hBexcl_Obdy hB))]
            exact hB
        · exact (disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u)
            (hCu ▸ Or.inl ⟨z, Or.inr hzL, rfl⟩)).elim
      · have hfix := hΦ_colL _ (Or.inl hcol)
        have hCu : C.disc.disc.core u = C₂.disc.disc.core u :=
          Φ_all.injective ((hC₂_core_pt u).symm.trans hfix.symm)
        by_cases hkl : k = l
        · subst hkl
          by_cases hu1 : ‖(u : Euc2)‖ < 1
          · have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
              (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
            exact (hC_open_own u.1 hu1 (hcore ▸ hCu.symm ▸ Or.inr hcol)).elim
          · have h1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
            have hB : C.disc.disc.core u ∈ B_excl := hBexcl_eq_Cbdy ▸ ⟨u, h1, rfl⟩
            exact hCu ▸ hB
        · exact (disjoint_left.mp (hC_foreign l (Ne.symm hkl)) (mem_range_self u) (hCu.symm ▸ Or.inr hcol)).elim
    have hB_sub_C : B_excl ⊆ range C.disc.disc.core := hBexcl_eq_Cbdy ▸ image_subset_range _ _
    have hkl : k = l := by
      by_contra hne_kl
      exact disjoint_left.mp (hC_foreign l (Ne.symm hne_kl)) (hB_sub_C hu_in_Bexcl) huB
    have hu1 : ‖(u : Euc2)‖ = 1 := by
      by_contra hne1
      have hlt : ‖(u : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) hne1
      have hfix := hΦ_Obdy _ (hBexcl_Obdy hu_in_Bexcl)
      have hCu : C.disc.disc.core u = C₂.disc.disc.core u :=
        Φ_all.injective ((hC₂_core_pt u).symm.trans hfix.symm)
      have hcore : C.disc.disc.core u = C.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (C.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hC_open_own u.1 hlt (hcore ▸ hCu.symm ▸ hkl ▸ huB)
    exact ⟨hu_in_Bexcl, hkl, hu1⟩
  have hC₂_open_own : ∀ u : Euc2, ‖u‖ < 1 →
      C₂.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉
        (C1.T6 k).baseCarrier \ (C1.T6 l).Φ '' r₃.surface.image := by
    intro u hu hmem
    let ucl : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
    have hcore : C₂.disc.disc.core ucl = C₂.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
      (C₂.disc.disc.extMap_eq (ucl, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    by_cases hkl : k = l
    · subst hkl
      have h1 := (hC₂_T6_diff_implies_bdy ucl (hcore.symm ▸ hmem)).2.2
      change ‖u‖ = 1 at h1; linarith
    · have hfix := hΦ_for _ (mem_iUnion.mpr ⟨⟨k, hkl⟩, hmem.1⟩)
      have hCu : C.disc.disc.core ucl = C₂.disc.disc.core ucl :=
        Φ_all.injective ((hC₂_core_pt ucl).symm.trans (hcore.symm ▸ hfix).symm)
      have hcoreC : C.disc.disc.core ucl = C.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
        (C.disc.disc.extMap_eq (ucl, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hC_open_own u hu (hcoreC ▸ hCu.symm ▸ hcore.symm ▸ hmem.1)
  have hC₂_foreign : ∀ m, m ≠ k →
      Disjoint (range C₂.disc.disc.core)
        ((C1.T6 m).baseCarrier \ (C1.T6 l).Φ '' r₃.surface.image) := by
    intro m hmk; rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
    by_cases hml : m = l
    · subst hml
      exact hmk (hC₂_T6_diff_implies_bdy u hmem).2.1.symm
    · have hfix := hΦ_for _ (mem_iUnion.mpr ⟨⟨m, hml⟩, hmem.1⟩)
      have hCu : C.disc.disc.core u = C₂.disc.disc.core u :=
        Φ_all.injective ((hC₂_core_pt u).symm.trans hfix.symm)
      exact disjoint_left.mp (hC_foreign m hmk) (mem_range_self u) (hCu.symm ▸ hmem.1)
  refine ⟨C₂, O_X, hC₂_disj_G, hGen₄.dp_fin, hGood_r3, hC₂_open_own, hC₂_foreign, hC₂_disj_obs,
    ?_, ?_, ?_, hOX_o, hX_OX, ?_, ?_,
    p1bStep3_cap_off_r3_realNormalNearStage6_dual dec i₁ i₂ C₂ hC₂_open_own hC₂_foreign⟩
  · -- `range C₂.core ⊆ range C.core ∪ (Ω_room \ (K_prot ∪ ((⋃ m, baseCarrier m) \ Φ '' r₃.image) ∪ obs))`
    rintro y ⟨u, rfl⟩
    by_cases hyC : C₂.disc.disc.core u ∈ range C.disc.disc.core
    · exact Or.inl hyC
    · right
      refine ⟨?_, ?_⟩
      · by_contra hnΩ
        have hfix := hΦ_out _ hnΩ
        have hCu : C.disc.disc.core u = C₂.disc.disc.core u :=
          Φ_all.injective ((hC₂_core_pt u).symm.trans hfix.symm)
        exact hyC ⟨u, hCu⟩
      · rintro ((hK | ⟨hm, hnr3⟩) | hO)
        · have hfix := hΦ_Kprot _ hK
          exact hyC ⟨u, Φ_all.injective ((hC₂_core_pt u).symm.trans hfix.symm)⟩
        · obtain ⟨m, hBm⟩ := mem_iUnion.mp hm
          by_cases hml : m = l
          · subst hml
            have hB := (hC₂_T6_diff_implies_bdy u ⟨hBm, hnr3⟩).1
            exact hyC ((hBexcl_eq_Cbdy ▸ image_subset_range _ _ : B_excl ⊆ range C.disc.disc.core) hB)
          · have hfix := hΦ_for _ (mem_iUnion.mpr ⟨⟨m, hml⟩, hBm⟩)
            exact hyC ⟨u, Φ_all.injective ((hC₂_core_pt u).symm.trans hfix.symm)⟩
        · exact disjoint_left.mp hC₂_disj_obs (mem_range_self u) hO
  · -- `range C₂.core ∩ K_prot = range C.core ∩ K_prot`
    change range C₂_cap.disc.core ∩ K_prot = range C.disc.disc.core ∩ K_prot
    rw [hC₂_range]; ext y; constructor
    · rintro ⟨⟨a, haC, rfl⟩, hK⟩
      exact ⟨Φ_all.injective (hΦ_Kprot _ hK).symm ▸ haC, hK⟩
    · rintro ⟨hyC, hK⟩
      exact ⟨⟨y, hyC, hΦ_Kprot y hK⟩, hK⟩
  · -- `∀ u, C₂.core u ∈ K_prot → C₂.core u = C.core u`
    intro u hK
    exact (Φ_all.injective ((hC₂_core_pt u).symm.trans (hΦ_Kprot _ hK).symm)).symm
  · -- `∀ u, (C.core u ∈ O_X ∨ C₂.core u ∈ O_X) → C₂.core u = C.core u`
    intro u hu
    rcases hu with hC | hC2
    · exact (hC₂_core_pt u).trans (hΦ_OX _ hC)
    · exact (Φ_all.injective ((hC₂_core_pt u).symm.trans (hΦ_OX _ hC2).symm)).symm
  · -- `∀ u, C.core u ∈ O_X → discCoreMap4D C₂ =ᶠ[𝓝 u.1] discCoreMap4D C`
    intro u hOX
    exact (Filter.EventuallyEq.of_eq (funext hCo_all_pt)).trans
      (p1bStep2_diffeo_ev_eq_at C.disc Φ_all hOX_o hΦ_OX hOX)

end MasterDriver

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_clear_outletDisk_crossings_to_stage6
#print axioms Poincare4DModern.Core.p1bStep3_clear_stage6_sdiff_to_stage5
#print axioms Poincare4DModern.Core.p1bStep3_pushOff_and_pushDown_to_stage3
