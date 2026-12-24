import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2B_BdyTwistV2_P3A_02A_GuardThinAndLeafClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_05B_SurfaceThickeningExpel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Auto-Chain P3A-02B:
# Unconditional Single-Guard-Set Clearing (`P1BStep3P181S3_S2P1_ClearOneGuardSet`)
(`OAI_SwarmP1BDirect_Step2B_BdyTwistV2_P3A_02B_ClearOneGuardSet4D`)

Unconditionally proves **`p3a_clear_height2Grope_guardSet_uncond`**, closing the sole open piece
(`P1BStep3P181S3_S2P1_ClearOneGuardSet`, `k = 1 → 0`) of BKKPR Prop. 18.1 Step 2 Phase A:

1. **`p3a_clear_surfaceStage_upTo_Rcut`**: composes compiled
   `FillTwist_03C2b1b.p1bStep3_clear_surfaceStage_core_and_slabs` + compiled
   `RouteB_05B.routeB_expel_surfaceStage_base_and_tori` inside `Ω_work` to clear any
   `SmoothModelSurfaceStage4D` up to `R_cut ∈ [1/2, 1]` (`R_cut = 1` for Stage-2 full thickening;
   `R_cut = 3/4` for Stage-1 inner base + all tori + coreSurface) while keeping compact `K_prev`
   disjoint and preserving `P1BStep2GenericCap`, `discSelfInterSignSum`, and `𝓝ˢ attachingCircle` germ.
2. **`p3a_clear_height2Grope_guardSet_uncond`**: given ANY `G : P1BStep3OutletHeight2Grope`,
   embedded leaf collar radii `(r_L, δ_L)` from `p1bStep3_gropeLeafCollarRadius`, generic cap `C`,
   open `Ω_G`, and closed `K_prot` with `p1bStep3_height2Grope_guardSet G r_L ⊆ Ω_G \ K_prot`:
   - Step 1: Clears all leaf-cap cores & embedded outer collars (`P3A_02A.p3a_clear_height2Grope_all_leafCaps_guardOnly`).
   - Step 2: Iteratively clears all `2 * g₁` Stage-2 children thickenings (`R_cut = 1`).
   - Step 3: Guard-preserving outer-collar thins Stage-1 into `Ω_G \ K_prot`
     (`P3A_02A.p3a_surfaceStage_thinOuterCollar_into_open`) and clears Stage-1 (`R_cut = 3/4`)!
   Returns a single compactly supported ambient diffeomorphism inside `Ω_G \ K_prot` clearing
   100% of all 6 pieces of `p1bStep3_height2Grope_guardSet G r_L`!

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

section ClearOneGuardSet

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Combined Surface-Stage Core + Base (`‖u‖ ≤ R_cut`) + All-Tori Clearing -/

set_option maxHeartbeats 1600000 in
/-- **Surface-Stage Clearing up to `R_cut ∈ [1/2, 1]` (`p3a_clear_surfaceStage_upTo_Rcut`)**:
Combines `p1bStep3_clear_surfaceStage_core_and_slabs` (`FillTwist_03C2b1b`) and
`routeB_expel_surfaceStage_base_and_tori` (`RouteB_05B`) inside open `Ω_work` while preserving
compact `K_prev`, `P1BStep2GenericCap`, `discSelfInterSignSum`, and `𝓝ˢ attachingCircle` germ! -/
theorem p3a_clear_surfaceStage_upTo_Rcut
    (orient : SmoothOrientation4D M) {K_obs K_S : Set M}
    {b_S : FramedDiskBoundary M K_S} (S : SmoothModelSurfaceStage4D b_S)
    {R_cut : ℝ} (hR_lo : 1 / 2 ≤ R_cut) (hR_hi : R_cut ≤ 1)
    {Ω_work K_prev : Set M} {b_C : FramedDiskBoundary M K_obs}
    (hΩw_o : IsOpen Ω_work) (hS_sub_Ω : S.toThickened.thickening ⊆ Ω_work)
    (hΩ_obs : Disjoint Ω_work K_obs) (hΩ_bdy : Disjoint Ω_work (range b_C.map))
    (hKp_cpt : IsCompact K_prev)
    (hKp_disj_core : Disjoint K_prev S.toThickened.coreSurface)
    (hKp_disj_int : ∀ j : Fin S.toThickened.genus, Disjoint K_prev (S.torusMap j '' modelPuncturedTorus4DInt))
    (hKp_disj_base : Disjoint K_prev
      (S.baseMap '' (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
        {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ R_cut}))))
    (hKp_tor : ∀ j : Fin S.toThickened.genus, ∀ z ∈ modelPuncturedTorus4D, S.torusMap j z ∈ K_prev →
      S.torusMap j z ∈ range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)
    (C : SmoothCap4D b_C) (hGen : P1BStep2GenericCap orient C)
    (hC_Kp : Disjoint (range C.disc.core) K_prev)
    (hC_basis : ∀ j : Fin S.toThickened.genus,
      Disjoint (range C.disc.core) (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map)) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ Ω_work ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) K_prev ∧
      Disjoint (range C'.disc.core) S.toThickened.coreSurface ∧
      Disjoint (range C'.disc.core)
        (S.baseMap '' (handleToEuc4 '' (puncturedDiscBase S.toThickened.genus S.genus_pos ∩
          {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ R_cut}))) ∧
      Disjoint (range C'.disc.core) (⋃ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D) := by
  obtain ⟨K₁, Φ₁, C₁, w₀, hK₁_cpt, hK₁_sub, hΦ₁_out, hFr₁, hCo₁, hCopt₁, hG₁, hsi₁, hgm₁,
      hw0, hw016, hD₁⟩ :=
    p1bStep3_clear_surfaceStage_core_and_slabs orient S hΩw_o hKp_cpt hS_sub_Ω hΩ_obs hΩ_bdy
      hKp_disj_core hKp_disj_int C hGen hC_Kp hC_basis
  have hC₁_Kp : Disjoint (range C₁.disc.core) K_prev :=
    hD₁.mono_right (subset_union_left.trans subset_union_left)
  have hC₁_core : Disjoint (range C₁.disc.core) S.toThickened.coreSurface :=
    hD₁.mono_right (subset_union_right.trans subset_union_left)
  have hC₁_basis : ∀ j : Fin S.toThickened.genus,
      Disjoint (range C₁.disc.core) (range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map) :=
    fun j => hD₁.mono_right <| by
      rintro y (hyA | hyB)
      · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inr hyA)⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr hyB⟩)
  have hC₁_slabA : ∀ j : Fin S.toThickened.genus,
      Disjoint (range C₁.disc.core) (p1bStep3_torusSlabA S j w₀) :=
    fun j => hD₁.mono_right <| fun _ hy =>
      Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl (Or.inl hy))⟩)
  have hC₁_slabB : ∀ j : Fin S.toThickened.genus,
      Disjoint (range C₁.disc.core) (p1bStep3_torusSlabB S j w₀) :=
    fun j => hD₁.mono_right <| fun _ hy =>
      Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl (Or.inr hy))⟩)
  obtain ⟨K₂, Φ₂, C₂, hK₂_cpt, hK₂_sub, hΦ₂_out, hFr₂, _, hCo₂, hCopt₂, hG₂, hsi₂, hgm₂,
      hC₂_Kp, hC₂_core, hC₂_base, hC₂_tor⟩ :=
    routeB_expel_surfaceStage_base_and_tori orient S hR_lo hR_hi hΩw_o hS_sub_Ω hΩ_obs hΩ_bdy
      hKp_cpt.isClosed hKp_disj_base hKp_tor C₁ hG₁ hC₁_Kp hC₁_core hC₁_basis hw0 hw016
      hC₁_slabA hC₁_slabB
  refine ⟨K₁ ∪ K₂, Φ₁.trans Φ₂, C₂, hK₁_cpt.union hK₂_cpt,
    union_subset hK₁_sub (hK₂_sub.trans sdiff_subset),
    fun x hx => by
      change Φ₂ (Φ₁ x) = x
      rw [hΦ₁_out x (fun h => hx (Or.inl h)), hΦ₂_out x (fun h => hx (Or.inr h))],
    by rw [hFr₂, hFr₁, ← image_comp]; rfl,
    by rw [hCo₂, hCo₁, ← image_comp]; rfl,
    fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C.disc u)); rw [hCopt₂, hCopt₁],
    hG₂, hsi₂.trans hsi₁, hgm₂.trans hgm₁, hC₂_Kp, hC₂_core, hC₂_base, hC₂_tor⟩

/-! ## Section 2 — Unconditional Full Height-2 Grope Guard-Set Clearing -/

private lemma p3a_torus_mem_basis_of_exists_basis {K_S : Set M} {b_S : FramedDiskBoundary M K_S}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    {z : Euc4} (hz : z ∈ modelPuncturedTorus4D)
    (hex : ∃ l : Fin S.toThickened.genus,
      S.torusMap j z ∈ range (S.toThickened.basisA l).map ∪ range (S.toThickened.basisB l).map) :
    S.torusMap j z ∈ range (S.toThickened.basisA j).map ∪ range (S.toThickened.basisB j).map := by
  obtain ⟨l, hl⟩ := hex
  have hl_tor : S.torusMap j z ∈ S.torusMap l '' modelPuncturedTorus4D := by
    rcases hl with hA | hB
    · exact (S.basisA_subset_bdry l hA).1
    · exact (S.basisB_subset_bdry l hB).1
  by_cases hlj : l = j
  · rwa [hlj] at hl
  · exact (disjoint_left.mp (S.torus_pw_disjoint hlj) hl_tor ⟨z, hz, rfl⟩).elim

private lemma p3a_diffeo_disj_fixed {A B : Set M} {Φ : SmoothDiffeo4D M}
    (hAB : Disjoint A B) (hΦ_fix : ∀ x ∈ B, Φ x = x) :
    Disjoint (Φ '' A) B := by
  rw [disjoint_left]; rintro _ ⟨a, ha, rfl⟩ hb
  exact disjoint_left.mp hAB ha ((Φ.injective (hΦ_fix _ hb).symm) ▸ hb)

private lemma p3a_puncturedDiscBase_of_eq {n m : ℕ} (h : n = m) {hn : 1 ≤ n} {hm : 1 ≤ m}
    {p : StandardHandle} (hp : p ∈ puncturedDiscBase n hn) : p ∈ puncturedDiscBase m hm := by
  subst h; exact hp

set_option maxHeartbeats 3200000 in
/-- **Unconditional Single-Guard-Set Clearing with Sign-Sum Preservation
(`p3a_clear_height2Grope_guardSet_with_signSum`)**:
Clears ANY generic `C : SmoothCap4D b_C` off ALL 6 pieces of `p1bStep3_height2Grope_guardSet G r_L`
via a single compactly supported ambient diffeomorphism inside `Ω_G \ K_prot`, preserving
`P1BStep2GenericCap`, `discSelfInterSignSum`, `𝓝ˢ attachingCircle` germ, and `K_prot`-disjointness! -/
theorem p3a_clear_height2Grope_guardSet_with_signSum
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {g : FramedCircle} {Φ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g Φ)
    (r_L δ_L : GropeLeafCapIndex G.grope → ℝ)
    (hrL_lo : ∀ i, 1 / 2 < r_L i) (hrL_lt1 : ∀ i, r_L i < 1)
    (hδL_pos : ∀ i, 0 < δ_L i) (hδL_small : ∀ i, 2 * δ_L i < r_L i - 1 / 2)
    (hCol_bij : ∀ i (z : Euc4), r_L i - 2 * δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L i → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L i →
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((gropeLeafCap G.grope i).disc.extMap z) ∘
        (gropeLeafCap G.grope i).disc.extMap) z))
    (hCol_inj : ∀ i, InjOn (gropeLeafCap G.grope i).disc.extMap
      {z : Euc4 | r_L i - 2 * δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L i})
    (hCol_disj_in : ∀ i, Disjoint
      ((gropeLeafCap G.grope i).disc.extMap '' {z : Euc4 | r_L i - δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_L i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ_L i})
      ((gropeLeafCap G.grope i).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < r_L i - δ_L i}))
    {b_C : FramedDiskBoundary M K_obs} (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    {Ω_G K_prot : Set M}
    (hΩ_open : IsOpen Ω_G) (hΩ_obs : Disjoint Ω_G K_obs) (hΩ_bdy : Disjoint Ω_G (range b_C.map))
    (hGuard_sub_Ω : p1bStep3_height2Grope_guardSet G r_L ⊆ Ω_G)
    (hKp_cl : IsClosed K_prot)
    (hKp_disj_guard : Disjoint K_prot (p1bStep3_height2Grope_guardSet G r_L))
    (hC_disj_Kp : Disjoint (range C.disc.core) K_prot) :
    ∃ (K_supp : Set M) (Φ_d : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ Ω_G \ K_prot ∧
      (∀ x ∉ K_supp, Φ_d x = x) ∧
      range C'.disc.framing = Φ_d '' range C.disc.framing ∧
      range C'.disc.core = Φ_d '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ_d (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) K_prot ∧
      Disjoint (range C'.disc.core) (p1bStep3_height2Grope_guardSet G r_L) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let _ : Finite (GropeLeafCapIndex G.grope) := p1bStep3_gropeLeafCapIndex_finite G.grope
  let Ω_work : Set M := Ω_G \ K_prot
  have hΩw_o : IsOpen Ω_work := hΩ_open.sdiff hKp_cl
  have hΩw_obs : Disjoint Ω_work K_obs := hΩ_obs.mono_left sdiff_subset
  have hΩw_bdy : Disjoint Ω_work (range b_C.map) := hΩ_bdy.mono_left sdiff_subset
  have hGuard_Uw : p1bStep3_height2Grope_guardSet G r_L ⊆ Ω_work := fun y hy =>
    ⟨hGuard_sub_Ω hy, fun hK => disjoint_left.mp hKp_disj_guard hK hy⟩
  let K_leaves : Set M :=
    (⋃ i : GropeLeafCapIndex G.grope, range (gropeLeafCap G.grope i).disc.core) ∪
    (⋃ i : GropeLeafCapIndex G.grope,
      (gropeLeafCap G.grope i).disc.framing '' {p : StandardHandle | r_L i ≤ ‖(p.1 : Euc2)‖})
  have hKleav_cpt : IsCompact K_leaves :=
    (isCompact_iUnion fun i => isCompact_range (gropeLeafCap G.grope i).disc.core.continuous).union
      (isCompact_iUnion fun i =>
        ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
          (gropeLeafCap G.grope i).disc.framing.continuous)
  have hKleav_sub_guard : K_leaves ⊆ p1bStep3_height2Grope_guardSet G r_L :=
    subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))
  have hKleav_sub_fr : K_leaves ⊆ ⋃ i : GropeLeafCapIndex G.grope, range (gropeLeafCap G.grope i).disc.framing := by
    rintro y (hyC | hyCol)
    · rcases mem_iUnion.mp hyC with ⟨i, ⟨u, rfl⟩⟩
      exact mem_iUnion.mpr ⟨i, (u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    · rcases mem_iUnion.mp hyCol with ⟨i, ⟨p, _, rfl⟩⟩
      exact mem_iUnion.mpr ⟨i, p, rfl⟩
  -- Step 1: Clear ALL leaf-cap cores and embedded outer collars inside `Ω_work = Ω_G \ K_prot`.
  obtain ⟨K₁, Φ₁, C₁, hK₁_cpt, hK₁_sub, hΦ₁_out, hFr₁, hCo₁, hCopt₁, hG₁, hsi₁, hgm₁, _, hC₁_leaves⟩ :=
    p3a_clear_height2Grope_all_leafCaps_guardOnly orient G r_L δ_L hrL_lo hrL_lt1 hδL_pos hδL_small
      hCol_bij hCol_inj hCol_disj_in C hGen hΩ_open hΩ_obs hΩ_bdy hKp_cl
      (hKleav_sub_guard.trans hGuard_Uw) hC_disj_Kp
  -- Step 2: Clear ALL Stage-2 children thickenings across `c : Fin g₁ ⊕ Fin g₁` (keeping `K_leaves` disjoint!).
  let g₁ := G.grope.stage.toThickened.genus
  let childThick (c : Fin g₁ ⊕ Fin g₁) : Set M :=
    Sum.elim (fun j₁ => (G.grope.childA j₁).stage.toThickened.thickening)
      (fun j₁ => (G.grope.childB j₁).stage.toThickened.thickening) c
  have hChild_cpt (c : Fin g₁ ⊕ Fin g₁) : IsCompact (childThick c) := by
    cases c with
    | inl j₁ => exact (G.grope.childA j₁).stage.toThickened.isCompact_thickening
    | inr j₁ => exact (G.grope.childB j₁).stage.toThickened.isCompact_thickening
  have hChild_Uw (c : Fin g₁ ⊕ Fin g₁) : childThick c ⊆ Ω_work := by
    refine Subset.trans ?_ hGuard_Uw
    cases c with
    | inl j₁ =>
      exact (subset_union_left.trans (subset_iUnion (fun j =>
        (G.grope.childA j).stage.toThickened.thickening ∪ (G.grope.childB j).stage.toThickened.thickening) j₁)).trans
        (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    | inr j₁ =>
      exact (subset_union_right.trans (subset_iUnion (fun j =>
        (G.grope.childA j).stage.toThickened.thickening ∪ (G.grope.childB j).stage.toThickened.thickening) j₁)).trans
        (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  -- Leaf-cap boundaries of childA/childB lie inside `K_leaves`:
  have hChildA_basis_sub_leaves (j₁ : Fin g₁) (j₂ : Fin (G.grope.childA j₁).stage.toThickened.genus) :
      range ((G.grope.childA j₁).stage.toThickened.basisA j₂).map ∪
        range ((G.grope.childA j₁).stage.toThickened.basisB j₂).map ⊆ K_leaves := by
    rintro y (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · right
      refine mem_iUnion.mpr ⟨⟨j₁, Sum.inl ⟨j₂, Sum.inl ()⟩⟩, p.1, ?_,
        ((gropeLeafCap G.grope ⟨j₁, Sum.inl ⟨j₂, Sum.inl ()⟩⟩).disc.agrees_boundary p)⟩
      change r_L _ ≤ ‖(p.1.1 : Euc2)‖
      rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hrL_lt1 _).le
    · right
      refine mem_iUnion.mpr ⟨⟨j₁, Sum.inl ⟨j₂, Sum.inr ()⟩⟩, p.1, ?_,
        ((gropeLeafCap G.grope ⟨j₁, Sum.inl ⟨j₂, Sum.inr ()⟩⟩).disc.agrees_boundary p)⟩
      change r_L _ ≤ ‖(p.1.1 : Euc2)‖
      rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hrL_lt1 _).le
  have hChildB_basis_sub_leaves (j₁ : Fin g₁) (j₂ : Fin (G.grope.childB j₁).stage.toThickened.genus) :
      range ((G.grope.childB j₁).stage.toThickened.basisA j₂).map ∪
        range ((G.grope.childB j₁).stage.toThickened.basisB j₂).map ⊆ K_leaves := by
    rintro y (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · right
      refine mem_iUnion.mpr ⟨⟨j₁, Sum.inr ⟨j₂, Sum.inl ()⟩⟩, p.1, ?_,
        ((gropeLeafCap G.grope ⟨j₁, Sum.inr ⟨j₂, Sum.inl ()⟩⟩).disc.agrees_boundary p)⟩
      change r_L _ ≤ ‖(p.1.1 : Euc2)‖
      rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hrL_lt1 _).le
    · right
      refine mem_iUnion.mpr ⟨⟨j₁, Sum.inr ⟨j₂, Sum.inr ()⟩⟩, p.1, ?_,
        ((gropeLeafCap G.grope ⟨j₁, Sum.inr ⟨j₂, Sum.inr ()⟩⟩).disc.agrees_boundary p)⟩
      change r_L _ ≤ ‖(p.1.1 : Euc2)‖
      rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hrL_lt1 _).le
  have hStep2 : ∀ s : Finset (Fin g₁ ⊕ Fin g₁),
      ∃ (K_s : Set M) (Φ_s : SmoothDiffeo4D M) (C_s : SmoothCap4D b_C),
        IsCompact K_s ∧ K_s ⊆ Ω_work ∧ (∀ x ∉ K_s, Φ_s x = x) ∧
        range C_s.disc.framing = Φ_s '' range C₁.disc.framing ∧
        range C_s.disc.core = Φ_s '' range C₁.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_s.disc u = Φ_s (discCoreMap4D C₁.disc u)) ∧
        P1BStep2GenericCap orient C_s ∧
        discSelfInterSignSum orient C_s.disc = discSelfInterSignSum orient C₁.disc ∧
        ((C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C_s.disc.core) (K_leaves ∪ ⋃ c ∈ s, childThick c) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨∅, SmoothDiffeo4D.refl M, C₁, isCompact_empty, empty_subset _, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl, hG₁, rfl, EventuallyEq.rfl, ?_⟩
      simpa only [Finset.notMem_empty, iUnion_false, iUnion_empty, union_empty] using hC₁_leaves
    | @insert c₀ s hc₀ ih =>
      obtain ⟨K_s, Φ_s, C_s, hKs_cpt, hKs_sub, hΦs_out, hFr_s, hCo_s, hCopt_s, hG_s, hsi_s, hgm_s, hD_s⟩ := ih
      let K_p : Set M := K_leaves ∪ ⋃ c ∈ s, childThick c
      have hKp_cpt : IsCompact K_p := hKleav_cpt.union (s.isCompact_biUnion fun c _ => hChild_cpt c)
      -- Helper to close both `inl j₁` and `inr j₁`:
      have hDoChild : ∃ (K_c : Set M) (Φ_c : SmoothDiffeo4D M) (C_c : SmoothCap4D b_C),
          IsCompact K_c ∧ K_c ⊆ Ω_work ∧ (∀ x ∉ K_c, Φ_c x = x) ∧
          range C_c.disc.framing = Φ_c '' range C_s.disc.framing ∧
          range C_c.disc.core = Φ_c '' range C_s.disc.core ∧
          (∀ u : Euc2, discCoreMap4D C_c.disc u = Φ_c (discCoreMap4D C_s.disc u)) ∧
          P1BStep2GenericCap orient C_c ∧
          discSelfInterSignSum orient C_c.disc = discSelfInterSignSum orient C_s.disc ∧
          ((C_c.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
            (C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
          Disjoint (range C_c.disc.core) K_p ∧
          Disjoint (range C_c.disc.core) (childThick c₀) := by
        cases c₀ with
        | inl j₁ =>
          let S₂ := (G.grope.childA j₁).stage
          have hKp_inter : ∀ y ∈ K_p, y ∈ S₂.toThickened.thickening →
              ∃ j₂ : Fin S₂.toThickened.genus,
                y ∈ range (S₂.toThickened.basisA j₂).map ∪ range (S₂.toThickened.basisB j₂).map := by
            intro y hyKp hyS2
            rcases hyKp with hyL | hyPrev
            · rcases mem_iUnion.mp (hKleav_sub_fr hyL) with ⟨i, hi⟩
              exact p3a_height2_leaf_inter_childA G i j₁ y hi hyS2
            · rcases mem_iUnion₂.mp hyPrev with ⟨c, hc, hyc⟩
              have hne : c ≠ Sum.inl j₁ := fun h => hc₀ (h ▸ hc)
              exact (disjoint_left.mp (p3a_height2_children_pw_disjoint G.grope hne) hyc hyS2).elim
          have hKp_core : Disjoint K_p S₂.toThickened.coreSurface := by
            rw [disjoint_left]; intro y hyKp hyCore
            obtain ⟨j₂, hj₂⟩ := hKp_inter y hyKp (S₂.toThickened.coreSurface_subset hyCore)
            exact disjoint_left.mp (p3a_stage_basis_disj_core_and_int S₂ j₂).1 hj₂ hyCore
          have hKp_int : ∀ j₂ : Fin S₂.toThickened.genus, Disjoint K_p (S₂.torusMap j₂ '' modelPuncturedTorus4DInt) := by
            intro j₂; rw [disjoint_left]; intro y hyKp hyInt
            have hyS2 : y ∈ S₂.toThickened.thickening :=
              S₂.toThickened.intSet_subset (S₂.intSet_eq.symm ▸ Or.inl (Or.inr (mem_iUnion.mpr ⟨j₂, hyInt⟩)))
            obtain ⟨l, hl⟩ := hKp_inter y hyKp hyS2
            exact disjoint_left.mp ((p3a_stage_basis_disj_core_and_int S₂ l).2 j₂) hl hyInt
          have hKp_base : Disjoint K_p (S₂.baseMap '' (handleToEuc4 ''
              (puncturedDiscBase S₂.toThickened.genus S₂.genus_pos ∩ {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1}))) := by
            rw [disjoint_left]; intro y hyKp hyB
            have hyB' : y ∈ S₂.baseMap '' (handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos) :=
              (image_mono (image_mono inter_subset_left)) hyB
            obtain ⟨l, hl⟩ := hKp_inter y hyKp (S₂.thickening_eq.symm ▸ Or.inl hyB')
            exact disjoint_left.mp (p3a_stage_basis_disj_baseMap S₂ l) hl hyB'
          have hKp_tor : ∀ j₂ : Fin S₂.toThickened.genus, ∀ z ∈ modelPuncturedTorus4D, S₂.torusMap j₂ z ∈ K_p →
              S₂.torusMap j₂ z ∈ range (S₂.toThickened.basisA j₂).map ∪ range (S₂.toThickened.basisB j₂).map := by
            intro j₂ z hz hyKp
            exact p3a_torus_mem_basis_of_exists_basis S₂ j₂ hz
              (hKp_inter _ hyKp (S₂.thickening_eq.symm ▸ Or.inr (mem_iUnion.mpr ⟨j₂, z, hz, rfl⟩)))
          have hCs_basis : ∀ j₂ : Fin S₂.toThickened.genus,
              Disjoint (range C_s.disc.core) (range (S₂.toThickened.basisA j₂).map ∪ range (S₂.toThickened.basisB j₂).map) :=
            fun j₂ => hD_s.mono_right ((hChildA_basis_sub_leaves j₁ j₂).trans subset_union_left)
          obtain ⟨K_c, Φ_c, C_c, hKc_cpt, hKc_sub, hΦc_out, hFr_c, hCo_c, hCopt_c, hG_c, hsi_c, hgm_c,
              hCc_Kp, _, hCc_base, hCc_tor⟩ :=
            p3a_clear_surfaceStage_upTo_Rcut orient S₂ (R_cut := 1) (by norm_num) le_rfl
              hΩw_o (hChild_Uw (Sum.inl j₁)) hΩw_obs hΩw_bdy hKp_cpt hKp_core hKp_int hKp_base hKp_tor
              C_s hG_s hD_s hCs_basis
          refine ⟨K_c, Φ_c, C_c, hKc_cpt, hKc_sub, hΦc_out, hFr_c, hCo_c, hCopt_c, hG_c, hsi_c, hgm_c, hCc_Kp, ?_⟩
          change Disjoint (range C_c.disc.core) S₂.toThickened.thickening
          rw [S₂.thickening_eq]
          refine Disjoint.union_right ?_ hCc_tor
          refine hCc_base.mono_right ?_
          rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨handleToEuc4 p, ⟨p, ⟨hp, mem_closedBall_zero_iff.mp p.1.2⟩, rfl⟩, rfl⟩
        | inr j₁ =>
          let S₂ := (G.grope.childB j₁).stage
          have hKp_inter : ∀ y ∈ K_p, y ∈ S₂.toThickened.thickening →
              ∃ j₂ : Fin S₂.toThickened.genus,
                y ∈ range (S₂.toThickened.basisA j₂).map ∪ range (S₂.toThickened.basisB j₂).map := by
            intro y hyKp hyS2
            rcases hyKp with hyL | hyPrev
            · rcases mem_iUnion.mp (hKleav_sub_fr hyL) with ⟨i, hi⟩
              exact p3a_height2_leaf_inter_childB G i j₁ y hi hyS2
            · rcases mem_iUnion₂.mp hyPrev with ⟨c, hc, hyc⟩
              have hne : c ≠ Sum.inr j₁ := fun h => hc₀ (h ▸ hc)
              exact (disjoint_left.mp (p3a_height2_children_pw_disjoint G.grope hne) hyc hyS2).elim
          have hKp_core : Disjoint K_p S₂.toThickened.coreSurface := by
            rw [disjoint_left]; intro y hyKp hyCore
            obtain ⟨j₂, hj₂⟩ := hKp_inter y hyKp (S₂.toThickened.coreSurface_subset hyCore)
            exact disjoint_left.mp (p3a_stage_basis_disj_core_and_int S₂ j₂).1 hj₂ hyCore
          have hKp_int : ∀ j₂ : Fin S₂.toThickened.genus, Disjoint K_p (S₂.torusMap j₂ '' modelPuncturedTorus4DInt) := by
            intro j₂; rw [disjoint_left]; intro y hyKp hyInt
            have hyS2 : y ∈ S₂.toThickened.thickening :=
              S₂.toThickened.intSet_subset (S₂.intSet_eq.symm ▸ Or.inl (Or.inr (mem_iUnion.mpr ⟨j₂, hyInt⟩)))
            obtain ⟨l, hl⟩ := hKp_inter y hyKp hyS2
            exact disjoint_left.mp ((p3a_stage_basis_disj_core_and_int S₂ l).2 j₂) hl hyInt
          have hKp_base : Disjoint K_p (S₂.baseMap '' (handleToEuc4 ''
              (puncturedDiscBase S₂.toThickened.genus S₂.genus_pos ∩ {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1}))) := by
            rw [disjoint_left]; intro y hyKp hyB
            have hyB' : y ∈ S₂.baseMap '' (handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos) :=
              (image_mono (image_mono inter_subset_left)) hyB
            obtain ⟨l, hl⟩ := hKp_inter y hyKp (S₂.thickening_eq.symm ▸ Or.inl hyB')
            exact disjoint_left.mp (p3a_stage_basis_disj_baseMap S₂ l) hl hyB'
          have hKp_tor : ∀ j₂ : Fin S₂.toThickened.genus, ∀ z ∈ modelPuncturedTorus4D, S₂.torusMap j₂ z ∈ K_p →
              S₂.torusMap j₂ z ∈ range (S₂.toThickened.basisA j₂).map ∪ range (S₂.toThickened.basisB j₂).map := by
            intro j₂ z hz hyKp
            exact p3a_torus_mem_basis_of_exists_basis S₂ j₂ hz
              (hKp_inter _ hyKp (S₂.thickening_eq.symm ▸ Or.inr (mem_iUnion.mpr ⟨j₂, z, hz, rfl⟩)))
          have hCs_basis : ∀ j₂ : Fin S₂.toThickened.genus,
              Disjoint (range C_s.disc.core) (range (S₂.toThickened.basisA j₂).map ∪ range (S₂.toThickened.basisB j₂).map) :=
            fun j₂ => hD_s.mono_right ((hChildB_basis_sub_leaves j₁ j₂).trans subset_union_left)
          obtain ⟨K_c, Φ_c, C_c, hKc_cpt, hKc_sub, hΦc_out, hFr_c, hCo_c, hCopt_c, hG_c, hsi_c, hgm_c,
              hCc_Kp, _, hCc_base, hCc_tor⟩ :=
            p3a_clear_surfaceStage_upTo_Rcut orient S₂ (R_cut := 1) (by norm_num) le_rfl
              hΩw_o (hChild_Uw (Sum.inr j₁)) hΩw_obs hΩw_bdy hKp_cpt hKp_core hKp_int hKp_base hKp_tor
              C_s hG_s hD_s hCs_basis
          refine ⟨K_c, Φ_c, C_c, hKc_cpt, hKc_sub, hΦc_out, hFr_c, hCo_c, hCopt_c, hG_c, hsi_c, hgm_c, hCc_Kp, ?_⟩
          change Disjoint (range C_c.disc.core) S₂.toThickened.thickening
          rw [S₂.thickening_eq]
          refine Disjoint.union_right ?_ hCc_tor
          refine hCc_base.mono_right ?_
          rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          exact ⟨handleToEuc4 p, ⟨p, ⟨hp, mem_closedBall_zero_iff.mp p.1.2⟩, rfl⟩, rfl⟩
      obtain ⟨K_c, Φ_c, C_c, hKc_cpt, hKc_sub, hΦc_out, hFr_c, hCo_c, hCopt_c, hG_c, hsi_c, hgm_c, hCc_Kp, hCc_c0⟩ :=
        hDoChild
      refine ⟨K_s ∪ K_c, Φ_s.trans Φ_c, C_c, hKs_cpt.union hKc_cpt, union_subset hKs_sub hKc_sub,
        fun x hx => by
          change Φ_c (Φ_s x) = x
          rw [hΦs_out x fun h => hx (Or.inl h), hΦc_out x fun h => hx (Or.inr h)],
        by rw [hFr_c, hFr_s, ← image_comp]; rfl,
        by rw [hCo_c, hCo_s, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_c.disc u = Φ_c (Φ_s (discCoreMap4D C₁.disc u)); rw [hCopt_c, hCopt_s],
        hG_c, hsi_c.trans hsi_s, hgm_c.trans hgm_s, ?_⟩
      rw [disjoint_left]; intro y hyC hyU
      rcases hyU with hyL | hyS
      · exact disjoint_left.mp hCc_Kp hyC (Or.inl hyL)
      · rcases mem_iUnion₂.mp hyS with ⟨c, hc, hyc⟩
        rcases Finset.mem_insert.mp hc with rfl | hcs
        · exact disjoint_left.mp hCc_c0 hyC hyc
        · exact disjoint_left.mp hCc_Kp hyC (Or.inr (mem_iUnion₂.mpr ⟨c, hcs, hyc⟩))
  obtain ⟨K₂, Φ₂, C₂, hK₂_cpt, hK₂_sub, hΦ₂_out, hFr₂, hCo₂, hCopt₂, hG₂, hsi₂, hgm₂, hC₂_prev⟩ :=
    hStep2 Finset.univ
  let K_prev_all : Set M := K_leaves ∪ ⋃ c ∈ (Finset.univ : Finset (Fin g₁ ⊕ Fin g₁)), childThick c
  have hKpa_cpt : IsCompact K_prev_all :=
    hKleav_cpt.union (Finset.univ.isCompact_biUnion fun c _ => hChild_cpt c)
  -- Step 3: Outer-collar thin Stage-1 `S₁` into `Ω_work` preserving `{‖u‖ ≤ 3/4}`, `torusMap`, `coreSurface`, `basisA/B`!
  let S₁ := G.grope.stage
  have hS1_tor_Uw : ∀ j₁ : Fin g₁, S₁.torusMap j₁ '' modelPuncturedTorus4D ⊆ Ω_work := fun j₁ =>
    ((subset_iUnion (fun l : Fin g₁ => S₁.torusMap l '' modelPuncturedTorus4D) j₁).trans
      (subset_union_right.trans (subset_union_left.trans subset_union_left))).trans hGuard_Uw
  have hS1_base34_Uw : S₁.baseMap '' (handleToEuc4 ''
      (puncturedDiscBase g₁ S₁.genus_pos ∩ {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 3 / 4})) ⊆ Ω_work :=
    (subset_union_right.trans subset_union_left).trans hGuard_Uw
  have hS1_coreOut_Uw : S₁.baseMap '' (handleToEuc4 ''
      {p : StandardHandle | 3 / 4 ≤ ‖(p.1 : Euc2)‖ ∧ (p.2 : Euc2) = 0}) ⊆ Ω_work :=
    subset_union_right.trans hGuard_Uw
  obtain ⟨b₁', S₁', hS1'_gen, hS1'_Uw, hS1'_sub, hS1'_core, hS1'_eq, hS1'_base34⟩ :=
    p3a_surfaceStage_thinOuterCollar_into_open S₁ hΩw_o hS1_tor_Uw hS1_base34_Uw hS1_coreOut_Uw
  have hKpa_inter_S1' : ∀ y ∈ K_prev_all, y ∈ S₁'.toThickened.thickening →
      ∃ j₁ : Fin S₁'.toThickened.genus,
        y ∈ range (S₁'.toThickened.basisA j₁).map ∪ range (S₁'.toThickened.basisB j₁).map := by
    intro y hyKp hyS1'
    have hyS1 : y ∈ S₁.toThickened.thickening := hS1'_sub hyS1'
    rcases hyKp with hyL | hyCh
    · rcases mem_iUnion.mp (hKleav_sub_fr hyL) with ⟨i, hi⟩
      exact (disjoint_left.mp (p3a_height2_leaf_disj_stage1 G i) hi hyS1).elim
    · rcases mem_iUnion₂.mp hyCh with ⟨c, _, hyc⟩
      cases c with
      | inl j₁ =>
        have hba : y ∈ range (S₁.toThickened.basisA j₁).map :=
          (p3a_height2_child_inter_stage1 G.grope j₁).1 ▸ ⟨hyc, hyS1⟩
        let j₁' : Fin S₁'.toThickened.genus := ⟨j₁.1, hS1'_gen.symm ▸ j₁.2⟩
        have hEq := (hS1'_eq hS1'_gen j₁').2.1
        refine ⟨j₁', Or.inl ?_⟩; rwa [hEq]
      | inr j₁ =>
        have hbb : y ∈ range (S₁.toThickened.basisB j₁).map :=
          (p3a_height2_child_inter_stage1 G.grope j₁).2 ▸ ⟨hyc, hyS1⟩
        let j₁' : Fin S₁'.toThickened.genus := ⟨j₁.1, hS1'_gen.symm ▸ j₁.2⟩
        have hEq := (hS1'_eq hS1'_gen j₁').2.2
        refine ⟨j₁', Or.inr ?_⟩; rwa [hEq]
  have hKpa_core : Disjoint K_prev_all S₁'.toThickened.coreSurface := by
    rw [disjoint_left]; intro y hyKp hyCore
    obtain ⟨j₁, hj₁⟩ := hKpa_inter_S1' y hyKp (S₁'.toThickened.coreSurface_subset hyCore)
    exact disjoint_left.mp (p3a_stage_basis_disj_core_and_int S₁' j₁).1 hj₁ hyCore
  have hKpa_int : ∀ j₁ : Fin S₁'.toThickened.genus, Disjoint K_prev_all (S₁'.torusMap j₁ '' modelPuncturedTorus4DInt) := by
    intro j₁; rw [disjoint_left]; intro y hyKp hyInt
    have hyS1' : y ∈ S₁'.toThickened.thickening :=
      S₁'.toThickened.intSet_subset (S₁'.intSet_eq.symm ▸ Or.inl (Or.inr (mem_iUnion.mpr ⟨j₁, hyInt⟩)))
    obtain ⟨l, hl⟩ := hKpa_inter_S1' y hyKp hyS1'
    exact disjoint_left.mp ((p3a_stage_basis_disj_core_and_int S₁' l).2 j₁) hl hyInt
  have hKpa_base34 : Disjoint K_prev_all (S₁'.baseMap '' (handleToEuc4 ''
      (puncturedDiscBase S₁'.toThickened.genus S₁'.genus_pos ∩
        {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 3 / 4}))) := by
    rw [disjoint_left]; intro y hyKp hyB
    have hyB' : y ∈ S₁'.baseMap '' (handleToEuc4 '' puncturedDiscBase S₁'.toThickened.genus S₁'.genus_pos) :=
      (image_mono (image_mono inter_subset_left)) hyB
    obtain ⟨l, hl⟩ := hKpa_inter_S1' y hyKp (S₁'.thickening_eq.symm ▸ Or.inl hyB')
    exact disjoint_left.mp (p3a_stage_basis_disj_baseMap S₁' l) hl hyB'
  have hKpa_tor : ∀ j₁ : Fin S₁'.toThickened.genus, ∀ z ∈ modelPuncturedTorus4D, S₁'.torusMap j₁ z ∈ K_prev_all →
      S₁'.torusMap j₁ z ∈ range (S₁'.toThickened.basisA j₁).map ∪ range (S₁'.toThickened.basisB j₁).map := by
    intro j₁ z hz hyKp
    exact p3a_torus_mem_basis_of_exists_basis S₁' j₁ hz
      (hKpa_inter_S1' _ hyKp (S₁'.thickening_eq.symm ▸ Or.inr (mem_iUnion.mpr ⟨j₁, z, hz, rfl⟩)))
  have hC₂_basis : ∀ j₁ : Fin S₁'.toThickened.genus,
      Disjoint (range C₂.disc.core) (range (S₁'.toThickened.basisA j₁).map ∪ range (S₁'.toThickened.basisB j₁).map) := by
    intro j₁
    refine hC₂_prev.mono_right ?_
    rintro y (hyA | hyB)
    · let j₁₀ : Fin g₁ := j₁.cast hS1'_gen
      rw [(hS1'_eq hS1'_gen j₁).2.1] at hyA
      exact Or.inr (mem_iUnion₂.mpr ⟨Sum.inl j₁₀, Finset.mem_univ _,
        (G.grope.childA j₁₀).stage.toThickened.bdry_subset hyA⟩)
    · let j₁₀ : Fin g₁ := j₁.cast hS1'_gen
      rw [(hS1'_eq hS1'_gen j₁).2.2] at hyB
      exact Or.inr (mem_iUnion₂.mpr ⟨Sum.inr j₁₀, Finset.mem_univ _,
        (G.grope.childB j₁₀).stage.toThickened.bdry_subset hyB⟩)
  obtain ⟨K₃, Φ₃, C₃, hK₃_cpt, hK₃_sub, hΦ₃_out, hFr₃, hCo₃, hCopt₃, hG₃, hsi₃, hgm₃,
      hC₃_prev, hC₃_core, hC₃_base34, hC₃_tor⟩ :=
    p3a_clear_surfaceStage_upTo_Rcut orient S₁' (R_cut := 3 / 4) (by norm_num) (by norm_num)
      hΩw_o hS1'_Uw hΩw_obs hΩw_bdy hKpa_cpt hKpa_core hKpa_int hKpa_base34 hKpa_tor
      C₂ hG₂ hC₂_prev hC₂_basis
  -- Step 4: Compose all 3 diffeomorphisms and verify `K_prot` + all 6 pieces of `p1bStep3_height2Grope_guardSet`!
  let K_tot : Set M := K₁ ∪ (K₂ ∪ K₃)
  let Φ_tot : SmoothDiffeo4D M := Φ₁.trans (Φ₂.trans Φ₃)
  have hKtot_sub : K_tot ⊆ Ω_work := union_subset hK₁_sub (union_subset hK₂_sub hK₃_sub)
  have hΦtot_out : ∀ x ∉ K_tot, Φ_tot x = x := fun x hx => by
    change Φ₃ (Φ₂ (Φ₁ x)) = x
    rw [hΦ₁_out x fun h => hx (Or.inl h), hΦ₂_out x fun h => hx (Or.inr (Or.inl h)),
      hΦ₃_out x fun h => hx (Or.inr (Or.inr h))]
  have hCo_tot : range C₃.disc.core = Φ_tot '' range C.disc.core := by
    rw [hCo₃, hCo₂, hCo₁, ← image_comp, ← image_comp]; rfl
  refine ⟨K_tot, Φ_tot, C₃, hK₁_cpt.union (hK₂_cpt.union hK₃_cpt), hKtot_sub, hΦtot_out,
    by rw [hFr₃, hFr₂, hFr₁, ← image_comp, ← image_comp]; rfl,
    hCo_tot,
    fun u => by rw [hCopt₃, hCopt₂, hCopt₁]; rfl,
    hG₃, (hsi₃.trans hsi₂).trans hsi₁, (hgm₃.trans hgm₂).trans hgm₁, ?_, ?_⟩
  · rw [hCo_tot]
    exact p3a_diffeo_disj_fixed hC_disj_Kp fun x hx => hΦtot_out x fun hxK => (hKtot_sub hxK).2 hx
  · rw [disjoint_left]; intro y hyC hyG
    rcases hyG with ((((hLc | hLcol) | hS2) | hT1) | hB1) | hB2
    · exact disjoint_left.mp hC₃_prev hyC (Or.inl (Or.inl hLc))
    · exact disjoint_left.mp hC₃_prev hyC (Or.inl (Or.inr hLcol))
    · rcases mem_iUnion.mp hS2 with ⟨j₁, hyA | hyB⟩
      · exact disjoint_left.mp hC₃_prev hyC (Or.inr (mem_iUnion₂.mpr ⟨Sum.inl j₁, Finset.mem_univ _, hyA⟩))
      · exact disjoint_left.mp hC₃_prev hyC (Or.inr (mem_iUnion₂.mpr ⟨Sum.inr j₁, Finset.mem_univ _, hyB⟩))
    · rcases mem_iUnion.mp hT1 with ⟨j₁, hyT⟩
      let j₁' : Fin S₁'.toThickened.genus := ⟨j₁.1, hS1'_gen.symm ▸ j₁.2⟩
      have hTeq : S₁'.torusMap j₁' = S₁.torusMap j₁ := (hS1'_eq hS1'_gen j₁').1
      exact disjoint_left.mp hC₃_tor hyC (mem_iUnion.mpr ⟨j₁', hTeq.symm ▸ hyT⟩)
    · rcases hB1 with ⟨_, ⟨p, ⟨hp, hple⟩, rfl⟩, rfl⟩
      have hp' : p ∈ puncturedDiscBase S₁'.toThickened.genus S₁'.genus_pos :=
        p3a_puncturedDiscBase_of_eq hS1'_gen.symm hp
      have hEq : S₁'.baseMap (handleToEuc4 p) = S₁.baseMap (handleToEuc4 p) := hS1'_base34 p hple
      exact disjoint_left.mp hC₃_base34 hyC ⟨handleToEuc4 p, ⟨p, ⟨hp', hple⟩, rfl⟩, hEq⟩
    · rcases hB2 with ⟨_, ⟨p, ⟨hpge, hp0⟩, rfl⟩, rfl⟩
      have hp_base : p ∈ puncturedDiscBase g₁ S₁.genus_pos :=
        outerAnnulus_subset_puncturedDiscBase g₁ S₁.genus_pos (show (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖ by linarith)
      have hyCore : S₁.baseMap (handleToEuc4 p) ∈ S₁'.toThickened.coreSurface := by
        rw [hS1'_core, S₁.coreSurface_eq]
        exact Or.inl ⟨handleToEuc4 p, ⟨p, ⟨hp_base, hp0⟩, rfl⟩, rfl⟩
      exact disjoint_left.mp hC₃_core hyC hyCore

/-- **Exact `P1BStep3P181S3_S2P1_ClearOneGuardSet` Signature (`p3a_clear_height2Grope_guardSet_uncond`)**:
Drops the extra `discSelfInterSignSum` conjunct to match `P1BStep3P181S3_S2P1_ClearOneGuardSet` verbatim! -/
theorem p3a_clear_height2Grope_guardSet_uncond
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {g : FramedCircle} {Φ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g Φ)
    (r_L δ_L : GropeLeafCapIndex G.grope → ℝ)
    (hrL_lo : ∀ i, 1 / 2 < r_L i) (hrL_lt1 : ∀ i, r_L i < 1)
    (hδL_pos : ∀ i, 0 < δ_L i) (hδL_small : ∀ i, 2 * δ_L i < r_L i - 1 / 2)
    (hCol_bij : ∀ i (z : Euc4), r_L i - 2 * δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L i → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L i →
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((gropeLeafCap G.grope i).disc.extMap z) ∘
        (gropeLeafCap G.grope i).disc.extMap) z))
    (hCol_inj : ∀ i, InjOn (gropeLeafCap G.grope i).disc.extMap
      {z : Euc4 | r_L i - 2 * δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L i})
    (hCol_disj_in : ∀ i, Disjoint
      ((gropeLeafCap G.grope i).disc.extMap '' {z : Euc4 | r_L i - δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_L i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ_L i})
      ((gropeLeafCap G.grope i).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < r_L i - δ_L i}))
    {b_C : FramedDiskBoundary M K_obs} (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    {Ω_G K_prot : Set M}
    (hΩ_open : IsOpen Ω_G) (hΩ_obs : Disjoint Ω_G K_obs) (hΩ_bdy : Disjoint Ω_G (range b_C.map))
    (hGuard_sub_Ω : p1bStep3_height2Grope_guardSet G r_L ⊆ Ω_G)
    (hKp_cl : IsClosed K_prot)
    (hKp_disj_guard : Disjoint K_prot (p1bStep3_height2Grope_guardSet G r_L))
    (hC_disj_Kp : Disjoint (range C.disc.core) K_prot) :
    ∃ (K_supp : Set M) (Φ_d : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ Ω_G \ K_prot ∧
      (∀ x ∉ K_supp, Φ_d x = x) ∧
      range C'.disc.framing = Φ_d '' range C.disc.framing ∧
      range C'.disc.core = Φ_d '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ_d (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) K_prot ∧
      Disjoint (range C'.disc.core) (p1bStep3_height2Grope_guardSet G r_L) := by
  obtain ⟨K_supp, Φ_d, C', h1, h2, h3, h4, h5, h6, h7, _, h8, h9, h10⟩ :=
    p3a_clear_height2Grope_guardSet_with_signSum orient G r_L δ_L hrL_lo hrL_lt1 hδL_pos hδL_small
      hCol_bij hCol_inj hCol_disj_in C hGen hΩ_open hΩ_obs hΩ_bdy hGuard_sub_Ω hKp_cl hKp_disj_guard hC_disj_Kp
  exact ⟨K_supp, Φ_d, C', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end ClearOneGuardSet

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p3a_clear_surfaceStage_upTo_Rcut
#print axioms Poincare4DModern.Core.p3a_clear_height2Grope_guardSet_with_signSum
#print axioms Poincare4DModern.Core.p3a_clear_height2Grope_guardSet_uncond
