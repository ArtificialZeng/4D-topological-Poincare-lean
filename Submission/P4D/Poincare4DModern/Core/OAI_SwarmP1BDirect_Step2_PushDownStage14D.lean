import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownTower4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4B-3c: Stage-1 Push-Down Corollaries (`OAI_SwarmP1BDirect_Step2_PushDownStage14D`)

Specializes `p1bStep2_pushDown_tower_to_root` to `ER : P1BDirectRerootedSixLevelRim D H5 l`:
1. `p1bStep2_pushDown_tower_to_stage1`: pushes ALL crossings of a generic cap `C` on Stages 2–6 of
   `ER` down onto off-rim Stage-1 hits ready for `p1bStep2_stage1_clear_all_hits`, staying inside
   `H5.U l`, fixing `C_avoid ∪ range collarMap ∪ Φ '' L ∪ OG.obstacleWExt`, and preserving
   `discSelfInterSignSum` and collar germ!
2. `p1bStep2_pushDown_stage6_hits_to_stage1_pairs`: when Stage 1 is initially clear (as after a
   Stage-6 boundary twist!), pushes all Stage-2..6 hits down into an explicit `pairs` list satisfying
   every hypothesis of `p1bStep2_stage1_clear_paired_hits_preserving_signSum` (`Δ discSelfInterSignSum = 0`!).

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

section Stage1PushDownCorollaries

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- Helper: builds `O_bdy` around `range b_C.map` disjoint from `Φ '' (h₁ i).support` for all `i`,
and proves `closure (O_bdy ∪ OG.obstacleWExt ∪ C_avoid ∪ (range collarMap ∪ Φ '' L))` is disjoint from
`Φ '' p1bStep2_towerAboveRoot ER.extra.T6.tower`. -/
private lemma p1bStep2_sixLevel_aboveRoot_protected
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (ER : P1BDirectRerootedSixLevelRim D H5 l)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hT : ER.extra.T6.tower = Tower.attach r₁ h₁)
    {b_C : FramedDiskBoundary M OG.obstacleWExt}
    (hb_disj_higher : ∀ i : r₁.Outlet, Disjoint (range b_C.map) (ER.extra.T6.Φ '' (h₁ i).support))
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj_active : Disjoint C_avoid (ER.extra.T6.Φ '' p1bStep2_towerActiveAboveRoot ER.extra.T6.tower)) :
    ∃ O_bdy : Set M,
      IsOpen O_bdy ∧ range b_C.map ⊆ O_bdy ∧
      Disjoint (closure (O_bdy ∪ OG.obstacleWExt ∪ C_avoid ∪ (range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L)))
        (ER.extra.T6.Φ '' p1bStep2_towerActiveAboveRoot ER.extra.T6.tower) := by
  let E := ER.extra
  have hAct_abv : p1bStep2_towerActiveAboveRoot E.T6.tower ⊆ p1bStep2_towerAboveRoot E.T6.tower :=
    p1bStep2_towerActiveAboveRoot_sub_aboveRoot E.T6.admissible
  have hAbv_eq : p1bStep2_towerAboveRoot E.T6.tower = ⋃ i : r₁.Outlet, (h₁ i).support := by
    rw [hT, p1bStep2_towerAboveRoot]; simp
  have hAbv_sub_W : p1bStep2_towerAboveRoot E.T6.tower ⊆ E.T6.W := by
    rw [hAbv_eq]; exact iUnion_subset fun i => ((Tower.child_subset h₁ i).trans (hT ▸ Subset.rfl)).trans
      (subset_union_left.trans E.T6.base_sub)
  have hAbv_cpt : IsCompact (E.T6.Φ '' p1bStep2_towerAboveRoot E.T6.tower) :=
    (p1bStep2_towerAboveRoot_compact E.T6.tower).image_of_continuousOn (E.T6.smooth.continuousOn.mono hAbv_sub_W)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hb_cpt : IsCompact (range b_C.map) := by
    have hcl : IsClosed attachingRegion := isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hcl.isCompact
    exact isCompact_range b_C.isEmbedding.continuous
  have hb_disj : Disjoint (range b_C.map) (E.T6.Φ '' p1bStep2_towerAboveRoot E.T6.tower) := by
    rw [hAbv_eq, image_iUnion, disjoint_iUnion_right]; exact hb_disj_higher
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hb_cpt.exists_cthickening_subset_open hAbv_cpt.isClosed.isOpen_compl
    (disjoint_left.mp hb_disj)
  let O_bdy : Set M := Metric.thickening δ (range b_C.map)
  have hCol_cpt : IsCompact (range E.T6.collar.collarMap ∪ E.T6.Φ '' E.T6.L) := by
    have hAnnulus : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnnulus
    have h1 : IsCompact (range E.T6.collar.collarMap) := isCompact_range E.T6.collar.isEmbedding.continuous
    have h2 : IsCompact (E.T6.Φ '' E.T6.L) :=
      E.T6.compactL.image_of_continuousOn (E.T6.smooth.continuousOn.mono (subset_union_right.trans E.T6.base_sub))
    exact h1.union h2
  refine ⟨O_bdy, Metric.isOpen_thickening, Metric.self_subset_thickening hδ_pos _, ?_⟩
  rw [closure_union, closure_union, closure_union, hC_cpt.isClosed.closure_eq, hCol_cpt.isClosed.closure_eq,
    disjoint_union_left, disjoint_union_left, disjoint_union_left]
  refine ⟨⟨⟨disjoint_left.mpr fun x hcl hx =>
      hδ_sub ((closure_minimal (Metric.thickening_subset_cthickening δ _) isClosed_cthickening) hcl) (image_mono hAct_abv hx), ?_⟩,
      hC_disj_active⟩, ?_⟩
  · have h1 : Disjoint (H5.U l) (closure OG.obstacleWExt) := disjoint_left.mpr fun x hx hcl => by
      obtain ⟨y, hyU, hyO⟩ := mem_closure_iff_nhds.mp hcl (H5.U l) (IsOpen.mem_nhds (H5.U_open l) hx)
      exact H5.U_sub_ext l hyU hyO
    exact h1.symm.mono_right ((image_mono (hAct_abv.trans hAbv_sub_W)).trans E.T6.image_sub)
  · exact (by rw [hAbv_eq, image_iUnion, disjoint_iUnion_right]; exact ER.collar_L_disj_higher r₁ h₁ hT :
      Disjoint _ (E.T6.Φ '' p1bStep2_towerAboveRoot E.T6.tower)).mono_right (image_mono hAct_abv)

set_option maxHeartbeats 2400000 in
/-- **Corollary 1 (`p1bStep2_pushDown_tower_to_stage1`)**:
Pushes ALL crossings of a generic cap `C` on Stages 2–6 of `ER : P1BDirectRerootedSixLevelRim D H5 l`
down onto off-rim Stage-1 hits ready for `p1bStep2_stage1_clear_all_hits`, staying inside `H5.U l`,
fixing `C_avoid ∪ range collarMap ∪ Φ '' L ∪ OG.obstacleWExt`, and preserving `discSelfInterSignSum`
and collar germ! -/
theorem p1bStep2_pushDown_tower_to_stage1
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (ER : P1BDirectRerootedSixLevelRim D H5 l)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hT : ER.extra.T6.tower = Tower.attach r₁ h₁)
    {b_C : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap P.orient C)
    (hGood : P1BStep2GoodTowerHits P.orient C ER.extra.T6.tower ER.extra.T6.Φ)
    (hCol_disj : Disjoint (range C.disc.core) (range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L))
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj_active : Disjoint C_avoid (ER.extra.T6.Φ '' p1bStep2_towerActiveAboveRoot ER.extra.T6.tower))
    (hb_disj_higher : ∀ i : r₁.Outlet, Disjoint (range b_C.map) (ER.extra.T6.Φ '' (h₁ i).support)) :
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      (∀ x ∉ ER.extra.T6.Φ '' ER.extra.T6.W, Φ x = x) ∧
      (∀ x ∈ C_avoid ∪ (range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L), Φ x = x) ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ H5.U l ∧
      Disjoint (range C'.disc.framing \ range C.disc.framing)
        (C_avoid ∪ (range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L)) ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      P1BStep2GenericCap P.orient C' ∧
      discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc ∧
      Disjoint (range C'.disc.core) (range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L) ∧
      (∀ i : r₁.Outlet, Disjoint (range C'.disc.core) (ER.extra.T6.Φ '' (h₁ i).support)) ∧
      {u : ClosedD2 | C'.disc.core u ∈ ER.extra.T6.Φ '' r₁.surface.image}.Finite ∧
      (∀ u : ClosedD2, C'.disc.core u ∈ ER.extra.T6.Φ '' r₁.surface.image →
        u.1 ∈ OpenD2 ∧ (∀ v : ClosedD2, C'.disc.core v = C'.disc.core u → v = u) ∧
        ∃ x ∈ r₁.surface.sites.regularInterior,
          ER.extra.T6.Φ (r₁.surface.parametrization x) = C'.disc.core u ∧
          C'.disc.core u ∉ range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L ∧
          p1bStep2_surfaceOrientedSign4D P.orient r₁.surface ER.extra.T6.Φ (discCoreMap4D C'.disc) u.1 x ≠ 0) := by
  let E := ER.extra
  obtain ⟨O_bdy, hO_o, hO_bdy, hZ_disj⟩ := p1bStep2_sixLevel_aboveRoot_protected ER hT hb_disj_higher hC_cpt hC_disj_active
  let Z_ext := O_bdy ∪ OG.obstacleWExt ∪ C_avoid ∪ (range E.T6.collar.collarMap ∪ E.T6.Φ '' E.T6.L)
  obtain ⟨Φ, C', _, _, _, _, hΦ_out, hΦ_Z, _, hFr, hFr_s, hCo, _, hGen', hsi', hgerm', hAbv_clear, hGood_r1, _, _, _, _⟩ :=
    p1bStep2_pushDown_tower_to_root P.orient E.T6.openW E.T6.smooth E.T6.injective E.T6.regular
      E.T6.tower r₁ h₁ hT E.T6.admissible (subset_union_left.trans E.T6.base_sub) C
      E.T6.openV (image_mono (subset_union_left.trans E.T6.base_sub)) hO_o hO_bdy
      (subset_union_left.trans (subset_union_left.trans subset_union_left))
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
      hZ_disj Set.finite_empty disjoint_bot_left hGen hGood
  have hCol_clear' : Disjoint (range C'.disc.core) (range E.T6.collar.collarMap ∪ E.T6.Φ '' E.T6.L) := by
    rw [hCo, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyCol
    exact disjoint_left.mp hCol_disj hyC ((Φ.injective (hΦ_Z _ (Or.inr hyCol)).symm) ▸ hyCol)
  have hHigher_clear : ∀ i : r₁.Outlet, Disjoint (range C'.disc.core) (E.T6.Φ '' (h₁ i).support) := by
    rw [hT, p1bStep2_towerAboveRoot] at hAbv_clear
    simp only [reduceCtorEq, ↓reduceIte, union_empty, image_iUnion, disjoint_iUnion_right] at hAbv_clear
    exact hAbv_clear
  refine ⟨Φ, C', hΦ_out, fun x hx => hΦ_Z x (hx.elim (fun h => Or.inl (Or.inr h)) Or.inr),
    hFr_s.trans (union_subset subset_union_left (E.T6.image_sub.trans subset_union_right)),
    disjoint_left.mpr fun y ⟨hy', hnotC⟩ hyCA => by
      rw [hFr] at hy'; obtain ⟨z, hzC, hzEq⟩ := hy'
      exact hnotC ((Φ.injective (hzEq.trans (hΦ_Z y (hyCA.elim (fun h => Or.inl (Or.inr h)) Or.inr)).symm)) ▸ hzC),
    hgerm', hGen', hsi', hCol_clear', hHigher_clear, hGood_r1.1, fun u hu => ?_⟩
  obtain ⟨hu_o, hu_u, x, hx_reg, hx_eq, hx_sgn⟩ := hGood_r1.2 u hu
  exact ⟨hu_o, hu_u, x, hx_reg, hx_eq, fun hc => disjoint_left.mp hCol_clear' (mem_range_self u) hc, hx_sgn⟩

set_option maxHeartbeats 2400000 in
/-- **Corollary 2 (`p1bStep2_pushDown_stage6_hits_to_stage1_pairs`)**:
When `C` is initially disjoint from Stage 1 (`r₁.surface.image`) and has good hits on Stages 2–6
(in particular after a Stage-6 boundary twist!), pushes all hits down onto Stage 1 as an explicit
`pairs : List (ClosedD2 × ClosedD2)` satisfying EVERY hypothesis of
`p1bStep2_stage1_clear_paired_hits_preserving_signSum` (`Δ discSelfInterSignSum = 0`!). -/
theorem p1bStep2_pushDown_stage6_hits_to_stage1_pairs
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (ER : P1BDirectRerootedSixLevelRim D H5 l)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hT : ER.extra.T6.tower = Tower.attach r₁ h₁)
    {b_C : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap P.orient C)
    (hGood : P1BStep2GoodTowerHits P.orient C ER.extra.T6.tower ER.extra.T6.Φ)
    (hStage1_clear : Disjoint (range C.disc.core) (ER.extra.T6.Φ '' r₁.surface.image))
    (hCol_disj : Disjoint (range C.disc.core) (range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L))
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj_active : Disjoint C_avoid (ER.extra.T6.Φ '' p1bStep2_towerActiveAboveRoot ER.extra.T6.tower))
    (hb_disj_higher : ∀ i : r₁.Outlet, Disjoint (range b_C.map) (ER.extra.T6.Φ '' (h₁ i).support)) :
    ∃ (C' : SmoothCap4D b_C) (pairs : List (ClosedD2 × ClosedD2)),
      range C'.disc.framing ⊆ range C.disc.framing ∪ H5.U l ∧
      Disjoint (range C'.disc.framing \ range C.disc.framing)
        (C_avoid ∪ (range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L)) ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      P1BStep2GenericCap P.orient C' ∧
      discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc ∧
      Disjoint (range C'.disc.core) (range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L) ∧
      (∀ i : r₁.Outlet, Disjoint (range C'.disc.core) (ER.extra.T6.Φ '' (h₁ i).support)) ∧
      (pairs.flatMap fun p => [p.1, p.2]).Nodup ∧
      {u : ClosedD2 | C'.disc.core u ∈ ER.extra.T6.Φ '' r₁.surface.image} =
        {u : ClosedD2 | u ∈ pairs.flatMap fun p => [p.1, p.2]} ∧
      (∀ u : ClosedD2, C'.disc.core u ∈ ER.extra.T6.Φ '' r₁.surface.image →
        u.1 ∈ OpenD2 ∧ (∀ v : ClosedD2, C'.disc.core v = C'.disc.core u → v = u) ∧
        ∃ x ∈ r₁.surface.sites.regularInterior,
          ER.extra.T6.Φ (r₁.surface.parametrization x) = C'.disc.core u ∧
          C'.disc.core u ∉ range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L ∧
          p1bStep2_surfaceOrientedSign4D P.orient r₁.surface ER.extra.T6.Φ (discCoreMap4D C'.disc) u.1 x ≠ 0) ∧
      (∀ p ∈ pairs, ∀ x₁ ∈ r₁.surface.sites.regularInterior, ∀ x₂ ∈ r₁.surface.sites.regularInterior,
        ER.extra.T6.Φ (r₁.surface.parametrization x₁) = C'.disc.core p.1 →
        ER.extra.T6.Φ (r₁.surface.parametrization x₂) = C'.disc.core p.2 →
        p1bStep2_surfaceOrientedSign4D P.orient r₁.surface ER.extra.T6.Φ (discCoreMap4D C'.disc) p.2.1 x₂ =
          - p1bStep2_surfaceOrientedSign4D P.orient r₁.surface ER.extra.T6.Φ (discCoreMap4D C'.disc) p.1.1 x₁) := by
  let E := ER.extra
  obtain ⟨O_bdy, hO_o, hO_bdy, hZ_disj⟩ := p1bStep2_sixLevel_aboveRoot_protected ER hT hb_disj_higher hC_cpt hC_disj_active
  let Z_ext := O_bdy ∪ OG.obstacleWExt ∪ C_avoid ∪ (range E.T6.collar.collarMap ∪ E.T6.Φ '' E.T6.L)
  have hR1_sub_W : r₁.surface.image ⊆ E.T6.W :=
    (r₁.body.trans (Tower.stage h₁)).trans (hT ▸ (subset_union_left.trans E.T6.base_sub))
  obtain ⟨Φ, C', _, pairs, _, _, _, hΦ_Z, _, hFr, hFr_s, hCo, _, hGen', hsi', hgerm', hAbv_clear, hGood_r1,
      hnd, _, hPar_eq, hpairs⟩ :=
    p1bStep2_pushDown_tower_to_root P.orient E.T6.openW E.T6.smooth E.T6.injective E.T6.regular
      E.T6.tower r₁ h₁ hT E.T6.admissible (subset_union_left.trans E.T6.base_sub) C
      E.T6.openV (image_mono (subset_union_left.trans E.T6.base_sub)) hO_o hO_bdy
      (subset_union_left.trans (subset_union_left.trans subset_union_left))
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
      hZ_disj Set.finite_empty disjoint_bot_left hGen hGood
  have hEmpty_C : {u : ClosedD2 | C.disc.core u ∈ E.T6.Φ '' r₁.surface.image} = ∅ := by
    ext u; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun hu => disjoint_left.mp hStage1_clear (mem_range_self u) hu
  have hCol_clear' : Disjoint (range C'.disc.core) (range E.T6.collar.collarMap ∪ E.T6.Φ '' E.T6.L) := by
    rw [hCo, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyCol
    exact disjoint_left.mp hCol_disj hyC ((Φ.injective (hΦ_Z _ (Or.inr hyCol)).symm) ▸ hyCol)
  have hHigher_clear : ∀ i : r₁.Outlet, Disjoint (range C'.disc.core) (E.T6.Φ '' (h₁ i).support) := by
    rw [hT, p1bStep2_towerAboveRoot] at hAbv_clear
    simp only [reduceCtorEq, ↓reduceIte, union_empty, image_iUnion, disjoint_iUnion_right] at hAbv_clear
    exact hAbv_clear
  refine ⟨C', pairs, hFr_s.trans (union_subset subset_union_left (E.T6.image_sub.trans subset_union_right)),
    disjoint_left.mpr fun y ⟨hy', hnotC⟩ hyCA => by
      rw [hFr] at hy'; obtain ⟨z, hzC, hzEq⟩ := hy'
      exact hnotC ((Φ.injective (hzEq.trans (hΦ_Z y (hyCA.elim (fun h => Or.inl (Or.inr h)) Or.inr)).symm)) ▸ hzC),
    hgerm', hGen', hsi', hCol_clear', hHigher_clear, hnd, by rw [hPar_eq, hEmpty_C, empty_union],
    fun u hu => let ⟨hu_o, hu_u, x, hx_reg, hx_eq, hx_sgn⟩ := hGood_r1.2 u hu
      ⟨hu_o, hu_u, x, hx_reg, hx_eq, fun hc => disjoint_left.mp hCol_clear' (mem_range_self u) hc, hx_sgn⟩,
    fun p hp x₁ hx₁ x₂ hx₂ he₁ he₂ => ?_⟩
  obtain ⟨q, hq, w₁, hw₁, w₂, hw₂, hx₁', hx₂', he₁', he₂', hsgn⟩ := hpairs p hp
  have hEq1 : x₁ = r₁.surface.sites.torusInclusion q (torusParam w₁) :=
    r₁.surface.embeddingOn_parametrization.injOn hx₁.1.1 hx₁'.1.1
      (E.T6.injective (hR1_sub_W (mem_image_of_mem _ hx₁.1.1)) (hR1_sub_W (mem_image_of_mem _ hx₁'.1.1)) (he₁.trans he₁'))
  have hEq2 : x₂ = r₁.surface.sites.torusInclusion q (torusParam w₂) :=
    r₁.surface.embeddingOn_parametrization.injOn hx₂.1.1 hx₂'.1.1
      (E.T6.injective (hR1_sub_W (mem_image_of_mem _ hx₂.1.1)) (hR1_sub_W (mem_image_of_mem _ hx₂'.1.1)) (he₂.trans he₂'))
  rw [hEq1, hEq2]; exact hsgn

end Stage1PushDownCorollaries

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_pushDown_tower_to_stage1
#print axioms Poincare4DModern.Core.p1bStep2_pushDown_stage6_hits_to_stage1_pairs
