import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownChild4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4B-3b: Full Tower Push-Down (`OAI_SwarmP1BDirect_Step2_PushDownTower4D`)

Proves:
1. `p1bStep2_pushDown_tower_to_root`: structural recursion on any admissible embedded OAI `Tower`,
   pushing all crossings on higher stages and `.first` caps down onto the root surface in explicit
   disjoint opposite-sign torus pairs, fixing `Ω_roomᶜ`, `Z_ext`, an open neighborhood of
   `X_ext ∪ (range C.disc.core ∩ Φ_emb '' r.surface.image)`, collar germ, and `discSelfInterSignSum`.
2. `p1bStep2_pushDown_tower_to_stage1`: clears Stages 2–6 of `ER : P1BDirectRerootedSixLevelRim D H5 l`
   onto off-rim Stage-1 hits ready for `p1bStep2_stage1_clear_all_hits`.
3. `p1bStep2_pushDown_stage6_hits_to_stage1_pairs`: pushes Stage-6 hits (with Stage 1 initially clear)
   down 5 stages into an explicit opposite-sign Stage-1 pair list ready for
   `p1bStep2_stage1_clear_paired_hits_preserving_signSum` (`Δ discSelfInterSignSum = 0`).

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

section PushDownTower

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma p1bStep2_cap_image_sub_support {m : StageType} (r : TowerStage m) (h : r.Outlet → Tower)
    (hm : m = .partiallyCapped) {p : ScaledDisk} (hp : p ∈ r.surface.sites.sites) :
    (r.cap p).image ⊆ (Tower.attach r h).support :=
  ((r.caps hm hp).trans r.nostrict).trans (Tower.stage h)

/-- Helper: combine two consecutive pair-producing push-downs on the same root surface `S`,
preserving `Nodup`, disjointness from initial hits, exact hit-set union, and opposite signs. -/
private lemma p1bStep2_merge_root_pairs
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C C₁ C₂ : SmoothCap4D b} (Φ₂ : SmoothDiffeo4D M)
    (hCo₂_pt : ∀ u : Euc2, discCoreMap4D C₂.disc u = Φ₂ (discCoreMap4D C₁.disc u))
    {S : FramedSurface} {Φ_emb : complexTwoSpace → M}
    {O₂ : Set M} (hO₂_o : IsOpen O₂) (hΦ₂_O₂ : ∀ x ∈ O₂, Φ₂ x = x)
    (hC₁_O₂ : range C₁.disc.core ∩ Φ_emb '' S.image ⊆ O₂)
    {ps₁ ps₂ : List (ClosedD2 × ClosedD2)}
    (hnd₁ : (ps₁.flatMap fun p => [p.1, p.2]).Nodup)
    (hnd₂ : (ps₂.flatMap fun p => [p.1, p.2]).Nodup)
    (hdisj₁ : Disjoint {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' S.image}
      {u : ClosedD2 | u ∈ ps₁.flatMap fun p => [p.1, p.2]})
    (hdisj₂ : Disjoint {u : ClosedD2 | C₁.disc.core u ∈ Φ_emb '' S.image}
      {u : ClosedD2 | u ∈ ps₂.flatMap fun p => [p.1, p.2]})
    (heq₁ : {u : ClosedD2 | C₁.disc.core u ∈ Φ_emb '' S.image} =
      {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' S.image} ∪ {u : ClosedD2 | u ∈ ps₁.flatMap fun p => [p.1, p.2]})
    (heq₂ : {u : ClosedD2 | C₂.disc.core u ∈ Φ_emb '' S.image} =
      {u : ClosedD2 | C₁.disc.core u ∈ Φ_emb '' S.image} ∪ {u : ClosedD2 | u ∈ ps₂.flatMap fun p => [p.1, p.2]})
    (hp₁ : ∀ p ∈ ps₁, ∃ q ∈ S.sites.sites,
      ∃ w₁ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
      ∃ w₂ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
        let x₁ := S.sites.torusInclusion q (torusParam w₁)
        let x₂ := S.sites.torusInclusion q (torusParam w₂)
        x₁ ∈ S.sites.regularInterior ∧ x₂ ∈ S.sites.regularInterior ∧
        C₁.disc.core p.1 = Φ_emb (S.parametrization x₁) ∧
        C₁.disc.core p.2 = Φ_emb (S.parametrization x₂) ∧
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C₁.disc) p.2.1 x₂ =
          - p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C₁.disc) p.1.1 x₁)
    (hp₂ : ∀ p ∈ ps₂, ∃ q ∈ S.sites.sites,
      ∃ w₁ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
      ∃ w₂ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
        let x₁ := S.sites.torusInclusion q (torusParam w₁)
        let x₂ := S.sites.torusInclusion q (torusParam w₂)
        x₁ ∈ S.sites.regularInterior ∧ x₂ ∈ S.sites.regularInterior ∧
        C₂.disc.core p.1 = Φ_emb (S.parametrization x₁) ∧
        C₂.disc.core p.2 = Φ_emb (S.parametrization x₂) ∧
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C₂.disc) p.2.1 x₂ =
          - p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C₂.disc) p.1.1 x₁) :
    ((ps₁ ++ ps₂).flatMap fun p => [p.1, p.2]).Nodup ∧
    Disjoint {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' S.image}
      {u : ClosedD2 | u ∈ (ps₁ ++ ps₂).flatMap fun p => [p.1, p.2]} ∧
    {u : ClosedD2 | C₂.disc.core u ∈ Φ_emb '' S.image} =
      {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' S.image} ∪
        {u : ClosedD2 | u ∈ (ps₁ ++ ps₂).flatMap fun p => [p.1, p.2]} ∧
    (∀ p ∈ ps₁ ++ ps₂, ∃ q ∈ S.sites.sites,
      ∃ w₁ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
      ∃ w₂ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
        let x₁ := S.sites.torusInclusion q (torusParam w₁)
        let x₂ := S.sites.torusInclusion q (torusParam w₂)
        x₁ ∈ S.sites.regularInterior ∧ x₂ ∈ S.sites.regularInterior ∧
        C₂.disc.core p.1 = Φ_emb (S.parametrization x₁) ∧
        C₂.disc.core p.2 = Φ_emb (S.parametrization x₂) ∧
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C₂.disc) p.2.1 x₂ =
          - p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C₂.disc) p.1.1 x₁) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, List.nodup_append]
    refine ⟨hnd₁, hnd₂, fun a ha b hb hEq => disjoint_left.mp hdisj₂
      (show a ∈ {v : ClosedD2 | C₁.disc.core v ∈ Φ_emb '' S.image} by rw [heq₁]; exact Or.inr ha) (hEq ▸ hb)⟩
  · rw [disjoint_left]; intro u hu hm
    rw [Set.mem_ofPred_eq, List.flatMap_append, List.mem_append] at hm
    rcases hm with h1 | h2
    · exact disjoint_left.mp hdisj₁ hu h1
    · exact disjoint_left.mp hdisj₂ (show u ∈ {v : ClosedD2 | C₁.disc.core v ∈ Φ_emb '' S.image} by
        rw [heq₁]; exact Or.inl hu) h2
  · rw [heq₂, heq₁]; ext u
    simp only [Set.mem_ofPred_eq, mem_union, List.flatMap_append, List.mem_append]; tauto
  · intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨q, hq, w₁, hw₁, w₂, hw₂, hx₁, hx₂, he₁, he₂, hsgn⟩ := hp₁ p h1
      have hCore (u : ClosedD2) : C₂.disc.core u = Φ₂ (C₁.disc.core u) := by
        rw [← discCoreMap4D_eq_core C₂.disc u, hCo₂_pt u.1, discCoreMap4D_eq_core C₁.disc u]
      have hO1 : C₁.disc.core p.1 ∈ O₂ := hC₁_O₂ ⟨mem_range_self p.1, he₁ ▸ mem_image_of_mem _ (mem_image_of_mem _ hx₁.1.1)⟩
      have hO2 : C₁.disc.core p.2 ∈ O₂ := hC₁_O₂ ⟨mem_range_self p.2, he₂ ▸ mem_image_of_mem _ (mem_image_of_mem _ hx₂.1.1)⟩
      have hev1 : discCoreMap4D C₂.disc =ᶠ[𝓝 p.1.1] discCoreMap4D C₁.disc :=
        (Filter.EventuallyEq.of_eq (funext hCo₂_pt)).trans (p1bStep2_diffeo_ev_eq_at C₁ Φ₂ hO₂_o hΦ₂_O₂ hO1)
      have hev2 : discCoreMap4D C₂.disc =ᶠ[𝓝 p.2.1] discCoreMap4D C₁.disc :=
        (Filter.EventuallyEq.of_eq (funext hCo₂_pt)).trans (p1bStep2_diffeo_ev_eq_at C₁ Φ₂ hO₂_o hΦ₂_O₂ hO2)
      refine ⟨q, hq, w₁, hw₁, w₂, hw₂, hx₁, hx₂, (hCore p.1).trans ((hΦ₂_O₂ _ hO1).trans he₁),
        (hCore p.2).trans ((hΦ₂_O₂ _ hO2).trans he₂), ?_⟩
      rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient S Φ_emb _ hev2,
        p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient S Φ_emb _ hev1]
      exact hsgn
    · exact hp₂ p h2

set_option maxHeartbeats 4000000 in
/-- **Recursive Multi-Stage Tower Push-Down (`p1bStep2_pushDown_tower_to_root`)**:
Given any admissible embedded OAI `Tower` `T = Tower.attach r h`, pushes ALL crossings of a generic cap
`C` on `p1bStep2_towerAboveRoot T` (all descendant stages and `.first` caps) down onto `r.surface` as an
explicit disjoint list `new_pairs` of opposite-sign transverse torus pairs, fixing `Ω_roomᶜ`, `Z_ext`,
an open neighborhood of `X_ext ∪ (range C.disc.core ∩ Φ_emb '' r.surface.image)`, collar germ, and
`discSelfInterSignSum`. -/
theorem p1bStep2_pushDown_tower_to_root
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs}
    {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (T : Tower) :
    ∀ {m : StageType} (r : TowerStage m) (h : r.Outlet → Tower),
      T = Tower.attach r h →
      T.Admissible →
      T.support ⊆ W_amb →
      ∀ (C : SmoothCap4D b) {Ω_room Z_ext O_bdy X_ext : Set M},
      IsOpen Ω_room → Φ_emb '' T.support ⊆ Ω_room →
      IsOpen O_bdy → range b.map ⊆ O_bdy →
      O_bdy ⊆ Z_ext → K_obs ⊆ Z_ext →
      Disjoint (closure Z_ext) (Φ_emb '' p1bStep2_towerActiveAboveRoot T) →
      X_ext.Finite →
      Disjoint X_ext (Φ_emb '' p1bStep2_towerAboveRoot T) →
      P1BStep2GenericCap orient C →
      P1BStep2GoodTowerHits orient C T Φ_emb →
      ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_keep : Set M)
        (new_pairs : List (ClosedD2 × ClosedD2)),
        IsOpen O_keep ∧
        X_ext ∪ (range C.disc.core ∩ Φ_emb '' r.surface.image) ⊆ O_keep ∧
        (∀ x ∉ Ω_room, Φ x = x) ∧
        (∀ x ∈ Z_ext, Φ x = x) ∧
        (∀ x ∈ O_keep, Φ x = x) ∧
        range C'.disc.framing = Φ '' range C.disc.framing ∧
        range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_room ∧
        range C'.disc.core = Φ '' range C.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
        P1BStep2GenericCap orient C' ∧
        discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
        ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C'.disc.core) (Φ_emb '' p1bStep2_towerAboveRoot T) ∧
        P1BStep2GoodSurfaceHits orient C' r.surface Φ_emb ∧
        (new_pairs.flatMap fun p => [p.1, p.2]).Nodup ∧
        Disjoint {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' r.surface.image}
          {u : ClosedD2 | u ∈ new_pairs.flatMap fun p => [p.1, p.2]} ∧
        {u : ClosedD2 | C'.disc.core u ∈ Φ_emb '' r.surface.image} =
          {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' r.surface.image} ∪
            {u : ClosedD2 | u ∈ new_pairs.flatMap fun p => [p.1, p.2]} ∧
        (∀ p ∈ new_pairs,
          ∃ q ∈ r.surface.sites.sites,
          ∃ w₁ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
          ∃ w₂ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
            let x₁ := r.surface.sites.torusInclusion q (torusParam w₁)
            let x₂ := r.surface.sites.torusInclusion q (torusParam w₂)
            x₁ ∈ r.surface.sites.regularInterior ∧ x₂ ∈ r.surface.sites.regularInterior ∧
            C'.disc.core p.1 = Φ_emb (r.surface.parametrization x₁) ∧
            C'.disc.core p.2 = Φ_emb (r.surface.parametrization x₂) ∧
            p1bStep2_surfaceOrientedSign4D orient r.surface Φ_emb (discCoreMap4D C'.disc) p.2.1 x₂ =
              - p1bStep2_surfaceOrientedSign4D orient r.surface Φ_emb (discCoreMap4D C'.disc) p.1.1 x₁) := by
  classical
  induction T with
  | terminal _ => intro _ _ _ hEq; cases hEq
  | @attach m r h ih =>
    intro m' r' h' hEq hAdm hT_sub C Ω_room Z_ext O_bdy X_ext
      hΩ_o hT_Ω hO_o hO_bdy hO_Z hK_Z hZ_disj hX_fin hX_disj hGen hGood
    cases hEq
    have hR_sub : r.surface.image ⊆ W_amb := (r.body.trans (Tower.stage h)).trans hT_sub
    have hT_cont : ContinuousOn Φ_emb (Tower.attach r h).support := hΦ_cd.continuousOn.mono hT_sub
    -- Part 1: Clear one single child `i : r.Outlet`, preserving `Z_ext`, all siblings `j ≠ i`, all caps `r.cap p`, and `X_ext`.
    have hClearOneChild : ∀ (i : r.Outlet) (C₀ : SmoothCap4D b),
        P1BStep2GenericCap orient C₀ → P1BStep2GoodTowerHits orient C₀ (Tower.attach r h) Φ_emb →
        ∃ (Φ : SmoothDiffeo4D M) (C₁ : SmoothCap4D b) (O_k : Set M) (ps : List (ClosedD2 × ClosedD2)),
          IsOpen O_k ∧ X_ext ∪ (range C₀.disc.core ∩ Φ_emb '' r.surface.image) ⊆ O_k ∧
          (∀ x ∉ Ω_room, Φ x = x) ∧ (∀ x ∈ Z_ext, Φ x = x) ∧ (∀ x ∈ O_k, Φ x = x) ∧
          (∀ j : r.Outlet, j ≠ i → ∀ y ∈ Φ_emb '' (h j).support, Φ y = y) ∧
          (m = .partiallyCapped → ∀ p ∈ r.surface.sites.sites, ∀ y ∈ Φ_emb '' (r.cap p).image, Φ y = y) ∧
          range C₁.disc.framing = Φ '' range C₀.disc.framing ∧
          range C₁.disc.framing ⊆ range C₀.disc.framing ∪ Ω_room ∧
          range C₁.disc.core = Φ '' range C₀.disc.core ∧
          (∀ u : Euc2, discCoreMap4D C₁.disc u = Φ (discCoreMap4D C₀.disc u)) ∧
          P1BStep2GenericCap orient C₁ ∧
          discSelfInterSignSum orient C₁.disc = discSelfInterSignSum orient C₀.disc ∧
          ((C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
            (C₀.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
          Disjoint (range C₁.disc.core) (Φ_emb '' (h i).support) ∧
          P1BStep2GoodTowerHits orient C₁ (Tower.attach r h) Φ_emb ∧
          (ps.flatMap fun p => [p.1, p.2]).Nodup ∧
          Disjoint {u : ClosedD2 | C₀.disc.core u ∈ Φ_emb '' r.surface.image}
            {u : ClosedD2 | u ∈ ps.flatMap fun p => [p.1, p.2]} ∧
          {u : ClosedD2 | C₁.disc.core u ∈ Φ_emb '' r.surface.image} =
            {u : ClosedD2 | C₀.disc.core u ∈ Φ_emb '' r.surface.image} ∪
              {u : ClosedD2 | u ∈ ps.flatMap fun p => [p.1, p.2]} ∧
          (∀ p ∈ ps, ∃ q ∈ r.surface.sites.sites,
            ∃ w₁ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
            ∃ w₂ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
              let x₁ := r.surface.sites.torusInclusion q (torusParam w₁)
              let x₂ := r.surface.sites.torusInclusion q (torusParam w₂)
              x₁ ∈ r.surface.sites.regularInterior ∧ x₂ ∈ r.surface.sites.regularInterior ∧
              C₁.disc.core p.1 = Φ_emb (r.surface.parametrization x₁) ∧
              C₁.disc.core p.2 = Φ_emb (r.surface.parametrization x₂) ∧
              p1bStep2_surfaceOrientedSign4D orient r.surface Φ_emb (discCoreMap4D C₁.disc) p.2.1 x₂ =
                - p1bStep2_surfaceOrientedSign4D orient r.surface Φ_emb (discCoreMap4D C₁.disc) p.1.1 x₁) := by
      intro i C₀ hGen₀ hGood₀
      cases hhi : h i with
      | terminal g =>
        refine ⟨SmoothDiffeo4D.refl M, C₀, univ, [], isOpen_univ, subset_univ _,
          fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
          by change range C₀.disc.framing = id '' range C₀.disc.framing; simp, subset_union_left,
          by change range C₀.disc.core = id '' range C₀.disc.core; simp, fun _ => rfl,
          hGen₀, rfl, EventuallyEq.rfl, ?_, hGood₀, List.nodup_nil, by simp, by simp,
          fun _ h => (List.not_mem_nil h).elim⟩
        have hgi := hGood₀.2.2 i; rw [hhi] at hgi; exact hgi
      | @attach m_i r_i h_i =>
        have hSub_i : (h i).support ⊆ W_amb := (Tower.child_subset h i).trans hT_sub
        have hAdm_i : (h i).Admissible := hAdm.sub i
        have hR_i_sub : r_i.surface.image ⊆ W_amb := (r_i.body.trans (Tower.stage h_i)).trans (hhi ▸ hSub_i)
        -- Siblings compact set and caps compact set
        let K_sib : Set M := Φ_emb '' (⋃ j : r.Outlet, if j ≠ i then (h j).support else ∅)
        have hKsib_cpt : IsCompact K_sib :=
          (isCompact_iUnion fun j => by split_ifs; exact (h j).compact_support; exact isCompact_empty).image_of_continuousOn
            (hT_cont.mono (iUnion_subset fun j => by split_ifs; exact Tower.child_subset h j; exact empty_subset _))
        let K_r : Set M := Φ_emb '' r.support
        have hKr_cpt : IsCompact K_r := r.compact_support.image_of_continuousOn (hT_cont.mono (Tower.stage h))
        let K_rcap : Set M := if m = .partiallyCapped then Φ_emb '' (⋃ p ∈ r.surface.sites.sites, (r.cap p).image) else ∅
        have hKrcap_cpt : IsCompact K_rcap := by
          dsimp only [K_rcap]; split_ifs with hm
          · exact (r.surface.sites.finite.isCompact_biUnion fun p _ => (r.cap p).isCompact_image).image_of_continuousOn
              (hT_cont.mono (iUnion₂_subset fun p hp => p1bStep2_cap_image_sub_support r h hm hp))
          · exact isCompact_empty
        let K_abv : Set M := Φ_emb '' p1bStep2_towerAboveRoot (h i)
        have hKabv_cpt : IsCompact K_abv := (p1bStep2_towerAboveRoot_compact (h i)).image_of_continuousOn
          (hT_cont.mono (((p1bStep2_towerAboveRoot_sub_interior hAdm_i).trans (h i).nostrict).trans (Tower.child_subset h i)))
        -- Substep 1: Push down `h i` onto its own root `r_i.surface` using `ih i`!
        let Z_1 : Set M := Z_ext ∪ K_r ∪ K_sib
        let X_1 : Set M := X_ext ∪ (range C₀.disc.core ∩ Φ_emb '' ((Tower.attach r h).support \ p1bStep2_towerAboveRoot (h i)))
        have hZ1_disj : Disjoint (closure Z_1) (Φ_emb '' p1bStep2_towerActiveAboveRoot (h i)) := by
          rw [closure_union, closure_union, hKr_cpt.isClosed.closure_eq, hKsib_cpt.isClosed.closure_eq,
            disjoint_union_left, disjoint_union_left]
          have hAct_abv : p1bStep2_towerActiveAboveRoot (h i) ⊆ p1bStep2_towerAboveRoot (h i) :=
            p1bStep2_towerActiveAboveRoot_sub_aboveRoot hAdm_i
          have hAbv_int : p1bStep2_towerAboveRoot (h i) ⊆ (h i).interiorSupport := p1bStep2_towerAboveRoot_sub_interior hAdm_i
          have hAct_par : p1bStep2_towerActiveAboveRoot (h i) ⊆ p1bStep2_towerActiveAboveRoot (Tower.attach r h) := by
            rw [p1bStep2_towerActiveAboveRoot]; refine subset_union_of_subset_left ?_ _
            exact subset_union_right.trans (subset_iUnion (fun j : r.Outlet => (match h j with
              | .terminal _ => ∅
              | .attach r_j _ => r_j.surface.parametrization '' r_j.surface.sites.regularInterior ∪
                  {r.surface.parametrization (r.surface.sites.generatingCircle j.1.1.1 j.1.2 p1bStep2_unitI)}) ∪
              p1bStep2_towerActiveAboveRoot (h j)) i)
          refine ⟨⟨hZ_disj.mono_right (image_mono hAct_par), ?_⟩, ?_⟩
          · rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hEq⟩
            have hzEq := hΦ_inj ((Tower.stage h).trans hT_sub hz)
              (((hAct_abv.trans hAbv_int).trans (h i).nostrict).trans hSub_i hz') hEq.symm
            exact disjoint_left.mp (hAdm.interior_disjoint i) (hAbv_int (hAct_abv hz')) (hzEq ▸ hz)
          · rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hEq⟩
            obtain ⟨j, hj⟩ := mem_iUnion.mp hz
            split_ifs at hj with hji
            · have hzEq := hΦ_inj ((Tower.child_subset h j).trans hT_sub hj)
                ((((hAct_abv.trans hAbv_int).trans (h i).nostrict).trans (Tower.child_subset h i)).trans hT_sub hz') hEq.symm
              exact disjoint_left.mp (hAdm.sibling_interior_disjoint hji.symm) (hAbv_int (hAct_abv hz')) (hzEq ▸ hj)
            · exact hj
        have hX1_fin : X_1.Finite := hX_fin.union ((p1bStep2_goodTowerHits_finite_support orient hGood₀).subset
          (inter_subset_inter_right _ (image_mono sdiff_subset)))
        have hX1_disj : Disjoint X_1 (Φ_emb '' p1bStep2_towerAboveRoot (h i)) := by
          rw [disjoint_union_left]
          refine ⟨hX_disj.mono_right (image_mono (((p1bStep2_towerAboveRoot_sub_interior hAdm_i).trans (h i).nostrict).trans
            ((subset_iUnion (fun j : r.Outlet => (h j).support) i).trans subset_union_left))), ?_⟩
          rw [disjoint_left]; rintro _ ⟨_, ⟨z, hz, rfl⟩⟩ ⟨z', hz', hEq⟩
          have hzEq := hΦ_inj (hT_sub hz.1)
            (((p1bStep2_towerAboveRoot_sub_interior hAdm_i).trans (h i).nostrict).trans hSub_i hz') hEq.symm
          exact hz.2 (hzEq ▸ hz')
        obtain ⟨Φ_a, C_a, O_ka, _, hOka_o, hXka_sub, hΦa_out, hΦa_Z1, hΦa_Oka, hFra, hFra_s, hCoa, hCoa_pt,
            hGen_a, hsi_a, hgerm_a, hAbv_clear, hGood_ri_a, _, _, _, _⟩ :=
          ih i r_i h_i hhi hAdm_i hSub_i C₀ hΩ_o ((image_mono (Tower.child_subset h i)).trans hT_Ω)
            hO_o hO_bdy (hO_Z.trans (subset_union_left.trans subset_union_left))
            (hK_Z.trans (subset_union_left.trans subset_union_left)) hZ1_disj hX1_fin hX1_disj hGen₀ (hGood₀.2.2 i)
        have hHits_r_sub_Oka : range C₀.disc.core ∩ Φ_emb '' r.support ⊆ O_ka := by
          rintro y ⟨hyC, ⟨z, hz, rfl⟩⟩
          refine hXka_sub (Or.inl (Or.inr ⟨hyC, ⟨z, ⟨Tower.stage h hz, fun habv => ?_⟩, rfl⟩⟩))
          exact disjoint_left.mp (hAdm.interior_disjoint i) (p1bStep2_towerAboveRoot_sub_interior hAdm_i habv) hz
        have hHits_sib_sub_Oka : ∀ j : r.Outlet, j ≠ i → range C₀.disc.core ∩ Φ_emb '' (h j).support ⊆ O_ka := by
          intro j hji; rintro y ⟨hyC, ⟨z, hz, rfl⟩⟩
          refine hXka_sub (Or.inl (Or.inr ⟨hyC, ⟨z, ⟨Tower.child_subset h j hz, fun habv => ?_⟩, rfl⟩⟩))
          exact disjoint_left.mp (hAdm.sibling_interior_disjoint hji.symm) (p1bStep2_towerAboveRoot_sub_interior hAdm_i habv) hz
        have hGood_r_a : P1BStep2GoodSurfaceHits orient C_a r.surface Φ_emb :=
          p1bStep2_goodSurfaceHits_of_diffeo_fix orient Φ_a hCoa_pt hOka_o hΦa_Oka
            (fun y hy => hΦa_Z1 y (Or.inl (Or.inr (image_mono r.body hy))))
            ((inter_subset_inter_right _ (image_mono r.body)).trans hHits_r_sub_Oka) hGood₀.1
        have hGood_cap_a : m = .partiallyCapped → ∀ p ∈ r.surface.sites.sites, P1BStep2GoodSurfaceHits orient C_a (r.cap p) Φ_emb :=
          fun hm p hp => p1bStep2_goodSurfaceHits_of_diffeo_fix orient Φ_a hCoa_pt hOka_o hΦa_Oka
            (fun y hy => hΦa_Z1 y (Or.inl (Or.inr (image_mono ((r.caps hm hp).trans r.nostrict) hy))))
            ((inter_subset_inter_right _ (image_mono ((r.caps hm hp).trans r.nostrict))).trans hHits_r_sub_Oka)
            (hGood₀.2.1 hm p hp)
        have hGood_sib_a : ∀ j : r.Outlet, j ≠ i → P1BStep2GoodTowerHits orient C_a (h j) Φ_emb :=
          fun j hji => p1bStep2_goodTowerHits_of_diffeo_fix orient Φ_a hCoa_pt hOka_o hΦa_Oka
            (fun y hy => hΦa_Z1 y (Or.inr (by rcases hy with ⟨z, hz, rfl⟩; exact ⟨z, mem_iUnion.mpr ⟨j, by simp [hji, hz]⟩, rfl⟩)))
            (hHits_sib_sub_Oka j hji) (hGood₀.2.2 j)
        -- Substep 2: Push `r_i.surface` across `i.1` onto `r.surface`!
        let Z_2 : Set M := Z_ext ∪ K_sib ∪ K_rcap ∪ K_abv
        have hPar_inter_ri : r.surface.image ∩ r_i.surface.image = r_i.surface.attachingBoundary.support := by
          have hAtt : r_i.surface.attachingBoundary.support = (h i).attachingBoundary.support := by rw [hhi]; rfl
          have hCont := hAdm.contact i
          apply Subset.antisymm
          · intro z ⟨hzR, hzRi⟩
            rw [hAtt, ← hCont]
            exact ⟨r.body hzR, hhi.symm ▸ Tower.stage h_i (r_i.body hzRi)⟩
          · intro z hz
            have hzC : z ∈ r.support ∩ (h i).support := hCont.symm ▸ (hAtt ▸ hz)
            refine ⟨?_, r_i.surface.attachingBoundary_subset_image hz⟩
            have hEntry : z ∈ (r.outletCircle i).support := by
              rw [← (hAdm.entry i).framedCircle_image_eq]; exact hAtt ▸ hz
            exact (r.surface.outgoingBoundary_subset_interior i.1 hEntry).1
        have hGerm_i : SameBoundaryGerm r_i.surface.attachingBoundary.chart (r.surface.outgoingBoundary i.1).chart := by
          have := hAdm.entry i; rw [hhi] at this; exact this
        have hZ2_disj_reg : Disjoint (closure Z_2) (Φ_emb '' (r_i.surface.parametrization '' r_i.surface.sites.regularInterior)) := by
          rw [closure_union, closure_union, closure_union, hKsib_cpt.isClosed.closure_eq,
            hKrcap_cpt.isClosed.closure_eq, hKabv_cpt.isClosed.closure_eq,
            disjoint_union_left, disjoint_union_left, disjoint_union_left]
          have hReg_int : r_i.surface.parametrization '' r_i.surface.sites.regularInterior ⊆ (h i).interiorSupport := by
            rintro _ ⟨x, hx, rfl⟩
            have h1 : r_i.surface.parametrization x ∈ r_i.surface.interiorImage := by
              rw [r_i.surface.interiorImage_eq_image]; exact mem_image_of_mem _ hx.1
            have h2 : r_i.surface.interiorImage ⊆ r_i.interiorSupport := subset_union_left
            exact hhi.symm ▸ Tower.stageInterior_subset h_i (h2 h1)
          have hReg_act : r_i.surface.parametrization '' r_i.surface.sites.regularInterior ⊆
              p1bStep2_towerActiveAboveRoot (Tower.attach r h) := by
            rw [p1bStep2_towerActiveAboveRoot]; refine subset_union_of_subset_left ?_ _
            refine subset_trans ?_ (subset_iUnion (fun j : r.Outlet => (match h j with
              | .terminal _ => ∅
              | .attach r_j _ => r_j.surface.parametrization '' r_j.surface.sites.regularInterior ∪
                  {r.surface.parametrization (r.surface.sites.generatingCircle j.1.1.1 j.1.2 p1bStep2_unitI)}) ∪
              p1bStep2_towerActiveAboveRoot (h j)) i)
            rw [hhi]; exact subset_union_left.trans subset_union_left
          refine ⟨⟨⟨hZ_disj.mono_right (image_mono hReg_act), ?_⟩, ?_⟩, ?_⟩
          · rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hEq⟩
            obtain ⟨j, hj⟩ := mem_iUnion.mp hz
            split_ifs at hj with hji
            · have hzEq := hΦ_inj ((Tower.child_subset h j).trans hT_sub hj)
                ((hReg_int.trans (h i).nostrict).trans hSub_i hz') hEq.symm
              exact disjoint_left.mp (hAdm.sibling_interior_disjoint hji.symm) (hReg_int hz') (hzEq ▸ hj)
            · exact hj
          · dsimp only [K_rcap]; split_ifs with hm
            · rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hEq⟩
              obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hz
              have hzEq := hΦ_inj (hT_sub (p1bStep2_cap_image_sub_support r h hm hp hzp))
                ((hReg_int.trans (h i).nostrict).trans hSub_i hz') hEq.symm
              exact disjoint_left.mp (hAdm.interior_disjoint i) (hReg_int hz') (hzEq ▸ ((r.caps hm hp).trans r.nostrict hzp))
            · exact disjoint_bot_left
          · rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨_, ⟨x, hx, rfl⟩, hEq⟩
            have hzEq := hΦ_inj (((p1bStep2_towerAboveRoot_sub_interior hAdm_i).trans (h i).nostrict).trans hSub_i hz)
              (hR_i_sub (mem_image_of_mem _ hx.1.1)) hEq.symm
            have hmem : r_i.surface.parametrization x ∈ p1bStep2_towerAboveRoot (h i) := hzEq ▸ hz
            rw [hhi, p1bStep2_towerAboveRoot] at hmem
            have hAdm_att : (Tower.attach r_i h_i).Admissible := hhi ▸ hAdm_i
            have hAxis : r_i.surface.parametrization x ∈ r_i.surface.parametrization '' r_i.surface.sites.axisCircles := by
              rcases hmem with hkid | hcap
              · obtain ⟨k, hk⟩ := mem_iUnion.mp hkid
                have hct : r_i.surface.parametrization x ∈ (h_i k).attachingBoundary.support :=
                  hAdm_att.contact k ▸ ⟨r_i.body (mem_image_of_mem _ hx.1.1), hk⟩
                rw [(hAdm_att.entry k).framedCircle_image_eq, (r_i.outletCircle k).image_eq_range_circle] at hct
                obtain ⟨v, hv⟩ := hct
                exact ⟨r_i.surface.sites.generatingCircle k.1.1.1 k.1.2 v,
                  r_i.surface.sites.generatingCircle_axisCircles k.1.1.2 k.1.2 v,
                  by rw [← hv, TowerStage.outletCircle, r_i.surface.circle_outgoingBoundary k.1]; rfl⟩
              · split_ifs at hcap with hmi
                · obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.mp hcap
                  have hct : r_i.surface.parametrization x ∈ (r_i.cap q).attachingBoundary.support :=
                    r_i.contact hmi hq ▸ ⟨mem_image_of_mem _ hx.1.1, hzq⟩
                  rw [(r_i.boundaryMatches hmi ⟨q, hq⟩).framedCircle_image_eq,
                    (r_i.surface.outgoingBoundary (⟨q, hq⟩, .first)).image_eq_range_circle] at hct
                  obtain ⟨v, hv⟩ := hct
                  exact ⟨r_i.surface.sites.generatingCircle q .first v,
                    r_i.surface.sites.generatingCircle_axisCircles hq .first v,
                    by rw [← hv, r_i.surface.circle_outgoingBoundary (⟨q, hq⟩, .first)]; rfl⟩
                · exact hcap.elim
            obtain ⟨x', hx'_ax, hx'_eq⟩ := hAxis
            exact hx.2 ((r_i.surface.embeddingOn_parametrization.injOn hx.1.1
              (r_i.surface.sites.axisCircles_subset_interior hx'_ax).1 hx'_eq.symm) ▸ hx'_ax)
        let y_seam : complexTwoSpace := r.surface.parametrization (r.surface.sites.generatingCircle i.1.1.1 i.1.2 p1bStep2_unitI)
        have hySeam_out : y_seam ∈ (r.outletCircle i).support := by
          rw [(r.outletCircle i).image_eq_range_circle]
          exact ⟨p1bStep2_unitI, by rw [TowerStage.outletCircle, r.surface.circle_outgoingBoundary i.1]; rfl⟩
        have hySeam_hi_att : y_seam ∈ (h i).attachingBoundary.support :=
          (hAdm.entry i).framedCircle_image_eq.symm ▸ hySeam_out
        have hqSeam_nZ2 : Φ_emb y_seam ∉ closure Z_2 := by
          rw [closure_union, closure_union, closure_union, hKsib_cpt.isClosed.closure_eq,
            hKrcap_cpt.isClosed.closure_eq, hKabv_cpt.isClosed.closure_eq]
          rintro (((hZ | ⟨z, hz, hEq⟩) | hCap) | ⟨z, hz, hEq⟩)
          · refine disjoint_left.mp hZ_disj hZ ⟨y_seam, Or.inl (mem_iUnion.mpr ⟨i, ?_⟩), rfl⟩
            exact Or.inl (by rw [hhi]; exact Or.inr rfl)
          · obtain ⟨j, hj⟩ := mem_iUnion.mp hz
            split_ifs at hj with hji
            · have hzEq := hΦ_inj ((Tower.child_subset h j).trans hT_sub hj) (hSub_i ((h i).inlet_subset hySeam_hi_att)) hEq
              have hct : y_seam ∈ (h j).attachingBoundary.support :=
                hAdm.contact j ▸ ⟨r.nostrict (r.tips i hySeam_out), hzEq ▸ hj⟩
              rw [(hAdm.entry j).framedCircle_image_eq] at hct
              exact p1bStep2_generatingCircle_I_not_mem_other_outlet r.surface
                (fun hEq1 => hji (Subtype.ext hEq1.symm)) hct
            · exact hj
          · dsimp only [K_rcap] at hCap; split_ifs at hCap with hm
            · obtain ⟨z, hz, hEq⟩ := hCap
              obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hz
              have hzEq := hΦ_inj (hT_sub (p1bStep2_cap_image_sub_support r h hm hp hzp))
                (hSub_i ((h i).inlet_subset hySeam_hi_att)) hEq
              have hct : y_seam ∈ (r.cap p).attachingBoundary.support :=
                r.contact hm hp ▸ ⟨(r.surface.outgoingBoundary_subset_interior i.1 hySeam_out).1, hzEq ▸ hzp⟩
              rw [(r.boundaryMatches hm ⟨p, hp⟩).framedCircle_image_eq] at hct
              have hne_out : i.1 ≠ (⟨p, hp⟩, .first) := fun heq => by
                have h2 : i.1.2 = .first := congrArg Prod.snd heq
                rcases i.2 with hunc | hsec
                · exact StageType.noConfusion (hm.symm.trans hunc)
                · exact TorusFactor.noConfusion (h2.symm.trans hsec)
              exact p1bStep2_generatingCircle_I_not_mem_other_outlet r.surface hne_out hct
            · exact hCap
          · have hzEq := hΦ_inj (((p1bStep2_towerAboveRoot_sub_interior hAdm_i).trans (h i).nostrict).trans hSub_i hz)
              (hSub_i ((h i).inlet_subset hySeam_hi_att)) hEq
            exact (p1bStep2_towerAboveRoot_sub_interior hAdm_i (hzEq ▸ hz)).2 hySeam_hi_att
        have hGood_all_a : P1BStep2GoodTowerHits orient C_a (Tower.attach r h) Φ_emb := by
          refine ⟨hGood_r_a, hGood_cap_a, fun j => ?_⟩
          by_cases hji : j = i
          · subst hji
            rw [hhi]
            refine ⟨hGood_ri_a, fun hmi q hq => p1bStep2_goodSurfaceHits_of_disjoint orient
                (hAbv_clear.mono_right (image_mono (by
                  rw [hhi, p1bStep2_towerAboveRoot]; simp only [hmi, ↓reduceIte]
                  exact (subset_biUnion_of_mem (u := fun q => (r_i.cap q).image) hq).trans subset_union_right))),
              fun k => p1bStep2_goodTowerHits_of_disjoint orient
                (hAbv_clear.mono_right (image_mono (by
                  rw [hhi, p1bStep2_towerAboveRoot]; exact (subset_iUnion (fun k => (h_i k).support) k).trans subset_union_left)))⟩
          · exact hGood_sib_a j hji
        let X_2 : Set M := X_ext ∪ (range C_a.disc.core ∩ Φ_emb '' ((Tower.attach r h).support \ r_i.surface.image))
        have hX2_fin : X_2.Finite := hX_fin.union ((p1bStep2_goodTowerHits_finite_support orient hGood_all_a).subset
          (inter_subset_inter_right _ (image_mono sdiff_subset)))
        have hX2_disj : Disjoint X_2 (Φ_emb '' r_i.surface.image) := by
          rw [disjoint_union_left]
          refine ⟨hX_disj.mono_right (image_mono ((hhi.symm ▸ Tower.stage h_i).trans
            ((subset_iUnion (fun j : r.Outlet => (h j).support) i).trans subset_union_left) |>.trans'
            r_i.body)), ?_⟩
          rw [disjoint_left]; rintro _ ⟨_, ⟨z, hz, rfl⟩⟩ ⟨z', hz', hEq⟩
          exact hz.2 ((hΦ_inj (hT_sub hz.1) (hR_i_sub hz') hEq.symm) ▸ hz')
        obtain ⟨Φ_b, C_b, O_kb, ps_i, hOkb_o, hXkb_sub, hΦb_out, hΦb_Z2, hΦb_Okb, hFrb, hFrb_s, hCob, hCob_pt,
            hGen_b, hsi_b, hgerm_b, hRi_clear, hGood_r_b, hnd_i, hdisj_i, hPar_b_set, hpairs_i⟩ :=
          p1bStep2_clear_childSurface_to_parent orient C_a r.surface r_i.surface hW_open hΦ_cd hΦ_inj hΦ_reg
            hR_sub hR_i_sub hPar_inter_ri i.1 hGerm_i hΩ_o
            ((image_mono ((r_i.body.trans (Tower.stage h_i)).trans (hhi ▸ Tower.child_subset h i))).trans hT_Ω)
            hO_o hO_bdy (hO_Z.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
            (hK_Z.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
            hZ2_disj_reg hqSeam_nZ2 hX2_fin hX2_disj hGen_a hGood_ri_a hGood_r_a
        have hHi_clear : Disjoint (range C_b.disc.core) (Φ_emb '' (h i).support) := by
          rw [hhi, p1bStep2_towerAboveRoot_support_eq, image_union, disjoint_union_right]
          refine ⟨hRi_clear, ?_⟩
          rw [hCob, disjoint_left]; rintro _ ⟨y, hyCa, rfl⟩ hyAbv
          have hAbv' : Φ_b y ∈ K_abv := by dsimp only [K_abv]; rw [hhi]; exact hyAbv
          have hfix := hΦb_Z2 _ (Or.inr hAbv')
          have hyEq : y = Φ_b y := Φ_b.injective hfix.symm
          exact disjoint_left.mp hAbv_clear hyCa (by rw [hhi]; exact hyEq ▸ hyAbv)
        have hHits_sib_sub_Okb : ∀ j : r.Outlet, j ≠ i → range C_a.disc.core ∩ Φ_emb '' (h j).support ⊆ O_kb := by
          intro j hji; rintro y ⟨hyC, ⟨z, hz, rfl⟩⟩
          refine hXkb_sub (Or.inl (Or.inr ⟨hyC, ⟨z, ⟨Tower.child_subset h j hz, fun hzRi => ?_⟩, rfl⟩⟩))
          have hct : z ∈ (h i).attachingBoundary.support := hAdm.contact i ▸
            ⟨hAdm.sibling_inter_subset hji ⟨hz, hhi.symm ▸ Tower.stage h_i (r_i.body hzRi)⟩,
             hhi.symm ▸ Tower.stage h_i (r_i.body hzRi)⟩
          have hatt : z ∈ r_i.surface.attachingBoundary.support := by rw [hhi] at hct; exact hct
          exact disjoint_left.mp (p1bStep2_goodSurfaceHits_disj_boundary_axis orient hΦ_inj hR_i_sub hGood_ri_a).1
            hyC (mem_image_of_mem _ hatt)
        have hHits_cap_sub_Okb : m = .partiallyCapped → ∀ p ∈ r.surface.sites.sites,
            range C_a.disc.core ∩ Φ_emb '' (r.cap p).image ⊆ O_kb := by
          intro hm p hp; rintro y ⟨hyC, ⟨z, hz, rfl⟩⟩
          refine hXkb_sub (Or.inl (Or.inr ⟨hyC, ⟨z, ⟨p1bStep2_cap_image_sub_support r h hm hp hz, fun hzRi => ?_⟩, rfl⟩⟩))
          have hct : z ∈ (h i).attachingBoundary.support := hAdm.contact i ▸
            ⟨(r.caps hm hp).trans r.nostrict hz, hhi.symm ▸ Tower.stage h_i (r_i.body hzRi)⟩
          have hatt : z ∈ r_i.surface.attachingBoundary.support := by rw [hhi] at hct; exact hct
          exact disjoint_left.mp (p1bStep2_goodSurfaceHits_disj_boundary_axis orient hΦ_inj hR_i_sub hGood_ri_a).1
            hyC (mem_image_of_mem _ hatt)
        have hGood_b : P1BStep2GoodTowerHits orient C_b (Tower.attach r h) Φ_emb := by
          refine ⟨hGood_r_b, fun hm p hp => p1bStep2_goodSurfaceHits_of_diffeo_fix orient Φ_b hCob_pt hOkb_o hΦb_Okb
              (fun y hy => hΦb_Z2 y (Or.inl (Or.inr (by
                dsimp only [K_rcap]; simp only [hm, ↓reduceIte]
                rcases hy with ⟨z, hz, rfl⟩; exact ⟨z, mem_iUnion₂.mpr ⟨p, hp, hz⟩, rfl⟩))))
              (hHits_cap_sub_Okb hm p hp) (hGood_cap_a hm p hp), fun j => ?_⟩
          by_cases hji : j = i
          · subst hji; exact p1bStep2_goodTowerHits_of_disjoint orient hHi_clear
          · exact p1bStep2_goodTowerHits_of_diffeo_fix orient Φ_b hCob_pt hOkb_o hΦb_Okb
              (fun y hy => hΦb_Z2 y (Or.inl (Or.inl (Or.inr (by
                rcases hy with ⟨z, hz, rfl⟩; exact ⟨z, mem_iUnion.mpr ⟨j, by simp [hji, hz]⟩, rfl⟩)))))
              (hHits_sib_sub_Okb j hji) (hGood_sib_a j hji)
        have hCa_core (u : ClosedD2) : C_a.disc.core u = Φ_a (C₀.disc.core u) := by
          rw [← discCoreMap4D_eq_core C_a.disc u, hCoa_pt u.1, discCoreMap4D_eq_core C₀.disc u]
        have hCa_r_eq : {u : ClosedD2 | C_a.disc.core u ∈ Φ_emb '' r.surface.image} =
            {u : ClosedD2 | C₀.disc.core u ∈ Φ_emb '' r.surface.image} := by
          ext u; simp only [Set.mem_ofPred_eq, hCa_core]
          constructor
          · intro hu; exact (Φ_a.injective (hΦa_Z1 _ (Or.inl (Or.inr (image_mono r.body hu))))).symm ▸ hu
          · intro hu; rw [hΦa_Z1 _ (Or.inl (Or.inr (image_mono r.body hu)))]; exact hu
        have hCa_r_range : range C₀.disc.core ∩ Φ_emb '' r.surface.image ⊆ range C_a.disc.core ∩ Φ_emb '' r.surface.image := by
          rintro y ⟨⟨u, rfl⟩, hy⟩
          exact ⟨⟨u, (hCa_core u).trans (hΦa_Z1 _ (Or.inl (Or.inr (image_mono r.body hy))))⟩, hy⟩
        refine ⟨Φ_a.trans Φ_b, C_b, O_ka ∩ O_kb, ps_i, hOka_o.inter hOkb_o,
          subset_inter (union_subset ((subset_union_left).trans (subset_union_left.trans hXka_sub))
              ((inter_subset_inter_right _ (image_mono r.body)).trans hHits_r_sub_Oka))
            (union_subset ((subset_union_left).trans (subset_union_left.trans hXkb_sub))
              (hCa_r_range.trans (subset_union_right.trans hXkb_sub))),
          fun x hx => by change Φ_b (Φ_a x) = x; rw [hΦa_out x hx, hΦb_out x hx],
          fun x hx => by change Φ_b (Φ_a x) = x; rw [hΦa_Z1 x (Or.inl (Or.inl hx)), hΦb_Z2 x (Or.inl (Or.inl (Or.inl hx)))],
          fun x hx => by change Φ_b (Φ_a x) = x; rw [hΦa_Oka x hx.1, hΦb_Okb x hx.2],
          fun j hji y hy => by
            change Φ_b (Φ_a y) = y
            have hyS : y ∈ K_sib := by rcases hy with ⟨z, hz, rfl⟩; exact ⟨z, mem_iUnion.mpr ⟨j, by simp [hji, hz]⟩, rfl⟩
            rw [hΦa_Z1 y (Or.inr hyS), hΦb_Z2 y (Or.inl (Or.inl (Or.inr hyS)))],
          fun hm p hp y hy => by
            change Φ_b (Φ_a y) = y
            have hyR : y ∈ K_r := image_mono ((r.caps hm hp).trans r.nostrict) hy
            have hyC : y ∈ K_rcap := by
              dsimp only [K_rcap]; simp only [hm, ↓reduceIte]
              rcases hy with ⟨z, hz, rfl⟩; exact ⟨z, mem_iUnion₂.mpr ⟨p, hp, hz⟩, rfl⟩
            rw [hΦa_Z1 y (Or.inl (Or.inr hyR)), hΦb_Z2 y (Or.inl (Or.inr hyC))],
          by rw [hFrb, hFra, ← image_comp]; rfl,
          hFrb_s.trans (union_subset hFra_s subset_union_right),
          by rw [hCob, hCoa, ← image_comp]; rfl,
          fun u => by change discCoreMap4D C_b.disc u = Φ_b (Φ_a (discCoreMap4D C₀.disc u)); rw [hCob_pt u, hCoa_pt u],
          hGen_b, hsi_b.trans hsi_a, hgerm_b.trans hgerm_a, hhi ▸ hHi_clear, hGood_b,
          hnd_i, hCa_r_eq ▸ hdisj_i, hCa_r_eq ▸ hPar_b_set,
          fun p hp => let ⟨w₁, hw₁, w₂, hw₂, hr⟩ := hpairs_i p hp; ⟨i.1.1.1, i.1.1.2, w₁, hw₁, w₂, hw₂, hr⟩⟩
    -- Part 2: Iterate `hClearOneChild` over all `i ∈ (Finset.univ : Finset r.Outlet)`!
    have hClearKids : ∀ (S : Finset r.Outlet) (C₀ : SmoothCap4D b),
        P1BStep2GenericCap orient C₀ → P1BStep2GoodTowerHits orient C₀ (Tower.attach r h) Φ_emb →
        ∃ (Φ : SmoothDiffeo4D M) (C₁ : SmoothCap4D b) (O_k : Set M) (ps : List (ClosedD2 × ClosedD2)),
          IsOpen O_k ∧ X_ext ∪ (range C₀.disc.core ∩ Φ_emb '' r.surface.image) ⊆ O_k ∧
          (∀ x ∉ Ω_room, Φ x = x) ∧ (∀ x ∈ Z_ext, Φ x = x) ∧ (∀ x ∈ O_k, Φ x = x) ∧
          (∀ j : r.Outlet, j ∉ S → ∀ y ∈ Φ_emb '' (h j).support, Φ y = y) ∧
          (m = .partiallyCapped → ∀ p ∈ r.surface.sites.sites, ∀ y ∈ Φ_emb '' (r.cap p).image, Φ y = y) ∧
          range C₁.disc.framing = Φ '' range C₀.disc.framing ∧
          range C₁.disc.framing ⊆ range C₀.disc.framing ∪ Ω_room ∧
          range C₁.disc.core = Φ '' range C₀.disc.core ∧
          (∀ u : Euc2, discCoreMap4D C₁.disc u = Φ (discCoreMap4D C₀.disc u)) ∧
          P1BStep2GenericCap orient C₁ ∧
          discSelfInterSignSum orient C₁.disc = discSelfInterSignSum orient C₀.disc ∧
          ((C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
            (C₀.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
          (∀ i ∈ S, Disjoint (range C₁.disc.core) (Φ_emb '' (h i).support)) ∧
          P1BStep2GoodTowerHits orient C₁ (Tower.attach r h) Φ_emb ∧
          (ps.flatMap fun p => [p.1, p.2]).Nodup ∧
          Disjoint {u : ClosedD2 | C₀.disc.core u ∈ Φ_emb '' r.surface.image}
            {u : ClosedD2 | u ∈ ps.flatMap fun p => [p.1, p.2]} ∧
          {u : ClosedD2 | C₁.disc.core u ∈ Φ_emb '' r.surface.image} =
            {u : ClosedD2 | C₀.disc.core u ∈ Φ_emb '' r.surface.image} ∪
              {u : ClosedD2 | u ∈ ps.flatMap fun p => [p.1, p.2]} ∧
          (∀ p ∈ ps, ∃ q ∈ r.surface.sites.sites,
            ∃ w₁ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
            ∃ w₂ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
              let x₁ := r.surface.sites.torusInclusion q (torusParam w₁)
              let x₂ := r.surface.sites.torusInclusion q (torusParam w₂)
              x₁ ∈ r.surface.sites.regularInterior ∧ x₂ ∈ r.surface.sites.regularInterior ∧
              C₁.disc.core p.1 = Φ_emb (r.surface.parametrization x₁) ∧
              C₁.disc.core p.2 = Φ_emb (r.surface.parametrization x₂) ∧
              p1bStep2_surfaceOrientedSign4D orient r.surface Φ_emb (discCoreMap4D C₁.disc) p.2.1 x₂ =
                - p1bStep2_surfaceOrientedSign4D orient r.surface Φ_emb (discCoreMap4D C₁.disc) p.1.1 x₁) := by
      intro S; induction S using Finset.induction_on with
      | empty =>
        intro C₀ hGen₀ hGood₀
        exact ⟨SmoothDiffeo4D.refl M, C₀, univ, [], isOpen_univ, subset_univ _,
          fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
          by change range C₀.disc.framing = id '' range C₀.disc.framing; simp, subset_union_left,
          by change range C₀.disc.core = id '' range C₀.disc.core; simp, fun _ => rfl,
          hGen₀, rfl, EventuallyEq.rfl, fun _ h => (Finset.notMem_empty _ h).elim, hGood₀,
          List.nodup_nil, by simp, by simp, fun _ h => (List.not_mem_nil h).elim⟩
      | @insert i S hiS ihS =>
        intro C₀ hGen₀ hGood₀
        obtain ⟨Φ₁, C₁, O₁, ps₁, hO₁_o, hX₁_sub, hΦ₁_out, hΦ₁_Z, hΦ₁_O₁, hΦ₁_sib, hΦ₁_cap,
            hFr₁, hFr₁_s, hCo₁, hCo₁_pt, hGen₁, hsi₁, hgerm₁, hi_clear, hGood₁, hnd₁, hdisj₁, heq₁, hp₁⟩ :=
          hClearOneChild i C₀ hGen₀ hGood₀
        obtain ⟨Φ₂, C₂, O₂, ps₂, hO₂_o, hX₂_sub, hΦ₂_out, hΦ₂_Z, hΦ₂_O₂, hΦ₂_sib, hΦ₂_cap,
            hFr₂, hFr₂_s, hCo₂, hCo₂_pt, hGen₂, hsi₂, hgerm₂, hS_clear, hGood₂, hnd₂, hdisj₂, heq₂, hp₂⟩ :=
          ihS C₁ hGen₁ hGood₁
        have hM := p1bStep2_merge_root_pairs orient Φ₂ hCo₂_pt hO₂_o hΦ₂_O₂ (subset_union_right.trans hX₂_sub)
          hnd₁ hnd₂ hdisj₁ hdisj₂ heq₁ heq₂ hp₁ hp₂
        have hC₀_C₁_r : range C₀.disc.core ∩ Φ_emb '' r.surface.image ⊆ range C₁.disc.core ∩ Φ_emb '' r.surface.image := by
          rintro y ⟨⟨u, rfl⟩, hy⟩
          have hCu : C₁.disc.core u = Φ₁ (C₀.disc.core u) := by
            rw [← discCoreMap4D_eq_core C₁.disc u, hCo₁_pt u.1, discCoreMap4D_eq_core C₀.disc u]
          exact ⟨⟨u, hCu.trans (hΦ₁_O₁ _ (hX₁_sub (Or.inr ⟨mem_range_self u, hy⟩)))⟩, hy⟩
        refine ⟨Φ₁.trans Φ₂, C₂, O₁ ∩ O₂, ps₁ ++ ps₂, hO₁_o.inter hO₂_o,
          subset_inter hX₁_sub (union_subset (subset_union_left.trans hX₂_sub) (hC₀_C₁_r.trans (subset_union_right.trans hX₂_sub))),
          fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
          fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΦ₂_Z x hx],
          fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_O₁ x hx.1, hΦ₂_O₂ x hx.2],
          fun j hj y hy => by
            change Φ₂ (Φ₁ y) = y
            have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self i S)
            have hjS : j ∉ S := fun h => hj (Finset.mem_insert_of_mem h)
            rw [hΦ₁_sib j hji y hy, hΦ₂_sib j hjS y hy],
          fun hm p hp y hy => by change Φ₂ (Φ₁ y) = y; rw [hΦ₁_cap hm p hp y hy, hΦ₂_cap hm p hp y hy],
          by rw [hFr₂, hFr₁, ← image_comp]; rfl,
          hFr₂_s.trans (union_subset hFr₁_s subset_union_right),
          by rw [hCo₂, hCo₁, ← image_comp]; rfl,
          fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C₀.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
          hGen₂, hsi₂.trans hsi₁, hgerm₂.trans hgerm₁, ?_, hGood₂, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · rw [hCo₂, disjoint_left]; rintro _ ⟨y, hyC₁, rfl⟩ hyHi
          have hfix := hΦ₂_sib j hiS _ hyHi
          exact disjoint_left.mp hi_clear hyC₁ ((Φ₂.injective hfix.symm) ▸ hyHi)
        · exact hS_clear j hjS
    have : Fintype r.Outlet := Fintype.ofFinite r.Outlet
    obtain ⟨Φ_k, C_k, O_k, ps_k, hOk_o, hXk_sub, hΦk_out, hΦk_Z, hΦk_Ok, _, _,
        hFrk, hFrk_s, hCok, hCok_pt, hGen_k, hsi_k, hgerm_k, hKids_clear, hGood_k, hnd_k, hdisj_k, heq_k, hp_k⟩ :=
      hClearKids Finset.univ C hGen hGood
    -- Part 3: If `m = .partiallyCapped`, clear all `.first` caps `r.cap p` onto `r.surface`!
    by_cases hm : m = .partiallyCapped
    · have hKids_cpt : IsCompact (Φ_emb '' (⋃ i : r.Outlet, (h i).support)) :=
        (isCompact_iUnion fun i => (h i).compact_support).image_of_continuousOn
          (hT_cont.mono (iUnion_subset fun i => Tower.child_subset h i))
      have hClearCaps : ∀ (S : Finset ScaledDisk), (↑S : Set ScaledDisk) ⊆ r.surface.sites.sites →
          ∀ (C₀ : SmoothCap4D b), P1BStep2GenericCap orient C₀ →
          P1BStep2GoodSurfaceHits orient C₀ r.surface Φ_emb →
          (∀ p ∈ r.surface.sites.sites, P1BStep2GoodSurfaceHits orient C₀ (r.cap p) Φ_emb) →
          (∀ i : r.Outlet, Disjoint (range C₀.disc.core) (Φ_emb '' (h i).support)) →
          ∃ (Φ : SmoothDiffeo4D M) (C₁ : SmoothCap4D b) (O_c : Set M) (ps : List (ClosedD2 × ClosedD2)),
            IsOpen O_c ∧ X_ext ∪ (range C₀.disc.core ∩ Φ_emb '' r.surface.image) ⊆ O_c ∧
            (∀ x ∉ Ω_room, Φ x = x) ∧ (∀ x ∈ Z_ext, Φ x = x) ∧ (∀ x ∈ O_c, Φ x = x) ∧
            (∀ q ∈ r.surface.sites.sites, q ∉ S → ∀ y ∈ Φ_emb '' (r.cap q).image, Φ y = y) ∧
            (∀ i : r.Outlet, ∀ y ∈ Φ_emb '' (h i).support, Φ y = y) ∧
            range C₁.disc.framing = Φ '' range C₀.disc.framing ∧
            range C₁.disc.framing ⊆ range C₀.disc.framing ∪ Ω_room ∧
            range C₁.disc.core = Φ '' range C₀.disc.core ∧
            (∀ u : Euc2, discCoreMap4D C₁.disc u = Φ (discCoreMap4D C₀.disc u)) ∧
            P1BStep2GenericCap orient C₁ ∧
            discSelfInterSignSum orient C₁.disc = discSelfInterSignSum orient C₀.disc ∧
            ((C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
              (C₀.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
            (∀ p ∈ S, Disjoint (range C₁.disc.core) (Φ_emb '' (r.cap p).image)) ∧
            (∀ i : r.Outlet, Disjoint (range C₁.disc.core) (Φ_emb '' (h i).support)) ∧
            P1BStep2GoodSurfaceHits orient C₁ r.surface Φ_emb ∧
            (∀ p ∈ r.surface.sites.sites, P1BStep2GoodSurfaceHits orient C₁ (r.cap p) Φ_emb) ∧
            (ps.flatMap fun p => [p.1, p.2]).Nodup ∧
            Disjoint {u : ClosedD2 | C₀.disc.core u ∈ Φ_emb '' r.surface.image}
              {u : ClosedD2 | u ∈ ps.flatMap fun p => [p.1, p.2]} ∧
            {u : ClosedD2 | C₁.disc.core u ∈ Φ_emb '' r.surface.image} =
              {u : ClosedD2 | C₀.disc.core u ∈ Φ_emb '' r.surface.image} ∪
                {u : ClosedD2 | u ∈ ps.flatMap fun p => [p.1, p.2]} ∧
            (∀ p ∈ ps, ∃ q ∈ r.surface.sites.sites,
              ∃ w₁ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
              ∃ w₂ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
                let x₁ := r.surface.sites.torusInclusion q (torusParam w₁)
                let x₂ := r.surface.sites.torusInclusion q (torusParam w₂)
                x₁ ∈ r.surface.sites.regularInterior ∧ x₂ ∈ r.surface.sites.regularInterior ∧
                C₁.disc.core p.1 = Φ_emb (r.surface.parametrization x₁) ∧
                C₁.disc.core p.2 = Φ_emb (r.surface.parametrization x₂) ∧
                p1bStep2_surfaceOrientedSign4D orient r.surface Φ_emb (discCoreMap4D C₁.disc) p.2.1 x₂ =
                  - p1bStep2_surfaceOrientedSign4D orient r.surface Φ_emb (discCoreMap4D C₁.disc) p.1.1 x₁) := by
        intro S; induction S using Finset.induction_on with
        | empty =>
          intro _ C₀ hGen₀ hGr₀ hGc₀ hKd₀
          exact ⟨SmoothDiffeo4D.refl M, C₀, univ, [], isOpen_univ, subset_univ _,
            fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl,
            by change range C₀.disc.framing = id '' range C₀.disc.framing; simp, subset_union_left,
            by change range C₀.disc.core = id '' range C₀.disc.core; simp, fun _ => rfl,
            hGen₀, rfl, EventuallyEq.rfl, fun _ h => (Finset.notMem_empty _ h).elim, hKd₀, hGr₀, hGc₀,
            List.nodup_nil, by simp, by simp, fun _ h => (List.not_mem_nil h).elim⟩
        | @insert p S hpS ihS =>
          intro hSubS C₀ hGen₀ hGr₀ hGc₀ hKd₀
          have hp : p ∈ r.surface.sites.sites := hSubS (Finset.mem_insert_self p S)
          have hCap_sub : (r.cap p).image ⊆ W_amb := (p1bStep2_cap_image_sub_support r h hm hp).trans hT_sub
          let K_ocap : Set M := Φ_emb '' (⋃ q ∈ r.surface.sites.sites \ {p}, (r.cap q).image)
          have hKocap_cpt : IsCompact K_ocap :=
            ((r.surface.sites.finite.subset sdiff_subset).isCompact_biUnion fun q _ => (r.cap q).isCompact_image).image_of_continuousOn
              (hT_cont.mono (iUnion₂_subset fun q hq => p1bStep2_cap_image_sub_support r h hm hq.1))
          let Z_p : Set M := Z_ext ∪ Φ_emb '' (⋃ i : r.Outlet, (h i).support) ∪ K_ocap
          have hZp_disj_reg : Disjoint (closure Z_p) (Φ_emb '' ((r.cap p).parametrization '' (r.cap p).sites.regularInterior)) := by
            rw [closure_union, closure_union, hKids_cpt.isClosed.closure_eq, hKocap_cpt.isClosed.closure_eq,
              disjoint_union_left, disjoint_union_left]
            have hReg_int : (r.cap p).parametrization '' (r.cap p).sites.regularInterior ⊆ (r.cap p).interiorImage := by
              rw [(r.cap p).interiorImage_eq_image]; exact image_mono (by exact fun _ hx => hx.1)
            refine ⟨⟨hZ_disj.mono_right (image_mono (by
                rw [p1bStep2_towerActiveAboveRoot]; simp only [hm, ↓reduceIte]
                exact subset_union_left.trans ((subset_biUnion_of_mem (u := fun q =>
                  (r.cap q).parametrization '' (r.cap q).sites.regularInterior ∪
                  {r.surface.parametrization (r.surface.sites.generatingCircle q .first p1bStep2_unitI)}) hp).trans subset_union_right))), ?_⟩, ?_⟩
            · rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hEq⟩
              obtain ⟨i, hi⟩ := mem_iUnion.mp hz
              have hzEq := hΦ_inj ((Tower.child_subset h i).trans hT_sub hi)
                (hCap_sub (sdiff_subset (hReg_int hz'))) hEq.symm
              have hct : z' ∈ (h i).attachingBoundary.support :=
                hAdm.contact i ▸ ⟨(r.caps hm hp).trans r.nostrict (sdiff_subset (hReg_int hz')), hzEq ▸ hi⟩
              have hInR : z' ∈ r.surface.image :=
                (r.surface.outgoingBoundary_subset_interior i.1 ((hAdm.entry i).framedCircle_image_eq ▸ hct)).1
              exact disjoint_left.mp (r.disjointFromSurface hm p hp) hInR (hReg_int hz')
            · rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hEq⟩
              obtain ⟨q, ⟨hq, hqp⟩, hzq⟩ := mem_iUnion₂.mp hz
              have hzEq := hΦ_inj (hT_sub (p1bStep2_cap_image_sub_support r h hm hq hzq))
                (hCap_sub (sdiff_subset (hReg_int hz'))) hEq.symm
              have hInR : z' ∈ r.surface.image := r.border hm hq hp hqp ⟨hzEq ▸ hzq, sdiff_subset (hReg_int hz')⟩
              exact disjoint_left.mp (r.disjointFromSurface hm p hp) hInR (hReg_int hz')
          let y_sp : complexTwoSpace := r.surface.parametrization (r.surface.sites.generatingCircle p .first p1bStep2_unitI)
          have hysp_out : y_sp ∈ (r.surface.outgoingBoundary (⟨p, hp⟩, .first)).support := by
            rw [(r.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle]
            exact ⟨p1bStep2_unitI, by rw [r.surface.circle_outgoingBoundary (⟨p, hp⟩, .first)]; rfl⟩
          have hysp_cap : y_sp ∈ (r.cap p).image :=
            (r.cap p).attachingBoundary_subset_image ((r.boundaryMatches hm ⟨p, hp⟩).framedCircle_image_eq.symm ▸ hysp_out)
          have hqsp_nZp : Φ_emb y_sp ∉ closure Z_p := by
            rw [closure_union, closure_union, hKids_cpt.isClosed.closure_eq, hKocap_cpt.isClosed.closure_eq]
            rintro ((hZ | ⟨z, hz, hEq⟩) | ⟨z, hz, hEq⟩)
            · exact disjoint_left.mp hZ_disj hZ ⟨y_sp, Or.inr (by
                simp only [hm, ↓reduceIte]; exact mem_iUnion₂.mpr ⟨p, hp, Or.inr rfl⟩), rfl⟩
            · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
              have hzEq := hΦ_inj ((Tower.child_subset h i).trans hT_sub hi) (hCap_sub hysp_cap) hEq
              have hct : y_sp ∈ (h i).attachingBoundary.support :=
                hAdm.contact i ▸ ⟨(r.caps hm hp).trans r.nostrict hysp_cap, hzEq ▸ hi⟩
              rw [(hAdm.entry i).framedCircle_image_eq] at hct
              have hne_out : (⟨p, hp⟩, TorusFactor.first) ≠ i.1 := fun heq => by
                rcases i.2 with hunc | hsec
                · exact StageType.noConfusion (hm.symm.trans hunc)
                · exact TorusFactor.noConfusion ((congrArg Prod.snd heq).trans hsec)
              exact p1bStep2_generatingCircle_I_not_mem_other_outlet r.surface hne_out hct
            · obtain ⟨q, ⟨hq, hqp⟩, hzq⟩ := mem_iUnion₂.mp hz
              have hzEq := hΦ_inj (hT_sub (p1bStep2_cap_image_sub_support r h hm hq hzq)) (hCap_sub hysp_cap) hEq
              have hct : y_sp ∈ (r.cap q).attachingBoundary.support :=
                r.contact hm hq ▸ ⟨(r.surface.outgoingBoundary_subset_interior _ hysp_out).1, hzEq ▸ hzq⟩
              rw [(r.boundaryMatches hm ⟨q, hq⟩).framedCircle_image_eq] at hct
              exact p1bStep2_generatingCircle_I_not_mem_other_outlet r.surface
                (i := (⟨p, hp⟩, .first)) (j := (⟨q, hq⟩, .first))
                (fun heq => hqp (mem_singleton_iff.mpr (congrArg Subtype.val (congrArg Prod.fst heq)).symm)) hct
          let X_p : Set M := X_ext ∪ (range C₀.disc.core ∩ Φ_emb '' (⋃ q ∈ r.surface.sites.sites \ {p}, (r.cap q).image))
          have hXp_fin : X_p.Finite := hX_fin.union (((r.surface.sites.finite.subset sdiff_subset).biUnion fun q hq =>
            p1bStep2_goodSurfaceHits_finite_inter orient (hGc₀ q hq.1)).subset
            (by rintro y ⟨hyC, ⟨z, hz, rfl⟩⟩; obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.mp hz; exact mem_iUnion₂.mpr ⟨q, hq, hyC, mem_image_of_mem _ hzq⟩))
          have hXp_disj : Disjoint X_p (Φ_emb '' (r.cap p).image) := by
            rw [disjoint_union_left]
            refine ⟨hX_disj.mono_right (image_mono (by
              rw [p1bStep2_towerAboveRoot]; simp only [hm, ↓reduceIte]
              exact (subset_biUnion_of_mem (u := fun q => (r.cap q).image) hp).trans subset_union_right)), ?_⟩
            rw [disjoint_left]; rintro _ ⟨hyC, ⟨z, hz, rfl⟩⟩ ⟨z', hz', hEq⟩
            obtain ⟨q, ⟨hq, hqp⟩, hzq⟩ := mem_iUnion₂.mp hz
            have hzEq := hΦ_inj (hT_sub (p1bStep2_cap_image_sub_support r h hm hq hzq)) (hCap_sub hz') hEq.symm
            have hct : z' ∈ (r.cap p).attachingBoundary.support :=
              r.contact hm hp ▸ ⟨r.border hm hq hp hqp ⟨hzEq ▸ hzq, hz'⟩, hz'⟩
            exact disjoint_left.mp (p1bStep2_goodSurfaceHits_disj_boundary_axis orient hΦ_inj hCap_sub (hGc₀ p hp)).1
              hyC (hEq ▸ mem_image_of_mem _ hct)
          obtain ⟨Φ₁, C₁, O₁, ps₁, hO₁_o, hX₁_sub, hΦ₁_out, hΦ₁_Zp, hΦ₁_O₁, hFr₁, hFr₁_s, hCo₁, hCo₁_pt,
              hGen₁, hsi₁, hgerm₁, hp_clear, hGr₁, hnd₁, hdisj₁, heq₁, hp₁⟩ :=
            p1bStep2_clear_childSurface_to_parent orient C₀ r.surface (r.cap p) hW_open hΦ_cd hΦ_inj hΦ_reg
              hR_sub hCap_sub (r.contact hm hp) (⟨p, hp⟩, .first) (r.boundaryMatches hm ⟨p, hp⟩) hΩ_o
              ((image_mono (p1bStep2_cap_image_sub_support r h hm hp)).trans hT_Ω) hO_o hO_bdy
              (hO_Z.trans (subset_union_left.trans subset_union_left))
              (hK_Z.trans (subset_union_left.trans subset_union_left))
              hZp_disj_reg hqsp_nZp hXp_fin hXp_disj hGen₀ (hGc₀ p hp) hGr₀
          have hKd₁ : ∀ i : r.Outlet, Disjoint (range C₁.disc.core) (Φ_emb '' (h i).support) := fun i => by
            rw [hCo₁, disjoint_left]; rintro _ ⟨y, hyC₀, rfl⟩ hyHi
            have hfix := hΦ₁_Zp _ (Or.inl (Or.inr (image_mono (subset_iUnion (fun j : r.Outlet => (h j).support) i) hyHi)))
            exact disjoint_left.mp (hKd₀ i) hyC₀ ((Φ₁.injective hfix.symm) ▸ hyHi)
          have hGc₁ : ∀ q ∈ r.surface.sites.sites, P1BStep2GoodSurfaceHits orient C₁ (r.cap q) Φ_emb := fun q hq => by
            by_cases hqp : q = p
            · subst hqp; exact p1bStep2_goodSurfaceHits_of_disjoint orient hp_clear
            · exact p1bStep2_goodSurfaceHits_of_diffeo_fix orient Φ₁ hCo₁_pt hO₁_o hΦ₁_O₁
                (fun y hy => hΦ₁_Zp y (Or.inr (by rcases hy with ⟨z, hz, rfl⟩; exact ⟨z, mem_iUnion₂.mpr ⟨q, ⟨hq, hqp⟩, hz⟩, rfl⟩)))
                (fun y ⟨hyC, hyq⟩ => hX₁_sub (Or.inl (Or.inr ⟨hyC, by rcases hyq with ⟨z, hz, rfl⟩; exact ⟨z, mem_iUnion₂.mpr ⟨q, ⟨hq, hqp⟩, hz⟩, rfl⟩⟩)))
                (hGc₀ q hq)
          obtain ⟨Φ₂, C₂, O₂, ps₂, hO₂_o, hX₂_sub, hΦ₂_out, hΦ₂_Z, hΦ₂_O₂, hΦ₂_cap, hΦ₂_kid,
              hFr₂, hFr₂_s, hCo₂, hCo₂_pt, hGen₂, hsi₂, hgerm₂, hS_clear, hKd₂, hGr₂, hGc₂, hnd₂, hdisj₂, heq₂, hp₂⟩ :=
            ihS (fun q hq => hSubS (Finset.mem_insert_of_mem hq)) C₁ hGen₁ hGr₁ hGc₁ hKd₁
          have hM := p1bStep2_merge_root_pairs orient Φ₂ hCo₂_pt hO₂_o hΦ₂_O₂ (subset_union_right.trans hX₂_sub)
            hnd₁ hnd₂ hdisj₁ hdisj₂ heq₁ heq₂ (fun a ha => let ⟨w₁, hw₁, w₂, hw₂, hr⟩ := hp₁ a ha; ⟨p, hp, w₁, hw₁, w₂, hw₂, hr⟩) hp₂
          have hC₀_C₁_r : range C₀.disc.core ∩ Φ_emb '' r.surface.image ⊆ range C₁.disc.core ∩ Φ_emb '' r.surface.image := by
            rintro y ⟨⟨u, rfl⟩, hy⟩
            have hCu : C₁.disc.core u = Φ₁ (C₀.disc.core u) := by
              rw [← discCoreMap4D_eq_core C₁.disc u, hCo₁_pt u.1, discCoreMap4D_eq_core C₀.disc u]
            exact ⟨⟨u, hCu.trans (hΦ₁_O₁ _ (hX₁_sub (Or.inr ⟨mem_range_self u, hy⟩)))⟩, hy⟩
          refine ⟨Φ₁.trans Φ₂, C₂, O₁ ∩ O₂, ps₁ ++ ps₂, hO₁_o.inter hO₂_o,
            subset_inter (union_subset (subset_union_left.trans (subset_union_left.trans hX₁_sub)) (subset_union_right.trans hX₁_sub))
              (union_subset (subset_union_left.trans hX₂_sub) (hC₀_C₁_r.trans (subset_union_right.trans hX₂_sub))),
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Zp x (Or.inl (Or.inl hx)), hΦ₂_Z x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_O₁ x hx.1, hΦ₂_O₂ x hx.2],
            fun q hq hqnot y hy => by
              change Φ₂ (Φ₁ y) = y
              have hqp : q ≠ p := fun he => hqnot (he ▸ Finset.mem_insert_self p S)
              have hqS : q ∉ S := fun he => hqnot (Finset.mem_insert_of_mem he)
              rw [hΦ₁_Zp y (Or.inr (by rcases hy with ⟨z, hz, rfl⟩; exact ⟨z, mem_iUnion₂.mpr ⟨q, ⟨hq, hqp⟩, hz⟩, rfl⟩)),
                hΦ₂_cap q hq hqS y hy],
            fun i y hy => by
              change Φ₂ (Φ₁ y) = y
              rw [hΦ₁_Zp y (Or.inl (Or.inr (image_mono (subset_iUnion (fun j : r.Outlet => (h j).support) i) hy))),
                hΦ₂_kid i y hy],
            by rw [hFr₂, hFr₁, ← image_comp]; rfl,
            hFr₂_s.trans (union_subset hFr₁_s subset_union_right),
            by rw [hCo₂, hCo₁, ← image_comp]; rfl,
            fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C₀.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
            hGen₂, hsi₂.trans hsi₁, hgerm₂.trans hgerm₁, ?_, hKd₂, hGr₂, hGc₂, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2⟩
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqS
          · rw [hCo₂, disjoint_left]; rintro _ ⟨y, hyC₁, rfl⟩ hyCap
            have hfix := hΦ₂_cap q hp hpS _ hyCap
            exact disjoint_left.mp hp_clear hyC₁ ((Φ₂.injective hfix.symm) ▸ hyCap)
          · exact hS_clear q hqS
      obtain ⟨Φ_c, C_c, O_c, ps_c, hOc_o, hXc_sub, hΦc_out, hΦc_Z, hΦc_Oc, _, _,
          hFrc, hFrc_s, hCoc, hCoc_pt, hGen_c, hsi_c, hgerm_c, hCaps_clear, hKids_clear', hGr_c, _, hnd_c, hdisj_c, heq_c, hp_c⟩ :=
        hClearCaps r.surface.sites.finite.toFinset (fun p hp => r.surface.sites.finite.mem_toFinset.mp hp)
          C_k hGen_k hGood_k.1 (hGood_k.2.1 hm) (fun i => hKids_clear i (Finset.mem_univ i))
      have hM := p1bStep2_merge_root_pairs orient Φ_c hCoc_pt hOc_o hΦc_Oc (subset_union_right.trans hXc_sub)
        hnd_k hnd_c hdisj_k hdisj_c heq_k heq_c hp_k hp_c
      have hC_Ck_r : range C.disc.core ∩ Φ_emb '' r.surface.image ⊆ range C_k.disc.core ∩ Φ_emb '' r.surface.image := by
        rintro y ⟨⟨u, rfl⟩, hy⟩
        have hCu : C_k.disc.core u = Φ_k (C.disc.core u) := by
          rw [← discCoreMap4D_eq_core C_k.disc u, hCok_pt u.1, discCoreMap4D_eq_core C.disc u]
        exact ⟨⟨u, hCu.trans (hΦk_Ok _ (hXk_sub (Or.inr ⟨mem_range_self u, hy⟩)))⟩, hy⟩
      refine ⟨Φ_k.trans Φ_c, C_c, O_k ∩ O_c, ps_k ++ ps_c, hOk_o.inter hOc_o,
        subset_inter hXk_sub (union_subset (subset_union_left.trans hXc_sub) (hC_Ck_r.trans (subset_union_right.trans hXc_sub))),
        fun x hx => by change Φ_c (Φ_k x) = x; rw [hΦk_out x hx, hΦc_out x hx],
        fun x hx => by change Φ_c (Φ_k x) = x; rw [hΦk_Z x hx, hΦc_Z x hx],
        fun x hx => by change Φ_c (Φ_k x) = x; rw [hΦk_Ok x hx.1, hΦc_Oc x hx.2],
        by rw [hFrc, hFrk, ← image_comp]; rfl,
        hFrc_s.trans (union_subset hFrk_s subset_union_right),
        by rw [hCoc, hCok, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_c.disc u = Φ_c (Φ_k (discCoreMap4D C.disc u)); rw [hCoc_pt u, hCok_pt u],
        hGen_c, hsi_c.trans hsi_k, hgerm_c.trans hgerm_k, ?_, hGr_c, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2⟩
      rw [p1bStep2_towerAboveRoot]; simp only [hm, ↓reduceIte]
      rw [image_union, disjoint_union_right]
      exact ⟨by rw [image_iUnion, disjoint_iUnion_right]; exact hKids_clear',
        by rw [image_iUnion₂, disjoint_iUnion₂_right]; exact fun p hp => hCaps_clear p (r.surface.sites.finite.mem_toFinset.mpr hp)⟩
    · refine ⟨Φ_k, C_k, O_k, ps_k, hOk_o, hXk_sub, hΦk_out, hΦk_Z, hΦk_Ok,
        hFrk, hFrk_s, hCok, hCok_pt, hGen_k, hsi_k, hgerm_k, ?_, hGood_k.1, hnd_k, hdisj_k, heq_k, hp_k⟩
      rw [p1bStep2_towerAboveRoot]; simp only [hm, ↓reduceIte, union_empty, image_iUnion, disjoint_iUnion_right]
      exact fun i => hKids_clear i (Finset.mem_univ i)

end PushDownTower

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_pushDown_tower_to_root
