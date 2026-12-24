import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Stage1Tubing_Core4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Stage1DualGenV2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4A-2d3: Single-Hit & Sign-Preserving Paired Stage-1 Tubing (`OAI_SwarmP1BDirect_Step2_Stage1Tubing_Pair4D`)

Wraps `p1bStep2_dual_make_generic_rel_hit_v2`, `exists_good_parallel_sphere_pushoff`, and
`p1bStep2_tube_one_generic_sphere` into the two Stage-1 flat-patch tubing engines:
1. `p1bStep2_stage1_tube_one_hit`: tubes a single transverse simple Stage-1 flat-patch hit `(y_D, x_start)`
   off Stage 1 into `D.Q.dual l` (`mG = 0`), preserving all generic cap invariants, collar germ, and `C_avoid`.
2. `p1bStep2_stage1_tube_pair_preserving_signSum`: tubes an opposite-sign pair `(y₁, x₁), (y₂, x₂)` of
   transverse simple Stage-1 flat-patch hits sequentially into a generic parallel push-off pair `(g₁, g₂)`
   inside `range (D.Q.dual l).framing`, unconditionally proving
   `discSelfInterSignSum P.orient C₂.disc = discSelfInterSignSum P.orient C.disc`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

section Stage1PatchTubing

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

private lemma p1bStep2_exists_rho_cap {Y_hits : Set ClosedD2} (hY_fin : Y_hits.Finite)
    {y_D : ClosedD2} (hy_open : y_D.1 ∈ OpenD2) :
    ∃ ρ_cap : ℝ, 0 < ρ_cap ∧ Metric.closedBall y_D.1 ρ_cap ⊆ OpenD2 ∧
      ∀ u ∈ Y_hits, u ≠ y_D → ρ_cap ≤ ‖u.1 - y_D.1‖ := by
  have hy_lt : ‖y_D.1‖ < 1 := mem_ball_zero_iff.mp hy_open
  have hS_cl : IsClosed (Y_hits \ {y_D}) := (hY_fin.subset sdiff_subset).isClosed
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hS_cl.isOpen_compl y_D (fun h => h.2 rfl)
  let ρ : ℝ := min ((1 - ‖y_D.1‖) / 2) (δ / 2)
  refine ⟨ρ, lt_min (by linarith) (half_pos hδ), fun z hz => ?_, fun u hu hne => ?_⟩
  · rw [mem_ball_zero_iff]
    have h1 : ‖z - y_D.1‖ ≤ ρ := by rwa [mem_closedBall, dist_eq_norm] at hz
    have h2 : ρ ≤ (1 - ‖y_D.1‖) / 2 := min_le_left _ _
    have htri := norm_add_le (z - y_D.1) y_D.1
    rw [sub_add_cancel] at htri; linarith
  · by_contra! hlt
    have h2 : ρ ≤ δ / 2 := min_le_right _ _
    exact hsub (show dist u y_D < δ by change dist u.1 y_D.1 < δ; rw [dist_eq_norm]; linarith) ⟨hu, hne⟩

private lemma p1bStep2_finite_CF_of_hits {b_F b_C : FramedDiskBoundary M OG.obstacleWExt}
    (F : CInfFramedDisc b_F) (C : SmoothCap4D b_C) (hF_inj : Function.Injective F.framing)
    {S_r1 : Set M} (hF_r1 : range F.core ⊆ S_r1)
    {Y_hits : Set ClosedD2} (hY_fin : Y_hits.Finite)
    (hY_sub : {u : ClosedD2 | C.disc.core u ∈ S_r1} ⊆ Y_hits) :
    {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = F.core p.2}.Finite := by
  have hF_core_inj : Function.Injective F.core := fun u₁ u₂ h => congrArg Prod.fst (hF_inj h)
  refine (hY_fin.biUnion fun u _ =>
    (finite_singleton u).prod ((finite_singleton (C.disc.core u)).preimage hF_core_inj.injOn)).subset ?_
  rintro ⟨u, x⟩ hEq
  have huY : u ∈ Y_hits := hY_sub (show C.disc.core u ∈ S_r1 from hEq.symm ▸ hF_r1 (mem_range_self x))
  exact mem_biUnion huY ⟨rfl, hEq.symm⟩

private lemma p1bStep2_sign_eq_pm_one_of_ne_zero {α β : Euc2 → M} {x y : Euc2}
    (hne : manifoldTransverseSign4D P.orient α β x y ≠ 0) :
    manifoldTransverseSign4D P.orient α β x y = 1 ∨ manifoldTransverseSign4D P.orient α β x y = -1 := by
  have hcs := P.orient.chartSign_eq_pm_one (chartAt Euc4 (α x))
    (IsManifold.chart_mem_maximalAtlas _) (α x) (mem_chart_source _ _)
  dsimp only [manifoldTransverseSign4D, transverseSign] at hne ⊢
  split_ifs at hne ⊢
  · rcases hcs with h | h <;> simp [h]
  · rcases hcs with h | h <;> simp [h]
  · exact (hne (by simp)).elim

set_option maxHeartbeats 2400000 in
/-- **Single Stage-1 Flat-Patch Tubing (`p1bStep2_stage1_tube_one_hit`)**:
Tubes a single transverse simple Stage-1 hit `(y_D, x_start)` inside the flat patch disc `F`
into a generic parallel copy of `D.Q.dual l`, preserving all generic cap invariants, collar germ,
and `C_avoid`. -/
theorem p1bStep2_stage1_tube_one_hit
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 l)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hT : E.T6.tower = Tower.attach r₁ h₁)
    {r_v : ℝ} {b_F : FramedDiskBoundary M OG.obstacleWExt} (F : CInfFramedDisc b_F)
    (hrv_pos : 0 < r_v) (hrv_le1 : r_v ≤ 1)
    (hF_core : ∀ u : ClosedD2, F.core u =
      (D.G_W l).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase l + ((7 / 8 : ℝ) * D.Q.patchRadius l) • u.1, 0)))
    (hF_ext : ∀ u v : Euc2, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      F.extMap (euc2ProdToEuc4 (u, v)) =
        (D.G_W l).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase l + ((7 / 8 : ℝ) * D.Q.patchRadius l) • u, r_v • v)))
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (hF_inj : Function.Injective F.framing)
    (hF_dual : range F.framing ⊆ range (D.Q.dual l).framing)
    (hF_core_r1 : range F.core ⊆ E.T6.Φ '' r₁.surface.image)
    (hF_base : range F.framing ∩ E.T6.baseCarrier ⊆ range F.core)
    {b_C : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b_C)
    (hC_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (hC_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (hC_nt : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w)
    (hC_dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite)
    {Y_hits : Set ClosedD2} (hY_fin : Y_hits.Finite)
    (hY_sub : {u : ClosedD2 | C.disc.core u ∈ E.T6.Φ '' r₁.surface.image} ⊆ Y_hits)
    {y_D : ClosedD2} (hy_open : y_D.1 ∈ OpenD2)
    {x_start : ClosedD2} (hxs_open : x_start.1 ∈ OpenD2)
    (hDF_eq : C.disc.core y_D = F.core x_start)
    (hDF_tr : manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D F) y_D.1 x_start.1 ≠ 0)
    (hY_uniq : ∀ u : ClosedD2, C.disc.core u = F.core x_start → u = y_D)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj_dual : Disjoint (range (D.Q.dual l).framing) C_avoid)
    (hb_disj_dual : Disjoint (range (D.Q.dual l).framing) (range b_C.map)) :
    ∃ C' : SmoothCap4D b_C,
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ range (D.Q.dual l).framing ∧
      Disjoint (range C'.disc.framing \ range C.disc.framing) C_avoid ∧
      (∀ u : ClosedD2, C'.disc.core u ∈ E.T6.baseCarrier → u ≠ y_D ∧ C'.disc.core u = C.disc.core u) ∧
      {u : ClosedD2 | C'.disc.core u ∈ E.T6.Φ '' r₁.surface.image} =
        {u : ClosedD2 | C.disc.core u ∈ E.T6.Φ '' r₁.surface.image} \ {y_D} ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite ∧
      (∀ u ∈ Y_hits, u ≠ y_D → discCoreMap4D C'.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc) := by
  have hCF_fin := p1bStep2_finite_CF_of_hits F C hF_inj hF_core_r1 hY_fin hY_sub
  obtain ⟨Q', g, x_end, _, _, _, _, hxe_open, _, _, _, hg_rng, _, hg_bij, hg_self_tr, hg_C_tr,
      hFg_uniq, hFg_eq, hg_base_iff, _, hnt_ggg, hnt_ggCD, hnt_gCC, hnt_gCF⟩ :=
    p1bStep2_dual_make_generic_rel_hit_v2 E hT hrv_pos hrv_le1 hF_core hF_ext hF_inj hF_core_r1
      C hb_disj_dual hC_dp_fin hCF_fin
  have hx_ne : x_start.1 ≠ x_end.1 := fun h =>
    hnt_gCF y_D x_start (Q'.hitSphere l) hDF_eq (hFg_eq.symm.trans (congrArg F.core (Subtype.ext h.symm)) |>.trans hDF_eq.symm)
  obtain ⟨ρ_cap, hρ_pos, hρ_open, hρ_other⟩ := p1bStep2_exists_rho_cap hY_fin hy_open
  obtain ⟨C', r_out, _, hrout_lt, _, hC'_ev_out, hgerm, hC'_rng, hC'_disjC, hBaseOut, hR1_eq, hdp, htr, hnt, hfin, _, _⟩ :=
    p1bStep2_tube_one_generic_sphere E hT F hF_bij hF_inj hF_core_r1 hF_base
      C hC_dp_open hC_tr hC_nt hC_dp_fin hY_fin hY_sub hy_open hxs_open hDF_eq hDF_tr hY_uniq
      g hg_bij (Q'.hitSphere l) hxe_open hx_ne hFg_eq.symm (hFg_uniq x_end (Q'.hitSphere l) hFg_eq).2.2
      hg_base_iff hg_self_tr hg_C_tr hnt_ggg
      (fun y₁ y₂ x hne hEq => (hnt_ggCD y₁ y₂ x hne hEq).1)
      (fun y₁ y₂ x hne hEq => (hnt_ggCD y₁ y₂ x hne hEq).2)
      hnt_gCC hnt_gCF hC_cpt finite_empty (notMem_empty _) (notMem_empty _)
      ((hC_disj_dual.mono_left (F.range_core_subset.trans hF_dual)).mono_left (by
        rintro _ ⟨z, hz, rfl⟩; rw [discCoreMap4D_eq_core F ⟨z, Metric.ball_subset_closedBall hz.1⟩]; exact mem_range_self _))
      (hC_disj_dual.mono_left hg_rng)
      (hb_disj_dual.mono_left hF_dual).symm (hb_disj_dual.mono_left hg_rng).symm
      Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      hρ_pos hρ_open hρ_other
  refine ⟨C', hgerm, hC'_rng.trans (union_subset (union_subset subset_union_left (hF_dual.trans subset_union_right))
    (hg_rng.trans subset_union_right)), hC'_disjC, hBaseOut, hR1_eq, hdp, htr, hnt, hfin,
    fun u hu hne => hC'_ev_out u.1 (hrout_lt.trans_le (hρ_other u hu hne))⟩

set_option maxHeartbeats 4000000 in
/-- **Sign-Preserving Opposite-Sign Paired Stage-1 Tubing (`p1bStep2_stage1_tube_pair_preserving_signSum`)**:
Tubes an opposite-sign pair `(y₁, x₁), (y₂, x₂)` of transverse simple Stage-1 flat-patch hits
sequentially into a generic parallel push-off pair `(g₁, g₂)` inside `range (D.Q.dual l).framing`,
unconditionally preserving `discSelfInterSignSum P.orient C₂.disc = discSelfInterSignSum P.orient C.disc`! -/
theorem p1bStep2_stage1_tube_pair_preserving_signSum
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 l)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hT : E.T6.tower = Tower.attach r₁ h₁)
    {r_v : ℝ} {b_F : FramedDiskBoundary M OG.obstacleWExt} (F : CInfFramedDisc b_F)
    (hrv_pos : 0 < r_v) (hrv_le1 : r_v ≤ 1)
    (hF_core : ∀ u : ClosedD2, F.core u =
      (D.G_W l).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase l + ((7 / 8 : ℝ) * D.Q.patchRadius l) • u.1, 0)))
    (hF_ext : ∀ u v : Euc2, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      F.extMap (euc2ProdToEuc4 (u, v)) =
        (D.G_W l).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase l + ((7 / 8 : ℝ) * D.Q.patchRadius l) • u, r_v • v)))
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (hF_inj : Function.Injective F.framing)
    (hF_dual : range F.framing ⊆ range (D.Q.dual l).framing)
    (hF_core_r1 : range F.core ⊆ E.T6.Φ '' r₁.surface.image)
    (hF_base : range F.framing ∩ E.T6.baseCarrier ⊆ range F.core)
    {b_C : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b_C)
    (hC_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (hC_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (hC_nt : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w)
    (hC_dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite)
    {Y_hits : Set ClosedD2} (hY_fin : Y_hits.Finite)
    (hY_sub : {u : ClosedD2 | C.disc.core u ∈ E.T6.Φ '' r₁.surface.image} ⊆ Y_hits)
    {y₁ y₂ : ClosedD2} (hy₁₂ : y₁ ≠ y₂) (hy₁_open : y₁.1 ∈ OpenD2) (hy₂_open : y₂.1 ∈ OpenD2)
    {x₁ x₂ : ClosedD2} (hx₁_open : x₁.1 ∈ OpenD2) (hx₂_open : x₂.1 ∈ OpenD2)
    (hDF₁_eq : C.disc.core y₁ = F.core x₁) (hDF₂_eq : C.disc.core y₂ = F.core x₂)
    (hDF₁_tr : manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D F) y₁.1 x₁.1 ≠ 0)
    (hOppSign : manifoldTransverseSign4D P.orient (discCoreMap4D F) (discCoreMap4D C.disc) x₂.1 y₂.1 =
      - manifoldTransverseSign4D P.orient (discCoreMap4D F) (discCoreMap4D C.disc) x₁.1 y₁.1)
    (hY₁_uniq : ∀ u : ClosedD2, C.disc.core u = F.core x₁ → u = y₁)
    (hY₂_uniq : ∀ u : ClosedD2, C.disc.core u = F.core x₂ → u = y₂)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj_dual : Disjoint (range (D.Q.dual l).framing) C_avoid)
    (hb_disj_dual : Disjoint (range (D.Q.dual l).framing) (range b_C.map)) :
    ∃ C₂ : SmoothCap4D b_C,
      ((C₂.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      range C₂.disc.framing ⊆ range C.disc.framing ∪ range (D.Q.dual l).framing ∧
      Disjoint (range C₂.disc.framing \ range C.disc.framing) C_avoid ∧
      (∀ u : ClosedD2, C₂.disc.core u ∈ E.T6.baseCarrier → u ≠ y₁ ∧ u ≠ y₂ ∧ C₂.disc.core u = C.disc.core u) ∧
      {u : ClosedD2 | C₂.disc.core u ∈ E.T6.Φ '' r₁.surface.image} =
        {u : ClosedD2 | C.disc.core u ∈ E.T6.Φ '' r₁.surface.image} \ {y₁, y₂} ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C₂.disc u = discCoreMap4D C₂.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C₂.disc u = discCoreMap4D C₂.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C₂.disc) (discCoreMap4D C₂.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C₂.disc u = discCoreMap4D C₂.disc v →
        discCoreMap4D C₂.disc u = discCoreMap4D C₂.disc w → u = v ∨ u = w ∨ v = w) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C₂.disc.core p.1 = C₂.disc.core p.2}.Finite ∧
      discSelfInterSignSum P.orient C₂.disc = discSelfInterSignSum P.orient C.disc ∧
      (∀ u ∈ Y_hits, u ≠ y₁ → u ≠ y₂ → discCoreMap4D C₂.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have horient_loc := P.orient.chartSign_locallyConstant
  have hF_core_inj : Function.Injective F.core := fun u₁ u₂ h => congrArg Prod.fst (hF_inj h)
  have hCF_fin := p1bStep2_finite_CF_of_hits F C hF_inj hF_core_r1 hY_fin hY_sub
  -- Step 1: Generic dual sphere `g₁` via `p1bStep2_dual_make_generic_rel_hit_v2`.
  obtain ⟨Q', g₁, x_end₁, _, _, _, _, hxe₁_open, _, _, _, hg₁_rng, hg₁_disj_bF, hg₁_bij, hg₁_self_tr, hg₁_C_tr,
      hFg₁_uniq, hFg₁_eq, hg₁_base_iff, _, hnt_g₁g₁g₁, hnt_g₁g₁CD, hnt_g₁CC, hnt_g₁CF⟩ :=
    p1bStep2_dual_make_generic_rel_hit_v2 E hT hrv_pos hrv_le1 hF_core hF_ext hF_inj hF_core_r1
      C hb_disj_dual hC_dp_fin hCF_fin
  let u_g₁ : SphereS2 := Q'.hitSphere l
  have hFg₁_tr : manifoldTransverseSign4D P.orient (discCoreMap4D F) (sphereLocalCoreMap4D g₁ u_g₁)
      x_end₁.1 (sphereLocalCoord4D u_g₁) ≠ 0 := (hFg₁_uniq x_end₁ u_g₁ hFg₁_eq).2.2
  have hx₁_ne_e₁ : x₁.1 ≠ x_end₁.1 := fun h =>
    hnt_g₁CF y₁ x₁ u_g₁ hDF₁_eq (hFg₁_eq.symm.trans (congrArg F.core (Subtype.ext h.symm)) |>.trans hDF₁_eq.symm)
  -- Step 2: Parallel push-off `g₂` of `g₁` relative to `D_fin := ![C.disc, F]` avoiding `E_closed`!
  have hInt_open : IsOpen (F.framing '' handleInterior) :=
    framing_open_on_interior_of_bijective_fderiv F hF_bij handleInterior Subset.rfl
      ((isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)).inter
        (isOpen_ball.preimage (continuous_subtype_val.comp continuous_snd)))
  let K_base_out : Set M := E.T6.baseCarrier \ (F.framing '' handleInterior)
  let E_closed : Set M := C_avoid ∪ K_base_out ∪ {F.core x₁, F.core x₂}
  have hE_cl : IsClosed E_closed :=
    (hC_cpt.isClosed.union (E.T6.isCompact_baseCarrier.isClosed.sdiff hInt_open)).union
      ((isClosed_singleton (x := F.core x₁)).union isClosed_singleton)
  have hE_disj : Disjoint (range g₁.core) E_closed := by
    rw [disjoint_left]; rintro _ ⟨s, rfl⟩ ((hCA | ⟨hbase, hnotInt⟩) | (h1 | h2))
    · exact disjoint_left.mp hC_disj_dual (hg₁_rng (g₁.range_core_subset (mem_range_self s))) hCA
    · have hs : s = u_g₁ := (hg₁_base_iff s).mp hbase; subst hs
      exact hnotInt ⟨(x_end₁, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hxe₁_open, mem_ball_self zero_lt_one⟩, hFg₁_eq⟩
    · exact hnt_g₁CF y₁ x₁ s hDF₁_eq (h1.trans hDF₁_eq.symm)
    · exact hnt_g₁CF y₂ x₂ s hDF₂_eq (h2.trans hDF₂_eq.symm)
  let b_fin : Fin 2 → FramedDiskBoundary M OG.obstacleWExt := fun a => match a with | ⟨0, _⟩ => b_C | ⟨1, _⟩ => b_F
  let D_fin : ∀ a : Fin 2, CInfFramedDisc (b_fin a) := fun a => match a with | ⟨0, _⟩ => C.disc | ⟨1, _⟩ => F
  obtain ⟨g₂, hg₂_sub, hg₂_bij, hg₂_E, hD_eq, _, ⟨e_self, he_self⟩, ⟨e_cross, he_cross⟩,
      hnt_222, hnt_221, hnt_211, hnt_22D, hnt_21D, _, _, hnt_2DD, _, _⟩ :=
    exists_good_parallel_sphere_pushoff P.orient g₁ hg₁_bij hg₁_self_tr D_fin
      (fun a p => by fin_cases a; exact C.bij_fderiv p; exact hF_bij p)
      (fun a => by fin_cases a; exact hb_disj_dual.mono_left hg₁_rng; exact hg₁_disj_bF)
      (fun a x y hEq => by
        fin_cases a
        · exact hg₁_C_tr x y hEq
        · exact (hFg₁_uniq x y hEq).2.2)
      Fin.elim0 (fun b => b.elim0)
      hnt_g₁g₁g₁
      (fun a y₁ y₂ x hne hEq => by fin_cases a; exact (hnt_g₁g₁CD y₁ y₂ x hne hEq).1; exact (hnt_g₁g₁CD y₁ y₂ x hne hEq).2)
      (fun b => b.elim0)
      (fun a₁ a₂ x₁ x₂ y hne hEq => by
        fin_cases a₁ <;> fin_cases a₂
        · exact hnt_g₁CC x₁ x₂ y (hne.resolve_left (fun h => h rfl)) hEq
        · exact hnt_g₁CF x₁ x₂ y hEq
        · exact fun h => hnt_g₁CF x₂ x₁ y hEq.symm (h.trans hEq)
        · exact ((hne.resolve_left (fun h => h rfl)) (hF_core_inj hEq)).elim)
      (fun _ b => b.elim0) (fun b₁ => b₁.elim0) hE_cl hE_disj
  have hg₂_rng : range g₂.framing ⊆ range (D.Q.dual l).framing := hg₂_sub.trans hg₁_rng
  -- Extract unique `F ∩ g₂` hit `(x_end₂, u_g₂)` and all properties of `g₂`:
  obtain ⟨e_C, he_C⟩ := hD_eq 0
  obtain ⟨e_F, he_F⟩ := hD_eq 1
  let pF₁ : {p : ClosedD2 × SphereS2 | (D_fin 1).core p.1 = g₁.core p.2} := ⟨(x_end₁, u_g₁), hFg₁_eq⟩
  let x_end₂ : ClosedD2 := (e_F pF₁).1.1
  let u_g₂ : SphereS2 := (e_F pF₁).1.2
  have hFg₂_eq : F.core x_end₂ = g₂.core u_g₂ := (e_F pF₁).2
  have hFg₂_uniq : ∀ (x : ClosedD2) (y : SphereS2), F.core x = g₂.core y → x = x_end₂ ∧ y = u_g₂ := fun x y hEq => by
    let q : {p : ClosedD2 × SphereS2 | (D_fin 1).core p.1 = g₂.core p.2} := ⟨(x, y), hEq⟩
    have hpre : e_F.symm q = pF₁ := by
      have hu := hFg₁_uniq (e_F.symm q).1.1 (e_F.symm q).1.2 (e_F.symm q).2
      exact Subtype.ext (Prod.ext hu.1 hu.2.1)
    have hq : q = e_F pF₁ := by rw [← hpre, e_F.apply_symm_apply]
    exact ⟨congrArg (fun t => t.1.1) hq, congrArg (fun t => t.1.2) hq⟩
  have hFg₂_sign : manifoldTransverseSign4D P.orient (discCoreMap4D F) (sphereLocalCoreMap4D g₂ u_g₂)
      x_end₂.1 (sphereLocalCoord4D u_g₂) =
      manifoldTransverseSign4D P.orient (discCoreMap4D F) (sphereLocalCoreMap4D g₁ u_g₁)
        x_end₁.1 (sphereLocalCoord4D u_g₁) := he_F pF₁
  have hFg₂_tr : manifoldTransverseSign4D P.orient (discCoreMap4D F) (sphereLocalCoreMap4D g₂ u_g₂)
      x_end₂.1 (sphereLocalCoord4D u_g₂) ≠ 0 := hFg₂_sign.symm ▸ hFg₁_tr
  have hxe₂_open : x_end₂.1 ∈ OpenD2 := by
    have hnotin := disjoint_left.mp hg₂_E (mem_range_self u_g₂)
    have hbase : g₂.core u_g₂ ∈ E.T6.baseCarrier := Or.inl (image_mono (fun q hq => Or.inl (by
      rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl hq)) (hFg₂_eq ▸ hF_core_r1 (mem_range_self x_end₂)))
    have hInInt : g₂.core u_g₂ ∈ F.framing '' handleInterior := by
      by_contra hni; exact hnotin (Or.inl (Or.inr ⟨hbase, hni⟩))
    obtain ⟨p, hpInt, hpEq⟩ := hInInt
    have hEqp : p = (x_end₂, ⟨0, mem_closedBall_self zero_le_one⟩) := hF_inj (hpEq.trans hFg₂_eq.symm)
    rw [hEqp] at hpInt; exact hpInt.1
  have hg₂_base_iff : ∀ s : SphereS2, g₂.core s ∈ E.T6.baseCarrier ↔ s = u_g₂ := fun s => by
    constructor
    · intro hbase
      have hInInt : g₂.core s ∈ F.framing '' handleInterior := by
        by_contra hni; exact disjoint_left.mp hg₂_E (mem_range_self s) (Or.inl (Or.inr ⟨hbase, hni⟩))
      obtain ⟨x, hx⟩ := hF_base ⟨(image_subset_range _ _) hInInt, hbase⟩
      exact (hFg₂_uniq x s hx).2
    · rintro rfl; exact Or.inl (image_mono (fun q hq => Or.inl (by
        rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl hq)) (hFg₂_eq ▸ hF_core_r1 (mem_range_self x_end₂)))
  have hx₁_ne_e₂ : x₁.1 ≠ x_end₂.1 := fun h =>
    disjoint_left.mp hg₂_E (mem_range_self u_g₂) (Or.inr (Or.inl (hFg₂_eq.symm.trans (congrArg F.core (Subtype.ext h.symm)))))
  have hx₂_ne_e₂ : x₂.1 ≠ x_end₂.1 := fun h =>
    disjoint_left.mp hg₂_E (mem_range_self u_g₂) (Or.inr (Or.inr (hFg₂_eq.symm.trans (congrArg F.core (Subtype.ext h.symm)))))
  have he₁_ne_e₂ : x_end₁.1 ≠ x_end₂.1 := fun h =>
    hnt_21D 1 u_g₂ u_g₁ x_end₁ (hFg₂_eq.symm.trans (congrArg F.core (Subtype.ext h.symm) |>.trans hFg₁_eq))
      (hFg₂_eq.symm.trans (congrArg F.core (Subtype.ext h.symm)))
  have hg₂_self_tr : ∀ y₁ y₂ : SphereS2, y₁ ≠ y₂ → g₂.core y₁ = g₂.core y₂ →
      manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D g₂ y₁) (sphereLocalCoreMap4D g₂ y₂)
        (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0 := fun a b hne hEq => by
    let q : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g₂.core p.1 = g₂.core p.2} := ⟨(a, b), hne, hEq⟩
    have h := he_self (e_self.symm q); rw [e_self.apply_symm_apply] at h
    rw [h]; exact hg₁_self_tr _ _ (e_self.symm q).2.1 (e_self.symm q).2.2
  have hg₂_C_tr : ∀ (x : ClosedD2) (y : SphereS2), C.disc.core x = g₂.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (sphereLocalCoreMap4D g₂ y)
        x.1 (sphereLocalCoord4D y) ≠ 0 := fun x y hEq => by
    let q : {p : ClosedD2 × SphereS2 | (D_fin 0).core p.1 = g₂.core p.2} := ⟨(x, y), hEq⟩
    have h := he_C (e_C.symm q); rw [e_C.apply_symm_apply] at h
    change manifoldTransverseSign4D P.orient (discCoreMap4D (D_fin 0)) (sphereLocalCoreMap4D g₂ y) x.1 (sphereLocalCoord4D y) ≠ 0
    rw [h]; exact hg₁_C_tr _ _ (e_C.symm q).2
  have hg₁g₂_tr : ∀ y₁ y₂ : SphereS2, g₁.core y₁ = g₂.core y₂ →
      manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D g₁ y₁) (sphereLocalCoreMap4D g₂ y₂)
        (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0 := fun a b hEq => by
    let q : {p : SphereS2 × SphereS2 | g₂.core p.1 = g₁.core p.2} := ⟨(b, a), hEq.symm⟩
    have h := he_cross (e_cross.symm q); rw [e_cross.apply_symm_apply] at h
    rw [manifoldTransverseSign4D_swap P.orient (by rw [swarmW04E_sphereLocalCoreMap4D_coord, swarmW04E_sphereLocalCoreMap4D_coord]; exact hEq.symm), h]
    exact hg₁_self_tr _ _ (e_cross.symm q).2.1 (e_cross.symm q).2.2
  obtain ⟨hg₁_self_fin, _, _, _⟩ := sphere_pert_transverse_stability_self P.orient horient_loc g₁ hg₁_bij hg₁_self_tr
  let e_swap : {p : SphereS2 × SphereS2 | g₂.core p.1 = g₁.core p.2} ≃ {p : SphereS2 × SphereS2 | g₁.core p.1 = g₂.core p.2} :=
    { toFun := fun p => ⟨(p.1.2, p.1.1), p.2.symm⟩, invFun := fun p => ⟨(p.1.2, p.1.1), p.2.symm⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hg₁g₂_fin : {p : SphereS2 × SphereS2 | g₁.core p.1 = g₂.core p.2}.Finite := by
    have : Finite {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g₁.core p.1 = g₁.core p.2} := hg₁_self_fin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (e_cross.trans e_swap))
  -- Exact sum identities for `g₁` and `g₂` via equivalence of finite sets!
  have hSumEquiv : ∀ {α β : Type} {S : Set α} {T : Set β} {f : α → ℤ} {g : β → ℤ} (e : S ≃ T),
      (∀ p : S, g (e p).1 = f p.1) →
      (if h : T.Finite then ∑ q ∈ h.toFinset, g q else 0) =
      (if h : S.Finite then ∑ p ∈ h.toFinset, f p else 0) := by
    intro α β S T f g e hfg
    by_cases hS : S.Finite
    · have hT : T.Finite := by
        have : Finite S := hS.to_subtype
        exact Set.finite_coe_iff.mp (Finite.of_equiv _ e)
      simp only [hT, hS, ↓reduceDIte]
      rw [← Finset.sum_attach hT.toFinset, ← Finset.sum_attach hS.toFinset]
      let e' : {x // x ∈ hS.toFinset} ≃ {y // y ∈ hT.toFinset} :=
        { toFun := fun p => ⟨(e ⟨p.1, hS.mem_toFinset.mp p.2⟩).1, hT.mem_toFinset.mpr (e ⟨p.1, hS.mem_toFinset.mp p.2⟩).2⟩
          invFun := fun q => ⟨(e.symm ⟨q.1, hT.mem_toFinset.mp q.2⟩).1, hS.mem_toFinset.mpr (e.symm ⟨q.1, hT.mem_toFinset.mp q.2⟩).2⟩
          left_inv := fun p => by
            ext; change (e.symm (e ⟨p.1, hS.mem_toFinset.mp p.2⟩)).1 = p.1; rw [e.symm_apply_apply]
          right_inv := fun q => by
            ext; change (e (e.symm ⟨q.1, hT.mem_toFinset.mp q.2⟩)).1 = q.1; rw [e.apply_symm_apply] }
      exact (Fintype.sum_equiv e' _ _ fun p => (hfg ⟨p.1, hS.mem_toFinset.mp p.2⟩).symm).symm
    · have hT : ¬ T.Finite := fun hT => hS (by
        have : Finite T := hT.to_subtype
        exact Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm))
      simp only [hT, hS, ↓reduceDIte]
  have hSelf_eq : p1bStep2_sphereSelfSum4D P.orient g₂ = p1bStep2_sphereSelfSum4D P.orient g₁ :=
    hSumEquiv e_self he_self
  have hCg_eq : p1bStep2_discSphereSum4D P.orient C.disc g₂ = p1bStep2_discSphereSum4D P.orient C.disc g₁ :=
    hSumEquiv e_C he_C
  have hCross_eq : p1bStep2_sphereSphereSum4D P.orient g₁ g₂ = p1bStep2_sphereSelfSum4D P.orient g₁ := by
    refine hSumEquiv (e_cross.trans e_swap) fun p => ?_
    change manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D g₁ (e_cross p).1.2) (sphereLocalCoreMap4D g₂ (e_cross p).1.1)
      (sphereLocalCoord4D (e_cross p).1.2) (sphereLocalCoord4D (e_cross p).1.1) = _
    rw [manifoldTransverseSign4D_swap P.orient (by rw [swarmW04E_sphereLocalCoreMap4D_coord, swarmW04E_sphereLocalCoreMap4D_coord]; exact (e_cross p).2)]
    exact he_cross p
  -- Step 3: Tube `(y₁, x₁)` into `g₁` with companion sphere `G_comp := ![g₂]` and `Z_extra := {x_end₂.1}`!
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_open, hρ₁_other⟩ := p1bStep2_exists_rho_cap hY_fin hy₁_open
  let G_comp : Fin 1 → CInfFramedSphere M OG.obstacleWExt := fun _ => g₂
  obtain ⟨C₁, r_out₁, _, hrout₁_lt, hC₁_fr_out, hC₁_ev_out, hC₁_germ, hC₁_rng, hC₁_disjC, hC₁_base,
      hC₁_r1, hC₁_dp_open, hC₁_tr, hC₁_nt, hC₁_dp_fin, hC₁_sum, hC₁_comp⟩ :=
    p1bStep2_tube_one_generic_sphere E hT F hF_bij hF_inj hF_core_r1 hF_base
      C hC_dp_open hC_tr hC_nt hC_dp_fin hY_fin hY_sub hy₁_open hx₁_open hDF₁_eq hDF₁_tr hY₁_uniq
      g₁ hg₁_bij u_g₁ hxe₁_open hx₁_ne_e₁ hFg₁_eq.symm hFg₁_tr hg₁_base_iff hg₁_self_tr hg₁_C_tr
      hnt_g₁g₁g₁ (fun a b x hne hEq => (hnt_g₁g₁CD a b x hne hEq).1) (fun a b x hne hEq => (hnt_g₁g₁CD a b x hne hEq).2)
      hnt_g₁CC hnt_g₁CF hC_cpt (finite_singleton x_end₂.1) hx₁_ne_e₂ he₁_ne_e₂
      ((hC_disj_dual.mono_left (F.range_core_subset.trans hF_dual)).mono_left (by
        rintro _ ⟨z, hz, rfl⟩; rw [discCoreMap4D_eq_core F ⟨z, Metric.ball_subset_closedBall hz.1⟩]; exact mem_range_self _))
      (hC_disj_dual.mono_left hg₁_rng) (hb_disj_dual.mono_left hF_dual).symm (hb_disj_dual.mono_left hg₁_rng).symm
      G_comp (fun _ => hg₂_bij)
      (fun _ => disjoint_left.mpr fun _ ⟨z, ⟨hz_o, hz_ne⟩, hzEq⟩ ⟨s, hsEq⟩ => by
        let zp : ClosedD2 := ⟨z, Metric.ball_subset_closedBall hz_o⟩
        rw [discCoreMap4D_eq_core F zp] at hzEq
        exact hz_ne (congrArg Subtype.val (hFg₂_uniq zp s (hzEq.trans hsEq.symm)).1))
      (fun _ => hb_disj_dual.mono_left hg₂_rng)
      (fun _ => hg₂_C_tr) (fun _ => hg₁g₂_tr) (fun _ => hg₁g₂_fin)
      (fun _ a b y hne hEq => hnt_2DD 0 0 a b y (Or.inr hne) hEq)
      (fun _ a b y hne hEq => hnt_211 y a b hne hEq)
      (fun _ x a b hEq => fun h => hnt_21D 0 b a x (h.trans hEq) h)
      (fun _ a b x hEq => fun h => hnt_21D 1 b a x hEq.symm (hEq.symm.trans h))
      (fun _ a b y hEq => hnt_2DD 0 1 a b y (Or.inl (by decide)) hEq)
      (fun _ a b x hne hEq => hnt_22D 0 a b x hne hEq)
      (fun _ a b y hne hEq => hnt_221 a b y hne hEq)
      hρ₁_pos hρ₁_open hρ₁_other
  -- Step 4: Tube `(y₂, x₂)` of `C₁` into `g₂` (`mG = 0`)!
  have hy₂_in_Y : y₂ ∈ Y_hits := hY_sub (show C.disc.core y₂ ∈ E.T6.Φ '' r₁.surface.image from hDF₂_eq ▸ hF_core_r1 (mem_range_self x₂))
  have hy₂_far : r_out₁ < ‖y₂.1 - y₁.1‖ := hrout₁_lt.trans_le (hρ₁_other y₂ hy₂_in_Y hy₁₂.symm)
  have hC₁_y₂_eq : C₁.disc.core y₂ = F.core x₂ := by
    have h1 := hC₁_fr_out (y₂, ⟨0, mem_closedBall_self zero_le_one⟩) hy₂_far.le
    exact h1.trans hDF₂_eq
  have hC₁_ev_y₂ : discCoreMap4D C₁.disc =ᶠ[𝓝 y₂.1] discCoreMap4D C.disc := hC₁_ev_out y₂.1 hy₂_far
  have hDF₂_sign_C₁ : manifoldTransverseSign4D P.orient (discCoreMap4D F) (discCoreMap4D C₁.disc) x₂.1 y₂.1 =
      manifoldTransverseSign4D P.orient (discCoreMap4D F) (discCoreMap4D C.disc) x₂.1 y₂.1 :=
    p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient EventuallyEq.rfl hC₁_ev_y₂
  have hFC₁_tr : manifoldTransverseSign4D P.orient (discCoreMap4D F) (discCoreMap4D C.disc) x₁.1 y₁.1 ≠ 0 := by
    rw [manifoldTransverseSign4D_swap P.orient (by rw [discCoreMap4D_eq_core C.disc y₁, discCoreMap4D_eq_core F x₁]; exact hDF₁_eq)]
    exact hDF₁_tr
  have hDF₂_tr_C₁ : manifoldTransverseSign4D P.orient (discCoreMap4D C₁.disc) (discCoreMap4D F) y₂.1 x₂.1 ≠ 0 := by
    rw [← manifoldTransverseSign4D_swap P.orient (by rw [discCoreMap4D_eq_core C₁.disc y₂, discCoreMap4D_eq_core F x₂]; exact hC₁_y₂_eq),
      hDF₂_sign_C₁, hOppSign]
    exact neg_ne_zero.mpr hFC₁_tr
  have hY₂_uniq_C₁ : ∀ u : ClosedD2, C₁.disc.core u = F.core x₂ → u = y₂ := fun u hu => by
    have hbase : C₁.disc.core u ∈ E.T6.baseCarrier := Or.inl (image_mono (fun q hq => Or.inl (by
      rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl hq)) (hu ▸ hF_core_r1 (mem_range_self x₂)))
    exact hY₂_uniq u ((hC₁_base u hbase).2.symm.trans hu)
  have hY_sub₁ : {u : ClosedD2 | C₁.disc.core u ∈ E.T6.Φ '' r₁.surface.image} ⊆ Y_hits \ {y₁} := by
    rw [hC₁_r1]; exact sdiff_subset_sdiff hY_sub Subset.rfl
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_open, hρ₂_other⟩ := p1bStep2_exists_rho_cap (hY_fin.subset sdiff_subset) hy₂_open
  obtain ⟨hg₂_C₁_tr, hnt_g₂C₁C₁, hnt_g₂g₂C₁, hnt_g₂C₁F, hC₁g₂_sum⟩ := hC₁_comp 0
  obtain ⟨C₂, r_out₂, _, hrout₂_lt, _, hC₂_ev_out, hC₂_germ, hC₂_rng, hC₂_disjC, hC₂_base, hC₂_r1,
      hC₂_dp_open, hC₂_tr, hC₂_nt, hC₂_dp_fin, hC₂_sum, _⟩ :=
    p1bStep2_tube_one_generic_sphere E hT F hF_bij hF_inj hF_core_r1 hF_base
      C₁ hC₁_dp_open hC₁_tr hC₁_nt hC₁_dp_fin (hY_fin.subset sdiff_subset) hY_sub₁ hy₂_open hx₂_open
      hC₁_y₂_eq hDF₂_tr_C₁ hY₂_uniq_C₁ g₂ hg₂_bij u_g₂ hxe₂_open hx₂_ne_e₂ hFg₂_eq.symm hFg₂_tr
      hg₂_base_iff hg₂_self_tr hg₂_C₁_tr hnt_222 hnt_g₂g₂C₁ (fun a b x hne hEq => hnt_22D 1 a b x hne hEq)
      hnt_g₂C₁C₁ hnt_g₂C₁F hC_cpt finite_empty (notMem_empty _) (notMem_empty _)
      ((hC_disj_dual.mono_left (F.range_core_subset.trans hF_dual)).mono_left (by
        rintro _ ⟨z, hz, rfl⟩; rw [discCoreMap4D_eq_core F ⟨z, Metric.ball_subset_closedBall hz.1⟩]; exact mem_range_self _))
      (hC_disj_dual.mono_left hg₂_rng) (hb_disj_dual.mono_left hF_dual).symm (hb_disj_dual.mono_left hg₂_rng).symm
      Fin.elim0 (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      hρ₂_pos hρ₂_open hρ₂_other
  -- Step 5: Exact algebraic cancellation `orderedDPSum C₂ = orderedDPSum C` → `discSelfInterSignSum C₂ = C`!
  let s₁ : ℤ := manifoldTransverseSign4D P.orient (discCoreMap4D F) (discCoreMap4D C.disc) x₁.1 y₁.1
  let sF : ℤ := manifoldTransverseSign4D P.orient (discCoreMap4D F) (sphereLocalCoreMap4D g₁ u_g₁) x_end₁.1 (sphereLocalCoord4D u_g₁)
  let σ₁ : ℤ := -(s₁ * sF)
  have hσ₁_sq : σ₁ * σ₁ = 1 := by
    have hs₁_pm := p1bStep2_sign_eq_pm_one_of_ne_zero hFC₁_tr
    have hsF_pm := p1bStep2_sign_eq_pm_one_of_ne_zero hFg₁_tr
    dsimp only [σ₁, s₁, sF]; rcases hs₁_pm with h1 | h1 <;> rcases hsF_pm with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hOrd_eq : p1bStep2_orderedDPSum4D P.orient C₂.disc = p1bStep2_orderedDPSum4D P.orient C.disc := by
    rw [hC₂_sum, hDF₂_sign_C₁, hOppSign, hFg₂_sign, hSelf_eq, hC₁g₂_sum, hCg_eq, hCross_eq, hC₁_sum]
    change p1bStep2_orderedDPSum4D P.orient C.disc + p1bStep2_sphereSelfSum4D P.orient g₁ +
        2 * σ₁ * p1bStep2_discSphereSum4D P.orient C.disc g₁ + p1bStep2_sphereSelfSum4D P.orient g₁ +
        2 * -(-s₁ * sF) * (p1bStep2_discSphereSum4D P.orient C.disc g₁ + σ₁ * p1bStep2_sphereSelfSum4D P.orient g₁) = _
    have hσ₂_eq : -(-s₁ * sF) = -σ₁ := by dsimp only [σ₁]; ring
    rw [hσ₂_eq]
    have hcalc : p1bStep2_orderedDPSum4D P.orient C.disc + p1bStep2_sphereSelfSum4D P.orient g₁ +
        2 * σ₁ * p1bStep2_discSphereSum4D P.orient C.disc g₁ + p1bStep2_sphereSelfSum4D P.orient g₁ +
        2 * (-σ₁) * (p1bStep2_discSphereSum4D P.orient C.disc g₁ + σ₁ * p1bStep2_sphereSelfSum4D P.orient g₁) =
        p1bStep2_orderedDPSum4D P.orient C.disc + 2 * (1 - σ₁ * σ₁) * p1bStep2_sphereSelfSum4D P.orient g₁ := by ring
    rw [hcalc, hσ₁_sq]; ring
  have hSign_eq : discSelfInterSignSum P.orient C₂.disc = discSelfInterSignSum P.orient C.disc := by
    rw [p1bStep2_discSelfInterSignSum_eq_div_two, p1bStep2_discSelfInterSignSum_eq_div_two, hOrd_eq]
  have hC₁_rng_dual : range C₁.disc.framing ⊆ range C.disc.framing ∪ range (D.Q.dual l).framing :=
    hC₁_rng.trans (union_subset (union_subset subset_union_left (hF_dual.trans subset_union_right)) (hg₁_rng.trans subset_union_right))
  refine ⟨C₂, hC₂_germ.trans hC₁_germ,
    hC₂_rng.trans (union_subset (union_subset hC₁_rng_dual (hF_dual.trans subset_union_right)) (hg₂_rng.trans subset_union_right)),
    disjoint_left.mpr fun x ⟨hx₂, hnotC⟩ hxCA => by
      by_cases hx₁ : x ∈ range C₁.disc.framing
      · exact disjoint_left.mp hC₁_disjC ⟨hx₁, hnotC⟩ hxCA
      · exact disjoint_left.mp hC₂_disjC ⟨hx₂, hx₁⟩ hxCA,
    fun u hbase => by
      obtain ⟨hne₂, hEq₂⟩ := hC₂_base u hbase
      obtain ⟨hne₁, hEq₁⟩ := hC₁_base u (hEq₂ ▸ hbase)
      exact ⟨hne₁, hne₂, hEq₂.trans hEq₁⟩,
    by rw [hC₂_r1, hC₁_r1]; ext u; simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto,
    hC₂_dp_open, hC₂_tr, hC₂_nt, hC₂_dp_fin, hSign_eq,
    fun u hu hne1 hne2 =>
      (hC₂_ev_out u.1 (hrout₂_lt.trans_le (hρ₂_other u ⟨hu, hne1⟩ hne2))).trans
        (hC₁_ev_out u.1 (hrout₁_lt.trans_le (hρ₁_other u hu hne1)))⟩

end Stage1PatchTubing

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_stage1_tube_one_hit
#print axioms Poincare4DModern.Core.p1bStep2_stage1_tube_pair_preserving_signSum
