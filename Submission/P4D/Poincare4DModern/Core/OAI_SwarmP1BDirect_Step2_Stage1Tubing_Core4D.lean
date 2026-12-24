import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Stage1Tubing_Thin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4A-2d2: Generic Signed Single-Sphere Stage-1 Tubing (`OAI_SwarmP1BDirect_Step2_Stage1Tubing_Core4D`)

Tubes a single transverse simple Stage-1 flat-patch hit `(y_D, x_start)` of a generic
`C : SmoothCap4D b_C` into a generic framed sphere `g`, preserving ALL generic DP invariants
(`dp_open`, `transverse`, `no_triple`, `dp_fin`), collar germ, `C_avoid`, and exporting the exact
algebraic sign shifts for BOTH `p1bStep2_orderedDPSum4D` AND any companion sphere family `G_comp`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

section GenericSingleSphereTube

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

lemma p1bStep2_manifoldTransverseSign4D_congr_nhds
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α₁ α₂ β₁ β₂ : Euc 2 → M} {x y : Euc 2}
    (hα : α₁ =ᶠ[𝓝 x] α₂) (hβ : β₁ =ᶠ[𝓝 y] β₂) :
    manifoldTransverseSign4D orient α₁ β₁ x y = manifoldTransverseSign4D orient α₂ β₂ x y := by
  unfold manifoldTransverseSign4D; rw [hα.eq_of_nhds]
  unfold transverseSign transverseDiffMap; dsimp only
  rw [(hα.fun_comp _).fderiv_eq, (hβ.fun_comp _).fderiv_eq]

set_option maxHeartbeats 3200000 in
/-- **Generic Signed Single-Sphere Tubing (`p1bStep2_tube_one_generic_sphere`)**:
Tubes a single transverse simple Stage-1 flat-patch hit `(y_D, x_start)` of a generic
`C : SmoothCap4D b_C` into a generic framed sphere `g` (transverse to `C` and `F`, unique hit
`(x_end, u_g)` with `E.T6.baseCarrier` and `F`, no triple points among `{C, F, g} ∪ G_comp`) via
`p1bStep2_exists_signed_clean_pipeData_along_arc` + `p1bStep2_localThin_tubedDisc`, returning
`C' : SmoothCap4D b_C` with:
- ALL generic DP invariants (`dp_open`, `transverse`, `no_triple`, `dp_fin`),
- EXACT ordered DP sum shift `orderedDPSum C' = orderedDPSum C + selfSum g + 2 * σ * (C · g)`
  where `σ = -(sign(F, C; x_start, y_D) * sign(F, g; x_end, u_g))`,
- EXACT companion-sphere transversality, triple-freeness, and `C' · G_comp j = C · G_comp j + σ * (g · G_comp j)`! -/
theorem p1bStep2_tube_one_generic_sphere
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 l)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hT : E.T6.tower = Tower.attach r₁ h₁)
    {b_F : FramedDiskBoundary M OG.obstacleWExt} (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (hF_inj : Function.Injective F.framing)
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
    (g : CInfFramedSphere M OG.obstacleWExt)
    (hg_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (x, v)) ∘ sphereLocalFramedMap4D g x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (u_g : SphereS2) {x_end : ClosedD2} (hxe_open : x_end.1 ∈ OpenD2) (hx_ne : x_start.1 ≠ x_end.1)
    (hgF_eq : g.core u_g = F.core x_end)
    (hgF_tr : manifoldTransverseSign4D P.orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g)
      x_end.1 (sphereLocalCoord4D u_g) ≠ 0)
    (hg_base_iff : ∀ s : SphereS2, g.core s ∈ E.T6.baseCarrier ↔ s = u_g)
    (hg_self_tr : ∀ y₁ y₂ : SphereS2, y₁ ≠ y₂ → g.core y₁ = g.core y₂ →
      manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D g y₁) (sphereLocalCoreMap4D g y₂)
        (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0)
    (hg_C_tr : ∀ (x : ClosedD2) (y : SphereS2), C.disc.core x = g.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (sphereLocalCoreMap4D g y)
        x.1 (sphereLocalCoord4D y) ≠ 0)
    (hnt_ggg : ∀ y₁ y₂ y₃ : SphereS2, y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ → g.core y₁ = g.core y₂ → g.core y₁ ≠ g.core y₃)
    (hnt_ggC : ∀ (y₁ y₂ : SphereS2) (x : ClosedD2), y₁ ≠ y₂ → g.core y₁ = g.core y₂ → g.core y₁ ≠ C.disc.core x)
    (hnt_ggF : ∀ (y₁ y₂ : SphereS2) (x : ClosedD2), y₁ ≠ y₂ → g.core y₁ = g.core y₂ → g.core y₁ ≠ F.core x)
    (hnt_gCC : ∀ (x₁ x₂ : ClosedD2) (y : SphereS2), x₁ ≠ x₂ → C.disc.core x₁ = C.disc.core x₂ → g.core y ≠ C.disc.core x₁)
    (hnt_gCF : ∀ (x₁ x₂ : ClosedD2) (y : SphereS2), C.disc.core x₁ = F.core x₂ → g.core y ≠ C.disc.core x₁)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    {Z_extra : Set Euc2} (hZe_fin : Z_extra.Finite)
    (hxs_nZe : x_start.1 ∉ Z_extra) (hxe_nZe : x_end.1 ∉ Z_extra)
    (hC_disj_F : Disjoint (discCoreMap4D F '' (OpenD2 \ Z_extra)) C_avoid)
    (hC_disj_g : Disjoint (range g.framing) C_avoid)
    (hb_disj_F : Disjoint (range b_C.map) (range F.framing))
    (hb_disj_g : Disjoint (range b_C.map) (range g.framing))
    {mG : ℕ} (G_comp : Fin mG → CInfFramedSphere M OG.obstacleWExt)
    (hGc_bij : ∀ j (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((G_comp j).framing (x, v)) ∘ sphereLocalFramedMap4D (G_comp j) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (hGc_disj_F : ∀ j, Disjoint (discCoreMap4D F '' (OpenD2 \ Z_extra)) (range (G_comp j).core))
    (hGc_disj_bC : ∀ j, Disjoint (range (G_comp j).framing) (range b_C.map))
    (hGc_C_tr : ∀ j (x : ClosedD2) (y : SphereS2), C.disc.core x = (G_comp j).core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (sphereLocalCoreMap4D (G_comp j) y)
        x.1 (sphereLocalCoord4D y) ≠ 0)
    (hGc_g_tr : ∀ j (y₁ y₂ : SphereS2), g.core y₁ = (G_comp j).core y₂ →
      manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D g y₁) (sphereLocalCoreMap4D (G_comp j) y₂)
        (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0)
    (hGc_g_fin : ∀ j, {p : SphereS2 × SphereS2 | g.core p.1 = (G_comp j).core p.2}.Finite)
    (hnt_GcCC : ∀ j (x₁ x₂ : ClosedD2) (y : SphereS2), x₁ ≠ x₂ → C.disc.core x₁ = C.disc.core x₂ → (G_comp j).core y ≠ C.disc.core x₁)
    (hnt_Gcgg : ∀ j (y₁ y₂ y : SphereS2), y₁ ≠ y₂ → g.core y₁ = g.core y₂ → (G_comp j).core y ≠ g.core y₁)
    (hnt_GcCg : ∀ j (x : ClosedD2) (y₁ y₂ : SphereS2), C.disc.core x = g.core y₁ → (G_comp j).core y₂ ≠ C.disc.core x)
    (hnt_GcgF : ∀ j (y₁ y₂ : SphereS2) (x : ClosedD2), g.core y₁ = (G_comp j).core y₂ → g.core y₁ ≠ F.core x)
    (hnt_GcCF : ∀ j (x₁ x₂ : ClosedD2) (y : SphereS2), C.disc.core x₁ = F.core x₂ → (G_comp j).core y ≠ C.disc.core x₁)
    (hnt_GcGcC : ∀ j (y₁ y₂ : SphereS2) (x : ClosedD2), y₁ ≠ y₂ → (G_comp j).core y₁ = (G_comp j).core y₂ → (G_comp j).core y₁ ≠ C.disc.core x)
    (hnt_GcGcg : ∀ j (y₁ y₂ y : SphereS2), y₁ ≠ y₂ → (G_comp j).core y₁ = (G_comp j).core y₂ → (G_comp j).core y₁ ≠ g.core y)
    {ρ_cap : ℝ} (hρ_pos : 0 < ρ_cap)
    (hρ_open : Metric.closedBall y_D.1 ρ_cap ⊆ OpenD2)
    (hρ_other : ∀ u ∈ Y_hits, u ≠ y_D → ρ_cap ≤ ‖u.1 - y_D.1‖) :
    let σ : ℤ := -(manifoldTransverseSign4D P.orient (discCoreMap4D F) (discCoreMap4D C.disc) x_start.1 y_D.1 *
      manifoldTransverseSign4D P.orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g) x_end.1 (sphereLocalCoord4D u_g))
    ∃ (C' : SmoothCap4D b_C) (r_out' : ℝ),
      0 < r_out' ∧ r_out' < ρ_cap ∧
      (∀ p : StandardHandle, r_out' ≤ ‖(p.1 : Euc2) - y_D.1‖ → C'.disc.framing p = C.disc.framing p) ∧
      (∀ u : Euc2, r_out' < ‖u - y_D.1‖ → discCoreMap4D C'.disc =ᶠ[𝓝 u] discCoreMap4D C.disc) ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ range F.framing ∪ range g.framing ∧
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
      p1bStep2_orderedDPSum4D P.orient C'.disc =
        p1bStep2_orderedDPSum4D P.orient C.disc + p1bStep2_sphereSelfSum4D P.orient g +
          2 * σ * p1bStep2_discSphereSum4D P.orient C.disc g ∧
      (∀ j : Fin mG,
        (∀ (x : ClosedD2) (y : SphereS2), C'.disc.core x = (G_comp j).core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (sphereLocalCoreMap4D (G_comp j) y)
            x.1 (sphereLocalCoord4D y) ≠ 0) ∧
        (∀ (x₁ x₂ : ClosedD2) (y : SphereS2), x₁ ≠ x₂ → C'.disc.core x₁ = C'.disc.core x₂ →
          (G_comp j).core y ≠ C'.disc.core x₁) ∧
        (∀ (y₁ y₂ : SphereS2) (x : ClosedD2), y₁ ≠ y₂ → (G_comp j).core y₁ = (G_comp j).core y₂ →
          (G_comp j).core y₁ ≠ C'.disc.core x) ∧
        (∀ (x₁ x₂ : ClosedD2) (y : SphereS2), C'.disc.core x₁ = F.core x₂ →
          (G_comp j).core y ≠ C'.disc.core x₁) ∧
        p1bStep2_discSphereSum4D P.orient C'.disc (G_comp j) =
          p1bStep2_discSphereSum4D P.orient C.disc (G_comp j) +
            σ * p1bStep2_sphereSphereSum4D P.orient g (G_comp j)) := by
  classical
  intro σ
  have horient_loc := P.orient.chartSign_locallyConstant
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hF_core_inj : Function.Injective F.core := fun u₁ u₂ h => congrArg Prod.fst (hF_inj h)
  -- Step 1: Finiteness of all transverse intersection sets & safe shrinking radius `ρ_use`!
  obtain ⟨hg_self_fin, _, _, _⟩ := sphere_pert_transverse_stability_self P.orient horient_loc g hg_bij hg_self_tr
  obtain ⟨hCg_fin, _, _, _⟩ := sphere_pert_transverse_stability_disc P.orient horient_loc C.disc g hg_bij hb_disj_g.symm hg_C_tr
  choose hCGc_fin _ _ _ using fun j : Fin mG =>
    sphere_pert_transverse_stability_disc P.orient horient_loc C.disc (G_comp j) (hGc_bij j) (hGc_disj_bC j) (hGc_C_tr j)
  let BadC : Set ClosedD2 :=
    (Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}) ∪
    (Prod.fst '' {p : ClosedD2 × SphereS2 | C.disc.core p.1 = g.core p.2}) ∪
    (⋃ j : Fin mG, Prod.fst '' {p : ClosedD2 × SphereS2 | C.disc.core p.1 = (G_comp j).core p.2})
  have hBadC_fin : BadC.Finite :=
    ((hC_dp_fin.image _).union (hCg_fin.image _)).union (finite_iUnion fun j => (hCGc_fin j).image _)
  have hyD_nBadC : y_D ∉ BadC := by
    rintro ((⟨⟨u₁, u₂⟩, ⟨hne, hEq⟩, rfl⟩ | ⟨⟨u, w⟩, hEq, rfl⟩) | hGc)
    · exact hne (hY_uniq u₂ (hEq.symm.trans hDF_eq)).symm
    · exact hnt_gCF u x_start w hDF_eq hEq.symm
    · obtain ⟨j, ⟨u, w⟩, hEq, rfl⟩ := mem_iUnion.mp hGc
      exact hnt_GcCF j u x_start w hDF_eq hEq.symm
  let BadG : Set SphereS2 :=
    (Prod.fst '' {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g.core p.1 = g.core p.2}) ∪
    (Prod.snd '' {p : ClosedD2 × SphereS2 | C.disc.core p.1 = g.core p.2}) ∪
    (⋃ j : Fin mG, Prod.fst '' {p : SphereS2 × SphereS2 | g.core p.1 = (G_comp j).core p.2})
  have hBadG_fin : BadG.Finite :=
    ((hg_self_fin.image _).union (hCg_fin.image _)).union (finite_iUnion fun j => (hGc_g_fin j).image _)
  have hug_nBadG : u_g ∉ BadG := by
    rintro ((⟨⟨w₁, w₂⟩, ⟨hne, hEq⟩, rfl⟩ | ⟨⟨u, w⟩, hEq, rfl⟩) | hGc)
    · exact hnt_ggF w₁ w₂ x_end hne hEq hgF_eq
    · exact hnt_gCF u x_end w (hEq.trans hgF_eq) hEq.symm
    · obtain ⟨j, ⟨w₁, w₂⟩, hEq, rfl⟩ := mem_iUnion.mp hGc
      exact hnt_GcgF j w₁ w₂ x_end hEq hgF_eq
  obtain ⟨δ_C, hδC_pos, hδC_avoid⟩ : ∃ δ_C > 0, ∀ u ∈ BadC, δ_C ≤ ‖u.1 - y_D.1‖ := by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hBadC_fin.isClosed.isOpen_compl y_D hyD_nBadC
    exact ⟨δ / 2, half_pos hδ, fun u hu => by
      by_contra! hlt
      exact hsub (show dist u y_D < δ by change dist u.1 y_D.1 < δ; rw [dist_eq_norm]; linarith only [hlt, hδ]) hu⟩
  obtain ⟨δ_pole, hδp_pos, hδp_avoid⟩ : ∃ δ_pole > 0, ∀ w ∈ BadG, δ_pole ≤ dist w u_g := by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hBadG_fin.isClosed.isOpen_compl u_g hug_nBadG
    exact ⟨δ / 2, half_pos hδ, fun w hw => by
      by_contra! hlt; exact hsub (by change dist w u_g < δ; linarith only [hlt, hδ]) hw⟩
  let ρ_use : ℝ := min ρ_cap (min (δ_C / 2) (δ_pole / 4))
  have hρu_pos : 0 < ρ_use := lt_min hρ_pos (lt_min (half_pos hδC_pos) (by positivity))
  have hρu_le_cap : ρ_use ≤ ρ_cap := min_le_left _ _
  have hρu_lt_δC : ρ_use < δ_C := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδC_pos))
  have hρu_lt_δp2 : ρ_use < δ_pole / 2 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith only [hδp_pos]))
  -- Step 2: Finite forbidden set `Z` and compact `C_pipe_avoid` for `SignedPipe4D`!
  let Z : Set Euc2 := Z_extra ∪
    {x : Euc2 | ∃ u ∈ Y_hits, u ≠ y_D ∧ ∃ hx : x ∈ ClosedD2, F.core ⟨x, hx⟩ = C.disc.core u}
  have hZ_fin : Z.Finite := by
    refine hZe_fin.union ?_
    have h1 : (F.core ⁻¹' (C.disc.core '' (Y_hits \ {y_D}))).Finite :=
      ((hY_fin.subset sdiff_subset).image C.disc.core).preimage hF_core_inj.injOn
    refine (h1.image (fun x : ClosedD2 => x.1)).subset ?_
    rintro x ⟨u, huY, hune, hx, hEq⟩
    exact ⟨⟨x, hx⟩, ⟨u, ⟨huY, hune⟩, hEq.symm⟩, rfl⟩
  have hxs_nZ : x_start.1 ∉ Z := by
    rintro (h | ⟨u, _, hune, hx, hEq⟩)
    · exact hxs_nZe h
    · exact hune (hY_uniq u (hEq.symm.trans (congrArg F.core (Subtype.ext rfl))))
  have hxe_nZ : x_end.1 ∉ Z := by
    rintro (h | ⟨u, _, _, hx, hEq⟩)
    · exact hxe_nZe h
    · have hEq' : C.disc.core u = F.core x_end := hEq.symm.trans (congrArg F.core (Subtype.ext rfl))
      exact hnt_gCF u x_end u_g hEq' (hgF_eq.trans hEq'.symm)
  have hF_arc_inj : ∀ x₁ x₂ : Euc2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z →
      discCoreMap4D F x₁ = discCoreMap4D F x₂ → x₁ = x₂ := fun x₁ x₂ hx₁ hx₂ hEq => by
    let p₁ : ClosedD2 := ⟨x₁, Metric.ball_subset_closedBall hx₁.1⟩
    let p₂ : ClosedD2 := ⟨x₂, Metric.ball_subset_closedBall hx₂.1⟩
    rw [discCoreMap4D_eq_core F p₁, discCoreMap4D_eq_core F p₂] at hEq
    exact congrArg Subtype.val (hF_core_inj hEq)
  have hD_only : ∀ x : ClosedD2, C.disc.core x ∈ discCoreMap4D F '' (OpenD2 \ Z) → x.1 = y_D.1 := by
    rintro x ⟨z, ⟨hz_o, hz_nZ⟩, hzEq⟩
    let zp : ClosedD2 := ⟨z, Metric.ball_subset_closedBall hz_o⟩
    rw [discCoreMap4D_eq_core F zp] at hzEq
    have hxY : x ∈ Y_hits := hY_sub (show C.disc.core x ∈ E.T6.Φ '' r₁.surface.image from
      hzEq ▸ hF_core_r1 (mem_range_self zp))
    by_contra hne
    exact hz_nZ (Or.inr ⟨x, hxY, fun h => hne (congrArg Subtype.val h), zp.2, hzEq⟩)
  have hg_only : ∀ w : SphereS2, g.core w ∈ discCoreMap4D F '' (OpenD2 \ Z) → w = u_g := by
    rintro w ⟨z, ⟨hz_o, _⟩, hzEq⟩
    let zp : ClosedD2 := ⟨z, Metric.ball_subset_closedBall hz_o⟩
    rw [discCoreMap4D_eq_core F zp] at hzEq
    refine (hg_base_iff w).mp ?_
    rw [← hzEq]
    exact Or.inl (image_mono (fun q hq => Or.inl (by rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl hq))
      (hF_core_r1 (mem_range_self zp)))
  let C_pipe_avoid : Set M := C_avoid ∪ ⋃ j : Fin mG, range (G_comp j).core
  have hCpa_cpt : IsCompact C_pipe_avoid :=
    hC_cpt.union (isCompact_iUnion fun j => isCompact_range (G_comp j).core.continuous)
  have hSubZ : OpenD2 \ Z ⊆ OpenD2 \ Z_extra := fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩
  have hCpa_disj : Disjoint (discCoreMap4D F '' (OpenD2 \ Z)) C_pipe_avoid :=
    disjoint_union_right.mpr ⟨hC_disj_F.mono_left (image_mono hSubZ),
      disjoint_iUnion_right.mpr fun j => (hGc_disj_F j).mono_left (image_mono hSubZ)⟩
  obtain ⟨D_m, g_m, T, r_supp, r_out, K_arc, flip_b, hTx₀, hρlt_rs, hrs_lt, hTu₀, hTlat, hTη,
      hDm_core, hDm_rng, hDm_int, hDm_ext, hDm_fr, hDm_bij, _, _, hgm_rng, hgm_bij,
      _, hKarc_sub, _, _, _, hr_out_le, hImg_sub, hImg_disjC, hFcore_pipe, hgm_flip_eq,
      hflip_sign, hTube_inj, hTube_disj_D, hTube_disj_gm⟩ :=
    p1bStep2_exists_signed_clean_pipeData_along_arc P.orient F hF_bij C.disc C.bij_fderiv g hg_bij
      hxs_open hxe_open hx_ne hZ_fin hxs_nZ hxe_nZ hy_open
      (by rw [discCoreMap4D_eq_core C.disc y_D, discCoreMap4D_eq_core F x_start]; exact hDF_eq)
      hDF_tr u_g (by rw [discCoreMap4D_eq_core F x_end]; exact hgF_eq) hgF_tr hF_arc_inj hD_only hg_only
      hCpa_cpt hCpa_disj zero_lt_one hρu_pos
  have hImg_in_F : T.pipeChart.imgBall ⊆ range F.framing := by
    refine hImg_sub.trans ?_
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    let pF : StandardHandle := (⟨u, Metric.ball_subset_closedBall (hKarc_sub hu).1⟩,
      ⟨v, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hv).le.trans (hr_out_le.trans (min_le_left _ _)))⟩)
    exact ⟨pF, (F.extMap_eq pF).symm⟩
  -- Step 3: Build locally normal-thinned `C'` via `p1bStep2_localThin_tubedDisc`!
  obtain ⟨C', r_out', hr_out'_gt, hr_out'_lt_u, hC'_fr_out, hC'_core_single, hC'_core_out, hC'_core_out_ev,
      hC'_rng, hC'_disjC, hC'_germ⟩ :=
    p1bStep2_localThin_tubedDisc F C g D_m g_m T hTx₀ hρlt_rs hrs_lt hρu_le_cap hTη hρ_open
      (fun u => congrArg (fun f : C(ClosedD2, M) => f u) hDm_core) hDm_rng hDm_int hDm_ext hDm_fr hDm_bij hgm_rng hgm_bij
      hImg_in_F ((hImg_disjC.mono_left hImg_sub).mono_right subset_union_left) hC_disj_g hb_disj_F hb_disj_g
  have hr_supp_pos : 0 < r_supp := lt_trans T.ρ₀_pos hρlt_rs
  have hr_out'_lt : r_out' < ρ_cap := hr_out'_lt_u.trans_le hρu_le_cap
  -- Step 4: Core zone formulas for `C'`!
  let c_in : ℝ := 2 / T.ρ₀ ^ 2
  have hc_in_pos : 0 < c_in := div_pos two_pos (sq_pos_of_pos T.ρ₀_pos)
  have hScaleEq : (2 * T.latR)⁻¹ * T.ρ₀⁻¹ = c_in := by
    rw [hTlat]; dsimp [c_in]; field_simp [T.ρ₀_pos.ne']; ring
  let φ_in : Euc2 → SphereS2 := fun z =>
    swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g (c_in • (z - y_D.1)))
  let ψ_in : SphereS2 → Euc2 := fun w => y_D.1 + swarmW12InnerCapInv u_g flip_b T.ρ₀ w
  have hφψ_in (w : SphereS2) (hw : w ≠ u_g) : φ_in (ψ_in w) = w := by
    dsimp [φ_in, ψ_in, c_in]; rw [add_sub_cancel_left]
    exact swarmW12_innerCap_right_inv u_g flip_b T.ρ₀_pos hw
  have hψφ_in (z : Euc2) : ψ_in (φ_in z) = z := by
    dsimp [φ_in, ψ_in, c_in]
    rw [swarmW12_innerCap_left_inv u_g flip_b T.ρ₀_pos (z - y_D.1), add_sub_cancel]
  have hC'_core_in (z : Euc2) (hz : ‖z - y_D.1‖ ≤ 1 / 2 * T.ρ₀) :
      discCoreMap4D C'.disc z = g.core (φ_in z) := by
    rw [hC'_core_single z,
      swarmW04C_single_of_le T (by simp only [swarmW04CRad, euc4ToEuc2Prod_euc2ProdToEuc4, hTx₀]; exact hz)]
    unfold swarmW04CDualSq
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, swarmW04C_sq_eq (by rw [norm_zero]; norm_num)]
    have hf0 : (!₂[-WithLp.ofLp (0 : Euc2) 0, WithLp.ofLp (0 : Euc2) 1] : Euc2) = 0 := by
      ext i; fin_cases i <;> simp
    rw [hf0]
    let y_s : SphereS2 := ⟨swarmW04CSpherePt T z, swarmW04C_spherePt_mem T z⟩
    have hgm_eq : g_m.extMap (swarmW04CSpherePt T z, 0) = g_m.core y_s :=
      g_m.extMap_eq y_s ⟨0, mem_closedBall_self zero_le_one⟩
    rw [show (sphereReflectTo T.u₀ (sphereS2HemisphereMinus ((2 * T.latR)⁻¹ • T.ρ₀⁻¹ • ((z, (0 : Euc2)).1 - T.x₀)))) =
      swarmW04CSpherePt T z from rfl, hgm_eq, hgm_flip_eq y_s]
    congr 1; apply congrArg (swarmW12SphereFlipHomeo u_g flip_b)
    apply Subtype.ext; change sphereReflectTo T.u₀ (sphereS2HemisphereMinus ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • (z - T.x₀)))) =
      sphereReflectTo u_g (sphereS2HemisphereMinus (c_in • (z - y_D.1)))
    rw [hTu₀, hTx₀, smul_smul, hScaleEq]
  have hC'_core_in_ev (z : Euc2) (hz : ‖z - y_D.1‖ < 1 / 2 * T.ρ₀) :
      ∀ᶠ x in 𝓝 z, discCoreMap4D C'.disc x = g.extMap ((φ_in x).1, 0) := by
    have hO : IsOpen {x : Euc2 | ‖x - y_D.1‖ < 1 / 2 * T.ρ₀} := isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    filter_upwards [hO.mem_nhds hz] with x hx
    rw [hC'_core_in x hx.le, g.extMap_eq (φ_in x) ⟨0, mem_closedBall_self zero_le_one⟩]; rfl
  have hC'_core_tube (u : ClosedD2) (hlo : 1 / 2 * T.ρ₀ ≤ ‖u.1 - y_D.1‖) (hhi : ‖u.1 - y_D.1‖ < T.ρ₀) :
      C'.disc.core u = T.pipeChart.scaledEmbed (modelFramedTube4D T.η (euc2ProdToEuc4 (T.ρ₀⁻¹ • (u.1 - y_D.1), 0))) := by
    rw [← discCoreMap4D_eq_core C'.disc u, hC'_core_single u.1]
    have h1 := swarmW04C_single_handle_tube T (q := (u, ⟨0, mem_closedBall_self zero_le_one⟩))
      (by rw [hTx₀]; exact hlo) (by rw [hTx₀]; exact hhi.le)
    simpa [handleToEuc4, hTx₀] using h1
  have hTube_in_img (u : ClosedD2) (hlo : 1 / 2 * T.ρ₀ ≤ ‖u.1 - y_D.1‖) (hhi : ‖u.1 - y_D.1‖ < T.ρ₀) :
      C'.disc.core u ∈ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) := by
    rw [hC'_core_tube u hlo hhi]
    have htm := swarmW04C_tube_handle_mem T (q := (u, ⟨0, mem_closedBall_self zero_le_one⟩))
      (by rw [hTx₀]; exact hlo) (by rw [hTx₀]; exact hhi.le)
    rw [hTx₀] at htm
    exact hImg_sub (T.pipeChart.scaledEmbed_subset_imgBall T.pipe_scale.le ⟨_, htm.1, rfl⟩)
  -- Step 5: `baseCarrier` clearance and Stage-1 hit set!
  have hBaseOut (u : ClosedD2) (hbase : C'.disc.core u ∈ E.T6.baseCarrier) :
      u ≠ y_D ∧ C'.disc.core u = C.disc.core u := by
    have hge : T.ρ₀ ≤ ‖u.1 - y_D.1‖ := by
      by_contra hlt; push Not at hlt
      by_cases h12 : ‖u.1 - y_D.1‖ ≤ 1 / 2 * T.ρ₀
      · rw [← discCoreMap4D_eq_core C'.disc u, hC'_core_in u.1 h12] at hbase
        have hEq_ug : φ_in u.1 = u_g := (hg_base_iff (φ_in u.1)).mp hbase
        have h1 := swarmW12_sphereFlipHomeo_stereoAtInv u_g flip_b (c_in • (u.1 - y_D.1))
        exact swarmW10_stereoAtInv_ne u_g (flipEuc2 flip_b (c_in • (u.1 - y_D.1))) (h1.symm.trans hEq_ug)
      · push Not at h12
        rw [hC'_core_tube u h12.le hlt] at hbase
        have htm := swarmW04C_tube_handle_mem T (q := (u, ⟨0, mem_closedBall_self zero_le_one⟩))
          (by rw [hTx₀]; exact h12.le) (by rw [hTx₀]; exact hlt.le)
        rw [hTx₀] at htm
        have hInFcore : T.pipeChart.scaledEmbed (modelFramedTube4D T.η (euc2ProdToEuc4 (T.ρ₀⁻¹ • (u.1 - y_D.1), 0))) ∈ range F.core :=
          hF_base ⟨hImg_in_F (T.pipeChart.scaledEmbed_subset_imgBall T.pipe_scale.le ⟨_, htm.1, rfl⟩), hbase⟩
        have hF_uniq : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁ :=
          fun x₁ hx₁ x₂ hEq => congrArg Subtype.val (hF_core_inj (hEq.trans (discCoreMap4D_eq_core F ⟨x₁, Metric.ball_subset_closedBall hx₁.1⟩)))
        obtain ⟨wA, ⟨hwA_pl, hwA_cb⟩, hwA_eq⟩ := hFcore_pipe hF_uniq ⟨hInFcore, ⟨_, htm.1, rfl⟩⟩
        exact htm.2 ((T.pipeChart.scaledEmbed_injOn T.pipe_scale.le hwA_cb htm.1 hwA_eq) ▸ hwA_pl)
    exact ⟨fun hEq => by rw [hEq, sub_self, norm_zero] at hge; linarith only [T.ρ₀_pos, hge], hC'_core_out u hge⟩
  have hR1_eq : {u : ClosedD2 | C'.disc.core u ∈ E.T6.Φ '' r₁.surface.image} =
      {u : ClosedD2 | C.disc.core u ∈ E.T6.Φ '' r₁.surface.image} \ {y_D} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · intro hu1
      have hbase : C'.disc.core u ∈ E.T6.baseCarrier := Or.inl (image_mono
        (fun q hq => Or.inl (by rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl hq)) hu1)
      obtain ⟨hne, hEqU⟩ := hBaseOut u hbase; exact ⟨hEqU ▸ hu1, hne⟩
    · rintro ⟨hu1, hne⟩
      have hEqU : C'.disc.core u = C.disc.core u :=
        hC'_fr_out (u, ⟨0, mem_closedBall_self zero_le_one⟩) (hr_out'_lt.le.trans (hρ_other u (hY_sub hu1) hne))
      rwa [hEqU]
  -- Step 6: Pole-independent orientation sign factor `σ`!
  have hs_FD_pm : manifoldTransverseSign4D P.orient (discCoreMap4D F) (discCoreMap4D C.disc) x_start.1 y_D.1 = 1 ∨
      manifoldTransverseSign4D P.orient (discCoreMap4D F) (discCoreMap4D C.disc) x_start.1 y_D.1 = -1 := by
    have htr' : manifoldTransverseSign4D P.orient (discCoreMap4D F) (discCoreMap4D C.disc) x_start.1 y_D.1 ≠ 0 := by
      rw [manifoldTransverseSign4D_swap P.orient (by rw [discCoreMap4D_eq_core C.disc y_D, discCoreMap4D_eq_core F x_start]; exact hDF_eq)]
      exact hDF_tr
    have hcs := P.orient.chartSign_eq_pm_one (chartAt Euc4 (discCoreMap4D F x_start.1))
      (IsManifold.chart_mem_maximalAtlas _) (discCoreMap4D F x_start.1) (mem_chart_source _ _)
    dsimp only [manifoldTransverseSign4D, transverseSign] at htr' ⊢
    split_ifs at htr' ⊢
    · rcases hcs with h | h <;> simp [h]
    · rcases hcs with h | h <;> simp [h]
    · exact (htr' (by simp)).elim
  obtain ⟨hσ_pm, hσ_spec⟩ := p1bStep2_signed_innerCap_sign_factor P.orient F g u_g
    (by rw [discCoreMap4D_eq_core F x_end]; exact hgF_eq) hgF_tr _ hs_FD_pm flip_b hflip_sign
  have hσ_ne : σ ≠ 0 := by dsimp only [σ]; rcases hσ_pm with h | h <;> rw [h] <;> decide
  have hσ_sq : σ * σ = 1 := by dsimp only [σ]; rcases hσ_pm with h | h <;> rw [h] <;> norm_num
  have hψ_BadG (w : SphereS2) (hw : w ∈ BadG) :
      ‖ψ_in w - y_D.1‖ < 1 / 2 * T.ρ₀ ∧ ψ_in w ∈ OpenD2 ∧ w ≠ u_g := by
    have hdist : δ_pole ≤ dist w u_g := hδp_avoid w hw
    have hne : w ≠ u_g := fun h => by rw [h, dist_self] at hdist; linarith only [hδp_pos, hdist]
    have hlt : ‖ψ_in w - y_D.1‖ < 1 / 2 * T.ρ₀ := by
      dsimp [ψ_in]; rw [add_sub_cancel_left]
      exact swarmW12_innerCapInv_norm_lt T.ρ₀_pos hδp_pos (by linarith only [hρlt_rs, hrs_lt, hρu_lt_δp2]) hdist
    have hop : ψ_in w ∈ OpenD2 := hρ_open (by rw [mem_closedBall, dist_eq_norm]; linarith only [T.ρ₀_pos, hρlt_rs, hrs_lt, hρu_le_cap, hlt])
    exact ⟨hlt, hop, hne⟩
  have hNoTubeDP (u v : ClosedD2) (huv : u ≠ v) (hEq : C'.disc.core u = C'.disc.core v) :
      ¬ (1 / 2 * T.ρ₀ ≤ ‖u.1 - y_D.1‖ ∧ ‖u.1 - y_D.1‖ < T.ρ₀) := by
    rintro ⟨hlo, hhi⟩
    by_cases hv_out : T.ρ₀ ≤ ‖v.1 - y_D.1‖
    · rw [hC'_core_tube u hlo hhi, hC'_core_out v hv_out] at hEq
      exact hTube_disj_D u v hlo hhi hv_out hEq
    · push Not at hv_out
      by_cases hv_in : ‖v.1 - y_D.1‖ < 1 / 2 * T.ρ₀
      · rw [hC'_core_tube u hlo hhi, ← discCoreMap4D_eq_core C'.disc v, hC'_core_in v.1 hv_in.le] at hEq
        have hgm : g.core (φ_in v.1) = g_m.core ⟨swarmW04CSpherePt T v.1, sphereReflectTo_mem_sphere T.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩ := by
          rw [hgm_flip_eq]; congr 1; apply congrArg (swarmW12SphereFlipHomeo u_g flip_b)
          apply Subtype.ext; change sphereReflectTo u_g (sphereS2HemisphereMinus (c_in • (v.1 - y_D.1))) =
            sphereReflectTo T.u₀ (sphereS2HemisphereMinus ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • (v.1 - T.x₀))))
          rw [hTu₀, hTx₀, smul_smul, hScaleEq]
        exact hTube_disj_gm u v hlo hhi hv_in (hEq.trans hgm)
      · push Not at hv_in
        rw [hC'_core_tube u hlo hhi, hC'_core_tube v hv_in hv_out] at hEq
        exact huv (hTube_inj ⟨hlo, hhi⟩ ⟨hv_in, hv_out⟩ hEq)
  have hDP_dichot (u v : ClosedD2) (huv : u ≠ v) (hEq : C'.disc.core u = C'.disc.core v) :
      (r_supp < ‖u.1 - y_D.1‖ ∧ r_supp < ‖v.1 - y_D.1‖ ∧ C.disc.core u = C.disc.core v) ∨
      (‖u.1 - y_D.1‖ < 1 / 2 * T.ρ₀ ∧ ‖v.1 - y_D.1‖ < 1 / 2 * T.ρ₀ ∧ φ_in u.1 ≠ φ_in v.1 ∧ g.core (φ_in u.1) = g.core (φ_in v.1)) ∨
      (r_supp < ‖u.1 - y_D.1‖ ∧ ‖v.1 - y_D.1‖ < 1 / 2 * T.ρ₀ ∧ C.disc.core u = g.core (φ_in v.1)) ∨
      (‖u.1 - y_D.1‖ < 1 / 2 * T.ρ₀ ∧ r_supp < ‖v.1 - y_D.1‖ ∧ C.disc.core v = g.core (φ_in u.1)) := by
    have hu_nt := hNoTubeDP u v huv hEq; have hv_nt := hNoTubeDP v u huv.symm hEq.symm
    rcases lt_or_ge ‖u.1 - y_D.1‖ (1 / 2 * T.ρ₀) with hu_in | hu_ge
    · rcases lt_or_ge ‖v.1 - y_D.1‖ (1 / 2 * T.ρ₀) with hv_in | hv_ge
      · right; left
        rw [← discCoreMap4D_eq_core C'.disc u, ← discCoreMap4D_eq_core C'.disc v, hC'_core_in u.1 hu_in.le, hC'_core_in v.1 hv_in.le] at hEq
        refine ⟨hu_in, hv_in, fun h => huv (Subtype.ext (by rw [← hψφ_in u.1, ← hψφ_in v.1, h])), hEq⟩
      · have hv_out : T.ρ₀ ≤ ‖v.1 - y_D.1‖ := le_of_not_gt fun h => hv_nt ⟨hv_ge, h⟩
        rw [← discCoreMap4D_eq_core C'.disc u, hC'_core_in u.1 hu_in.le, hC'_core_out v hv_out] at hEq
        exact Or.inr (Or.inr (Or.inr ⟨hu_in, by linarith only [hδC_avoid v (Or.inl (Or.inr ⟨(v, φ_in u.1), hEq.symm, rfl⟩)), hrs_lt, hρu_lt_δC], hEq.symm⟩))
    · have hu_out : T.ρ₀ ≤ ‖u.1 - y_D.1‖ := le_of_not_gt fun h => hu_nt ⟨hu_ge, h⟩
      rcases lt_or_ge ‖v.1 - y_D.1‖ (1 / 2 * T.ρ₀) with hv_in | hv_ge
      · rw [hC'_core_out u hu_out, ← discCoreMap4D_eq_core C'.disc v, hC'_core_in v.1 hv_in.le] at hEq
        exact Or.inr (Or.inr (Or.inl ⟨by linarith only [hδC_avoid u (Or.inl (Or.inr ⟨(u, φ_in v.1), hEq, rfl⟩)), hrs_lt, hρu_lt_δC], hv_in, hEq⟩))
      · have hv_out : T.ρ₀ ≤ ‖v.1 - y_D.1‖ := le_of_not_gt fun h => hv_nt ⟨hv_ge, h⟩
        rw [hC'_core_out u hu_out, hC'_core_out v hv_out] at hEq
        exact Or.inl ⟨by linarith only [hδC_avoid u (Or.inl (Or.inl ⟨(u, v), ⟨huv, hEq⟩, rfl⟩)), hrs_lt, hρu_lt_δC],
          by linarith only [hδC_avoid v (Or.inl (Or.inl ⟨(v, u), ⟨huv.symm, hEq.symm⟩, rfl⟩)), hrs_lt, hρu_lt_δC], hEq⟩
  -- Step 7: Build the exact equivalence `e_DP` on `orderedDPSet4D (discCoreMap4D C'.disc)`!
  let S_DP_C := orderedDPSet4D (discCoreMap4D C.disc)
  let S_DP_C' := orderedDPSet4D (discCoreMap4D C'.disc)
  let S_gg := {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g.core p.1 = g.core p.2}
  let S_Cg := {p : ClosedD2 × SphereS2 | C.disc.core p.1 = g.core p.2}
  have hSDC_fin : S_DP_C.Finite := by
    refine (hC_dp_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), by rwa [← discCoreMap4D_eq_core C.disc, ← discCoreMap4D_eq_core C.disc]⟩, rfl⟩
  have hSDC_bad (p : S_DP_C) : (⟨p.1.1, p.2.1⟩ : ClosedD2) ∈ BadC ∧ (⟨p.1.2, p.2.2.1⟩ : ClosedD2) ∈ BadC := by
    have hEqc : C.disc.core ⟨p.1.1, p.2.1⟩ = C.disc.core ⟨p.1.2, p.2.2.1⟩ := by
      rw [← discCoreMap4D_eq_core C.disc, ← discCoreMap4D_eq_core C.disc]; exact p.2.2.2.2
    exact ⟨Or.inl (Or.inl ⟨(⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1⟩), ⟨fun h => p.2.2.2.1 (congrArg Subtype.val h), hEqc⟩, rfl⟩),
      Or.inl (Or.inl ⟨(⟨p.1.2, p.2.2.1⟩, ⟨p.1.1, p.2.1⟩), ⟨fun h => p.2.2.2.1 (congrArg Subtype.val h).symm, hEqc.symm⟩, rfl⟩)⟩
  have hSgg_bad (p : S_gg) : p.1.1 ∈ BadG ∧ p.1.2 ∈ BadG :=
    ⟨Or.inl (Or.inl ⟨p.1, p.2, rfl⟩), Or.inl (Or.inl ⟨(p.1.2, p.1.1), ⟨p.2.1.symm, p.2.2.symm⟩, rfl⟩)⟩
  have hBad_ne (u : ClosedD2) (w : SphereS2) (hu : u ∈ BadC) (hw : w ∈ BadG) : u.1 ≠ ψ_in w := fun hEq => by
    have h1 := hδC_avoid u hu; have h2 := (hψ_BadG w hw).1; rw [hEq] at h1
    linarith only [T.ρ₀_pos, hρlt_rs, hrs_lt, hρu_lt_δC, h1, h2]
  have hC'_core_out_pt (u : ClosedD2) (hu : T.ρ₀ ≤ ‖u.1 - y_D.1‖) : discCoreMap4D C'.disc u.1 = discCoreMap4D C.disc u.1 := by
    rw [discCoreMap4D_eq_core C'.disc u, hC'_core_out u hu, ← discCoreMap4D_eq_core C.disc u]
  let toDP : (S_DP_C ⊕ S_gg) ⊕ (S_Cg × Bool) → S_DP_C'
    | Sum.inl (Sum.inl p) => ⟨p.1, by
        have hb := hSDC_bad p
        have hu_far : T.ρ₀ ≤ ‖p.1.1 - y_D.1‖ := by linarith only [hδC_avoid _ hb.1, hρlt_rs, hrs_lt, hρu_lt_δC]
        have hv_far : T.ρ₀ ≤ ‖p.1.2 - y_D.1‖ := by linarith only [hδC_avoid _ hb.2, hρlt_rs, hrs_lt, hρu_lt_δC]
        exact ⟨p.2.1, p.2.2.1, p.2.2.2.1,
          (hC'_core_out_pt ⟨p.1.1, p.2.1⟩ hu_far).trans (p.2.2.2.2.trans (hC'_core_out_pt ⟨p.1.2, p.2.2.1⟩ hv_far).symm)⟩⟩
    | Sum.inl (Sum.inr p) => ⟨(ψ_in p.1.1, ψ_in p.1.2), by
        have h1 := hψ_BadG p.1.1 (hSgg_bad p).1; have h2 := hψ_BadG p.1.2 (hSgg_bad p).2
        refine ⟨Metric.ball_subset_closedBall h1.2.1, Metric.ball_subset_closedBall h2.2.1,
          fun h => p.2.1 (by dsimp only at h; rw [← hφψ_in p.1.1 h1.2.2, ← hφψ_in p.1.2 h2.2.2, h]), ?_⟩
        rw [hC'_core_in _ h1.1.le, hC'_core_in _ h2.1.le, hφψ_in _ h1.2.2, hφψ_in _ h2.2.2]; exact p.2.2⟩
    | Sum.inr (p, false) => ⟨(p.1.1.1, ψ_in p.1.2), by
        have h1 : T.ρ₀ ≤ ‖p.1.1.1 - y_D.1‖ := by linarith only [hδC_avoid p.1.1 (Or.inl (Or.inr ⟨p.1, p.2, rfl⟩)), hρlt_rs, hrs_lt, hρu_lt_δC]
        have h2 := hψ_BadG p.1.2 (Or.inl (Or.inr ⟨p.1, p.2, rfl⟩))
        refine ⟨p.1.1.2, Metric.ball_subset_closedBall h2.2.1, fun h => by dsimp only at h; rw [h] at h1; linarith only [T.ρ₀_pos, h1, h2.1], ?_⟩
        rw [discCoreMap4D_eq_core C'.disc p.1.1, hC'_core_out p.1.1 h1, hC'_core_in _ h2.1.le, hφψ_in _ h2.2.2]; exact p.2⟩
    | Sum.inr (p, true) => ⟨(ψ_in p.1.2, p.1.1.1), by
        have h1 : T.ρ₀ ≤ ‖p.1.1.1 - y_D.1‖ := by linarith only [hδC_avoid p.1.1 (Or.inl (Or.inr ⟨p.1, p.2, rfl⟩)), hρlt_rs, hrs_lt, hρu_lt_δC]
        have h2 := hψ_BadG p.1.2 (Or.inl (Or.inr ⟨p.1, p.2, rfl⟩))
        refine ⟨Metric.ball_subset_closedBall h2.2.1, p.1.1.2, fun h => by dsimp only at h; rw [← h] at h1; linarith only [T.ρ₀_pos, h1, h2.1], ?_⟩
        rw [hC'_core_in _ h2.1.le, hφψ_in _ h2.2.2, discCoreMap4D_eq_core C'.disc p.1.1, hC'_core_out p.1.1 h1]; exact p.2.symm⟩
  have htoDP_bij : Function.Bijective toDP := by
    constructor
    · intro a b hab; have hval := congrArg Subtype.val hab
      have h1 := congrArg Prod.fst hval; have h2 := congrArg Prod.snd hval
      rcases a with (a | a) | ⟨a, (_ | _)⟩ <;> rcases b with (b | b) | ⟨b, (_ | _)⟩ <;>
        dsimp only [toDP] at h1 h2
      · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext (Prod.ext h1 h2))
      · exact (hBad_ne ⟨a.1.1, a.2.1⟩ b.1.1 (hSDC_bad a).1 (hSgg_bad b).1 h1).elim
      · exact (hBad_ne ⟨a.1.2, a.2.2.1⟩ b.1.2 (hSDC_bad a).2 (Or.inl (Or.inr ⟨b.1, b.2, rfl⟩)) h2).elim
      · exact (hBad_ne ⟨a.1.1, a.2.1⟩ b.1.2 (hSDC_bad a).1 (Or.inl (Or.inr ⟨b.1, b.2, rfl⟩)) h1).elim
      · exact (hBad_ne ⟨b.1.1, b.2.1⟩ a.1.1 (hSDC_bad b).1 (hSgg_bad a).1 h1.symm).elim
      · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (Prod.ext
          (by rw [← hφψ_in _ (hψ_BadG _ (hSgg_bad a).1).2.2, ← hφψ_in _ (hψ_BadG _ (hSgg_bad b).1).2.2, h1])
          (by rw [← hφψ_in _ (hψ_BadG _ (hSgg_bad a).2).2.2, ← hφψ_in _ (hψ_BadG _ (hSgg_bad b).2).2.2, h2])))
      · exact (hBad_ne b.1.1 a.1.1 (Or.inl (Or.inr ⟨b.1, b.2, rfl⟩)) (hSgg_bad a).1 h1.symm).elim
      · exact (hBad_ne b.1.1 a.1.2 (Or.inl (Or.inr ⟨b.1, b.2, rfl⟩)) (hSgg_bad a).2 h2.symm).elim
      · exact (hBad_ne ⟨b.1.2, b.2.2.1⟩ a.1.2 (hSDC_bad b).2 (Or.inl (Or.inr ⟨a.1, a.2, rfl⟩)) h2.symm).elim
      · exact (hBad_ne a.1.1 b.1.1 (Or.inl (Or.inr ⟨a.1, a.2, rfl⟩)) (hSgg_bad b).1 h1).elim
      · exact congrArg Sum.inr (Prod.ext (Subtype.ext (Prod.ext (Subtype.ext h1)
          (by rw [← hφψ_in _ (hψ_BadG _ (Or.inl (Or.inr ⟨a.1, a.2, rfl⟩))).2.2, ← hφψ_in _ (hψ_BadG _ (Or.inl (Or.inr ⟨b.1, b.2, rfl⟩))).2.2, h2]))) rfl)
      · exact (hBad_ne a.1.1 b.1.2 (Or.inl (Or.inr ⟨a.1, a.2, rfl⟩)) (Or.inl (Or.inr ⟨b.1, b.2, rfl⟩)) h1).elim
      · exact (hBad_ne ⟨b.1.1, b.2.1⟩ a.1.2 (hSDC_bad b).1 (Or.inl (Or.inr ⟨a.1, a.2, rfl⟩)) h1.symm).elim
      · exact (hBad_ne a.1.1 b.1.2 (Or.inl (Or.inr ⟨a.1, a.2, rfl⟩)) (hSgg_bad b).2 h2).elim
      · exact (hBad_ne b.1.1 a.1.2 (Or.inl (Or.inr ⟨b.1, b.2, rfl⟩)) (Or.inl (Or.inr ⟨a.1, a.2, rfl⟩)) h1.symm).elim
      · exact congrArg Sum.inr (Prod.ext (Subtype.ext (Prod.ext (Subtype.ext h2)
          (by rw [← hφψ_in _ (hψ_BadG _ (Or.inl (Or.inr ⟨a.1, a.2, rfl⟩))).2.2, ← hφψ_in _ (hψ_BadG _ (Or.inl (Or.inr ⟨b.1, b.2, rfl⟩))).2.2, h1]))) rfl)
    · rintro ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
      let uc : ClosedD2 := ⟨u, hu⟩; let vc : ClosedD2 := ⟨v, hv⟩
      have hEqc : C'.disc.core uc = C'.disc.core vc := by rwa [← discCoreMap4D_eq_core C'.disc, ← discCoreMap4D_eq_core C'.disc]
      rcases hDP_dichot uc vc (fun h => huv (congrArg Subtype.val h)) hEqc with
        ⟨_, _, hCeq⟩ | ⟨_, _, hne_g, hgeq⟩ | ⟨_, _, hCgeq⟩ | ⟨_, _, hCgeq⟩
      · exact ⟨Sum.inl (Sum.inl ⟨(u, v), hu, hv, huv, by rwa [discCoreMap4D_eq_core C.disc uc, discCoreMap4D_eq_core C.disc vc]⟩), rfl⟩
      · exact ⟨Sum.inl (Sum.inr ⟨(φ_in u, φ_in v), hne_g, hgeq⟩), Subtype.ext (Prod.ext (hψφ_in u) (hψφ_in v))⟩
      · exact ⟨Sum.inr (⟨(uc, φ_in v), hCgeq⟩, false), Subtype.ext (Prod.ext rfl (hψφ_in v))⟩
      · exact ⟨Sum.inr (⟨(vc, φ_in u), hCgeq⟩, true), Subtype.ext (Prod.ext (hψφ_in u) rfl)⟩
  let e_DP := Equiv.ofBijective toDP htoDP_bij
  have hSDC'_fin : S_DP_C'.Finite := by
    have : Finite ((S_DP_C ⊕ S_gg) ⊕ (S_Cg × Bool)) := by
      have := hSDC_fin.to_subtype; have := hg_self_fin.to_subtype; have := hCg_fin.to_subtype; infer_instance
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ e_DP)
  have hsD : ∀ p : S_DP_C, manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc)
      (e_DP (Sum.inl (Sum.inl p))).1.1 (e_DP (Sum.inl (Sum.inl p))).1.2 =
      manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) p.1.1 p.1.2 := fun p =>
    p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient
      (hC'_core_out_ev p.1.1 (by linarith only [hδC_avoid _ (hSDC_bad p).1, hrs_lt, hρu_lt_δC]))
      (hC'_core_out_ev p.1.2 (by linarith only [hδC_avoid _ (hSDC_bad p).2, hrs_lt, hρu_lt_δC]))
  have hsg : ∀ p : S_gg, manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc)
      (e_DP (Sum.inl (Sum.inr p))).1.1 (e_DP (Sum.inl (Sum.inr p))).1.2 =
      manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D g p.1.1) (sphereLocalCoreMap4D g p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) := fun p => by
    have h1 := hψ_BadG p.1.1 (Or.inl (Or.inl ⟨p.1, p.2, rfl⟩))
    have h2 := hψ_BadG p.1.2 (Or.inl (Or.inl ⟨(p.1.2, p.1.1), ⟨p.2.1.symm, p.2.2.symm⟩, rfl⟩))
    change manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) (ψ_in p.1.1) (ψ_in p.1.2) = _
    rw [hσ_spec g 0 y_D.1 hc_in_pos _ _ _ _ (hC'_core_in_ev _ h1.1)]
    have hφ1 : φ_in (ψ_in p.1.1) = p.1.1 := hφψ_in _ h1.2.2; have hφ2 : φ_in (ψ_in p.1.2) = p.1.2 := hφψ_in _ h2.2.2
    change σ * manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D g (φ_in (ψ_in p.1.1))) (discCoreMap4D C'.disc)
      (sphereLocalCoord4D (φ_in (ψ_in p.1.1))) (ψ_in p.1.2) = _
    rw [hφ1]
    have hEq_pt : sphereLocalCoreMap4D g p.1.1 (sphereLocalCoord4D p.1.1) = discCoreMap4D C'.disc (ψ_in p.1.2) := by
      rw [swarmW04E_sphereLocalCoreMap4D_coord, hC'_core_in _ h2.1.le, hφ2]; exact p.2.2
    rw [← manifoldTransverseSign4D_swap P.orient hEq_pt, hσ_spec g 0 y_D.1 hc_in_pos _ _ _ _ (hC'_core_in_ev _ h2.1)]
    change σ * (σ * manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D g (φ_in (ψ_in p.1.2)))
      (sphereLocalCoreMap4D g p.1.1) (sphereLocalCoord4D (φ_in (ψ_in p.1.2))) (sphereLocalCoord4D p.1.1)) = _
    rw [hφ2, ← mul_assoc, hσ_sq, one_mul,
      manifoldTransverseSign4D_swap P.orient (by rw [swarmW04E_sphereLocalCoreMap4D_coord, swarmW04E_sphereLocalCoreMap4D_coord]; exact p.2.2)]
  have hsDg : ∀ (p : S_Cg) (b₀ : Bool), manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc)
      (e_DP (Sum.inr (p, b₀))).1.1 (e_DP (Sum.inr (p, b₀))).1.2 =
      σ * manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (sphereLocalCoreMap4D g p.1.2)
        p.1.1.1 (sphereLocalCoord4D p.1.2) := fun p b₀ => by
    have h1 : r_supp < ‖p.1.1.1 - y_D.1‖ := by linarith only [hδC_avoid p.1.1 (Or.inl (Or.inr ⟨p.1, p.2, rfl⟩)), hrs_lt, hρu_lt_δC]
    have h2 := hψ_BadG p.1.2 (Or.inl (Or.inr ⟨p.1, p.2, rfl⟩))
    have hφ2 : φ_in (ψ_in p.1.2) = p.1.2 := hφψ_in _ h2.2.2
    have hEq_pt : discCoreMap4D C'.disc p.1.1.1 = discCoreMap4D C'.disc (ψ_in p.1.2) := by
      rw [discCoreMap4D_eq_core C'.disc p.1.1, hC'_core_out p.1.1 (by linarith only [hρlt_rs, h1]), hC'_core_in _ h2.1.le, hφ2]; exact p.2
    cases b₀
    · change manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) p.1.1.1 (ψ_in p.1.2) = _
      rw [← manifoldTransverseSign4D_swap P.orient hEq_pt, hσ_spec g 0 y_D.1 hc_in_pos _ _ _ _ (hC'_core_in_ev _ h2.1)]
      change σ * manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D g (φ_in (ψ_in p.1.2))) (discCoreMap4D C'.disc)
        (sphereLocalCoord4D (φ_in (ψ_in p.1.2))) p.1.1.1 = _
      rw [hφ2, p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient EventuallyEq.rfl (hC'_core_out_ev p.1.1.1 h1),
        manifoldTransverseSign4D_swap P.orient (by rw [swarmW04E_sphereLocalCoreMap4D_coord, discCoreMap4D_eq_core C.disc p.1.1]; exact p.2)]
    · change manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) (ψ_in p.1.2) p.1.1.1 = _
      rw [hσ_spec g 0 y_D.1 hc_in_pos _ _ _ _ (hC'_core_in_ev _ h2.1)]
      change σ * manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D g (φ_in (ψ_in p.1.2))) (discCoreMap4D C'.disc)
        (sphereLocalCoord4D (φ_in (ψ_in p.1.2))) p.1.1.1 = _
      rw [hφ2, p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient EventuallyEq.rfl (hC'_core_out_ev p.1.1.1 h1),
        manifoldTransverseSign4D_swap P.orient (by rw [swarmW04E_sphereLocalCoreMap4D_coord, discCoreMap4D_eq_core C.disc p.1.1]; exact p.2)]
  have hC'_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
    intro u hu v hv huv hEq
    let uc : ClosedD2 := ⟨u, hu⟩; let vc : ClosedD2 := ⟨v, hv⟩
    have hEqc : C'.disc.core uc = C'.disc.core vc := by rwa [← discCoreMap4D_eq_core C'.disc, ← discCoreMap4D_eq_core C'.disc]
    have hInOp : ∀ z : Euc2, ‖z - y_D.1‖ < 1 / 2 * T.ρ₀ → ‖z‖ < 1 := fun z hz =>
      mem_ball_zero_iff.mp (hρ_open (by rw [mem_closedBall, dist_eq_norm]; linarith only [T.ρ₀_pos, hρlt_rs, hrs_lt, hρu_le_cap, hz]))
    have hNotBdy : ∀ (z : ClosedD2) (w : SphereS2), C.disc.core z = g.core w → ‖z.1‖ < 1 := fun z w hzw => by
      by_contra! hge
      let q : attachingRegion := ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr (le_antisymm (mem_closedBall_zero_iff.mp z.2) hge)⟩
      exact disjoint_left.mp hb_disj_g ⟨q, (C.disc.agrees_boundary q).symm⟩ (hzw ▸ g.range_core_subset (mem_range_self w))
    rcases hDP_dichot uc vc (fun h => huv (congrArg Subtype.val h)) hEqc with
      ⟨_, _, hCeq⟩ | ⟨hu_in, hv_in, _, _⟩ | ⟨_, hv_in, hCgeq⟩ | ⟨hu_in, _, hCgeq⟩
    · exact hC_dp_open u hu v hv huv (by rwa [discCoreMap4D_eq_core C.disc uc, discCoreMap4D_eq_core C.disc vc])
    · exact ⟨hInOp u hu_in, hInOp v hv_in⟩
    · exact ⟨hNotBdy uc (φ_in v) hCgeq, hInOp v hv_in⟩
    · exact ⟨hInOp u hu_in, hNotBdy vc (φ_in u) hCgeq⟩
  have hC'_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v := by
    intro u hu v hv huv hEq
    refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp ?_
    let q : S_DP_C' := ⟨(u, v), hu, hv, huv, hEq⟩
    have hq : e_DP (e_DP.symm q) = q := e_DP.apply_symm_apply q
    have hq1 : (e_DP (e_DP.symm q)).1.1 = u := congrArg (fun t => t.1.1) hq
    have hq2 : (e_DP (e_DP.symm q)).1.2 = v := congrArg (fun t => t.1.2) hq
    rw [← hq1, ← hq2]
    cases hpre : e_DP.symm q with
    | inl a =>
      cases a with
      | inl p =>
        rw [hsD p]
        exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient p.2.2.2.2).mpr
          (hC_tr p.1.1 p.2.1 p.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      | inr p => rw [hsg p]; exact hg_self_tr p.1.1 p.1.2 p.2.1 p.2.2
    | inr pb => rw [hsDg pb.1 pb.2]; exact mul_ne_zero hσ_ne (hg_C_tr pb.1.1.1 pb.1.1.2 pb.1.2)
  have hC'_nt : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w := by
    intro u hu v hv w hw hEq1 hEq2
    by_contra hnot; push Not at hnot; rcases hnot with ⟨huv, huw, hvw⟩
    let uc : ClosedD2 := ⟨u, hu⟩; let vc : ClosedD2 := ⟨v, hv⟩; let wc : ClosedD2 := ⟨w, hw⟩
    have h1 : C'.disc.core uc = C'.disc.core vc := by rwa [← discCoreMap4D_eq_core C'.disc, ← discCoreMap4D_eq_core C'.disc]
    have h2 : C'.disc.core uc = C'.disc.core wc := by rwa [← discCoreMap4D_eq_core C'.disc, ← discCoreMap4D_eq_core C'.disc]
    have h1' := hDP_dichot uc vc (fun h => huv (congrArg Subtype.val h)) h1
    have h2' := hDP_dichot uc wc (fun h => huw (congrArg Subtype.val h)) h2
    have hDisjZone (z : Euc2) (hO : r_supp < ‖z - y_D.1‖) (hI : ‖z - y_D.1‖ < 1 / 2 * T.ρ₀) : False := by
      linarith only [T.ρ₀_pos, hρlt_rs, hO, hI]
    rcases h1' with ⟨huO, _, hC1⟩ | ⟨huI, _, hne1, hg1⟩ | ⟨huO, _, hCg1⟩ | ⟨huI, _, hCg1⟩
    · rcases h2' with ⟨_, _, hC2⟩ | ⟨huI, _, _, _⟩ | ⟨_, _, hCg2⟩ | ⟨huI, _, _⟩
      · rcases hC_nt u hu v hv w hw (by rwa [discCoreMap4D_eq_core C.disc uc, discCoreMap4D_eq_core C.disc vc])
            (by rwa [discCoreMap4D_eq_core C.disc uc, discCoreMap4D_eq_core C.disc wc]) with h | h | h
        · exact huv h
        · exact huw h
        · exact hvw h
      · exact hDisjZone u huO huI
      · exact hnt_gCC uc vc (φ_in w) (fun h => huv (congrArg Subtype.val h)) hC1 hCg2.symm
      · exact hDisjZone u huO huI
    · rcases h2' with ⟨huO, _, _⟩ | ⟨_, _, hne2, hg2⟩ | ⟨huO, _, _⟩ | ⟨_, _, hCg2⟩
      · exact hDisjZone u huO huI
      · exact hnt_ggg (φ_in u) (φ_in v) (φ_in w) hne1 hne2 (fun h => hvw (by rw [← hψφ_in v, ← hψφ_in w, h])) hg1 hg2
      · exact hDisjZone u huO huI
      · exact hnt_ggC (φ_in u) (φ_in v) wc hne1 hg1 hCg2.symm
    · rcases h2' with ⟨_, _, hC2⟩ | ⟨huI, _, _, _⟩ | ⟨_, _, hCg2⟩ | ⟨huI, _, _⟩
      · exact hnt_gCC uc wc (φ_in v) (fun h => huw (congrArg Subtype.val h)) hC2 hCg1.symm
      · exact hDisjZone u huO huI
      · exact hnt_ggC (φ_in v) (φ_in w) uc (fun h => hvw (by rw [← hψφ_in v, ← hψφ_in w, h])) (hCg1.symm.trans hCg2) hCg1.symm
      · exact hDisjZone u huO huI
    · rcases h2' with ⟨huO, _, _⟩ | ⟨_, _, hne2, hg2⟩ | ⟨huO, _, _⟩ | ⟨_, _, hCg2⟩
      · exact hDisjZone u huO huI
      · exact hnt_ggC (φ_in u) (φ_in w) vc hne2 hg2 hCg1.symm
      · exact hDisjZone u huO huI
      · exact hnt_gCC vc wc (φ_in u) (fun h => hvw (congrArg Subtype.val h)) (hCg1.trans hCg2.symm) hCg1.symm
  have hC'_dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite := by
    refine (hSDC'_fin.preimage (f := fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))
      (fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))).subset ?_
    rintro ⟨u, v⟩ ⟨huv, hEq⟩
    exact ⟨u.2, v.2, fun h => huv (Subtype.ext h), by rwa [discCoreMap4D_eq_core C'.disc u, discCoreMap4D_eq_core C'.disc v]⟩
  have hSum_eq : p1bStep2_orderedDPSum4D P.orient C'.disc =
      p1bStep2_orderedDPSum4D P.orient C.disc + p1bStep2_sphereSelfSum4D P.orient g +
        2 * σ * p1bStep2_discSphereSum4D P.orient C.disc g :=
    p1bStep2_orderedDPSum_shift_of_equiv P.orient C'.disc C.disc g σ hSDC_fin hg_self_fin hCg_fin hSDC'_fin e_DP hsD hsg hsDg
  -- Step 8: Companion-sphere transfer for every `j : Fin mG`!
  have hComp (j : Fin mG) :
      (∀ (x : ClosedD2) (y : SphereS2), C'.disc.core x = (G_comp j).core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (sphereLocalCoreMap4D (G_comp j) y)
          x.1 (sphereLocalCoord4D y) ≠ 0) ∧
      (∀ (x₁ x₂ : ClosedD2) (y : SphereS2), x₁ ≠ x₂ → C'.disc.core x₁ = C'.disc.core x₂ →
        (G_comp j).core y ≠ C'.disc.core x₁) ∧
      (∀ (y₁ y₂ : SphereS2) (x : ClosedD2), y₁ ≠ y₂ → (G_comp j).core y₁ = (G_comp j).core y₂ →
        (G_comp j).core y₁ ≠ C'.disc.core x) ∧
      (∀ (x₁ x₂ : ClosedD2) (y : SphereS2), C'.disc.core x₁ = F.core x₂ →
        (G_comp j).core y ≠ C'.disc.core x₁) ∧
      p1bStep2_discSphereSum4D P.orient C'.disc (G_comp j) =
        p1bStep2_discSphereSum4D P.orient C.disc (G_comp j) +
          σ * p1bStep2_sphereSphereSum4D P.orient g (G_comp j) := by
    have hTube_no_Gc (x : ClosedD2) (y : SphereS2) (hEq : C'.disc.core x = (G_comp j).core y) :
        ¬ (1 / 2 * T.ρ₀ ≤ ‖x.1 - y_D.1‖ ∧ ‖x.1 - y_D.1‖ < T.ρ₀) := by
      rintro ⟨hlo, hhi⟩
      exact disjoint_left.mp hImg_disjC (hTube_in_img x hlo hhi) (Or.inr (mem_iUnion.mpr ⟨j, hEq ▸ mem_range_self y⟩))
    have hGc_dichot (x : ClosedD2) (y : SphereS2) (hEq : C'.disc.core x = (G_comp j).core y) :
        (r_supp < ‖x.1 - y_D.1‖ ∧ C.disc.core x = (G_comp j).core y) ∨
        (‖x.1 - y_D.1‖ < 1 / 2 * T.ρ₀ ∧ g.core (φ_in x.1) = (G_comp j).core y) := by
      rcases lt_or_ge ‖x.1 - y_D.1‖ (1 / 2 * T.ρ₀) with hin | hge
      · right; refine ⟨hin, ?_⟩; rwa [← discCoreMap4D_eq_core C'.disc x, hC'_core_in x.1 hin.le] at hEq
      · have hout : T.ρ₀ ≤ ‖x.1 - y_D.1‖ := le_of_not_gt fun h => hTube_no_Gc x y hEq ⟨hge, h⟩
        rw [hC'_core_out x hout] at hEq
        exact Or.inl ⟨by linarith only [hδC_avoid x (Or.inr (mem_iUnion.mpr ⟨j, (x, y), hEq, rfl⟩)), hrs_lt, hρu_lt_δC], hEq⟩
    let S_CG := {p : ClosedD2 × SphereS2 | C.disc.core p.1 = (G_comp j).core p.2}
    let S_gG := {p : SphereS2 × SphereS2 | g.core p.1 = (G_comp j).core p.2}
    let S_C'G := {p : ClosedD2 × SphereS2 | C'.disc.core p.1 = (G_comp j).core p.2}
    let toComp : S_CG ⊕ S_gG → S_C'G
      | Sum.inl p => ⟨p.1, by
          have hout : T.ρ₀ ≤ ‖p.1.1.1 - y_D.1‖ := by
            linarith only [hδC_avoid p.1.1 (Or.inr (mem_iUnion.mpr ⟨j, p.1, p.2, rfl⟩)), hρlt_rs, hrs_lt, hρu_lt_δC]
          change C'.disc.core p.1.1 = (G_comp j).core p.1.2
          rw [hC'_core_out p.1.1 hout]; exact p.2⟩
      | Sum.inr p => ⟨(⟨ψ_in p.1.1, Metric.ball_subset_closedBall (hψ_BadG p.1.1 (Or.inr (mem_iUnion.mpr ⟨j, p.1, p.2, rfl⟩))).2.1⟩, p.1.2), by
          have h1 := hψ_BadG p.1.1 (Or.inr (mem_iUnion.mpr ⟨j, p.1, p.2, rfl⟩))
          change C'.disc.core ⟨ψ_in p.1.1, _⟩ = (G_comp j).core p.1.2
          rw [← discCoreMap4D_eq_core C'.disc, hC'_core_in _ h1.1.le, hφψ_in _ h1.2.2]; exact p.2⟩
    have htoC_bij : Function.Bijective toComp := by
      constructor
      · intro a b hab; have hval := congrArg Subtype.val hab
        have hv1 := congrArg Prod.fst hval; have hv2 := congrArg Prod.snd hval
        rcases a with a | a <;> rcases b with b | b <;> dsimp only [toComp] at hv1 hv2
        · exact congrArg Sum.inl (Subtype.ext (Prod.ext hv1 hv2))
        · exfalso; have h1 := hδC_avoid a.1.1 (Or.inr (mem_iUnion.mpr ⟨j, a.1, a.2, rfl⟩))
          have h2 := (hψ_BadG b.1.1 (Or.inr (mem_iUnion.mpr ⟨j, b.1, b.2, rfl⟩))).1
          rw [congrArg Subtype.val hv1] at h1; linarith only [T.ρ₀_pos, hρlt_rs, hrs_lt, hρu_lt_δC, h1, h2]
        · exfalso; have h1 := hδC_avoid b.1.1 (Or.inr (mem_iUnion.mpr ⟨j, b.1, b.2, rfl⟩))
          have h2 := (hψ_BadG a.1.1 (Or.inr (mem_iUnion.mpr ⟨j, a.1, a.2, rfl⟩))).1
          rw [← congrArg Subtype.val hv1] at h1; linarith only [T.ρ₀_pos, hρlt_rs, hrs_lt, hρu_lt_δC, h1, h2]
        · have h1 := hψ_BadG a.1.1 (Or.inr (mem_iUnion.mpr ⟨j, a.1, a.2, rfl⟩))
          have h2 := hψ_BadG b.1.1 (Or.inr (mem_iUnion.mpr ⟨j, b.1, b.2, rfl⟩))
          have hψeq : ψ_in a.1.1 = ψ_in b.1.1 := congrArg Subtype.val hv1
          exact congrArg Sum.inr (Subtype.ext (Prod.ext (by rw [← hφψ_in _ h1.2.2, ← hφψ_in _ h2.2.2, hψeq]) hv2))
      · rintro ⟨⟨x, y⟩, hEq⟩
        rcases hGc_dichot x y hEq with ⟨_, hCEq⟩ | ⟨_, hgEq⟩
        · exact ⟨Sum.inl ⟨(x, y), hCEq⟩, rfl⟩
        · exact ⟨Sum.inr ⟨(φ_in x.1, y), hgEq⟩, Subtype.ext (Prod.ext (Subtype.ext (hψφ_in x.1)) rfl)⟩
    let e_C := Equiv.ofBijective toComp htoC_bij
    have hSC'G_fin : S_C'G.Finite := by
      have : Finite (S_CG ⊕ S_gG) := by have := (hCGc_fin j).to_subtype; have := (hGc_g_fin j).to_subtype; infer_instance
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ e_C)
    have hsC_in : ∀ p : S_CG, manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (sphereLocalCoreMap4D (G_comp j) (e_C (Sum.inl p)).1.2)
        (e_C (Sum.inl p)).1.1.1 (sphereLocalCoord4D (e_C (Sum.inl p)).1.2) =
        manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (sphereLocalCoreMap4D (G_comp j) p.1.2)
          p.1.1.1 (sphereLocalCoord4D p.1.2) := fun p =>
      p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient
        (hC'_core_out_ev p.1.1.1 (by linarith only [hδC_avoid p.1.1 (Or.inr (mem_iUnion.mpr ⟨j, p.1, p.2, rfl⟩)), hrs_lt, hρu_lt_δC])) EventuallyEq.rfl
    have hsg_in : ∀ p : S_gG, manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (sphereLocalCoreMap4D (G_comp j) (e_C (Sum.inr p)).1.2)
        (e_C (Sum.inr p)).1.1.1 (sphereLocalCoord4D (e_C (Sum.inr p)).1.2) =
        σ * manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D g p.1.1) (sphereLocalCoreMap4D (G_comp j) p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) := fun p => by
      have h1 := hψ_BadG p.1.1 (Or.inr (mem_iUnion.mpr ⟨j, p.1, p.2, rfl⟩))
      change manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (sphereLocalCoreMap4D (G_comp j) p.1.2)
        (ψ_in p.1.1) (sphereLocalCoord4D p.1.2) = _
      rw [hσ_spec g 0 y_D.1 hc_in_pos _ _ _ _ (hC'_core_in_ev _ h1.1)]
      change σ * manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D g (φ_in (ψ_in p.1.1)))
        (sphereLocalCoreMap4D (G_comp j) p.1.2) (sphereLocalCoord4D (φ_in (ψ_in p.1.1))) (sphereLocalCoord4D p.1.2) = _
      rw [hφψ_in _ h1.2.2]
    refine ⟨?_, ?_, ?_, ?_, p1bStep2_discSphereSum_shift_of_equiv P.orient C'.disc C.disc g (G_comp j) σ
      (hCGc_fin j) (hGc_g_fin j) hSC'G_fin e_C hsC_in hsg_in⟩
    · intro x y hEq
      let q : S_C'G := ⟨(x, y), hEq⟩
      have hq : e_C (e_C.symm q) = q := e_C.apply_symm_apply q
      have hq1 : (e_C (e_C.symm q)).1.1.1 = x.1 := congrArg (fun t => t.1.1.1) hq
      have hq2 : (e_C (e_C.symm q)).1.2 = y := congrArg (fun t => t.1.2) hq
      rw [← hq1, ← hq2]
      cases hpre : e_C.symm q with
      | inl p => rw [hsC_in p]; exact hGc_C_tr j p.1.1 p.1.2 p.2
      | inr p => rw [hsg_in p]; exact mul_ne_zero hσ_ne (hGc_g_tr j p.1.1 p.1.2 p.2)
    · intro x₁ x₂ y hne hEq hHit
      rcases hDP_dichot x₁ x₂ hne hEq with ⟨hx1O, _, hCeq⟩ | ⟨hx1I, _, hneg, hgeq⟩ | ⟨hx1O, _, hCgeq⟩ | ⟨_, hx2O, hCgeq⟩
      · exact hnt_GcCC j x₁ x₂ y hne hCeq (by rw [← hC'_core_out x₁ (by linarith only [hρlt_rs, hx1O])]; exact hHit)
      · exact hnt_Gcgg j (φ_in x₁.1) (φ_in x₂.1) y hneg hgeq
          (by rw [← hC'_core_in x₁.1 hx1I.le, discCoreMap4D_eq_core C'.disc x₁]; exact hHit)
      · exact hnt_GcCg j x₁ (φ_in x₂.1) y hCgeq (by rw [← hC'_core_out x₁ (by linarith only [hρlt_rs, hx1O])]; exact hHit)
      · exact hnt_GcCg j x₂ (φ_in x₁.1) y hCgeq (by rw [← hC'_core_out x₂ (by linarith only [hρlt_rs, hx2O]), ← hEq]; exact hHit)
    · intro y₁ y₂ x hne hEq hHit
      rcases hGc_dichot x y₁ hHit.symm with ⟨_, hCEq⟩ | ⟨_, hgEq⟩
      · exact hnt_GcGcC j y₁ y₂ x hne hEq hCEq.symm
      · exact hnt_GcGcg j y₁ y₂ (φ_in x.1) hne hEq hgEq.symm
    · intro x₁ x₂ y hF hHit
      have hbase : C'.disc.core x₁ ∈ E.T6.baseCarrier := Or.inl (image_mono
        (fun q hq => Or.inl (by rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl hq))
        (hF ▸ hF_core_r1 (mem_range_self x₂)))
      obtain ⟨_, hCeq⟩ := hBaseOut x₁ hbase
      exact hnt_GcCF j x₁ x₂ y (hCeq ▸ hF) (hCeq ▸ hHit)
  exact ⟨C', r_out', lt_trans hr_supp_pos hr_out'_gt, hr_out'_lt, hC'_fr_out,
    fun u hu => hC'_core_out_ev u (hr_out'_gt.trans hu), hC'_germ, hC'_rng, hC'_disjC,
    hBaseOut, hR1_eq, hC'_dp_open, hC'_tr, hC'_nt, hC'_dp_fin, hSum_eq, hComp⟩

end GenericSingleSphereTube

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_tube_one_generic_sphere
