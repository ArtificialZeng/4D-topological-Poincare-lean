import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR16_1GeometricCasson4D
import Submission.P4D.Poincare4DModern.Core.Prop16ToDisjointGropes4D
import Submission.P4D.Poincare4DModern.Core.Prop16GeometricSurgery
import Submission.P4D.Poincare4DModern.Core.KirbyGropeModel4D
import Submission.P4D.Poincare4DModern.Core.Smooth4DSurgeryMoves
import Submission.P4D.Poincare4DModern.Core.SmoothCInfDET
import Submission.P4D.Poincare4DModern.Core.ControlRadiusArithmetic
import Submission.P4D.Poincare4DModern.DiffTop.SurfaceImmersions4D
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldTransversality4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Lemma 15.3 & Proposition 16.1 Full 4D Geometric Realization
(Behrens–Kalmár–Kim–Powell–Ray 2021, Lemma 15.3 & Proposition 16.1, pp. 228–232;
Freedman–Quinn §§5.7–5.8)

This module formalizes the complete controlled 4-dimensional geometric realization of the
Geometric Casson Lemma (BKKPR Lemma 15.3) and Proposition 16.1(1)–(11) on arbitrary smooth,
metrizable, second-countable 4-manifolds `M` over `[0, ∞)`, in four modular parts:

1. **Part 1 — Controlled Geometric Casson Lemma (BKKPR Lemma 15.3) & `π₁`-Negligibility
   (BKKPR Prop. 16.1(1)–(4))**:
   - **`controlled_geometric_casson_resolution_4d`** & **`controlled_geometric_casson_cluster_duality`**:
     combines `Prop16GeometricSurgery.smooth_cinfDET_tubing_all_excess_duals`,
     `BKKPR16_1GeometricCasson4D.controlled_geometric_casson_tubing_bound`, and
     `IntersectionPairing4D.geometric_casson_lemma` to construct modified disc configurations
     `F'Config` and geometrically dual sphere configurations `G'Config` with exact
     `chainControlRadius` bounds and unconditional global `LocallyFinite`.
   - **`pi1_negligible_meridian_of_geometric_dual`**: constructs an explicit continuous
     null-homotopy `H : C(ClosedD2, M)` (via radial retraction in the punctured transverse 4-ball +
     inverse-stereographic punctured dual 2-sphere `puncturedSphereCap`) for EVERY meridional loop
     around `f'` inside a transverse dual crossing chart, completely avoiding
     `K ∪ ⋃ j, Set.range (F' j).core` with exact `< η` control diameter!
   - **`meridional_delta_one_connected_reduction`** & **`meridional_delta_one_connected_of_isDeltaOneConnected`**:
     performs finite surgical disc replacement across transverse intersections with `⋃ F'`, turning
     `IsDeltaOneConnected r δ₁` + geometrically dual spheres `G'` into `< η`-controlled
     null-homotopies inside `M \ (K ∪ ⋃ j, Set.range (F' j).core)`!

2. **Part 2 — Controlled Whitney Circles on Smooth 4D Immersed Discs & `IsDeltaOneConnected`
   Spanning Discs Tubed Off `F'` (BKKPR Prop. 16.1(5)–(6), Fig. 16.3)**:
   - **`exists_controlled_whitney_circle_on_cinf_discs`** &
     **`exists_controlled_whitney_circle_self_intersection`**: transports
     `SurfaceImmersions4D.exists_whitney_arcs_on_domain_avoiding_finite` to arbitrary `CInfFramedDisc`s
     on any smooth metrizable 4-manifold `M` (handling BOTH mutual intersections `i₁ ≠ i₂` and
     self-intersections `i₁ = i₂` with disjoint interior arcs in `OpenD2`!), yielding controlled
     Whitney circles `γ : C(BoundaryS1, M)` passing through `p⁺, p⁻` and avoiding all other double
     points, `∂D²`, and `K`.
   - **`exists_controlled_spanning_disc_for_whitney_circle`** &
     **`exists_controlled_spanning_disc_in_compl_K`**: spans any controlled Whitney circle `γ` via
     `P.one_connected` (`IsDeltaOneConnected r δ`) by a continuous `< δ`-controlled disc `D`.
   - **`controlled_whitney_disc_tubing_off_F_prime`**: tubes smooth framed immersed Whitney discs
     `D_k` off `F'` into parallel push-offs of `G'` (BKKPR Fig. 16.3) AND surgically replaces
     interior intersections via `meridional_delta_one_connected_reduction`, producing `< η`-controlled,
     globally `LocallyFinite` configurations `TubedW k` and interior-disjoint Whitney discs
     `D'_k : C(ClosedD2, M)` whose interiors lie in `M \ (K ∪ ⋃ i, Set.range (F' i).core)`!

3. **Part 3 — Clifford Torus Capped Surfaces `Σ^c_k`, Symmetric Contraction `S_k`, &
   BKKPR Prop. 16.1(7)–(11) Assembly (Figs. 16.4–16.5)**:
   - **`prop16_1_algebraic_cancellation`**: certifies exact algebraic cancellation
     `λ(S_ℓ, S_m) = μ(S_ℓ) = e(S_ℓ) = 0`, `λ(S_ℓ, W_m) = δ_{ℓ,m}`, `geomInterCount(S_ℓ, F'_i) = 0`,
     and `λ(C_ℓ, C_m) = μ(C_ℓ) = e(C_ℓ) = 0` via `IntersectionPairing4D`.
   - **`clifford_capped_surface_and_contraction_at_crossing`** &
     **`controlled_prop16_1_assembly_4d`**: executes `KirbyGropeModel4D.resolve_crossing_with_clifford_caps`,
     `BKKPR16_1GeometricCasson4D.manifold_symmetric_contraction_with_smoothTrace`, and
     `BKKPR16_1GeometricCasson4D.controlled_clifford_sphere_factory_tubing`, tubing caps into `G'`
     and `S_k` to produce the complete controlled BKKPR Prop. 16.1(1)–(11) capped-surface assembly
     with **UNCONDITIONAL** variable-radius `HasControlDiameter r η`, **UNCONDITIONAL** global
     `LocallyFinite`, and exact algebraic cancellation `λ = μ = 0`!

4. **Part 4 — Explicit Non-Vacuity Witness on `ℝ⁴` (Zero Empty Stubs)**:
   - Concrete `CInfFramedDisc` pair (`modelFlatDiscEuc4`, `modelBentDiscEuc4`) intersecting in an
     exact opposite-sign pair `{(0, -1/2, 0, 0), (0, 1/2, 0, 0)}` with transverse signs `+1, -1`,
     concrete `C^∞` framed embedded dual 2-sphere `modelDualSphereEuc4` flat in `PlaneB` near `0`,
     concrete `SmoothTransverseChart`, and **`nonvacuity_bkkpr15_16_euc4`** instantiating Whitney
     circles, spanning discs, Clifford tori + meridional caps, and
     `pi1_negligible_meridian_of_geometric_dual` on `Euc4` with non-empty index `Fin 1`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Part 1 — Controlled Geometric Casson Lemma (BKKPR Lemma 15.3) & `π₁`-Negligibility -/

section GeometricCassonAndPi1Negligibility

private lemma SmoothTransverseChart.center_mem_imgBall
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K A B : Set M} {p : M}
    (T : SmoothTransverseChart r δ K A B p) : p ∈ T.chart.imgBall := by
  have h := T.chart.imgOpenBall_subset_imgBall T.chart.center_mem_imgOpenBall
  rwa [T.center_eq] at h

/-! ### 1.1 Controlled Geometric Casson Resolution (BKKPR Lemma 15.3, Prop. 16.1(1)–(2)) -/

/-- **Controlled Geometric Casson Resolution (`controlled_geometric_casson_resolution_4d`)**
(BKKPR Lemma 15.3 & Prop. 16.1(1)–(2)):
Given ANY target continuous positive control radius `η : ControlRadius`, let
`δ := chainControlRadius η 5 (by omega)`. Starting from ONLY `P : SmoothCInfDETInput r δ K ι` and
any disc-meeting tubing multiplicity `mult : ι → ι → ℕ`, simultaneously executes:
- all excess `f_i ∩ g_j` parallel push-off tubings (`Prop16GeometricSurgery.smooth_cinfDET_tubing_all_excess_duals`),
- all disc-meeting parallel push-off tubings (`BKKPR16_1GeometricCasson4D.controlled_geometric_casson_tubing_bound`),
- dual-sphere crossing chart collection for `G'`,
producing compact modified disc configurations `F'Config i` (with smooth 2D traces `F'Trace i`) and
dual-sphere configurations `G'Config i` (with smooth 2D traces `G'Trace i`) with:
1. `Set.range (P.boundary i).map ⊆ F'Config i` and `Set.range (P.dualCInf i).framing ⊆ G'Config i`,
2. **UNCONDITIONAL** `IsCompact`, `Disjoint K`, and `IsSmooth2DTrace`,
3. **UNCONDITIONAL** exact variable-radius `HasControlDiameter r η` for BOTH `F'Config` and `G'Config`,
4. **UNCONDITIONAL** global `LocallyFinite F'Config` and `LocallyFinite G'Config`! -/
theorem controlled_geometric_casson_resolution_4d
    (η : ControlRadius) :
    let δ : ControlRadius := chainControlRadius η 5 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      (P : SmoothCInfDETInput r δ K ι)
      (mult : ι → ι → ℕ),
      let meetingDiscs : ι → Finset ι := fun i => (P.finite_meeting_discs i).toFinset
      ∃ (excTubes : ∀ i, ExcessDualInter P i → Set M)
        (excOffs : ∀ i, ExcessDualInter P i → ClosedD2)
        (cassonTubes : ∀ i j, Fin (mult i j) → Set M)
        (cassonOffs : ∀ i j, Fin (mult i j) → ClosedD2),
        let F'Config : ι → Set M := fun i =>
          Set.range (P.discCInf i).framing ∪
          (⋃ j ∈ meetingDiscs i, Set.range (P.discCInf j).framing) ∪
          (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j), cassonTubes i j l) ∪
          (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j),
            Set.range ((P.dualCInf j).parallelPushoff (cassonOffs i j l))) ∪
          (⋃ e : ExcessDualInter P i, excTubes i e) ∪
          (⋃ e : ExcessDualInter P i,
            Set.range ((P.dualCInf e.dualIdx).parallelPushoff (excOffs i e)))
        let F'Trace : ι → Set M := fun i =>
          Set.range (P.discCInf i).core ∪
          (⋃ j ∈ meetingDiscs i, Set.range (P.discCInf j).core) ∪
          (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j),
            Set.range ((P.dualCInf j).parallelPushoff (cassonOffs i j l))) ∪
          (⋃ e : ExcessDualInter P i,
            Set.range ((P.dualCInf e.dualIdx).parallelPushoff (excOffs i e)))
        let G'Config : ι → Set M := fun i =>
          Set.range (P.dualCInf i).framing ∪
          (⋃ p : (P.diag_dual i).points, (P.diag_charts i p).chart.imgBall)
        let G'Trace : ι → Set M := fun i =>
          Set.range (P.dualCInf i).core
        (∀ i e, (excOffs i e : Euc 2) ≠ 0) ∧
        (∀ i, Function.Injective (excOffs i)) ∧
        (∀ i j l, (cassonOffs i j l : Euc 2) ≠ 0) ∧
        (∀ i j, Function.Injective (cassonOffs i j)) ∧
        (∀ i, Set.range (P.boundary i).map ⊆ F'Config i) ∧
        (∀ i, Set.range (P.dualCInf i).framing ⊆ G'Config i) ∧
        (∀ i, F'Trace i ⊆ F'Config i) ∧
        (∀ i, G'Trace i ⊆ G'Config i) ∧
        (∀ i, IsCompact (F'Config i)) ∧
        (∀ i, IsCompact (G'Config i)) ∧
        (∀ i, Disjoint (F'Config i) K) ∧
        (∀ i, Disjoint (G'Config i) K) ∧
        (∀ i, IsSmooth2DTrace (F'Trace i)) ∧
        (∀ i, IsSmooth2DTrace (G'Trace i)) ∧
        (∀ i, HasControlDiameter r η (F'Config i)) ∧
        (∀ i, HasControlDiameter r η (G'Config i)) ∧
        LocallyFinite F'Config ∧
        LocallyFinite G'Config := by
  intro δ M _ _ _ _ r K ι P mult meetingDiscs
  classical
  obtain ⟨excTubes, excOffs, hexc_sub, hexc_disjK, hexc_cpt, _, hexc_ne, hexc_inj, _, _, _, _⟩ :=
    smooth_cinfDET_tubing_all_excess_duals P
  obtain ⟨cassonTubes, cassonOffs, hcas_sub, hcas_cpt, hcas_disjK, _, _, hcas_ne, hcas_inj,
    hcas_bdy, hcas_trSub, hcas_cptF, hcas_disjKF, hcas_trF, _, _⟩ :=
    controlled_geometric_casson_tubing_bound η P mult
  let F'Config : ι → Set M := fun i =>
    Set.range (P.discCInf i).framing ∪
    (⋃ j ∈ meetingDiscs i, Set.range (P.discCInf j).framing) ∪
    (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j), cassonTubes i j l) ∪
    (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j),
      Set.range ((P.dualCInf j).parallelPushoff (cassonOffs i j l))) ∪
    (⋃ e : ExcessDualInter P i, excTubes i e) ∪
    (⋃ e : ExcessDualInter P i,
      Set.range ((P.dualCInf e.dualIdx).parallelPushoff (excOffs i e)))
  let F'Trace : ι → Set M := fun i =>
    Set.range (P.discCInf i).core ∪
    (⋃ j ∈ meetingDiscs i, Set.range (P.discCInf j).core) ∪
    (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j),
      Set.range ((P.dualCInf j).parallelPushoff (cassonOffs i j l))) ∪
    (⋃ e : ExcessDualInter P i,
      Set.range ((P.dualCInf e.dualIdx).parallelPushoff (excOffs i e)))
  let G'Config : ι → Set M := fun i =>
    Set.range (P.dualCInf i).framing ∪
    (⋃ p : (P.diag_dual i).points, (P.diag_charts i p).chart.imgBall)
  let G'Trace : ι → Set M := fun i =>
    Set.range (P.dualCInf i).core
  -- 2-step bidirectional `< δ` proximity from EVERY `x ∈ F'Config i` to `Set.range (P.discCInf i).framing`!
  have h2hopF : ∀ (i : ι) (x : M), x ∈ F'Config i →
      ∃ b a : M, a ∈ Set.range (P.discCInf i).framing ∧
        dist (r x) (r b) < δ (r x) ∧ dist (r b) (r x) < δ (r b) ∧
        dist (r b) (r a) < δ (r b) ∧ dist (r a) (r b) < δ (r a) := by
    intro i x hx
    have hmeet_pt : ∀ j ∈ meetingDiscs i,
        ∃ q ∈ Set.range (P.discCInf i).framing, q ∈ Set.range (P.discCInf j).framing := fun j hj => by
      rcases (P.finite_meeting_discs i).mem_toFinset.mp hj with ⟨q, hqi, hqj⟩
      exact ⟨q, hqi, hqj⟩
    rcases hx with ((((hxI | hxJ) | hxCT) | hxCP) | hxET) | hxEP
    · exact ⟨x, x, hxI,
        by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _,
        by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _⟩
    · rcases mem_iUnion₂.mp hxJ with ⟨j, hj, hxj⟩
      obtain ⟨q, hqi, hqj⟩ := hmeet_pt j hj
      exact ⟨q, q, hqi,
        P.disc_small j x hxj q hqj, P.disc_small j q hqj x hxj,
        by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _⟩
    · rcases mem_iUnion₂.mp hxCT with ⟨j, hj, hxjl⟩
      rcases mem_iUnion.mp hxjl with ⟨l, hxl⟩
      obtain ⟨q, hqi, hqj⟩ := hmeet_pt j hj
      let dj := (P.diag_dual j).distinguished
      let pj : M := (P.discCInf j).core dj.1.1
      have hpj_chart : pj ∈ (P.diag_charts j dj).chart.imgBall :=
        (P.diag_charts j dj).center_mem_imgBall
      have hpj_disc : pj ∈ Set.range (P.discCInf j).framing :=
        (P.discCInf j).range_core_subset ⟨dj.1.1, rfl⟩
      exact ⟨pj, q, hqi,
        (P.diag_charts j dj).imgBall_small x (hcas_sub i j l hxl) pj hpj_chart,
        (P.diag_charts j dj).imgBall_small pj hpj_chart x (hcas_sub i j l hxl),
        P.disc_small j pj hpj_disc q hqj, P.disc_small j q hqj pj hpj_disc⟩
    · rcases mem_iUnion₂.mp hxCP with ⟨j, hj, hxjl⟩
      rcases mem_iUnion.mp hxjl with ⟨l, hxl⟩
      obtain ⟨q, hqi, hqj⟩ := hmeet_pt j hj
      let dj := (P.diag_dual j).distinguished
      let pj : M := (P.discCInf j).core dj.1.1
      have hpj_eq : pj = (P.dualCInf j).core dj.1.2 :=
        (Set.ext_iff.mp (P.diag_dual j).eq_coincidence dj.1).mp dj.2
      have hpj_dual : pj ∈ Set.range (P.dualCInf j).framing :=
        (P.dualCInf j).range_core_subset ⟨dj.1.2, hpj_eq.symm⟩
      have hpj_disc : pj ∈ Set.range (P.discCInf j).framing :=
        (P.discCInf j).range_core_subset ⟨dj.1.1, rfl⟩
      have hx_dual : x ∈ Set.range (P.dualCInf j).framing :=
        (P.dualCInf j).range_parallelPushoff_subset (cassonOffs i j l) hxl
      exact ⟨pj, q, hqi,
        P.dual_small j x hx_dual pj hpj_dual, P.dual_small j pj hpj_dual x hx_dual,
        P.disc_small j pj hpj_disc q hqj, P.disc_small j q hqj pj hpj_disc⟩
    · rcases mem_iUnion.mp hxET with ⟨e, he⟩
      have hpe : e.point ∈ e.smoothChart.imgBall :=
        e.smoothChart.imgOpenBall_subset_imgBall
          (e.smoothChart_center ▸ e.smoothChart.center_mem_imgOpenBall)
      exact ⟨e.point, e.point, (P.discCInf i).range_core_subset e.point_mem_disc,
        e.smoothChart_small x (hexc_sub i e he) e.point hpe,
        e.smoothChart_small e.point hpe x (hexc_sub i e he),
        by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _⟩
    · rcases mem_iUnion.mp hxEP with ⟨e, he⟩
      have hx_dual : x ∈ Set.range (P.dualCInf e.dualIdx).framing :=
        (P.dualCInf e.dualIdx).range_parallelPushoff_subset (excOffs i e) he
      have hpe_dual : e.point ∈ Set.range (P.dualCInf e.dualIdx).framing :=
        (P.dualCInf e.dualIdx).range_core_subset ⟨e.spherePt, e.point_eq_dual_core.symm⟩
      exact ⟨e.point, e.point, (P.discCInf i).range_core_subset e.point_mem_disc,
        P.dual_small e.dualIdx x hx_dual e.point hpe_dual,
        P.dual_small e.dualIdx e.point hpe_dual x hx_dual,
        by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _⟩
  -- 1-step bidirectional `< δ` proximity from EVERY `x ∈ G'Config i` to `Set.range (P.dualCInf i).framing`!
  have h1hopG : ∀ (i : ι) (x : M), x ∈ G'Config i →
      ∃ a : M, a ∈ Set.range (P.dualCInf i).framing ∧
        dist (r x) (r a) < δ (r x) ∧ dist (r a) (r x) < δ (r a) := by
    intro i x hx
    rcases hx with hxG | hxC
    · exact ⟨x, hxG, by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _⟩
    · rcases mem_iUnion.mp hxC with ⟨p, hp⟩
      let pt : M := (P.discCInf i).core p.1.1
      have hpt_chart : pt ∈ (P.diag_charts i p).chart.imgBall :=
        (P.diag_charts i p).center_mem_imgBall
      have hpt_eq : pt = (P.dualCInf i).core p.1.2 :=
        (Set.ext_iff.mp (P.diag_dual i).eq_coincidence p.1).mp p.2
      have hpt_dual : pt ∈ Set.range (P.dualCInf i).framing :=
        (P.dualCInf i).range_core_subset ⟨p.1.2, hpt_eq.symm⟩
      exact ⟨pt, hpt_dual,
        (P.diag_charts i p).imgBall_small x hp pt hpt_chart,
        (P.diag_charts i p).imgBall_small pt hpt_chart x hp⟩
  have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine ⟨excTubes, excOffs, cassonTubes, cassonOffs,
    hexc_ne, hexc_inj, hcas_ne, hcas_inj,
    fun i => (hcas_bdy i).trans (subset_union_left.trans subset_union_left),
    fun _ => subset_union_left,
    ?_, fun i => (P.dualCInf i).range_core_subset.trans subset_union_left,
    ?_, ?_, ?_, ?_, ?_, fun i => (P.dualCInf i).isSmooth2DTrace_core, ?_, ?_, ?_, ?_⟩
  · -- `F'Trace i ⊆ F'Config i`
    intro i x hx
    rcases hx with hxCas | hxExc
    · exact Or.inl (Or.inl (hcas_trSub i hxCas))
    · exact Or.inr hxExc
  · -- `IsCompact (F'Config i)`
    intro i
    have : Finite (ExcessDualInter P i) := ExcessDualInter.finite_type P i
    exact ((hcas_cptF i).union (isCompact_iUnion (hexc_cpt i))).union
      (isCompact_iUnion fun e =>
        isCompact_range ((P.dualCInf e.dualIdx).parallelPushoff (excOffs i e)).continuous)
  · -- `IsCompact (G'Config i)`
    intro i
    have : Finite (P.diag_dual i).points := (P.diag_dual i).finite.to_subtype
    exact (isCompact_range (P.dualCInf i).framing.continuous).union
      (isCompact_iUnion fun p => (P.diag_charts i p).chart.isCompact_imgBall)
  · -- `Disjoint (F'Config i) K`
    intro i
    exact Disjoint.union_left
      (Disjoint.union_left (hcas_disjKF i) (disjoint_iUnion_left.mpr (hexc_disjK i)))
      (disjoint_iUnion_left.mpr fun e =>
        (P.dualCInf e.dualIdx).parallelPushoff_disjoint_K (excOffs i e))
  · -- `Disjoint (G'Config i) K`
    intro i
    exact Disjoint.union_left (P.dualCInf i).disjoint_K
      (disjoint_iUnion_left.mpr fun p => (P.diag_charts i p).chart.disjoint_K)
  · -- `IsSmooth2DTrace (F'Trace i)`
    intro i
    have : Finite (ExcessDualInter P i) := ExcessDualInter.finite_type P i
    let : Fintype (ExcessDualInter P i) := Fintype.ofFinite (ExcessDualInter P i)
    have htrE : IsSmooth2DTrace (⋃ e : ExcessDualInter P i,
        Set.range ((P.dualCInf e.dualIdx).parallelPushoff (excOffs i e))) := by
      have heq : (⋃ e : ExcessDualInter P i,
          Set.range ((P.dualCInf e.dualIdx).parallelPushoff (excOffs i e))) =
          ⋃ e ∈ (Finset.univ : Finset (ExcessDualInter P i)),
            Set.range ((P.dualCInf e.dualIdx).parallelPushoff (excOffs i e)) := by ext x; simp
      rw [heq]
      exact isSmooth2DTrace_biUnion_finset Finset.univ fun e _ =>
        (P.dualCInf e.dualIdx).isSmooth2DTrace_parallelPushoff (excOffs i e)
    exact (hcas_trF i).union htrE
  · -- `HasControlDiameter r η (F'Config i)` via exact 5-step chain!
    intro i
    refine hasControlDiameter_of_chain (N := 5) (by omega) fun x hx y hy => ?_
    obtain ⟨bx, ax, hax, hxbx, _, hbxax, _⟩ := h2hopF i x hx
    obtain ⟨by_, ay, hay, _, hbyy, _, hayby⟩ := h2hopF i y hy
    refine ⟨![x, bx, ax, ay, by_, y], rfl, rfl, fun k => ?_⟩
    fin_cases k
    · exact hxbx
    · exact hbxax
    · exact P.disc_small i ax hax ay hay
    · exact hayby
    · exact hbyy
  · -- `HasControlDiameter r η (G'Config i)` via 5-step chain!
    intro i
    refine hasControlDiameter_of_chain (N := 5) (by omega) fun x hx y hy => ?_
    obtain ⟨ax, hax, hxax, _⟩ := h1hopG i x hx
    obtain ⟨ay, hay, _, hayy⟩ := h1hopG i y hy
    refine ⟨![x, ax, ay, ay, ay, y], rfl, rfl, fun k => ?_⟩
    fin_cases k
    · exact hxax
    · exact P.dual_small i ax hax ay hay
    · change dist (r ay) (r ay) < δ (r ay); rw [dist_self]; exact δ.pos _
    · change dist (r ay) (r ay) < δ (r ay); rw [dist_self]; exact δ.pos _
    · exact hayy
  · -- Unconditional global `LocallyFinite F'Config`!
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r P.locally_finite ?_
    intro R
    obtain ⟨M₁, _, hM₁⟩ := exists_bound_controlRadius_on_Iic δ R
    obtain ⟨M₂, _, hM₂⟩ := exists_bound_controlRadius_on_Iic δ (R + M₁)
    refine ⟨R + M₁ + M₂, fun i x hx hxR => ?_⟩
    obtain ⟨b, a, ha, hxb, _, hba, _⟩ := h2hopF i x hx
    have hδx : δ (r x) ≤ M₁ := hM₁ (r x) hxR
    have hrb : (r b).1 ≤ R + M₁ := by
      have habs : |(r x).1 - (r b).1| < δ (r x) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hxb
      linarith [(abs_lt.mp habs).1]
    have hδb : δ (r b) ≤ M₂ := hM₂ (r b) hrb
    have hra : (r a).1 ≤ R + M₁ + M₂ := by
      have habs : |(r b).1 - (r a).1| < δ (r b) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hba
      linarith [(abs_lt.mp habs).1]
    exact ⟨a, Or.inl ha, hra⟩
  · -- Unconditional global `LocallyFinite G'Config`!
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r P.locally_finite ?_
    intro R
    obtain ⟨M₁, _, hM₁⟩ := exists_bound_controlRadius_on_Iic δ R
    refine ⟨R + M₁, fun i x hx hxR => ?_⟩
    obtain ⟨a, ha, hxa, _⟩ := h1hopG i x hx
    have hδx : δ (r x) ≤ M₁ := hM₁ (r x) hxR
    have hra : (r a).1 ≤ R + M₁ := by
      have habs : |(r x).1 - (r a).1| < δ (r x) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hxa
      linarith [(abs_lt.mp habs).1]
    exact ⟨a, Or.inr ha, hra⟩

/-- **Local Finite-Cluster Geometric Casson Duality (BKKPR Lemma 15.3)**:
On any finite sub-cluster `I : Finset ι` (for instance `meetingDiscs i`) with algebraic duality
`λ(F_a, G_b) = δ_{a,b}`, `IntersectionPairing4D.geometric_casson_lemma` produces a new intersection
record realizing exact geometric duality `geomInterCount R' (Sum.inl a) (Sum.inr b) = δ_{a,b}`
while preserving all algebraic invariants `algInter`, `selfInter`, and `euler`. -/
theorem controlled_geometric_casson_cluster_duality
    {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (R : IntersectionRecord (I ⊕ I))
    (hdelta : ∀ a b : I, algInter R (Sum.inl a) (Sum.inr b) = if a = b then 1 else 0)
    (extraIntra : List (DoublePoint (I ⊕ I) × DoublePoint (I ⊕ I)))
    (hextra : ∀ pq ∈ extraIntra,
      pq.1.sign = true ∧ pq.2.sign = false ∧ pq.1.sameSheetPair pq.2 ∧
      isCrossPoint pq.1 = false) :
    ∃ R' : IntersectionRecord (I ⊕ I),
      (∀ a b : I, geomInterCount R' (Sum.inl a) (Sum.inr b) = if a = b then 1 else 0) ∧
      (∀ x y, algInter R' x y = algInter R x y) ∧
      (∀ x, selfInter R' x = selfInter R x) ∧
      (∀ x, R'.euler x = R.euler x) :=
  geometric_casson_lemma R hdelta extraIntra hextra

/-! ### 1.2 Punctured Dual 2-Sphere & `pi1_negligible_meridian_of_geometric_dual` -/

/-- The north pole `(0, 0, 1) ∈ SphereS2 ⊆ ℝ³`. -/
def northPoleS2 : SphereS2 :=
  ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 1], by
    rw [SphereS2, mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), 0, 1] : Euc 3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), 0, 1] : Euc 3)]⟩

/-- Orthogonal Householder reflection on `Euc 3` mapping `northPoleS2` to `x₀ : SphereS2`
(identity when `x₀ = northPoleS2`). -/
def sphereReflectTo (x₀ : SphereS2) (v : Euc 3) : Euc 3 :=
  if x₀.1 = northPoleS2.1 then v
  else
    let w : Euc 3 := x₀.1 - northPoleS2.1
    v - (2 * inner ℝ v w / ‖w‖ ^ 2) • w

lemma continuous_sphereReflectTo (x₀ : SphereS2) : Continuous (sphereReflectTo x₀) := by
  unfold sphereReflectTo
  split_ifs
  · exact continuous_id
  · set w : Euc 3 := x₀.1 - northPoleS2.1
    have hsc : Continuous (fun v : Euc 3 => 2 * inner ℝ v w / ‖w‖ ^ 2) :=
      ((continuous_id.inner continuous_const).const_mul (2 : ℝ)).div_const (‖w‖ ^ 2)
    exact continuous_id.sub (hsc.smul continuous_const)

lemma sphereReflectTo_inner (x₀ : SphereS2) (u v : Euc 3) :
    inner ℝ (sphereReflectTo x₀ u) (sphereReflectTo x₀ v) = inner ℝ u v := by
  unfold sphereReflectTo
  by_cases h : x₀.1 = northPoleS2.1
  · simp [h]
  · simp only [h, ↓reduceIte]
    set w : Euc 3 := x₀.1 - northPoleS2.1
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr h
    have hw2_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
    generalize hcu : (2 * inner ℝ u w / ‖w‖ ^ 2) = cu
    generalize hcv : (2 * inner ℝ v w / ‖w‖ ^ 2) = cv
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm v w]
    simp only [starRingEnd_apply, star_trivial]
    rw [← hcu, ← hcv]
    field_simp [hw2_ne]
    ring

lemma sphereReflectTo_norm_sq (x₀ : SphereS2) (v : Euc 3) :
    ‖sphereReflectTo x₀ v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact sphereReflectTo_inner x₀ v v

lemma sphereReflectTo_mem_sphere (x₀ : SphereS2) {v : Euc 3} (hv : v ∈ SphereS2) :
    sphereReflectTo x₀ v ∈ SphereS2 := by
  rw [SphereS2, mem_sphere_zero_iff_norm] at hv ⊢
  have hsq : ‖sphereReflectTo x₀ v‖ ^ 2 = 1 := by
    rw [sphereReflectTo_norm_sq, hv, one_pow]
  nlinarith [norm_nonneg (sphereReflectTo x₀ v)]

lemma sphereReflectTo_northPole (x₀ : SphereS2) :
    sphereReflectTo x₀ northPoleS2.1 = x₀.1 := by
  unfold sphereReflectTo
  by_cases h : x₀.1 = northPoleS2.1
  · simp [h]
  · simp only [h, ↓reduceIte]
    set w : Euc 3 := x₀.1 - northPoleS2.1
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr h
    have hx1 : ‖x₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp x₀.2
    have hn1 : ‖northPoleS2.1‖ = 1 := mem_sphere_zero_iff_norm.mp northPoleS2.2
    have hw2 : ‖w‖ ^ 2 = 2 - 2 * inner ℝ northPoleS2.1 x₀.1 := by
      have h1 : ‖w‖ ^ 2 = ‖x₀.1‖ ^ 2 - 2 * inner ℝ x₀.1 northPoleS2.1 + ‖northPoleS2.1‖ ^ 2 := by
        simpa [w] using norm_sub_sq_real x₀.1 northPoleS2.1
      rw [hx1, hn1] at h1
      rw [real_inner_comm x₀.1 northPoleS2.1]
      linarith
    have hin : inner ℝ northPoleS2.1 w = inner ℝ northPoleS2.1 x₀.1 - 1 := by
      rw [show w = x₀.1 - northPoleS2.1 from rfl, inner_sub_right, real_inner_self_eq_norm_sq, hn1]
      ring
    have hcoeff : 2 * inner ℝ northPoleS2.1 w / ‖w‖ ^ 2 = -1 := by
      have hw2_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
      rw [div_eq_iff hw2_ne, hin, hw2]
      ring
    rw [hcoeff]
    simp only [neg_smul, one_smul, sub_neg_eq_add, w]
    abel

/-- Explicit continuous parametrization of the punctured 2-sphere `S² \ B_open(x₀)` as a closed
2-disc `ClosedD2 → SphereS2`, via inverse stereographic projection `sphereS2HemisphereMinus`
composed with the orthogonal reflection `sphereReflectTo x₀`. -/
def puncturedSphereCap (x₀ : SphereS2) {R : ℝ} (_hR : 0 < R) : C(ClosedD2, SphereS2) where
  toFun u :=
    ⟨sphereReflectTo x₀ (sphereS2HemisphereMinus (R⁻¹ • (u : Euc 2))),
      sphereReflectTo_mem_sphere x₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
  continuous_toFun :=
    ((continuous_sphereReflectTo x₀).comp
      (contDiff_sphereS2HemisphereMinus.continuous.comp
        (continuous_subtype_val.const_smul R⁻¹))).subtype_mk _

/-- The punctured 2-sphere disc `puncturedSphereCap x₀ hR` strictly avoids the pole `x₀`
everywhere on `ClosedD2`! -/
lemma puncturedSphereCap_avoids_pole (x₀ : SphereS2) {R : ℝ} (hR : 0 < R) (u : ClosedD2) :
    puncturedSphereCap x₀ hR u ≠ x₀ := by
  intro heq
  have hin : inner ℝ (puncturedSphereCap x₀ hR u).1 x₀.1 = 1 := by
    rw [heq, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x₀.2, one_pow]
  have hin' : inner ℝ (puncturedSphereCap x₀ hR u).1 x₀.1 =
      inner ℝ (sphereS2HemisphereMinus (R⁻¹ • (u : Euc 2))) northPoleS2.1 := by
    change inner ℝ (sphereReflectTo x₀ (sphereS2HemisphereMinus (R⁻¹ • (u : Euc 2)))) x₀.1 = _
    rw [← sphereReflectTo_northPole x₀, sphereReflectTo_inner]
  have hval : inner ℝ (sphereS2HemisphereMinus (R⁻¹ • (u : Euc 2))) northPoleS2.1 =
      (sphereS2HemisphereMinus (R⁻¹ • (u : Euc 2))) 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [northPoleS2]
  have hlt : (sphereS2HemisphereMinus (R⁻¹ • (u : Euc 2))) 2 < 1 := by
    set v : Euc 2 := R⁻¹ • (u : Euc 2)
    change (v 0 ^ 2 + v 1 ^ 2 - 1) / stereoDenom v < 1
    rw [div_lt_one (stereoDenom_pos v)]
    unfold stereoDenom
    linarith
  linarith

/-- On `BoundaryS1`, `puncturedSphereCap x₀ hR` agrees identically with the latitude circle
`z ↦ sphereReflectTo x₀ (sphereS2HemispherePlus (R • z))` around `x₀`! -/
lemma puncturedSphereCap_boundary (x₀ : SphereS2) {R : ℝ} (hR : 0 < R) (z : BoundaryS1) :
    (puncturedSphereCap x₀ hR (boundaryS1ToD2 z)).1 =
      sphereReflectTo x₀ (sphereS2HemispherePlus (R • (z : Euc 2))) := by
  change sphereReflectTo x₀ (sphereS2HemisphereMinus (R⁻¹ • (z : Euc 2))) = _
  congr 1
  have hz_sq : (z : Euc 2) 0 ^ 2 + (z : Euc 2) 1 ^ 2 = 1 := by
    have h1 : ‖(z : Euc 2)‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 z, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hR_ne : R ≠ 0 := hR.ne'
  have hd1 : stereoDenom (R⁻¹ • (z : Euc 2)) = 1 + R⁻¹ ^ 2 := by
    unfold stereoDenom
    change 1 + (R⁻¹ * (z : Euc 2) 0) ^ 2 + (R⁻¹ * (z : Euc 2) 1) ^ 2 = 1 + R⁻¹ ^ 2
    nlinarith [hz_sq]
  have hd2 : stereoDenom (R • (z : Euc 2)) = 1 + R ^ 2 := by
    unfold stereoDenom
    change 1 + (R * (z : Euc 2) 0) ^ 2 + (R * (z : Euc 2) 1) ^ 2 = 1 + R ^ 2
    nlinarith [hz_sq]
  have h1R2 : 1 + R ^ 2 ≠ 0 := by positivity
  ext i
  fin_cases i
  · change 2 * (R⁻¹ * (z : Euc 2) 0) / stereoDenom (R⁻¹ • (z : Euc 2)) =
      2 * (R * (z : Euc 2) 0) / stereoDenom (R • (z : Euc 2))
    rw [hd1, hd2]
    field_simp [hR_ne, h1R2]
    ring
  · change 2 * (R⁻¹ * (z : Euc 2) 1) / stereoDenom (R⁻¹ • (z : Euc 2)) =
      2 * (R * (z : Euc 2) 1) / stereoDenom (R • (z : Euc 2))
    rw [hd1, hd2]
    field_simp [hR_ne, h1R2]
    ring
  · change ((R⁻¹ * (z : Euc 2) 0) ^ 2 + (R⁻¹ * (z : Euc 2) 1) ^ 2 - 1) /
        stereoDenom (R⁻¹ • (z : Euc 2)) =
      (1 - (R * (z : Euc 2) 0) ^ 2 - (R * (z : Euc 2) 1) ^ 2) /
        stereoDenom (R • (z : Euc 2))
    rw [hd1, hd2]
    have hlhs : (R⁻¹ * (z : Euc 2) 0) ^ 2 + (R⁻¹ * (z : Euc 2) 1) ^ 2 - 1 = R⁻¹ ^ 2 - 1 := by
      nlinarith [hz_sq]
    have hrhs : 1 - (R * (z : Euc 2) 0) ^ 2 - (R * (z : Euc 2) 1) ^ 2 = 1 - R ^ 2 := by
      nlinarith [hz_sq]
    rw [hlhs, hrhs]
    field_simp [hR_ne, h1R2]
    ring

/-- Radial cone extension of any continuous circle map `φ : C(BoundaryS1, BoundaryS1)` to a
continuous disc map `ClosedD2 → ClosedD2` (`x ↦ ‖x‖ • φ(x / ‖x‖)`). -/
def coneExtensionD2 (φ : C(BoundaryS1, BoundaryS1)) : C(ClosedD2, ClosedD2) := by
  let raw : ClosedD2 → Euc 2 := fun x =>
    if hx : (x : Euc 2) = 0 then 0
    else
      let u : BoundaryS1 := ⟨‖(x : Euc 2)‖⁻¹ • (x : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
      ‖(x : Euc 2)‖ • (φ u : Euc 2)
  have hraw_mem : ∀ x : ClosedD2, raw x ∈ ClosedD2 := by
    intro x
    rw [mem_closedBall_zero_iff]
    by_cases hx : (x : Euc 2) = 0
    · simp [raw, hx]
    · simp only [raw, dite_eq_right hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        norm_eq_one_of_boundaryS1, mul_one]
      exact norm_le_one_of_closedD2 x
  have hraw_cont : Continuous raw := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : (x : Euc 2) = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun y hy => ?_⟩
      have hrx : raw x = 0 := by simp [raw, hx]
      rw [hrx, dist_zero_right]
      have hy_lt : ‖(y : Euc 2)‖ < ε := by
        simpa [Subtype.dist_eq, dist_eq_norm, hx] using hy
      by_cases hy0 : (y : Euc 2) = 0
      · simp [raw, hy0, hε]
      · simp only [raw, dite_eq_right hy0, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), norm_eq_one_of_boundaryS1, mul_one]
        exact hy_lt
    · let z₀ : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by
        rw [mem_sphere_zero_iff_norm]; simp⟩
      let uFun : ClosedD2 → BoundaryS1 := fun y =>
        ⟨if h : (y : Euc 2) = 0 then z₀.1 else ‖(y : Euc 2)‖⁻¹ • (y : Euc 2), by
          by_cases h : (y : Euc 2) = 0
          · simp [h]
          · simp only [dite_eq_right h, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
      let g : ClosedD2 → Euc 2 := fun y => ‖(y : Euc 2)‖ • (φ (uFun y) : Euc 2)
      have hopen : IsOpen {y : ClosedD2 | (y : Euc 2) ≠ 0} :=
        isOpen_ne.preimage continuous_subtype_val
      have hev : raw =ᶠ[𝓝 x] g := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        dsimp only [raw, g]
        rw [dite_eq_right hy]
        have hu_eq : (⟨‖(y : Euc 2)‖⁻¹ • (y : Euc 2), by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos (norm_pos_iff.mpr hy), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩ : BoundaryS1) =
            uFun y := by
          ext1
          change ‖(y : Euc 2)‖⁻¹ • (y : Euc 2) = (if h : (y : Euc 2) = 0 then z₀.1 else ‖(y : Euc 2)‖⁻¹ • (y : Euc 2))
          rw [dite_eq_right hy]
        rw [hu_eq]
      rw [continuousAt_congr hev]
      have hu_cont : ContinuousAt uFun x := by
        rw [Topology.IsInducing.subtypeVal'.continuousAt_iff]
        exact (((continuous_subtype_val.norm.continuousAt).inv₀ (norm_ne_zero_iff.mpr hx)).smul
          continuous_subtype_val.continuousAt).congr (by
            filter_upwards [hopen.mem_nhds hx] with y hy
            change ‖(y : Euc 2)‖⁻¹ • (y : Euc 2) = (if h : (y : Euc 2) = 0 then z₀.1 else ‖(y : Euc 2)‖⁻¹ • (y : Euc 2))
            rw [dite_eq_right hy])
      exact continuous_subtype_val.norm.continuousAt.smul
        ((continuous_subtype_val.comp φ.continuous).continuousAt.comp hu_cont)
  exact ⟨fun x => ⟨raw x, hraw_mem x⟩, hraw_cont.subtype_mk _⟩

lemma coneExtensionD2_boundary (φ : C(BoundaryS1, BoundaryS1)) (z : BoundaryS1) :
    coneExtensionD2 φ (boundaryS1ToD2 z) = boundaryS1ToD2 (φ z) := by
  ext1
  have hz1 : ‖(z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
  have hz0 : (z : Euc 2) ≠ 0 := fun h => by rw [h, norm_zero] at hz1; exact zero_ne_one hz1
  change (if hx : ((boundaryS1ToD2 z : ClosedD2) : Euc 2) = 0 then (0 : Euc 2) else _) = (φ z : Euc 2)
  have hzb : ((boundaryS1ToD2 z : ClosedD2) : Euc 2) ≠ 0 := hz0
  rw [dite_eq_right hzb]
  have hu : (⟨‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖⁻¹ • ((boundaryS1ToD2 z : ClosedD2) : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (norm_pos_iff.mpr hzb), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzb)]⟩ : BoundaryS1) = z := by
    ext1; change ‖(z : Euc 2)‖⁻¹ • (z : Euc 2) = (z : Euc 2); simp [hz1]
  change ‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖ •
    (φ ⟨‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖⁻¹ • ((boundaryS1ToD2 z : ClosedD2) : Euc 2), _⟩ : Euc 2) = (φ z : Euc 2)
  rw [hu]
  change ‖(z : Euc 2)‖ • (φ z : Euc 2) = (φ z : Euc 2)
  rw [hz1, one_smul]

private lemma euc4_norm_sq_realization (x : Euc4) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euc2_norm_sq_realization (x : Euc 2) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euc2ProdToEuc4_norm_sq (a b : Euc 2) :
    ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [euc4_norm_sq_realization, euc2_norm_sq_realization, euc2_norm_sq_realization]
  simp [euc2ProdToEuc4]
  ring

private lemma continuous_euc4ToEuc2Prod_realization : Continuous euc4ToEuc2Prod := by
  have h1 : Continuous (fun x : Euc4 => (WithLp.toLp 2 ![x 0, x 1] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
  have h2 : Continuous (fun x : Euc4 => (WithLp.toLp 2 ![x 2, x 3] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
  exact h1.prodMk h2

private lemma continuous_euc2ProdToEuc4_realization : Continuous euc2ProdToEuc4 := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).comp continuous_fst
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).comp continuous_fst
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).comp continuous_snd
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).comp continuous_snd

/-- **Geometric `π₁`-Negligibility of Meridians via a Geometrically Dual Sphere
(`pi1_negligible_meridian_of_geometric_dual`)** (BKKPR Lemma 15.3 / Prop. 16.1(3)–(4)):
Whenever a framed 2-sphere `g' : CInfFramedSphere M K` meets `F' i` transversely at a single point
`p = g'.core x₀` inside a controlled `SmoothTransverseChart` `T` (of radius `δ = chainControlRadius η 2 _`)
and misses all other `F' j` (`j ≠ i`), EVERY continuous meridional loop `γ : C(BoundaryS1, M)`
inside the punctured transverse chart `T.chart.scaledEmbed '' {x ∈ closedBall 0 1 | x ∉ PlaneA}`
bounds an explicit continuous null-homotopy `H : C(ClosedD2, M)` (radial retraction in the normal
4-ball glued to the punctured dual 2-sphere `puncturedSphereCap x₀ hR`) satisfying:
1. `∀ z : BoundaryS1, H (boundaryS1ToD2 z) = γ z`,
2. `Set.range H ⊆ T.chart.imgBall ∪ Set.range g'.core`,
3. `Disjoint (Set.range H) (K ∪ ⋃ j : ι, Set.range (F' j).core)`, AND
4. **`HasControlDiameter r η (Set.range H)`**! -/
theorem pi1_negligible_meridian_of_geometric_dual
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {η : ControlRadius} {K : Set M} {ι : Type}
    {b : ι → FramedDiskBoundary M K}
    (F' : ∀ j : ι, CInfFramedDisc (b j))
    (i : ι) (g' : CInfFramedSphere M K)
    (x₀ : SphereS2) {p : M} (hp : g'.core x₀ = p)
    (T : SmoothTransverseChart r (chainControlRadius η 2 (by omega)) K
      (Set.range (F' i).core) (Set.range g'.core) p)
    (hg'_small : HasControlDiameter r (chainControlRadius η 2 (by omega)) (Set.range g'.core))
    -- Inside `T.chart` closed unit ball, ONLY `PlaneA` belongs to `⋃ j, Set.range (F' j).core`:
    (hchart_excl : (⋃ j : ι, Set.range (F' j).core) ∩
      (T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1) ⊆
      T.chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1))
    -- `g'` meets `⋃ j, Set.range (F' j).core` ONLY at the unique pole `x₀`:
    (hunique : ∀ x : SphereS2, g'.core x ∈ (⋃ j : ι, Set.range (F' j).core) → x = x₀)
    -- On the boundary latitude circle `R > 0`, `g'.core` matches the chart meridian `(a, r₀ • z)`:
    {R : ℝ} (hR : 0 < R) (a : Euc 2) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (har₀ : ‖a‖ ^ 2 + r₀ ^ 2 ≤ 1)
    (hmeridian : ∀ z : BoundaryS1,
      g'.core (puncturedSphereCap x₀ hR (boundaryS1ToD2 z)) =
        T.chart.scaledEmbed (euc2ProdToEuc4 (a, r₀ • (z : Euc 2))))
    -- ANY continuous meridional loop `γ` in the punctured transverse chart:
    (γ : C(BoundaryS1, M))
    (hγ_in : ∀ z : BoundaryS1,
      γ z ∈ T.chart.scaledEmbed '' {x : Euc4 | x ∈ Metric.closedBall (0 : Euc4) 1 ∧ x ∉ DiffTop.PlaneA}) :
    ∃ H : C(ClosedD2, M),
      (∀ z : BoundaryS1, H (boundaryS1ToD2 z) = γ z) ∧
      Set.range H ⊆ T.chart.imgBall ∪ Set.range g'.core ∧
      Disjoint (Set.range H) (K ∪ ⋃ j : ι, Set.range (F' j).core) ∧
      HasControlDiameter r η (Set.range H) := by
  let δ := chainControlRadius η 2 (by omega)
  have h1le : 1 * T.chart.scale ≤ T.chart.radius := by
    linarith [T.scale_four, T.chart.scale_pos]
  -- Step 1: Automatically lift `γ : BoundaryS1 → M` into `Metric.closedBall (0 : Euc4) 1 \ PlaneA`!
  let fEmb : Metric.closedBall (0 : Euc4) 1 → (T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1 : Set M) :=
    fun x => ⟨T.chart.scaledEmbed x.1, ⟨x.1, x.2, rfl⟩⟩
  have hfEmb_isEmb : Topology.IsEmbedding fEmb := by
    rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
    exact T.chart.scaledEmbed_isEmbedding h1le
  have hfEmb_surj : Function.Surjective fEmb := by
    rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  let eChart : Metric.closedBall (0 : Euc4) 1 ≃ₜ
      (T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1 : Set M) :=
    hfEmb_isEmb.toHomeomorphOfSurjective hfEmb_surj
  have hγ_ball : ∀ z : BoundaryS1, γ z ∈ T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1 := by
    intro z
    rcases hγ_in z with ⟨x, hx, hxz⟩
    exact ⟨x, hx.1, hxz⟩
  let γChart : C(BoundaryS1, Euc4) :=
    ⟨fun z => (eChart.symm ⟨γ z, hγ_ball z⟩).1,
      continuous_subtype_val.comp (eChart.symm.continuous.comp (γ.continuous.subtype_mk hγ_ball))⟩
  have hγChart_ball : ∀ z : BoundaryS1, γChart z ∈ Metric.closedBall (0 : Euc4) 1 := fun z =>
    (eChart.symm ⟨γ z, hγ_ball z⟩).2
  have hγChart_eq : ∀ z : BoundaryS1, T.chart.scaledEmbed (γChart z) = γ z := fun z => by
    have h := congrArg Subtype.val (eChart.apply_symm_apply ⟨γ z, hγ_ball z⟩)
    exact h
  have hγChart_notA : ∀ z : BoundaryS1, γChart z ∉ DiffTop.PlaneA := by
    intro z hA
    rcases hγ_in z with ⟨x, ⟨hxB, hxnotA⟩, hxz⟩
    have heq : γChart z = x :=
      T.chart.scaledEmbed_injOn h1le (hγChart_ball z) hxB ((hγChart_eq z).trans hxz.symm)
    exact hxnotA (heq ▸ hA)
  -- Step 2: Normal-plane unit projection `φ : BoundaryS1 → BoundaryS1`.
  have hv_ne : ∀ z : BoundaryS1, (euc4ToEuc2Prod (γChart z)).2 ≠ 0 := by
    intro z h0
    apply hγChart_notA z
    have h2 : (γChart z) 2 = 0 := congrArg (fun v : Euc 2 => v 0) h0
    have h3 : (γChart z) 3 = 0 := congrArg (fun v : Euc 2 => v 1) h0
    exact ⟨h2, h3⟩
  let φ : C(BoundaryS1, BoundaryS1) :=
    ⟨fun z =>
        ⟨‖(euc4ToEuc2Prod (γChart z)).2‖⁻¹ • (euc4ToEuc2Prod (γChart z)).2, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.mpr (hv_ne z)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne z))]⟩,
      by
        have hv_cont : Continuous (fun z : BoundaryS1 => (euc4ToEuc2Prod (γChart z)).2) :=
          continuous_snd.comp (continuous_euc4ToEuc2Prod_realization.comp γChart.continuous)
        exact ((hv_cont.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hv_ne z)).smul hv_cont).subtype_mk _⟩
  -- Step 3: Build `H : ClosedD2 → M` by closed pasting of inner disc `‖x‖ ≤ 1/2` (punctured sphere)
  -- and outer annulus `1/2 ≤ ‖x‖ ≤ 1` (radial straight-line homotopy in `closedBall 0 1 \ PlaneA`).
  let A_in : Set ClosedD2 := {x : ClosedD2 | ‖(x : Euc 2)‖ ≤ 1 / 2}
  let A_out : Set ClosedD2 := {x : ClosedD2 | 1 / 2 ≤ ‖(x : Euc 2)‖}
  have hA_in_cl : IsClosed A_in := isClosed_le continuous_subtype_val.norm continuous_const
  have hA_out_cl : IsClosed A_out := isClosed_le continuous_const continuous_subtype_val.norm
  have hcov : A_in ∪ A_out = Set.univ := by
    ext x; simp only [A_in, A_out, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
  let z_ref : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
  let uDir : ClosedD2 → BoundaryS1 := fun x =>
    ⟨if h : (x : Euc 2) = 0 then z_ref.1 else ‖(x : Euc 2)‖⁻¹ • (x : Euc 2), by
      by_cases h : (x : Euc 2) = 0
      · simp [dite_eq_left h]
      · simp only [dite_eq_right h, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  let doubleIn : ClosedD2 → ClosedD2 := fun x =>
    ⟨if h : ‖(x : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc 2) else 0, by
      by_cases h : ‖(x : Euc 2)‖ ≤ 1 / 2
      · rw [dite_eq_left h, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num)]; linarith
      · rw [dite_eq_right h]; exact mem_closedBall_self zero_le_one⟩
  let H_in : ClosedD2 → M := fun x =>
    g'.core (puncturedSphereCap x₀ hR (coneExtensionD2 φ (doubleIn x)))
  let homotPt : ClosedD2 → Euc4 := fun x =>
    let t : ℝ := 2 - 2 * ‖(x : Euc 2)‖
    (1 - t) • γChart (uDir x) + t • euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))
  let H_out : ClosedD2 → M := fun x => T.chart.scaledEmbed (homotPt x)
  let Hfun : ClosedD2 → M := fun x => if ‖(x : Euc 2)‖ ≤ 1 / 2 then H_in x else H_out x
  -- Check that `homotPt x ∈ Metric.closedBall 0 1 \ PlaneA` for EVERY `x ∈ A_out`!
  have hhomot_ball : ∀ x ∈ A_out, homotPt x ∈ Metric.closedBall (0 : Euc4) 1 := by
    intro x hx
    have hge : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖ := hx
    have hle : ‖(x : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 x
    set t : ℝ := 2 - 2 * ‖(x : Euc 2)‖
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ 1 := by dsimp [t]; linarith
    have hnorm1 : ‖γChart (uDir x)‖ ≤ 1 := mem_closedBall_zero_iff.mp (hγChart_ball (uDir x))
    have hnorm2 : ‖euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))‖ ≤ 1 := by
      have hsq : ‖euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))‖ ^ 2 ≤ 1 := by
        rw [euc2ProdToEuc4_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀,
          norm_eq_one_of_boundaryS1, mul_one]
        exact har₀
      nlinarith [norm_nonneg (euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2)))]
    rw [mem_closedBall_zero_iff]
    calc ‖homotPt x‖
        ≤ ‖(1 - t) • γChart (uDir x)‖ + ‖t • euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))‖ :=
          norm_add_le _ _
      _ = (1 - t) * ‖γChart (uDir x)‖ + t * ‖euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
      _ ≤ (1 - t) * 1 + t * 1 := by
          nlinarith [sub_nonneg.mpr ht1]
      _ = 1 := by ring
  have hhomot_notA : ∀ x ∈ A_out, homotPt x ∉ DiffTop.PlaneA := by
    intro x hx hA
    have hge : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖ := hx
    have hle : ‖(x : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 x
    set t : ℝ := 2 - 2 * ‖(x : Euc 2)‖
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ 1 := by dsimp [t]; linarith
    set u := uDir x
    set v : Euc 2 := (euc4ToEuc2Prod (γChart u)).2
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr (hv_ne u)
    have hsc_pos : 0 < (1 - t) + t * r₀ * ‖v‖⁻¹ := by
      by_cases htzero : t = 0
      · rw [htzero]; norm_num
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htzero)
        have h2 : 0 < t * r₀ * ‖v‖⁻¹ := by positivity
        linarith
    have h2eq : (homotPt x) 2 = ((1 - t) + t * r₀ * ‖v‖⁻¹) * v 0 := by
      change (1 - t) * (γChart u) 2 + t * (r₀ * (‖v‖⁻¹ * v 0)) = _
      have hv0 : v 0 = (γChart u) 2 := rfl
      rw [hv0]; ring
    have h3eq : (homotPt x) 3 = ((1 - t) + t * r₀ * ‖v‖⁻¹) * v 1 := by
      change (1 - t) * (γChart u) 3 + t * (r₀ * (‖v‖⁻¹ * v 1)) = _
      have hv1 : v 1 = (γChart u) 3 := rfl
      rw [hv1]; ring
    have hv0_zero : v 0 = 0 := by
      have h2 : (homotPt x) 2 = 0 := hA.1
      rw [h2eq] at h2
      exact (mul_eq_zero.mp h2).resolve_left hsc_pos.ne'
    have hv1_zero : v 1 = 0 := by
      have h3 : (homotPt x) 3 = 0 := hA.2
      rw [h3eq] at h3
      exact (mul_eq_zero.mp h3).resolve_left hsc_pos.ne'
    exact hv_ne u (by ext k; fin_cases k <;> assumption)
  -- Continuity of `Hfun` by pasting on closed sets `A_in` and `A_out`!
  have hH_in_cont : ContinuousOn H_in A_in := by
    have hd_cont : ContinuousOn doubleIn A_in := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      exact (continuous_subtype_val.const_smul (2 : ℝ)).continuousOn.congr fun x hx => by
        have hx' : ‖(x : Euc 2)‖ ≤ 1 / 2 := hx
        change (if h : ‖(x : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc 2) else 0) = (2 : ℝ) • (x : Euc 2)
        rw [dite_eq_left hx']
    exact (g'.core.continuous.comp
      ((puncturedSphereCap x₀ hR).continuous.comp (coneExtensionD2 φ).continuous)).comp_continuousOn hd_cont
  have hH_out_cont : ContinuousOn H_out A_out := by
    have hu_cont : ContinuousOn uDir A_out := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      have hne : ∀ x ∈ A_out, (x : Euc 2) ≠ 0 := fun x hx h0 => by
        have : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖ := hx
        rw [h0, norm_zero] at this; linarith
      exact (((continuous_subtype_val.norm.continuousOn.inv₀
        fun x hx => norm_ne_zero_iff.mpr (hne x hx)).smul continuous_subtype_val.continuousOn)).congr
        fun x hx => by
          change (if h : (x : Euc 2) = 0 then z_ref.1 else ‖(x : Euc 2)‖⁻¹ • (x : Euc 2)) =
            ‖(x : Euc 2)‖⁻¹ • (x : Euc 2)
          rw [dite_eq_right (hne x hx)]
    have hhomot_cont : ContinuousOn homotPt A_out := by
      have ht_cont : ContinuousOn (fun x : ClosedD2 => 2 - 2 * ‖(x : Euc 2)‖) A_out :=
        (continuous_const.sub (continuous_subtype_val.norm.const_mul (2 : ℝ))).continuousOn
      have h1 : ContinuousOn (fun x : ClosedD2 => (1 - (2 - 2 * ‖(x : Euc 2)‖)) • γChart (uDir x)) A_out :=
        (continuousOn_const.sub ht_cont).smul (γChart.continuous.comp_continuousOn hu_cont)
      have h2 : ContinuousOn (fun x : ClosedD2 =>
          (2 - 2 * ‖(x : Euc 2)‖) • euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))) A_out :=
        ht_cont.smul (continuous_euc2ProdToEuc4_realization.comp_continuousOn
          (continuousOn_const.prodMk
            (((continuous_subtype_val.comp φ.continuous).comp_continuousOn hu_cont).const_smul r₀)))
      exact h1.add h2
    exact (T.chart.scaledEmbed_continuousOn h1le).comp hhomot_cont hhomot_ball
  have hseam : ∀ x : ClosedD2, ‖(x : Euc 2)‖ = 1 / 2 → H_in x = H_out x := by
    intro x hx
    have hx_ne : (x : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx; norm_num at hx
    have h2x_eq : doubleIn x = boundaryS1ToD2 (uDir x) := by
      ext1
      change (if h : ‖(x : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc 2) else 0) =
        (if h : (x : Euc 2) = 0 then z_ref.1 else ‖(x : Euc 2)‖⁻¹ • (x : Euc 2))
      rw [dite_eq_left hx.le, dite_eq_right hx_ne, hx]
      norm_num
    have ht1 : 2 - 2 * ‖(x : Euc 2)‖ = 1 := by linarith
    have hH_out_eq : H_out x = T.chart.scaledEmbed (euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))) := by
      change T.chart.scaledEmbed ((1 - (2 - 2 * ‖(x : Euc 2)‖)) • γChart (uDir x) +
        (2 - 2 * ‖(x : Euc 2)‖) • euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))) = _
      rw [ht1, sub_self, zero_smul, one_smul, zero_add]
    change g'.core (puncturedSphereCap x₀ hR (coneExtensionD2 φ (doubleIn x))) = H_out x
    rw [h2x_eq, coneExtensionD2_boundary, hmeridian (φ (uDir x)), hH_out_eq]
  have hHfun_cont : Continuous Hfun := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA_in_cl hA_out_cl
    · exact hH_in_cont.congr fun x hx => by
        have hx' : ‖(x : Euc 2)‖ ≤ 1 / 2 := hx
        dsimp only [Hfun]; rw [ite_eq_left hx']
    · exact hH_out_cont.congr fun x hx => by
        by_cases hle : ‖(x : Euc 2)‖ ≤ 1 / 2
        · have heq : ‖(x : Euc 2)‖ = 1 / 2 := le_antisymm hle hx
          dsimp only [Hfun]; rw [ite_eq_left hle]
          exact hseam x heq
        · dsimp only [Hfun]; rw [ite_eq_right hle]
  let H : C(ClosedD2, M) := ⟨Hfun, hHfun_cont⟩
  have hH_range : Set.range H ⊆ T.chart.imgBall ∪ Set.range g'.core := by
    rintro _ ⟨x, rfl⟩
    by_cases hle : ‖(x : Euc 2)‖ ≤ 1 / 2
    · right
      change (if ‖(x : Euc 2)‖ ≤ 1 / 2 then H_in x else H_out x) ∈ Set.range g'.core
      rw [ite_eq_left hle]
      exact ⟨_, rfl⟩
    · left
      change (if ‖(x : Euc 2)‖ ≤ 1 / 2 then H_in x else H_out x) ∈ T.chart.imgBall
      rw [ite_eq_right hle]
      have hxout : x ∈ A_out := le_of_not_ge hle
      exact T.chart.scaledEmbed_subset_imgBall h1le ⟨homotPt x, hhomot_ball x hxout, rfl⟩
  refine ⟨H, ?_, hH_range, ?_, ?_⟩
  · -- `∀ z : BoundaryS1, H (boundaryS1ToD2 z) = γ z`
    intro z
    have hz1 : ‖(z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hz0 : (z : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz1; exact zero_ne_one hz1
    have hnot : ¬ ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 1 / 2 := by
      change ¬ ‖(z : Euc 2)‖ ≤ 1 / 2; linarith
    change (if ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 1 / 2 then H_in _ else H_out _) = γ z
    rw [ite_eq_right hnot]
    have hu : uDir (boundaryS1ToD2 z) = z := by
      ext1
      have hzb : ((boundaryS1ToD2 z : ClosedD2) : Euc 2) ≠ 0 := hz0
      change (if h : ((boundaryS1ToD2 z : ClosedD2) : Euc 2) = 0 then z_ref.1
        else ‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖⁻¹ • ((boundaryS1ToD2 z : ClosedD2) : Euc 2)) = (z : Euc 2)
      rw [dite_eq_right hzb]
      change ‖(z : Euc 2)‖⁻¹ • (z : Euc 2) = (z : Euc 2)
      rw [hz1, inv_one, one_smul]
    have ht0 : 2 - 2 * ‖(boundaryS1ToD2 z : Euc 2)‖ = 0 := by
      change 2 - 2 * ‖(z : Euc 2)‖ = 0; linarith
    change T.chart.scaledEmbed ((1 - (2 - 2 * ‖(boundaryS1ToD2 z : Euc 2)‖)) •
        γChart (uDir (boundaryS1ToD2 z)) +
      (2 - 2 * ‖(boundaryS1ToD2 z : Euc 2)‖) •
        euc2ProdToEuc4 (a, r₀ • (φ (uDir (boundaryS1ToD2 z)) : Euc 2))) = γ z
    rw [ht0, hu, sub_zero, one_smul, zero_smul, add_zero, hγChart_eq z]
  · -- `Disjoint (Set.range H) (K ∪ ⋃ j, Set.range (F' j).core)`
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ hmem
    by_cases hle : ‖(x : Euc 2)‖ ≤ 1 / 2
    · change (if ‖(x : Euc 2)‖ ≤ 1 / 2 then H_in x else H_out x) ∈ _ at hmem
      rw [ite_eq_left hle] at hmem
      rcases hmem with hK | hF
      · exact Set.disjoint_left.mp (g'.disjoint_K.mono_left g'.range_core_subset) ⟨_, rfl⟩ hK
      · exact puncturedSphereCap_avoids_pole x₀ hR _ (hunique _ hF)
    · change (if ‖(x : Euc 2)‖ ≤ 1 / 2 then H_in x else H_out x) ∈ _ at hmem
      rw [ite_eq_right hle] at hmem
      have hxout : x ∈ A_out := le_of_not_ge hle
      have hwb : homotPt x ∈ Metric.closedBall (0 : Euc4) 1 := hhomot_ball x hxout
      rcases hmem with hK | hF
      · exact Set.disjoint_left.mp T.chart.disjoint_K
          (T.chart.scaledEmbed_subset_imgBall h1le ⟨homotPt x, hwb, rfl⟩) hK
      · have hA_img : H_out x ∈ T.chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1) :=
          hchart_excl ⟨hF, ⟨homotPt x, hwb, rfl⟩⟩
        rcases hA_img with ⟨w, ⟨hwA, hwB⟩, hweq⟩
        have hEq : homotPt x = w := T.chart.scaledEmbed_injOn h1le hwb hwB hweq.symm
        exact hhomot_notA x hxout (hEq ▸ hwA)
  · -- `HasControlDiameter r η (Set.range H)` via exact 2-step chain through `p`!
    have hp_chart : p ∈ T.chart.imgBall := T.center_mem_imgBall
    have hp_dual : p ∈ Set.range g'.core := ⟨x₀, hp⟩
    have hhop : ∀ y ∈ Set.range H, dist (r y) (r p) < δ (r y) ∧ dist (r p) (r y) < δ (r p) := by
      intro y hy
      rcases hH_range hy with hyC | hyG
      · exact ⟨T.imgBall_small y hyC p hp_chart, T.imgBall_small p hp_chart y hyC⟩
      · exact ⟨hg'_small y hyG p hp_dual, hg'_small p hp_dual y hyG⟩
    refine hasControlDiameter_of_chain (N := 2) (by omega) fun x hx y hy => ?_
    refine ⟨![x, p, y], rfl, rfl, fun k => ?_⟩
    fin_cases k
    · exact (hhop x hx).1
    · exact (hhop y hy).2

/-! ### 1.3 Geometrically Dual Sphere System & `meridional_delta_one_connected_reduction` -/

/-- A system of geometrically dual framed 2-spheres `G' i` for modified discs `F' i` at control
scale `δ`, recording each unique transverse intersection `p_i = (G' i).core (x₀ i)`, its controlled
`SmoothTransverseChart`, local chart exclusivity, and meridian latitude matching. -/
structure GeometricDualSystem
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → HalfLine) (δ : ControlRadius) (K : Set M) {ι : Type}
    (b : ι → FramedDiskBoundary M K) (F' : ∀ i : ι, CInfFramedDisc (b i)) where
  dual : ι → CInfFramedSphere M K
  dual_small : ∀ i, HasControlDiameter r δ (Set.range (dual i).framing)
  pole : ι → SphereS2
  hitPt : ι → M
  hitPt_eq_dual : ∀ i, (dual i).core (pole i) = hitPt i
  hitPt_mem_disc : ∀ i, hitPt i ∈ Set.range (F' i).core
  chart : ∀ i, SmoothTransverseChart r δ K
    (Set.range (F' i).core) (Set.range (dual i).core) (hitPt i)
  chart_excl : ∀ i, (⋃ j : ι, Set.range (F' j).core) ∩
    ((chart i).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1) ⊆
    (chart i).chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1)
  unique_inter : ∀ i (x : SphereS2),
    (dual i).core x ∈ (⋃ j : ι, Set.range (F' j).core) → x = pole i
  latR : ι → ℝ
  latR_pos : ∀ i, 0 < latR i
  merCenter : ι → Euc 2
  merRad : ι → ℝ
  merRad_pos : ∀ i, 0 < merRad i
  mer_in_ball : ∀ i, ‖merCenter i‖ ^ 2 + (merRad i) ^ 2 ≤ 1
  meridian_match : ∀ i (z : BoundaryS1),
    (dual i).core (puncturedSphereCap (pole i) (latR_pos i) (boundaryS1ToD2 z)) =
      (chart i).chart.scaledEmbed (euc2ProdToEuc4 (merCenter i, merRad i • (z : Euc 2)))

/-- **General Surgical Disc Replacement via Punctured Geometric Dual Spheres**:
Given ANY continuous disc `D : C(ClosedD2, M)` of `< δ₁`-diameter (`δ₁ = chainControlRadius η 5 _`),
a subset `S_avoid ⊆ ClosedD2` (for instance `Set.univ` in Part 1, or `{x | x.1 ∈ OpenD2}` in Part 2),
and finitely many pairwise disjoint closed interior discs `Metric.closedBall (u k) (ρ k) ⊆ OpenD2`
(`k : Fin m`) outside whose open interiors `D` maps `S_avoid` into `M \ (K ∪ ⋃ j, Set.range (F' j).core)`
and on whose boundaries `D` lies inside the punctured transverse chart `(GD.chart (hitIdx k))`,
surgically replaces `D` on every `Metric.closedBall (u k) (ρ k)` with the punctured dual null-homotopy
from `pi1_negligible_meridian_of_geometric_dual`, producing `D' : C(ClosedD2, M)` with:
1. `∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)`,
2. `Disjoint (D' '' S_avoid) (K ∪ ⋃ j : ι, Set.range (F' j).core)`,
3. `Set.range D' ⊆ Set.range D ∪ ⋃ k : Fin m, (GD.chart (hitIdx k)).chart.imgBall ∪ Set.range (GD.dual (hitIdx k)).core`,
4. **`HasControlDiameter r η (Set.range D')`**! -/
theorem surgical_disc_replacement_via_duals
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {η : ControlRadius} {K : Set M} {ι : Type}
    {b : ι → FramedDiskBoundary M K}
    (F' : ∀ j : ι, CInfFramedDisc (b j))
    (GD : GeometricDualSystem r (chainControlRadius η 5 (by omega)) K b F')
    (D : C(ClosedD2, M))
    (hD_small : HasControlDiameter r (chainControlRadius η 5 (by omega)) (Set.range D))
    (S_avoid : Set ClosedD2)
    {m : ℕ} (hitIdx : Fin m → ι)
    (u : Fin m → Euc 2) (ρ : Fin m → ℝ) (hρ : ∀ k, 0 < ρ k)
    (hB_in_open : ∀ k, Metric.closedBall (u k) (ρ k) ⊆ OpenD2)
    (hB_pw : Pairwise (fun k₁ k₂ => Disjoint (Metric.closedBall (u k₁) (ρ k₁)) (Metric.closedBall (u k₂) (ρ k₂))))
    (hD_out : ∀ x ∈ S_avoid, (∀ k : Fin m, (x : Euc 2) ∉ Metric.ball (u k) (ρ k)) →
      D x ∉ K ∪ ⋃ j : ι, Set.range (F' j).core)
    (hD_bdy : ∀ (k : Fin m) (z : BoundaryS1),
      let pt : ClosedD2 := ⟨u k + ρ k • (z : Euc 2),
        Metric.ball_subset_closedBall (hB_in_open k (by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (hρ k), norm_eq_one_of_boundaryS1, mul_one]))⟩
      D pt ∈ (GD.chart (hitIdx k)).chart.scaledEmbed ''
        {y : Euc4 | y ∈ Metric.closedBall (0 : Euc4) 1 ∧ y ∉ DiffTop.PlaneA}) :
    ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
      Disjoint (D' '' S_avoid) (K ∪ ⋃ j : ι, Set.range (F' j).core) ∧
      Set.range D' ⊆ Set.range D ∪
        ⋃ k : Fin m, (GD.chart (hitIdx k)).chart.imgBall ∪ Set.range (GD.dual (hitIdx k)).core ∧
      HasControlDiameter r η (Set.range D') := by
  classical
  let δ₁ := chainControlRadius η 5 (by omega)
  -- Create a generous auxiliary target `η_aux` with `δ₁ ≤ chainControlRadius η_aux 2 _` so
  -- `pi1_negligible_meridian_of_geometric_dual` applies cleanly at each ball `k : Fin m`.
  let η_aux : ControlRadius :=
    ⟨fun t => 16 * δ₁ t, continuous_const.mul δ₁.continuous_toFun, fun t => by linarith [δ₁.pos t]⟩
  have hδ₁_le_aux : ∀ t : HalfLine, δ₁ t ≤ chainControlRadius η_aux 2 (by omega) t := by
    intro t
    unfold chainControlRadius lipschitzControlRadius infConvFun
    refine le_ciInf fun z => ?_
    change δ₁ t ≤ η_aux z / (4 * (2 : ℝ)) + (1 / (4 * (2 : ℝ))) * dist t z
    have hlip := chainControlRadius_lipschitz η (N := 5) (by omega) t z
    have h1 : (1 / (4 * (5 : ℝ))) * dist t z ≤ (1 / (4 * (2 : ℝ))) * dist t z :=
      mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg
    have h2 : δ₁ t - δ₁ z ≤ (1 / (4 * (5 : ℝ))) * dist t z := (abs_le.mp hlip).2
    have h3 : η_aux z / (4 * (2 : ℝ)) = 2 * δ₁ z := by
      change 16 * δ₁ z / (4 * (2 : ℝ)) = 2 * δ₁ z; ring
    rw [h3]
    linarith [δ₁.pos z]
  -- Step 1: Apply `pi1_negligible_meridian_of_geometric_dual` on the boundary circle of EVERY ball `B_k`!
  have hfill : ∀ k : Fin m,
      ∃ H : C(ClosedD2, M),
        (∀ z : BoundaryS1, H (boundaryS1ToD2 z) =
          D ⟨u k + ρ k • (z : Euc 2),
            Metric.ball_subset_closedBall (hB_in_open k (by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_eq_abs, abs_of_pos (hρ k), norm_eq_one_of_boundaryS1, mul_one]))⟩) ∧
        Set.range H ⊆ (GD.chart (hitIdx k)).chart.imgBall ∪ Set.range (GD.dual (hitIdx k)).core ∧
        Disjoint (Set.range H) (K ∪ ⋃ j : ι, Set.range (F' j).core) := by
    intro k
    let γk : C(BoundaryS1, M) :=
      ⟨fun z => D ⟨u k + ρ k • (z : Euc 2),
        Metric.ball_subset_closedBall (hB_in_open k (by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (hρ k), norm_eq_one_of_boundaryS1, mul_one]))⟩,
        D.continuous.comp ((continuous_const.add (continuous_subtype_val.const_smul (ρ k))).subtype_mk _)⟩
    let Tk : SmoothTransverseChart r (chainControlRadius η_aux 2 (by omega)) K
        (Set.range (F' (hitIdx k)).core) (Set.range (GD.dual (hitIdx k)).core) (GD.hitPt (hitIdx k)) :=
      { chart := (GD.chart (hitIdx k)).chart
        center_eq := (GD.chart (hitIdx k)).center_eq
        scale_four := (GD.chart (hitIdx k)).scale_four
        imgBall_small := hasControlDiameter_mono_radius hδ₁_le_aux (GD.chart (hitIdx k)).imgBall_small
        planeA_subset := (GD.chart (hitIdx k)).planeA_subset
        planeB_subset := (GD.chart (hitIdx k)).planeB_subset }
    obtain ⟨H, hHbdy, hHran, hHdisj, _⟩ :=
      pi1_negligible_meridian_of_geometric_dual F' (hitIdx k) (GD.dual (hitIdx k))
        (GD.pole (hitIdx k)) (GD.hitPt_eq_dual (hitIdx k)) Tk
        (hasControlDiameter_mono_radius hδ₁_le_aux
          ((GD.dual_small (hitIdx k)).mono (GD.dual (hitIdx k)).range_core_subset))
        (GD.chart_excl (hitIdx k)) (GD.unique_inter (hitIdx k))
        (GD.latR_pos (hitIdx k)) (GD.merCenter (hitIdx k)) (GD.merRad_pos (hitIdx k))
        (GD.mer_in_ball (hitIdx k)) (GD.meridian_match (hitIdx k)) γk (hD_bdy k)
    exact ⟨H, hHbdy, hHran, hHdisj⟩
  choose H hH_bdy hH_ran hH_disj using hfill
  -- Step 2: Paste `D` on `A_out` with `H k` on each closed ball `A_k`.
  let A_k : Fin m → Set ClosedD2 := fun k => {x : ClosedD2 | (x : Euc 2) ∈ Metric.closedBall (u k) (ρ k)}
  let A_out : Set ClosedD2 := (⋃ k : Fin m, {x : ClosedD2 | (x : Euc 2) ∈ Metric.ball (u k) (ρ k)})ᶜ
  have hA_k_cl : ∀ k, IsClosed (A_k k) := fun k => isClosed_closedBall.preimage continuous_subtype_val
  have hA_out_cl : IsClosed A_out :=
    (isOpen_iUnion fun k => Metric.isOpen_ball.preimage continuous_subtype_val).isClosed_compl
  let rescalePt : ∀ k : Fin m, ClosedD2 → ClosedD2 := fun k x =>
    ⟨if h : x ∈ A_k k then (ρ k)⁻¹ • ((x : Euc 2) - u k) else 0, by
      by_cases h : x ∈ A_k k
      · rw [dite_eq_left h, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (hρ k)]
        have hx : ‖(x : Euc 2) - u k‖ ≤ ρ k := by simpa [A_k, Metric.mem_closedBall, dist_eq_norm] using h
        rw [inv_mul_le_iff₀ (hρ k), mul_one]; exact hx
      · rw [dite_eq_right h]; exact mem_closedBall_self zero_le_one⟩
  let g_k : Fin m → ClosedD2 → M := fun k x => H k (rescalePt k x)
  have hg_k_cont : ∀ k, ContinuousOn (g_k k) (A_k k) := by
    intro k
    have hr_cont : ContinuousOn (rescalePt k) (A_k k) := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      exact ((continuous_subtype_val.sub continuous_const).const_smul (ρ k)⁻¹).continuousOn.congr
        fun x hx => by
          change (if h : x ∈ A_k k then (ρ k)⁻¹ • ((x : Euc 2) - u k) else 0) =
            (ρ k)⁻¹ • ((x : Euc 2) - u k)
          rw [dite_eq_left hx]
    exact (H k).continuous.comp_continuousOn hr_cont
  let D'fun : ClosedD2 → M := fun x =>
    if h : ∃ k : Fin m, x ∈ A_k k then g_k h.choose x else D x
  have hD'_on_Ak : ∀ (k : Fin m) (x : ClosedD2), x ∈ A_k k → D'fun x = g_k k x := by
    intro k x hx
    have hex : ∃ k' : Fin m, x ∈ A_k k' := ⟨k, hx⟩
    dsimp only [D'fun]
    rw [dite_eq_left hex]
    have huniq : hex.choose = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hB_pw hne) hex.choose_spec hx
    rw [huniq]
  have hD'_on_out : ∀ x ∈ A_out, D'fun x = D x := by
    intro x hx
    by_cases hex : ∃ k : Fin m, x ∈ A_k k
    · rcases hex with ⟨k, hxk⟩
      rw [hD'_on_Ak k x hxk]
      have hnot_ball : (x : Euc 2) ∉ Metric.ball (u k) (ρ k) := fun hb =>
        hx (mem_iUnion.mpr ⟨k, hb⟩)
      have hdist_eq : ‖(x : Euc 2) - u k‖ = ρ k := by
        have hle : ‖(x : Euc 2) - u k‖ ≤ ρ k := by simpa [A_k, Metric.mem_closedBall, dist_eq_norm] using hxk
        have hge : ρ k ≤ ‖(x : Euc 2) - u k‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hnot_ball
        exact le_antisymm hle hge
      let z : BoundaryS1 := ⟨(ρ k)⁻¹ • ((x : Euc 2) - u k), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (hρ k), hdist_eq, inv_mul_cancel₀ (hρ k).ne']⟩
      have hres : rescalePt k x = boundaryS1ToD2 z := by
        ext1
        change (if h : x ∈ A_k k then (ρ k)⁻¹ • ((x : Euc 2) - u k) else 0) =
          (ρ k)⁻¹ • ((x : Euc 2) - u k)
        rw [dite_eq_left hxk]
      have hpt : (⟨u k + ρ k • (z : Euc 2),
          Metric.ball_subset_closedBall (hB_in_open k (by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos (hρ k), norm_eq_one_of_boundaryS1, mul_one]))⟩ : ClosedD2) = x := by
        ext1
        change u k + ρ k • ((ρ k)⁻¹ • ((x : Euc 2) - u k)) = (x : Euc 2)
        rw [smul_smul, mul_inv_cancel₀ (hρ k).ne', one_smul, add_sub_cancel]
      change H k (rescalePt k x) = D x
      rw [hres, hH_bdy k z, hpt]
    · dsimp only [D'fun]; rw [dite_eq_right hex]
  have hD'_cont : Continuous D'fun := by
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre : D'fun ⁻¹' C = (A_out ∩ D ⁻¹' C) ∪ ⋃ k : Fin m, (A_k k ∩ g_k k ⁻¹' C) := by
      ext x
      constructor
      · intro hxC
        by_cases hex : ∃ k : Fin m, x ∈ A_k k
        · rcases hex with ⟨k, hxk⟩
          right
          refine mem_iUnion.mpr ⟨k, hxk, ?_⟩
          change g_k k x ∈ C
          rw [← hD'_on_Ak k x hxk]; exact hxC
        · left
          have hxout : x ∈ A_out := by
            intro hmem
            rcases mem_iUnion.mp hmem with ⟨k, hbk⟩
            have hbk' : (x : Euc 2) ∈ Metric.ball (u k) (ρ k) := hbk
            have hcl : (x : Euc 2) ∈ Metric.closedBall (u k) (ρ k) :=
              Metric.ball_subset_closedBall hbk'
            exact hex ⟨k, hcl⟩
          refine ⟨hxout, ?_⟩
          change D x ∈ C
          rw [← hD'_on_out x hxout]; exact hxC
      · rintro (⟨hxout, hxC⟩ | hxU)
        · change D'fun x ∈ C; rw [hD'_on_out x hxout]; exact hxC
        · rcases mem_iUnion.mp hxU with ⟨k, hxk, hxC⟩
          change D'fun x ∈ C; rw [hD'_on_Ak k x hxk]; exact hxC
    rw [hpre]
    refine (hA_out_cl.inter (hC.preimage D.continuous)).union (isClosed_iUnion_of_finite fun k => ?_)
    exact (hg_k_cont k).preimage_isClosed_of_isClosed (hA_k_cl k) hC
  let D' : C(ClosedD2, M) := ⟨D'fun, hD'_cont⟩
  have hD'_ran : Set.range D' ⊆ Set.range D ∪
      ⋃ k : Fin m, (GD.chart (hitIdx k)).chart.imgBall ∪ Set.range (GD.dual (hitIdx k)).core := by
    rintro _ ⟨x, rfl⟩
    by_cases hex : ∃ k : Fin m, x ∈ A_k k
    · rcases hex with ⟨k, hxk⟩
      right
      refine mem_iUnion.mpr ⟨k, ?_⟩
      change D'fun x ∈ _
      rw [hD'_on_Ak k x hxk]
      exact hH_ran k ⟨rescalePt k x, rfl⟩
    · left
      change D'fun x ∈ Set.range D
      dsimp only [D'fun]; rw [dite_eq_right hex]
      exact ⟨x, rfl⟩
  -- 2-step `< δ₁` hop from every `y ∈ Set.range D'` to `Set.range D`!
  have h2hop : ∀ y ∈ Set.range D', ∃ b a : M, a ∈ Set.range D ∧
      dist (r y) (r b) < δ₁ (r y) ∧ dist (r b) (r y) < δ₁ (r b) ∧
      dist (r b) (r a) < δ₁ (r b) ∧ dist (r a) (r b) < δ₁ (r a) := by
    intro y hy
    rcases hD'_ran hy with hyD | hyU
    · exact ⟨y, y, hyD,
        by rw [dist_self]; exact δ₁.pos _, by rw [dist_self]; exact δ₁.pos _,
        by rw [dist_self]; exact δ₁.pos _, by rw [dist_self]; exact δ₁.pos _⟩
    · rcases mem_iUnion.mp hyU with ⟨k, hyk⟩
      let z0 : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
      let pt : ClosedD2 := ⟨u k + ρ k • (z0 : Euc 2),
        Metric.ball_subset_closedBall (hB_in_open k (by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (hρ k), norm_eq_one_of_boundaryS1, mul_one]))⟩
      have hDpt_chart : D pt ∈ (GD.chart (hitIdx k)).chart.imgBall := by
        rcases hD_bdy k z0 with ⟨w, hw, hweq⟩
        have h1le : 1 * (GD.chart (hitIdx k)).chart.scale ≤ (GD.chart (hitIdx k)).chart.radius := by
          linarith [(GD.chart (hitIdx k)).scale_four, (GD.chart (hitIdx k)).chart.scale_pos]
        exact (GD.chart (hitIdx k)).chart.scaledEmbed_subset_imgBall h1le ⟨w, hw.1, hweq⟩
      have hpk_chart : GD.hitPt (hitIdx k) ∈ (GD.chart (hitIdx k)).chart.imgBall :=
        (GD.chart (hitIdx k)).center_mem_imgBall
      have hpk_dual : GD.hitPt (hitIdx k) ∈ Set.range (GD.dual (hitIdx k)).core :=
        ⟨GD.pole (hitIdx k), GD.hitPt_eq_dual (hitIdx k)⟩
      rcases hyk with hyC | hyG
      · exact ⟨D pt, D pt, ⟨pt, rfl⟩,
          (GD.chart (hitIdx k)).imgBall_small y hyC (D pt) hDpt_chart,
          (GD.chart (hitIdx k)).imgBall_small (D pt) hDpt_chart y hyC,
          by rw [dist_self]; exact δ₁.pos _, by rw [dist_self]; exact δ₁.pos _⟩
      · have hg_small : HasControlDiameter r δ₁ (Set.range (GD.dual (hitIdx k)).core) :=
          (GD.dual_small (hitIdx k)).mono (GD.dual (hitIdx k)).range_core_subset
        exact ⟨GD.hitPt (hitIdx k), D pt, ⟨pt, rfl⟩,
          hg_small y hyG (GD.hitPt (hitIdx k)) hpk_dual,
          hg_small (GD.hitPt (hitIdx k)) hpk_dual y hyG,
          (GD.chart (hitIdx k)).imgBall_small (GD.hitPt (hitIdx k)) hpk_chart (D pt) hDpt_chart,
          (GD.chart (hitIdx k)).imgBall_small (D pt) hDpt_chart (GD.hitPt (hitIdx k)) hpk_chart⟩
  refine ⟨D', ?_, ?_, hD'_ran, ?_⟩
  · -- Boundary agreement: every `B_k ⊆ OpenD2`, so `BoundaryS1 ⊆ A_out`!
    intro z
    have hz_out : boundaryS1ToD2 z ∈ A_out := by
      intro hmem
      rcases mem_iUnion.mp hmem with ⟨k, hbk⟩
      have hbk' : (z : Euc 2) ∈ Metric.ball (u k) (ρ k) := hbk
      have hin : (z : Euc 2) ∈ OpenD2 := hB_in_open k (Metric.ball_subset_closedBall hbk')
      have hlt : ‖(z : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hin
      have heq : ‖(z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
      linarith
    exact hD'_on_out (boundaryS1ToD2 z) hz_out
  · -- Disjointness of `D' '' S_avoid` from `K ∪ ⋃ j, Set.range (F' j).core`!
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxS, rfl⟩ hmem
    by_cases hex : ∃ k : Fin m, x ∈ A_k k
    · rcases hex with ⟨k, hxk⟩
      change D'fun x ∈ _ at hmem
      rw [hD'_on_Ak k x hxk] at hmem
      exact Set.disjoint_left.mp (hH_disj k) ⟨rescalePt k x, rfl⟩ hmem
    · have hnot_ball : ∀ k : Fin m, (x : Euc 2) ∉ Metric.ball (u k) (ρ k) := fun k hb => by
        have hcl : (x : Euc 2) ∈ Metric.closedBall (u k) (ρ k) :=
          Metric.ball_subset_closedBall hb
        exact hex ⟨k, hcl⟩
      change D'fun x ∈ _ at hmem
      dsimp only [D'fun] at hmem
      rw [dite_eq_right hex] at hmem
      exact hD_out x hxS hnot_ball hmem
  · -- `HasControlDiameter r η (Set.range D')` via exact 5-step chain!
    refine hasControlDiameter_of_chain (N := 5) (by omega) fun x hx y hy => ?_
    obtain ⟨bx, ax, hax, hxbx, _, hbxax, _⟩ := h2hop x hx
    obtain ⟨by_, ay, hay, _, hbyy, _, hayby⟩ := h2hop y hy
    refine ⟨![x, bx, ax, ay, by_, y], rfl, rfl, fun k => ?_⟩
    fin_cases k
    · exact hxbx
    · exact hbxax
    · exact hD_small ax hax ay hay
    · exact hayby
    · exact hbyy

/-- **Controlled `π₁`-Negligibility Reduction (`meridional_delta_one_connected_reduction`)**
(BKKPR Prop. 16.1(3)–(4)):
Given `η : ControlRadius`, `δ₁ := chainControlRadius η 5 (by omega)`, modified discs `F'`, a
geometrically dual sphere system `GD : GeometricDualSystem r δ₁ K b F'`, and ANY `< δ₁`-controlled
loop `γ : C(BoundaryS1, M)` with a `< δ₁`-controlled spanning disc `D : C(ClosedD2, M)` (from
`IsDeltaOneConnected r δ₁`) avoiding `K` and intersecting `⋃ F'` transversely inside finitely many
small interior discs `Metric.closedBall (u k) (ρ k) ⊆ OpenD2`, tubing each intersection into the
punctured dual sphere `GD.dual (hitIdx k)` produces an explicit `< η`-controlled null-homotopy
`D' : C(ClosedD2, M)` of `γ` lying **COMPLETELY INSIDE `M \ (K ∪ ⋃ j, Set.range (F' j).core)`**! -/
theorem meridional_delta_one_connected_reduction
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {η : ControlRadius} {K : Set M} {ι : Type}
    {b : ι → FramedDiskBoundary M K}
    (F' : ∀ j : ι, CInfFramedDisc (b j))
    (GD : GeometricDualSystem r (chainControlRadius η 5 (by omega)) K b F')
    (γ : C(BoundaryS1, M))
    (D : C(ClosedD2, M))
    (hD_bdy : ∀ z : BoundaryS1, D (boundaryS1ToD2 z) = γ z)
    (hD_small : HasControlDiameter r (chainControlRadius η 5 (by omega)) (Set.range D))
    {m : ℕ} (hitIdx : Fin m → ι)
    (u : Fin m → Euc 2) (ρ : Fin m → ℝ) (hρ : ∀ k, 0 < ρ k)
    (hB_in_open : ∀ k, Metric.closedBall (u k) (ρ k) ⊆ OpenD2)
    (hB_pw : Pairwise (fun k₁ k₂ => Disjoint (Metric.closedBall (u k₁) (ρ k₁)) (Metric.closedBall (u k₂) (ρ k₂))))
    (hD_out : ∀ x : ClosedD2, (∀ k : Fin m, (x : Euc 2) ∉ Metric.ball (u k) (ρ k)) →
      D x ∉ K ∪ ⋃ j : ι, Set.range (F' j).core)
    (hD_bdy_chart : ∀ (k : Fin m) (z : BoundaryS1),
      let pt : ClosedD2 := ⟨u k + ρ k • (z : Euc 2),
        Metric.ball_subset_closedBall (hB_in_open k (by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (hρ k), norm_eq_one_of_boundaryS1, mul_one]))⟩
      D pt ∈ (GD.chart (hitIdx k)).chart.scaledEmbed ''
        {y : Euc4 | y ∈ Metric.closedBall (0 : Euc4) 1 ∧ y ∉ DiffTop.PlaneA}) :
    ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = γ z) ∧
      Disjoint (Set.range D') (K ∪ ⋃ j : ι, Set.range (F' j).core) ∧
      HasControlDiameter r η (Set.range D') := by
  obtain ⟨D', hD'_bdy, hD'_disj, _, hD'_small⟩ :=
    surgical_disc_replacement_via_duals F' GD D hD_small Set.univ
      hitIdx u ρ hρ hB_in_open hB_pw (fun x _ h => hD_out x h) hD_bdy_chart
  refine ⟨D', fun z => (hD'_bdy z).trans (hD_bdy z), ?_, hD'_small⟩
  rwa [Set.image_univ] at hD'_disj

/-- Direct `IsDeltaOneConnected` corollary: given `IsDeltaOneConnected r δ₁` plus transverse
position of the spanning disc relative to `⋃ F'`, produces a `< η`-controlled null-homotopy of `γ`
strictly inside `M \ (K ∪ ⋃ j, Set.range (F' j).core)`. -/
theorem meridional_delta_one_connected_of_isDeltaOneConnected
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {η : ControlRadius} {K : Set M} {ι : Type}
    {b : ι → FramedDiskBoundary M K}
    (F' : ∀ j : ι, CInfFramedDisc (b j))
    (GD : GeometricDualSystem r (chainControlRadius η 5 (by omega)) K b F')
    (hconn : IsDeltaOneConnected r (chainControlRadius η 5 (by omega)))
    (γ : C(BoundaryS1, M))
    (hγ_small : HasControlDiameter r (chainControlRadius η 5 (by omega)) (Set.range γ))
    -- Transverse position of the `< δ₁` spanning disc relative to `K ∪ ⋃ F'`:
    (hTrans : ∀ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = γ z) →
      HasControlDiameter r (chainControlRadius η 5 (by omega)) (Set.range D) →
      ∃ (D₀ : C(ClosedD2, M)) (m : ℕ) (hitIdx : Fin m → ι) (u : Fin m → Euc 2) (ρ : Fin m → ℝ)
        (hρ : ∀ k, 0 < ρ k) (hB_in_open : ∀ k, Metric.closedBall (u k) (ρ k) ⊆ OpenD2),
        (∀ z : BoundaryS1, D₀ (boundaryS1ToD2 z) = γ z) ∧
        HasControlDiameter r (chainControlRadius η 5 (by omega)) (Set.range D₀) ∧
        Pairwise (fun k₁ k₂ => Disjoint (Metric.closedBall (u k₁) (ρ k₁)) (Metric.closedBall (u k₂) (ρ k₂))) ∧
        (∀ x : ClosedD2, (∀ k : Fin m, (x : Euc 2) ∉ Metric.ball (u k) (ρ k)) →
          D₀ x ∉ K ∪ ⋃ j : ι, Set.range (F' j).core) ∧
        (∀ (k : Fin m) (z : BoundaryS1),
          let pt : ClosedD2 := ⟨u k + ρ k • (z : Euc 2),
            Metric.ball_subset_closedBall (hB_in_open k (by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_eq_abs, abs_of_pos (hρ k), norm_eq_one_of_boundaryS1, mul_one]))⟩
          D₀ pt ∈ (GD.chart (hitIdx k)).chart.scaledEmbed ''
            {y : Euc4 | y ∈ Metric.closedBall (0 : Euc4) 1 ∧ y ∉ DiffTop.PlaneA})) :
    ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = γ z) ∧
      Disjoint (Set.range D') (K ∪ ⋃ j : ι, Set.range (F' j).core) ∧
      HasControlDiameter r η (Set.range D') := by
  obtain ⟨D, hD_bdy, hD_small⟩ := hconn γ hγ_small
  obtain ⟨D₀, m, hitIdx, u, ρ, hρ, hB_in_open, hD₀_bdy, hD₀_small, hpw, hout, hbdy⟩ :=
    hTrans D hD_bdy hD_small
  exact meridional_delta_one_connected_reduction F' GD γ D₀ hD₀_bdy hD₀_small
    hitIdx u ρ hρ hB_in_open hpw hout hbdy

end GeometricCassonAndPi1Negligibility

/-! ## Part 2 — Controlled Whitney Circles on Smooth 4D Immersed Discs & Spanning Discs Tubed Off `F'` -/

section ControlledWhitneyCirclesAndTubing

/-! ### 2.1 Disjoint Embedded Arcs in `OpenD2` Avoiding Finite Double-Point Loci -/

/-- **Disjoint Embedded Arcs in `OpenD2` Avoiding a Finite Obstruction Set**:
Given 4 pairwise distinct points `a₁, b₁, a₂, b₂ ∈ OpenD2` and a finite obstruction set
`B ⊆ Euc 2` avoiding `{a₁, b₁, a₂, b₂}`, constructs two continuous embedded arcs
`α₁, α₂ : C(unitInterval, Euc 2)` inside `OpenD2 \ B` with `α₁ 0 = a₁`, `α₁ 1 = b₁`,
`α₂ 0 = a₂`, `α₂ 1 = b₂`, whose ENTIRE images `Set.range α₁` and `Set.range α₂` are
**COMPLETELY DISJOINT**! -/
theorem exists_disjoint_arcs_in_openD2_avoiding_finite
    {a₁ b₁ a₂ b₂ : Euc 2}
    (ha₁ : a₁ ∈ OpenD2) (hb₁ : b₁ ∈ OpenD2)
    (ha₂ : a₂ ∈ OpenD2) (hb₂ : b₂ ∈ OpenD2)
    (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂)
    (h12a : a₁ ≠ a₂) (h12b : a₁ ≠ b₂) (h21a : b₁ ≠ a₂) (h21b : b₁ ≠ b₂)
    {B : Set (Euc 2)} (hB : B.Finite)
    (ha₁B : a₁ ∉ B) (hb₁B : b₁ ∉ B) (ha₂B : a₂ ∉ B) (hb₂B : b₂ ∉ B) :
    ∃ (α₁ α₂ : C(unitInterval, Euc 2)),
      Topology.IsEmbedding α₁ ∧
      Topology.IsEmbedding α₂ ∧
      α₁ 0 = a₁ ∧ α₁ 1 = b₁ ∧
      α₂ 0 = a₂ ∧ α₂ 1 = b₂ ∧
      (∀ t : unitInterval, α₁ t ∈ OpenD2 ∧ α₁ t ∉ B) ∧
      (∀ t : unitInterval, α₂ t ∈ OpenD2 ∧ α₂ t ∉ B) ∧
      Disjoint (Set.range α₁) (Set.range α₂) := by
  let P4 : Set (Euc 2) := {a₁, b₁, a₂, b₂}
  let allPts : Set (Euc 2) := P4 ∪ B
  have hall_fin : allPts.Finite :=
    ((((Set.finite_singleton b₂).insert a₂).insert b₁).insert a₁).union hB
  let diffs : Set (Euc 2) := (fun pq : Euc 2 × Euc 2 => pq.1 - pq.2) '' (allPts ×ˢ allPts) \ {0}
  have hdiffs_fin : diffs.Finite := ((hall_fin.prod hall_fin).image _).sdiff
  -- Parameterize directions `(1, θ)` (normalized): each nonzero `d ∈ diffs` is orthogonal to at most ONE `θ`!
  let wRaw : ℝ → Euc 2 := fun θ => DiffTop.vec2 1 θ
  have hbad_sub : ∀ d ∈ diffs, ({θ : ℝ | inner ℝ d (wRaw θ) = 0}).Subsingleton := by
    intro d hd θ₁ h1 θ₂ h2
    have hd_ne : d ≠ 0 := fun h0 => hd.2 h0
    have he1 : d 0 + d 1 * θ₁ = 0 := by
      have h1' : inner ℝ d (wRaw θ₁) = 0 := h1
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h1'
      simpa [wRaw, mul_comm] using h1'
    have he2 : d 0 + d 1 * θ₂ = 0 := by
      have h2' : inner ℝ d (wRaw θ₂) = 0 := h2
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h2'
      simpa [wRaw, mul_comm] using h2'
    have hd1_ne : d 1 ≠ 0 := by
      intro h10
      have hd0 : d 0 = 0 := by simpa [h10] using he1
      exact hd_ne (by ext i; fin_cases i <;> assumption)
    have hmul : d 1 * (θ₁ - θ₂) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hd1_ne)
  have hbad_fin : (⋃ d ∈ diffs, {θ : ℝ | inner ℝ d (wRaw θ) = 0}).Finite :=
    hdiffs_fin.biUnion fun d hd => (hbad_sub d hd).finite
  obtain ⟨θ, _, hθ_not⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  have hwRaw_ne : wRaw θ ≠ 0 := fun h0 => by
    have := congrArg (fun x : Euc 2 => x 0) h0; simp [wRaw] at this
  have hwRaw_pos : 0 < ‖wRaw θ‖ := norm_pos_iff.mpr hwRaw_ne
  let w : Euc 2 := ‖wRaw θ‖⁻¹ • wRaw θ
  let wPerp : Euc 2 := DiffTop.vec2 (-w 1) (w 0)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwRaw_pos, inv_mul_cancel₀ hwRaw_pos.ne']
  have hwPerp_norm : ‖wPerp‖ = 1 := by
    have hsq : ‖wPerp‖ ^ 2 = 1 := by
      rw [euc2_norm_sq_realization]
      have hwsq : w 0 ^ 2 + w 1 ^ 2 = 1 := by rw [← euc2_norm_sq_realization, hw_norm, one_pow]
      simp [wPerp]; linarith
    nlinarith only [hsq, norm_nonneg wPerp]
  have hww : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
  have hpp : inner ℝ wPerp wPerp = 1 := by rw [real_inner_self_eq_norm_sq, hwPerp_norm, one_pow]
  have hwp : inner ℝ w wPerp = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [wPerp]; ring
  have hpw : inner ℝ wPerp w = 0 := by rw [real_inner_comm]; exact hwp
  have honb_inner_w : ∀ s t : ℝ, inner ℝ (s • w + t • wPerp) w = s := fun s t => by
    rw [inner_add_left, inner_smul_left (x := w), inner_smul_left (x := wPerp), hww, hpw]; simp
  have honb_inner_p : ∀ s t : ℝ, inner ℝ (s • w + t • wPerp) wPerp = t := fun s t => by
    rw [inner_add_left, inner_smul_left (x := w), inner_smul_left (x := wPerp), hwp, hpp]; simp
  -- Decompose any `x : Euc 2` in the orthonormal basis `(w, wPerp)`:
  have honb_eq : ∀ x : Euc 2, inner ℝ x w • w + inner ℝ x wPerp • wPerp = x := by
    intro x
    have hwsq : w 0 ^ 2 + w 1 ^ 2 = 1 := by rw [← euc2_norm_sq_realization, hw_norm, one_pow]
    ext i
    have hxw : inner ℝ x w = x 0 * w 0 + x 1 * w 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp; ring
    have hxp : inner ℝ x wPerp = -(x 0 * w 1) + x 1 * w 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [wPerp]; ring
    fin_cases i
    · change inner ℝ x w * w 0 + inner ℝ x wPerp * (-w 1) = x 0
      rw [hxw, hxp]
      calc (x 0 * w 0 + x 1 * w 1) * w 0 + (-(x 0 * w 1) + x 1 * w 0) * -w 1
          = x 0 * (w 0 ^ 2 + w 1 ^ 2) := by ring
        _ = x 0 := by rw [hwsq, mul_one]
    · change inner ℝ x w * w 1 + inner ℝ x wPerp * w 0 = x 1
      rw [hxw, hxp]
      calc (x 0 * w 0 + x 1 * w 1) * w 1 + (-(x 0 * w 1) + x 1 * w 0) * w 0
          = x 1 * (w 0 ^ 2 + w 1 ^ 2) := by ring
        _ = x 1 := by rw [hwsq, mul_one]
  have honb_norm_sq : ∀ s t : ℝ, ‖s • w + t • wPerp‖ ^ 2 = s ^ 2 + t ^ 2 := fun s t => by
    have h1 : ‖s • w‖ = |s| := by rw [norm_smul, Real.norm_eq_abs, hw_norm, mul_one]
    have h2 : ‖t • wPerp‖ = |t| := by rw [norm_smul, Real.norm_eq_abs, hwPerp_norm, mul_one]
    rw [norm_add_sq_real, h1, h2, sq_abs, sq_abs, inner_smul_left, inner_smul_right, hwp]
    simp
  have hx_inj : ∀ p ∈ allPts, ∀ q ∈ allPts, inner ℝ p w = inner ℝ q w → p = q := by
    intro p hp q hq heq
    by_contra hne
    have hd_mem : p - q ∈ diffs :=
      ⟨⟨(p, q), ⟨hp, hq⟩, rfl⟩, sub_ne_zero.mpr hne⟩
    have hzero : inner ℝ (p - q) (wRaw θ) = 0 := by
      have h1 : inner ℝ (p - q) w = 0 := by rw [inner_sub_left, heq, sub_self]
      dsimp [w] at h1
      rw [inner_smul_right] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hwRaw_pos.ne')
    exact hθ_not (mem_iUnion₂.mpr ⟨p - q, hd_mem, hzero⟩)
  -- Pick radius `r₁ ∈ (max ‖p‖, 1)` avoiding `{‖b‖ | b ∈ B}`!
  let rMax : ℝ := max (max ‖a₁‖ ‖b₁‖) (max ‖a₂‖ ‖b₂‖)
  have hrMax_lt : rMax < 1 := by
    simp only [rMax, max_lt_iff]
    exact ⟨⟨mem_ball_zero_iff.mp ha₁, mem_ball_zero_iff.mp hb₁⟩,
      ⟨mem_ball_zero_iff.mp ha₂, mem_ball_zero_iff.mp hb₂⟩⟩
  have hBnorm_fin : ((fun b : Euc 2 => ‖b‖) '' B).Finite := hB.image _
  obtain ⟨r₁, hr₁_ioo, hr₁_notB⟩ := ((Set.Ioo_infinite hrMax_lt).sdiff hBnorm_fin).nonempty
  have hr₁_lt1 : r₁ < 1 := hr₁_ioo.2
  have ha₁_lt : ‖a₁‖ < r₁ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hr₁_ioo.1
  have hb₁_lt : ‖b₁‖ < r₁ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hr₁_ioo.1
  have ha₂_lt : ‖a₂‖ < r₁ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hr₁_ioo.1
  have hb₂_lt : ‖b₂‖ < r₁ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hr₁_ioo.1
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (norm_nonneg a₁) ha₁_lt
  -- Helper building a single 3-piece arch arc for `(a, b)` with vertical sign `σ ∈ {+1, -1}`!
  have hbuildArch : ∀ (a b : Euc 2) (σ : ℝ), (σ = 1 ∨ σ = -1) →
      a ∈ P4 → b ∈ P4 → a ≠ b → ‖a‖ < r₁ → ‖b‖ < r₁ →
      ∃ α : C(unitInterval, Euc 2),
        Topology.IsEmbedding α ∧
        α 0 = a ∧ α 1 = b ∧
        (∀ t : unitInterval, α t ∈ OpenD2) ∧
        (∀ t : unitInterval, α t ∉ B) ∧
        (∀ t : unitInterval,
          (inner ℝ (α t) w = inner ℝ a w ∧ ‖α t‖ < r₁) ∨
          (inner ℝ (α t) w = inner ℝ b w ∧ ‖α t‖ < r₁) ∨
          (‖α t‖ = r₁ ∧ 0 < σ * inner ℝ (α t) wPerp)) := by
    intro a b σ hσ haP hbP hab ha_lt hb_lt
    have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    let xa : ℝ := inner ℝ a w
    let ya : ℝ := inner ℝ a wPerp
    let xb : ℝ := inner ℝ b w
    let yb : ℝ := inner ℝ b wPerp
    have hx_ne : xa ≠ xb := fun heq => hab (hx_inj a (Or.inl haP) b (Or.inl hbP) heq)
    have ha_sq : xa ^ 2 + ya ^ 2 = ‖a‖ ^ 2 := by
      rw [← honb_norm_sq xa ya, honb_eq a]
    have hb_sq : xb ^ 2 + yb ^ 2 = ‖b‖ ^ 2 := by
      rw [← honb_norm_sq xb yb, honb_eq b]
    have hxa_lt : xa ^ 2 < r₁ ^ 2 := by
      nlinarith only [ha_sq, ha_lt, sq_nonneg ya, norm_nonneg a, hr₁_pos]
    have hxb_lt : xb ^ 2 < r₁ ^ 2 := by
      nlinarith only [hb_sq, hb_lt, sq_nonneg yb, norm_nonneg b, hr₁_pos]
    have hx_conv_lt : ∀ s ∈ Set.Icc (0 : ℝ) 1, ((1 - s) * xa + s * xb) ^ 2 < r₁ ^ 2 := by
      intro s hs
      have hxa_abs : |xa| < r₁ := by
        have hsq : |xa| ^ 2 < r₁ ^ 2 := by rwa [sq_abs]
        nlinarith only [hsq, abs_nonneg xa, hr₁_pos]
      have hxb_abs : |xb| < r₁ := by
        have hsq : |xb| ^ 2 < r₁ ^ 2 := by rwa [sq_abs]
        nlinarith only [hsq, abs_nonneg xb, hr₁_pos]
      have habs : |(1 - s) * xa + s * xb| < r₁ := by
        calc |(1 - s) * xa + s * xb|
            ≤ |(1 - s) * xa| + |s * xb| := abs_add_le _ _
          _ = (1 - s) * |xa| + s * |xb| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
          _ < (1 - s) * r₁ + s * r₁ := by
              by_cases hs0 : s = 0
              · subst hs0; simp [hxa_abs]
              · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
                have h1 : (1 - s) * |xa| ≤ (1 - s) * r₁ :=
                  mul_le_mul_of_nonneg_left hxa_abs.le (sub_nonneg.mpr hs.2)
                have h2 : s * |xb| < s * r₁ := mul_lt_mul_of_pos_left hxb_abs hs_pos
                linarith only [h1, h2]
          _ = r₁ := by ring
      rw [← sq_abs]; nlinarith only [habs, abs_nonneg ((1 - s) * xa + s * xb), hr₁_pos]
    let yaTop : ℝ := σ * Real.sqrt (r₁ ^ 2 - xa ^ 2)
    let ybTop : ℝ := σ * Real.sqrt (r₁ ^ 2 - xb ^ 2)
    have hya_lt_rad : |ya| < Real.sqrt (r₁ ^ 2 - xa ^ 2) := by
      have h1 : |ya| ^ 2 < Real.sqrt (r₁ ^ 2 - xa ^ 2) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (by linarith only [hxa_lt])]
        nlinarith only [ha_sq, ha_lt, norm_nonneg a, hr₁_pos]
      nlinarith only [h1, abs_nonneg ya, Real.sqrt_nonneg (r₁ ^ 2 - xa ^ 2)]
    have hyb_lt_rad : |yb| < Real.sqrt (r₁ ^ 2 - xb ^ 2) := by
      have h1 : |yb| ^ 2 < Real.sqrt (r₁ ^ 2 - xb ^ 2) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (by linarith only [hxb_lt])]
        nlinarith only [hb_sq, hb_lt, norm_nonneg b, hr₁_pos]
      nlinarith only [h1, abs_nonneg yb, Real.sqrt_nonneg (r₁ ^ 2 - xb ^ 2)]
    have hya_ne : ya ≠ yaTop := by
      intro h; have h1 : |ya| = Real.sqrt (r₁ ^ 2 - xa ^ 2) := by
        rw [h, abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      linarith only [hya_lt_rad, h1]
    have hyb_ne : yb ≠ ybTop := by
      intro h; have h1 : |yb| = Real.sqrt (r₁ ^ 2 - xb ^ 2) := by
        rw [h, abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      linarith only [hyb_lt_rad, h1]
    let p1 : ℝ → Euc 2 := fun s => xa • w + ((1 - s) * ya + s * yaTop) • wPerp
    let p2 : ℝ → Euc 2 := fun s =>
      let xs := (1 - s) * xa + s * xb
      xs • w + (σ * Real.sqrt (r₁ ^ 2 - xs ^ 2)) • wPerp
    let p3 : ℝ → Euc 2 := fun s => xb • w + ((1 - s) * ybTop + s * yb) • wPerp
    have hp1_norm_lt : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖p1 s‖ < r₁ := by
      intro s ⟨hs0, hs1⟩
      have hrad_pos : 0 < Real.sqrt (r₁ ^ 2 - xa ^ 2) := Real.sqrt_pos.mpr (by linarith only [hxa_lt])
      have habs : |(1 - s) * ya + s * yaTop| < Real.sqrt (r₁ ^ 2 - xa ^ 2) := by
        have htop : |yaTop| = Real.sqrt (r₁ ^ 2 - xa ^ 2) := by
          dsimp [yaTop]; rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num,
            one_mul, abs_of_nonneg hrad_pos.le]
        calc |(1 - s) * ya + s * yaTop|
            ≤ |(1 - s) * ya| + |s * yaTop| := abs_add_le _ _
          _ = (1 - s) * |ya| + s * |yaTop| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hs1]), abs_of_nonneg hs0]
          _ < (1 - s) * Real.sqrt (r₁ ^ 2 - xa ^ 2) + s * Real.sqrt (r₁ ^ 2 - xa ^ 2) := by
              rw [htop]; nlinarith only [hs0, hs1, hya_lt_rad]
          _ = Real.sqrt (r₁ ^ 2 - xa ^ 2) := by ring
      have hsq : ‖p1 s‖ ^ 2 < r₁ ^ 2 := by
        rw [honb_norm_sq]
        have hysq : ((1 - s) * ya + s * yaTop) ^ 2 < Real.sqrt (r₁ ^ 2 - xa ^ 2) ^ 2 := by
          rw [← sq_abs]; nlinarith only [habs, abs_nonneg ((1 - s) * ya + s * yaTop), hrad_pos]
        rw [Real.sq_sqrt (by linarith only [hxa_lt])] at hysq
        linarith only [hysq]
      nlinarith only [hsq, norm_nonneg (p1 s), hr₁_pos]
    have hp3_norm_lt : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖p3 s‖ < r₁ := by
      intro s ⟨hs0, hs1⟩
      have hrad_pos : 0 < Real.sqrt (r₁ ^ 2 - xb ^ 2) := Real.sqrt_pos.mpr (by linarith only [hxb_lt])
      have habs : |(1 - s) * ybTop + s * yb| < Real.sqrt (r₁ ^ 2 - xb ^ 2) := by
        have htop : |ybTop| = Real.sqrt (r₁ ^ 2 - xb ^ 2) := by
          dsimp [ybTop]; rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num,
            one_mul, abs_of_nonneg hrad_pos.le]
        calc |(1 - s) * ybTop + s * yb|
            ≤ |(1 - s) * ybTop| + |s * yb| := abs_add_le _ _
          _ = (1 - s) * |ybTop| + s * |yb| := by
              rw [abs_mul (1 - s) ybTop, abs_mul s yb,
                abs_of_nonneg (by linarith only [hs1]), abs_of_nonneg hs0.le]
          _ < (1 - s) * Real.sqrt (r₁ ^ 2 - xb ^ 2) + s * Real.sqrt (r₁ ^ 2 - xb ^ 2) := by
              rw [htop]; nlinarith only [hs0, hs1, hyb_lt_rad]
          _ = Real.sqrt (r₁ ^ 2 - xb ^ 2) := by ring
      have hsq : ‖p3 s‖ ^ 2 < r₁ ^ 2 := by
        rw [honb_norm_sq]
        have hysq : ((1 - s) * ybTop + s * yb) ^ 2 < Real.sqrt (r₁ ^ 2 - xb ^ 2) ^ 2 := by
          rw [← sq_abs]; nlinarith only [habs, abs_nonneg ((1 - s) * ybTop + s * yb), hrad_pos]
        rw [Real.sq_sqrt (by linarith only [hxb_lt])] at hysq
        linarith only [hysq]
      nlinarith only [hsq, norm_nonneg (p3 s), hr₁_pos]
    have hp2_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖p2 s‖ = r₁ := by
      intro s hs
      have hsq : ‖p2 s‖ ^ 2 = r₁ ^ 2 := by
        dsimp only [p2]
        rw [honb_norm_sq, mul_pow, hσsq, one_mul, Real.sq_sqrt (by linarith only [hx_conv_lt s hs])]
        ring
      nlinarith only [hsq, norm_nonneg (p2 s), hr₁_pos]
    have hp2_wPerp : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < σ * inner ℝ (p2 s) wPerp := by
      intro s hs
      dsimp only [p2]
      rw [honb_inner_p]
      have hmul : σ * (σ * Real.sqrt (r₁ ^ 2 - ((1 - s) * xa + s * xb) ^ 2)) =
          σ ^ 2 * Real.sqrt (r₁ ^ 2 - ((1 - s) * xa + s * xb) ^ 2) := by ring
      rw [hmul, hσsq, one_mul]
      exact Real.sqrt_pos.mpr (by linarith only [hx_conv_lt s hs])
    let αfun : unitInterval → Euc 2 := fun t =>
      if (t : ℝ) ≤ 1 / 3 then p1 (3 * (t : ℝ))
      else if (t : ℝ) ≤ 2 / 3 then p2 (3 * (t : ℝ) - 1)
      else p3 (3 * (t : ℝ) - 2)
    have hC1 : IsClosed {t : unitInterval | (t : ℝ) ≤ 1 / 3} :=
      isClosed_le continuous_subtype_val continuous_const
    have hC2 : IsClosed {t : unitInterval | 1 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3} :=
      (isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const)
    have hC3 : IsClosed {t : unitInterval | 2 / 3 ≤ (t : ℝ)} :=
      isClosed_le continuous_const continuous_subtype_val
    have hp1_cont : Continuous (fun t : unitInterval => p1 (3 * (t : ℝ))) := by
      have hc : Continuous (fun t : unitInterval => (1 - 3 * (t : ℝ)) * ya + (3 * (t : ℝ)) * yaTop) := by
        fun_prop
      exact continuous_const.add (hc.smul continuous_const)
    have hp2_cont : Continuous (fun t : unitInterval => p2 (3 * (t : ℝ) - 1)) := by
      let xs : unitInterval → ℝ := fun t => (1 - (3 * (t : ℝ) - 1)) * xa + (3 * (t : ℝ) - 1) * xb
      have hxs : Continuous xs := by fun_prop
      have hys : Continuous (fun t : unitInterval => σ * Real.sqrt (r₁ ^ 2 - (xs t) ^ 2)) := by
        fun_prop
      exact (hxs.smul continuous_const).add (hys.smul continuous_const)
    have hp3_cont : Continuous (fun t : unitInterval => p3 (3 * (t : ℝ) - 2)) := by
      have hc : Continuous (fun t : unitInterval =>
          (1 - (3 * (t : ℝ) - 2)) * ybTop + (3 * (t : ℝ) - 2) * yb) := by fun_prop
      exact continuous_const.add (hc.smul continuous_const)
    have hα_on1 : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 3 → αfun t = p1 (3 * (t : ℝ)) := fun t ht => by
      dsimp only [αfun]; rw [ite_eq_left ht]
    have hα_on2 : ∀ t : unitInterval, 1 / 3 ≤ (t : ℝ) → (t : ℝ) ≤ 2 / 3 →
        αfun t = p2 (3 * (t : ℝ) - 1) := fun t ht1 ht2 => by
      dsimp only [αfun]
      by_cases hle : (t : ℝ) ≤ 1 / 3
      · have heq : (t : ℝ) = 1 / 3 := le_antisymm hle ht1
        rw [ite_eq_left hle, heq]
        dsimp only [p1, p2, yaTop]; norm_num
      · rw [ite_eq_right hle, ite_eq_left ht2]
    have hα_on3 : ∀ t : unitInterval, 2 / 3 ≤ (t : ℝ) → αfun t = p3 (3 * (t : ℝ) - 2) := fun t ht2 => by
      dsimp only [αfun]
      have hnot1 : ¬ (t : ℝ) ≤ 1 / 3 := by linarith only [ht2]
      rw [ite_eq_right hnot1]
      by_cases hle : (t : ℝ) ≤ 2 / 3
      · have heq : (t : ℝ) = 2 / 3 := le_antisymm hle ht2
        rw [ite_eq_left hle, heq]
        dsimp only [p2, p3, ybTop]; norm_num
      · rw [ite_eq_right hle]
    have hα_cont : Continuous αfun := by
      have hcov3 : {t : unitInterval | (t : ℝ) ≤ 1 / 3} ∪
          ({t : unitInterval | 1 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3} ∪
            {t : unitInterval | 2 / 3 ≤ (t : ℝ)}) = Set.univ := by
        ext t; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
        by_cases h1 : (t : ℝ) ≤ 1 / 3
        · exact Or.inl h1
        · by_cases h2 : (t : ℝ) ≤ 2 / 3
          · exact Or.inr (Or.inl ⟨le_of_not_ge h1, h2⟩)
          · exact Or.inr (Or.inr (le_of_not_ge h2))
      rw [← continuousOn_univ, ← hcov3]
      refine ContinuousOn.union_of_isClosed
        (hp1_cont.continuousOn.congr fun t ht => hα_on1 t ht)
        (ContinuousOn.union_of_isClosed
          (hp2_cont.continuousOn.congr fun t ht => hα_on2 t ht.1 ht.2)
          (hp3_cont.continuousOn.congr fun t ht => hα_on3 t ht) hC2 hC3)
        hC1 (hC2.union hC3)
    have hα_class : ∀ t : unitInterval,
        ((t : ℝ) < 1 / 3 ∧ αfun t = p1 (3 * (t : ℝ)) ∧ inner ℝ (αfun t) w = xa ∧ ‖αfun t‖ < r₁) ∨
        (1 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3 ∧ αfun t = p2 (3 * (t : ℝ) - 1) ∧
          ‖αfun t‖ = r₁ ∧ 0 < σ * inner ℝ (αfun t) wPerp) ∨
        (2 / 3 < (t : ℝ) ∧ αfun t = p3 (3 * (t : ℝ) - 2) ∧ inner ℝ (αfun t) w = xb ∧ ‖αfun t‖ < r₁) := by
      intro t
      by_cases h1 : (t : ℝ) < 1 / 3
      · left
        have heq := hα_on1 t h1.le
        have hi : inner ℝ (p1 (3 * (t : ℝ))) w = xa := honb_inner_w _ _
        exact ⟨h1, heq, heq ▸ hi, heq ▸ hp1_norm_lt (3 * (t : ℝ)) ⟨by linarith [t.2.1], by linarith⟩⟩
      · by_cases h2 : (t : ℝ) ≤ 2 / 3
        · right; left
          have hge : 1 / 3 ≤ (t : ℝ) := not_lt.mp h1
          have heq := hα_on2 t hge h2
          have hs : 3 * (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          exact ⟨hge, h2, heq, heq ▸ hp2_norm _ hs, heq ▸ hp2_wPerp _ hs⟩
        · right; right
          have hgt : 2 / 3 < (t : ℝ) := lt_of_not_ge h2
          have heq := hα_on3 t hgt.le
          have hi : inner ℝ (p3 (3 * (t : ℝ) - 2)) w = xb := honb_inner_w _ _
          exact ⟨hgt, heq, heq ▸ hi, heq ▸ hp3_norm_lt (3 * (t : ℝ) - 2) ⟨by linarith, by linarith [t.2.2]⟩⟩
    have hα_inj : Function.Injective αfun := by
      intro t₁ t₂ heq
      rcases hα_class t₁ with ⟨_, hp1₁, hx1, hn1⟩ | ⟨_, _, hp2₁, hn1, _⟩ | ⟨_, hp3₁, hx1, hn1⟩ <;>
      rcases hα_class t₂ with ⟨_, hp1₂, hx2, hn2⟩ | ⟨_, _, hp2₂, hn2, _⟩ | ⟨_, hp3₂, hx2, hn2⟩
      · have hy := congrArg (fun z => inner ℝ z wPerp) (hp1₁.symm.trans (heq.trans hp1₂))
        dsimp only [p1] at hy
        rw [honb_inner_p, honb_inner_p] at hy
        have hmul : (3 * (t₁ : ℝ) - 3 * (t₂ : ℝ)) * (yaTop - ya) = 0 := by linarith
        have hdiff : 3 * (t₁ : ℝ) - 3 * (t₂ : ℝ) = 0 :=
          (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hya_ne.symm)
        exact Subtype.ext (by linarith)
      · rw [heq] at hn1; linarith
      · rw [heq] at hx1; exact False.elim (hx_ne (hx1.symm.trans hx2))
      · rw [heq] at hn1; linarith
      · have hx := congrArg (fun z => inner ℝ z w) (hp2₁.symm.trans (heq.trans hp2₂))
        dsimp only [p2] at hx
        rw [honb_inner_w, honb_inner_w] at hx
        have hmul : (3 * (t₁ : ℝ) - 3 * (t₂ : ℝ)) * (xb - xa) = 0 := by linarith
        have hdiff : 3 * (t₁ : ℝ) - 3 * (t₂ : ℝ) = 0 :=
          (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hx_ne.symm)
        exact Subtype.ext (by linarith)
      · rw [heq] at hn1; linarith
      · rw [heq] at hx1; exact False.elim (hx_ne (hx2.symm.trans hx1))
      · rw [heq] at hn1; linarith
      · have hy := congrArg (fun z => inner ℝ z wPerp) (hp3₁.symm.trans (heq.trans hp3₂))
        dsimp only [p3] at hy
        rw [honb_inner_p, honb_inner_p] at hy
        have hmul : (3 * (t₁ : ℝ) - 3 * (t₂ : ℝ)) * (yb - ybTop) = 0 := by linarith
        have hdiff : 3 * (t₁ : ℝ) - 3 * (t₂ : ℝ) = 0 :=
          (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hyb_ne)
        exact Subtype.ext (by linarith)
    let α : C(unitInterval, Euc 2) := ⟨αfun, hα_cont⟩
    refine ⟨α, (hα_cont.isClosedEmbedding hα_inj).isEmbedding, ?_, ?_, ?_, ?_, ?_⟩
    · change αfun 0 = a
      rw [hα_on1 0 (by norm_num)]
      dsimp only [p1]; norm_num; exact honb_eq a
    · change αfun 1 = b
      rw [hα_on3 1 (by norm_num)]
      dsimp only [p3]; norm_num; exact honb_eq b
    · intro t
      rw [OpenD2, mem_ball_zero_iff]
      rcases hα_class t with ⟨_, _, _, hn⟩ | ⟨_, _, _, hn, _⟩ | ⟨_, _, _, hn⟩
      · exact lt_trans hn hr₁_lt1
      · change ‖αfun t‖ < 1; linarith
      · exact lt_trans hn hr₁_lt1
    · intro t hmemB
      rcases hα_class t with ⟨_, _, hx, _⟩ | ⟨_, _, _, hn, _⟩ | ⟨_, _, hx, _⟩
      · have hEq := hx_inj (α t) (Or.inr hmemB) a (Or.inl haP) hx
        have haB : a ∉ B := by
          rcases haP with rfl | rfl | rfl | rfl <;> assumption
        exact haB (hEq ▸ hmemB)
      · exact hr₁_notB ⟨α t, hmemB, hn⟩
      · have hEq := hx_inj (α t) (Or.inr hmemB) b (Or.inl hbP) hx
        have hbB : b ∉ B := by
          rcases hbP with rfl | rfl | rfl | rfl <;> assumption
        exact hbB (hEq ▸ hmemB)
    · intro t
      rcases hα_class t with ⟨_, _, hx, hn⟩ | ⟨_, _, _, hn, hpos⟩ | ⟨_, _, hx, hn⟩
      · exact Or.inl ⟨hx, hn⟩
      · exact Or.inr (Or.inr ⟨hn, hpos⟩)
      · exact Or.inr (Or.inl ⟨hx, hn⟩)
  obtain ⟨α₁, hα₁_emb, hα₁_0, hα₁_1, hα₁_open, hα₁_notB, hα₁_cl⟩ :=
    hbuildArch a₁ b₁ 1 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) hab₁ ha₁_lt hb₁_lt
  obtain ⟨α₂, hα₂_emb, hα₂_0, hα₂_1, hα₂_open, hα₂_notB, hα₂_cl⟩ :=
    hbuildArch a₂ b₂ (-1) (Or.inr rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
      hab₂ ha₂_lt hb₂_lt
  refine ⟨α₁, α₂, hα₁_emb, hα₂_emb, hα₁_0, hα₁_1, hα₂_0, hα₂_1,
    fun t => ⟨hα₁_open t, hα₁_notB t⟩, fun t => ⟨hα₂_open t, hα₂_notB t⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨t₁, rfl⟩ ⟨t₂, heq⟩
  rcases hα₁_cl t₁ with ⟨hx1, hn1⟩ | ⟨hx1, hn1⟩ | ⟨hn1, hp1⟩ <;>
  rcases hα₂_cl t₂ with ⟨hx2, hn2⟩ | ⟨hx2, hn2⟩ | ⟨hn2, hp2⟩
  · exact h12a (hx_inj a₁ (Or.inl (Or.inl rfl)) a₂ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      (hx1.symm.trans (heq ▸ hx2)))
  · exact h12b (hx_inj a₁ (Or.inl (Or.inl rfl)) b₂ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      (hx1.symm.trans (heq ▸ hx2)))
  · rw [heq] at hn2; linarith
  · exact h21a (hx_inj b₁ (Or.inl (Or.inr (Or.inl rfl))) a₂ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
      (hx1.symm.trans (heq ▸ hx2)))
  · exact h21b (hx_inj b₁ (Or.inl (Or.inr (Or.inl rfl))) b₂ (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
      (hx1.symm.trans (heq ▸ hx2)))
  · rw [heq] at hn2; linarith
  · rw [heq] at hn2; linarith
  · rw [heq] at hn2; linarith
  · rw [heq] at hp2; linarith

/-! ### 2.2 Controlled Whitney Circles on Smooth 4D Immersed Discs (BKKPR Prop. 16.1(5)) -/

/-- **Controlled Whitney Circle on Smooth 4D Immersed Discs (`exists_controlled_whitney_circle_on_cinf_discs`)**
(BKKPR Prop. 16.1(5)):
Transports `SurfaceImmersions4D.exists_whitney_arcs_on_domain_avoiding_finite` to ANY two
`CInfFramedDisc`s `f₁ : CInfFramedDisc b₁`, `f₂ : CInfFramedDisc b₂` on ANY smooth metrizable
4-manifold `M`: given two distinct opposite-sign interior transverse intersection points
`pPos = f₁.core x₁_pos = f₂.core x₂_pos`, `pNeg = f₁.core x₁_neg = f₂.core x₂_neg` (`pPos ≠ pNeg`),
finite double-point preimage sets `Bad₁, Bad₂ ⊆ OpenD2` containing ALL other intersections (mutual
and self), and `< chainControlRadius η 2 _` control on `f₁.core` and `f₂.core`, constructs a
controlled Whitney circle `γ : C(BoundaryS1, M)` (spliced via `DiffTop.whitneyLoop` from smooth
domain arcs `α₁, α₂` in `OpenD2`) such that:
1. `γ` passes through `pPos` and `pNeg`,
2. `Set.range γ ⊆ (f₁.core '' {u | (u : Euc 2) ∈ OpenD2}) ∪ (f₂.core '' {u | (u : Euc 2) ∈ OpenD2})`,
3. `Disjoint (Set.range γ) K`,
4. Both open interior Whitney arcs avoid ALL points of `Bad₁` (resp. `Bad₂`),
5. **`HasControlDiameter r η (Set.range γ)`**! -/
theorem exists_controlled_whitney_circle_on_cinf_discs
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {η : ControlRadius} {K : Set M}
    {b₁ b₂ : FramedDiskBoundary M K}
    (f₁ : CInfFramedDisc b₁) (f₂ : CInfFramedDisc b₂)
    (hf₁_small : HasControlDiameter r (chainControlRadius η 2 (by omega)) (Set.range f₁.core))
    (hf₂_small : HasControlDiameter r (chainControlRadius η 2 (by omega)) (Set.range f₂.core))
    {x₁_pos x₁_neg x₂_pos x₂_neg : ClosedD2}
    (hx₁_pos : (x₁_pos : Euc 2) ∈ OpenD2) (hx₁_neg : (x₁_neg : Euc 2) ∈ OpenD2)
    (hx₂_pos : (x₂_pos : Euc 2) ∈ OpenD2) (hx₂_neg : (x₂_neg : Euc 2) ∈ OpenD2)
    (hinter_pos : f₁.core x₁_pos = f₂.core x₂_pos)
    (hinter_neg : f₁.core x₁_neg = f₂.core x₂_neg)
    (hdistinct : f₁.core x₁_pos ≠ f₁.core x₁_neg)
    {Bad₁ Bad₂ : Set (Euc 2)} (hBad₁ : Bad₁.Finite) (hBad₂ : Bad₂.Finite)
    (hBad₁_pos : (x₁_pos : Euc 2) ∉ Bad₁) (hBad₁_neg : (x₁_neg : Euc 2) ∉ Bad₁)
    (hBad₂_pos : (x₂_pos : Euc 2) ∉ Bad₂) (hBad₂_neg : (x₂_neg : Euc 2) ∉ Bad₂) :
    ∃ (α₁ α₂ : C(unitInterval, ClosedD2)) (γ : C(BoundaryS1, M)),
      α₁ 0 = x₁_pos ∧ α₁ 1 = x₁_neg ∧
      α₂ 0 = x₂_pos ∧ α₂ 1 = x₂_neg ∧
      (∀ t : unitInterval, (α₁ t : Euc 2) ∈ OpenD2 ∧ (α₁ t : Euc 2) ∉ Bad₁) ∧
      (∀ t : unitInterval, (α₂ t : Euc 2) ∈ OpenD2 ∧ (α₂ t : Euc 2) ∉ Bad₂) ∧
      (∃ z₁ : BoundaryS1, γ z₁ = f₁.core x₁_pos) ∧
      (∃ z₂ : BoundaryS1, γ z₂ = f₁.core x₁_neg) ∧
      Set.range γ ⊆
        (f₁.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) ∪
        (f₂.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) ∧
      Disjoint (Set.range γ) K ∧
      HasControlDiameter r η (Set.range γ) := by
  have hx₁_ne : (x₁_pos : Euc 2) ≠ (x₁_neg : Euc 2) := fun h =>
    hdistinct (congrArg f₁.core (Subtype.ext h))
  have hx₂_ne : (x₂_pos : Euc 2) ≠ (x₂_neg : Euc 2) := fun h =>
    hdistinct (by rw [hinter_pos, hinter_neg, Subtype.ext h])
  obtain ⟨a₁, ha₁_sm, ha₁_0, ha₁_1, ha₁_mem, _, _, ha₁_avoid⟩ :=
    DiffTop.exists_whitney_arcs_on_domain_avoiding_finite
      Metric.isOpen_ball (convex_ball (0 : Euc 2) 1) hx₁_pos hx₁_neg hx₁_ne
      hBad₁ hBad₁_pos hBad₁_neg
  obtain ⟨a₂, ha₂_sm, ha₂_0, ha₂_1, ha₂_mem, _, _, ha₂_avoid⟩ :=
    DiffTop.exists_whitney_arcs_on_domain_avoiding_finite
      Metric.isOpen_ball (convex_ball (0 : Euc 2) 1) hx₂_pos hx₂_neg hx₂_ne
      hBad₂ hBad₂_pos hBad₂_neg
  let α₁ : C(unitInterval, ClosedD2) :=
    ⟨fun t => ⟨a₁ t.1, Metric.ball_subset_closedBall (ha₁_mem t.1 t.2)⟩,
      (ha₁_sm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let α₂ : C(unitInterval, ClosedD2) :=
    ⟨fun t => ⟨a₂ t.1, Metric.ball_subset_closedBall (ha₂_mem t.1 t.2)⟩,
      (ha₂_sm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let β₁ : C(unitInterval, M) := f₁.core.comp α₁
  let β₂ : C(unitInterval, M) := f₂.core.comp α₂
  have hβ0 : β₁ 0 = β₂ 0 := by
    change f₁.core (α₁ 0) = f₂.core (α₂ 0)
    have h1 : α₁ 0 = x₁_pos := Subtype.ext ha₁_0
    have h2 : α₂ 0 = x₂_pos := Subtype.ext ha₂_0
    rw [h1, h2, hinter_pos]
  have hβ1 : β₁ 1 = β₂ 1 := by
    change f₁.core (α₁ 1) = f₂.core (α₂ 1)
    have h1 : α₁ 1 = x₁_neg := Subtype.ext ha₁_1
    have h2 : α₂ 1 = x₂_neg := Subtype.ext ha₂_1
    rw [h1, h2, hinter_neg]
  let γ : C(BoundaryS1, M) := DiffTop.whitneyLoop β₁ β₂ hβ0 hβ1
  have hγ_sub : Set.range γ ⊆
      (f₁.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) ∪
      (f₂.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) := by
    intro y hy
    rcases DiffTop.range_whitneyLoop_subset β₁ β₂ hβ0 hβ1 hy with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact Or.inl ⟨α₁ t, ha₁_mem t.1 t.2, rfl⟩
    · exact Or.inr ⟨α₂ t, ha₂_mem t.1 t.2, rfl⟩
  have hγ_disjK : Disjoint (Set.range γ) K := by
    refine (Disjoint.union_left
      (f₁.disjoint_K.mono_left f₁.range_core_subset)
      (f₂.disjoint_K.mono_left f₂.range_core_subset)).mono_left ?_
    exact hγ_sub.trans (union_subset_union
      (Set.image_subset_range _ _) (Set.image_subset_range _ _))
  have hγ_small : HasControlDiameter r η (Set.range γ) := by
    let pPos : M := f₁.core x₁_pos
    have hp1 : pPos ∈ Set.range f₁.core := ⟨x₁_pos, rfl⟩
    have hp2 : pPos ∈ Set.range f₂.core := ⟨x₂_pos, hinter_pos.symm⟩
    have hhop : ∀ y ∈ Set.range γ,
        dist (r y) (r pPos) < chainControlRadius η 2 (by omega) (r y) ∧
        dist (r pPos) (r y) < chainControlRadius η 2 (by omega) (r pPos) := by
      intro y hy
      rcases hγ_sub hy with ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩
      · exact ⟨hf₁_small _ ⟨u, rfl⟩ pPos hp1, hf₁_small pPos hp1 _ ⟨u, rfl⟩⟩
      · exact ⟨hf₂_small _ ⟨u, rfl⟩ pPos hp2, hf₂_small pPos hp2 _ ⟨u, rfl⟩⟩
    refine hasControlDiameter_of_chain (N := 2) (by omega) fun x hx y hy => ?_
    refine ⟨![x, pPos, y], rfl, rfl, fun k => ?_⟩
    fin_cases k
    · exact (hhop x hx).1
    · exact (hhop y hy).2
  have hα₁_0 : α₁ 0 = x₁_pos := Subtype.ext ha₁_0
  have hα₁_1 : α₁ 1 = x₁_neg := Subtype.ext ha₁_1
  have hα₂_0 : α₂ 0 = x₂_pos := Subtype.ext ha₂_0
  have hα₂_1 : α₂ 1 = x₂_neg := Subtype.ext ha₂_1
  refine ⟨α₁, α₂, γ, hα₁_0, hα₁_1, hα₂_0, hα₂_1,
    fun t => ⟨ha₁_mem t.1 t.2, ha₁_avoid t.1 t.2⟩,
    fun t => ⟨ha₂_mem t.1 t.2, ha₂_avoid t.1 t.2⟩,
    ⟨_, (DiffTop.whitneyLoop_east β₁ β₂ hβ0 hβ1).trans (by
      change f₁.core (α₁ 0) = f₁.core x₁_pos; rw [hα₁_0])⟩,
    ⟨_, (DiffTop.whitneyLoop_west β₁ β₂ hβ0 hβ1).trans (by
      change f₁.core (α₁ 1) = f₁.core x₁_neg; rw [hα₁_1])⟩,
    hγ_sub, hγ_disjK, hγ_small⟩

/-- **Controlled Whitney Circle for Self-Intersections (`exists_controlled_whitney_circle_self_intersection`)**
(BKKPR Prop. 16.1(5), `i₁ = i₂` case):
For a SINGLE smooth framed immersed disc `f : CInfFramedDisc b` (`HasControlDiameter r δ (Set.range f.core)`)
with an opposite-sign self-intersection pair `pPos = f.core x₁_pos = f.core x₂_pos`,
`pNeg = f.core x₁_neg = f.core x₂_neg` (`4` distinct interior preimages in `OpenD2`), constructs
TWO **COMPLETELY DISJOINT** embedded interior arcs `α₁, α₂ : C(unitInterval, ClosedD2)` in `OpenD2`
avoiding ALL other double-point preimages `Bad`, splicing into a `< δ`-controlled Whitney circle
`γ : C(BoundaryS1, M)`! -/
theorem exists_controlled_whitney_circle_self_intersection
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M}
    {b : FramedDiskBoundary M K} (f : CInfFramedDisc b)
    (hf_small : HasControlDiameter r δ (Set.range f.core))
    {x₁_pos x₁_neg x₂_pos x₂_neg : ClosedD2}
    (hx₁_pos : (x₁_pos : Euc 2) ∈ OpenD2) (hx₁_neg : (x₁_neg : Euc 2) ∈ OpenD2)
    (hx₂_pos : (x₂_pos : Euc 2) ∈ OpenD2) (hx₂_neg : (x₂_neg : Euc 2) ∈ OpenD2)
    (h12a : (x₁_pos : Euc 2) ≠ (x₂_pos : Euc 2)) (h12b : (x₁_pos : Euc 2) ≠ (x₂_neg : Euc 2))
    (h21a : (x₁_neg : Euc 2) ≠ (x₂_pos : Euc 2)) (h21b : (x₁_neg : Euc 2) ≠ (x₂_neg : Euc 2))
    (hinter_pos : f.core x₁_pos = f.core x₂_pos)
    (hinter_neg : f.core x₁_neg = f.core x₂_neg)
    (hdistinct : f.core x₁_pos ≠ f.core x₁_neg)
    {Bad : Set (Euc 2)} (hBad : Bad.Finite)
    (hBad1 : (x₁_pos : Euc 2) ∉ Bad) (hBad2 : (x₁_neg : Euc 2) ∉ Bad)
    (hBad3 : (x₂_pos : Euc 2) ∉ Bad) (hBad4 : (x₂_neg : Euc 2) ∉ Bad) :
    ∃ (α₁ α₂ : C(unitInterval, ClosedD2)) (γ : C(BoundaryS1, M)),
      Topology.IsEmbedding α₁ ∧
      Topology.IsEmbedding α₂ ∧
      Disjoint (Set.range α₁) (Set.range α₂) ∧
      α₁ 0 = x₁_pos ∧ α₁ 1 = x₁_neg ∧
      α₂ 0 = x₂_pos ∧ α₂ 1 = x₂_neg ∧
      (∀ t : unitInterval, (α₁ t : Euc 2) ∈ OpenD2 ∧ (α₁ t : Euc 2) ∉ Bad) ∧
      (∀ t : unitInterval, (α₂ t : Euc 2) ∈ OpenD2 ∧ (α₂ t : Euc 2) ∉ Bad) ∧
      (∃ z₁ : BoundaryS1, γ z₁ = f.core x₁_pos) ∧
      (∃ z₂ : BoundaryS1, γ z₂ = f.core x₁_neg) ∧
      Set.range γ ⊆ f.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∧
      Disjoint (Set.range γ) K ∧
      HasControlDiameter r δ (Set.range γ) := by
  have hab₁ : (x₁_pos : Euc 2) ≠ (x₁_neg : Euc 2) := fun h =>
    hdistinct (congrArg f.core (Subtype.ext h))
  have hab₂ : (x₂_pos : Euc 2) ≠ (x₂_neg : Euc 2) := fun h =>
    hdistinct (by rw [hinter_pos, hinter_neg, Subtype.ext h])
  obtain ⟨a₁, a₂, ha₁_emb, ha₂_emb, ha₁_0, ha₁_1, ha₂_0, ha₂_1, ha₁_in, ha₂_in, hdisj⟩ :=
    exists_disjoint_arcs_in_openD2_avoiding_finite
      hx₁_pos hx₁_neg hx₂_pos hx₂_neg hab₁ hab₂ h12a h12b h21a h21b
      hBad hBad1 hBad2 hBad3 hBad4
  let α₁ : C(unitInterval, ClosedD2) :=
    ⟨fun t => ⟨a₁ t, Metric.ball_subset_closedBall (ha₁_in t).1⟩, a₁.continuous.subtype_mk _⟩
  let α₂ : C(unitInterval, ClosedD2) :=
    ⟨fun t => ⟨a₂ t, Metric.ball_subset_closedBall (ha₂_in t).1⟩, a₂.continuous.subtype_mk _⟩
  have hα₁_emb : Topology.IsEmbedding α₁ :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp ha₁_emb
  have hα₂_emb : Topology.IsEmbedding α₂ :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp ha₂_emb
  have hα_disj : Disjoint (Set.range α₁) (Set.range α₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, rfl⟩ ⟨t₂, heq⟩
    exact Set.disjoint_left.mp hdisj ⟨t₁, rfl⟩ ⟨t₂, congrArg Subtype.val heq⟩
  let β₁ : C(unitInterval, M) := f.core.comp α₁
  let β₂ : C(unitInterval, M) := f.core.comp α₂
  have hα₁_0 : α₁ 0 = x₁_pos := Subtype.ext ha₁_0
  have hα₁_1 : α₁ 1 = x₁_neg := Subtype.ext ha₁_1
  have hα₂_0 : α₂ 0 = x₂_pos := Subtype.ext ha₂_0
  have hα₂_1 : α₂ 1 = x₂_neg := Subtype.ext ha₂_1
  have hβ0 : β₁ 0 = β₂ 0 := by
    change f.core (α₁ 0) = f.core (α₂ 0)
    rw [hα₁_0, hα₂_0, hinter_pos]
  have hβ1 : β₁ 1 = β₂ 1 := by
    change f.core (α₁ 1) = f.core (α₂ 1)
    rw [hα₁_1, hα₂_1, hinter_neg]
  let γ : C(BoundaryS1, M) := DiffTop.whitneyLoop β₁ β₂ hβ0 hβ1
  have hγ_sub : Set.range γ ⊆ f.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} := by
    intro y hy
    rcases DiffTop.range_whitneyLoop_subset β₁ β₂ hβ0 hβ1 hy with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨α₁ t, (ha₁_in t).1, rfl⟩
    · exact ⟨α₂ t, (ha₂_in t).1, rfl⟩
  refine ⟨α₁, α₂, γ, hα₁_emb, hα₂_emb, hα_disj,
    hα₁_0, hα₁_1, hα₂_0, hα₂_1,
    ha₁_in, ha₂_in,
    ⟨_, (DiffTop.whitneyLoop_east β₁ β₂ hβ0 hβ1).trans (by
      change f.core (α₁ 0) = f.core x₁_pos; rw [hα₁_0])⟩,
    ⟨_, (DiffTop.whitneyLoop_west β₁ β₂ hβ0 hβ1).trans (by
      change f.core (α₁ 1) = f.core x₁_neg; rw [hα₁_1])⟩,
    hγ_sub,
    (f.disjoint_K.mono_left f.range_core_subset).mono_left (hγ_sub.trans (Set.image_subset_range _ _)),
    hf_small.mono (hγ_sub.trans (Set.image_subset_range _ _))⟩

/-! ### 2.3 Spanning Controlled Whitney Circles via `IsDeltaOneConnected` -/

/-- **Controlled Spanning Disc for a Whitney Circle (`exists_controlled_spanning_disc_for_whitney_circle`)**
(BKKPR Prop. 16.1(5)):
Using `P.one_connected : IsDeltaOneConnected r δ`, spans ANY `< δ`-controlled Whitney circle
`γ : C(BoundaryS1, M)` (passing through `pPos, pNeg`) by a continuous `< δ`-controlled disc
`D : C(ClosedD2, M)`! -/
theorem exists_controlled_spanning_disc_for_whitney_circle
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι)
    (γ : C(BoundaryS1, M))
    (hγ_small : HasControlDiameter r δ (Set.range γ))
    {pPos pNeg : M} (hpPos : ∃ z₁ : BoundaryS1, γ z₁ = pPos)
    (hpNeg : ∃ z₂ : BoundaryS1, γ z₂ = pNeg) :
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = γ z) ∧
      (∃ z₁ : BoundaryS1, D (boundaryS1ToD2 z₁) = pPos) ∧
      (∃ z₂ : BoundaryS1, D (boundaryS1ToD2 z₂) = pNeg) ∧
      HasControlDiameter r δ (Set.range D) := by
  obtain ⟨D, hDbdy, hDsmall⟩ := P.one_connected γ hγ_small
  rcases hpPos with ⟨z₁, hz₁⟩
  rcases hpNeg with ⟨z₂, hz₂⟩
  exact ⟨D, hDbdy, ⟨z₁, (hDbdy z₁).trans hz₁⟩, ⟨z₂, (hDbdy z₂).trans hz₂⟩, hDsmall⟩

/-- **Controlled Spanning Disc in `M \ K` (`exists_controlled_spanning_disc_in_compl_K`)**:
When `M \ K` is `(δ, 1)`-connected, spans ANY `< δ`-controlled Whitney circle `γ : C(BoundaryS1, M)`
avoiding `K` by a continuous `< δ`-controlled disc `D : C(ClosedD2, M)` strictly inside `M \ K`,
producing a `ControlledWhitneyPairing r δ K pPos pNeg`! -/
theorem exists_controlled_spanning_disc_in_compl_K
    {M : Type} [TopologicalSpace M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M}
    (hconnK : IsDeltaOneConnected (fun p : (Kᶜ : Set M) => r p.1) δ)
    (γ : C(BoundaryS1, M))
    (hγ_disjK : Disjoint (Set.range γ) K)
    (hγ_small : HasControlDiameter r δ (Set.range γ))
    {pPos pNeg : M} (hpPos : ∃ z₁ : BoundaryS1, γ z₁ = pPos)
    (hpNeg : ∃ z₂ : BoundaryS1, γ z₂ = pNeg) :
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = γ z) ∧
      Disjoint (Set.range D) K ∧
      HasControlDiameter r δ (Set.range D) ∧
      Nonempty (ControlledWhitneyPairing r δ K pPos pNeg) := by
  let γK : C(BoundaryS1, (Kᶜ : Set M)) :=
    ⟨fun z => ⟨γ z, Set.disjoint_left.mp hγ_disjK ⟨z, rfl⟩⟩, γ.continuous.subtype_mk _⟩
  have hγK_small : HasControlDiameter (fun p : (Kᶜ : Set M) => r p.1) δ (Set.range γK) := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    exact hγ_small (γ z₁) ⟨z₁, rfl⟩ (γ z₂) ⟨z₂, rfl⟩
  obtain ⟨DK, hDK_bdy, hDK_small⟩ := hconnK γK hγK_small
  let D : C(ClosedD2, M) := ⟨fun x => (DK x).1, continuous_subtype_val.comp DK.continuous⟩
  have hD_bdy : ∀ z : BoundaryS1, D (boundaryS1ToD2 z) = γ z := fun z =>
    congrArg Subtype.val (hDK_bdy z)
  have hD_disjK : Disjoint (Set.range D) K := by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxK; exact (DK x).2 hxK
  have hD_small : HasControlDiameter r δ (Set.range D) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hDK_small (DK x) ⟨x, rfl⟩ (DK y) ⟨y, rfl⟩
  rcases hpPos with ⟨z₁, hz₁⟩
  rcases hpNeg with ⟨z₂, hz₂⟩
  exact ⟨D, hD_bdy, hD_disjK, hD_small, ⟨{
    disc := D
    hits_first := ⟨z₁, (hD_bdy z₁).trans hz₁⟩
    hits_second := ⟨z₂, (hD_bdy z₂).trans hz₂⟩
    disjoint_obstacle := hD_disjK
    small := hD_small }⟩⟩

/-! ### 2.4 Tubing Immersed Whitney Discs Off `F'` into `G'` (BKKPR Prop. 16.1(6), Fig. 16.3) -/

/-- **Controlled Whitney-Disc Tubing Off `F'` into `G'` (`controlled_whitney_disc_tubing_off_F_prime`)**
(BKKPR Prop. 16.1(6), Fig. 16.3):
Given ANY target `η : ControlRadius`, let `δ := chainControlRadius η 5 (by omega)`.
Given `P : SmoothCInfDETInput r δ K ι`, modified smooth framed discs `F'` (`< δ`), a geometrically
dual sphere system `GD : GeometricDualSystem r δ K P.boundary F'`, and a globally `LocallyFinite`
family of smooth framed immersed Whitney discs `D : ∀ k : κ, CInfFramedDisc (b_W k)` (`< δ`) each
intersecting `⋃ i, Set.range (F' i).core` transversely at finitely many interior points `a : Fin (m k)`,
simultaneously performs:
1. Smooth 4D parallel push-off tubing of every `D k` into `(GD.dual (hitDisc k a)).parallelPushoff`
   (BKKPR Fig. 16.3) with smooth annulus tubes `wtubes k a` (`IsSmooth2DTrace`, `≃ₜ [-1, 1] × S¹`),
2. Punctured-dual surgical replacement (`surgical_disc_replacement_via_duals`) yielding continuous
   Whitney discs `D' : κ → C(ClosedD2, M)` with the EXACT same boundary `D' k|_{S¹} = (D k).core|_{S¹}`
   whose **INTERIORS LIE STRICTLY IN `M \ (K ∪ ⋃ i, Set.range (F' i).core)`**,
proving **UNCONDITIONAL** `IsCompact`, `Disjoint K`, `IsSmooth2DTrace`, variable-radius
**`HasControlDiameter r η`**, and **UNCONDITIONAL** global **`LocallyFinite`** for BOTH the tubed
4D configurations `TubedW` AND the interior-disjoint Whitney discs `D'`! -/
theorem controlled_whitney_disc_tubing_off_F_prime
    (η : ControlRadius) :
    let δ : ControlRadius := chainControlRadius η 5 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_in : ControlRadius} {K : Set M} {ι κ : Type}
      (P : SmoothCInfDETInput r δ_in K ι)
      (F' : ∀ i : ι, CInfFramedDisc (P.boundary i))
      (hF'_small : ∀ i, HasControlDiameter r δ (Set.range (F' i).framing))
      (GD : GeometricDualSystem r δ K P.boundary F')
      (b_W : κ → FramedDiskBoundary M K)
      (D : ∀ k : κ, CInfFramedDisc (b_W k))
      (hD_small : ∀ k, HasControlDiameter r δ (Set.range (D k).framing))
      (hD_lf : LocallyFinite (fun k => Set.range (D k).framing))
      (m : κ → ℕ)
      (hitDisc : ∀ k, Fin (m k) → ι)
      (hitPt : ∀ k, Fin (m k) → M)
      (hhit_memD : ∀ k a, hitPt k a ∈ Set.range (D k).core)
      (hhit_memF : ∀ k a, hitPt k a ∈ Set.range (F' (hitDisc k a)).core)
      (hitChart : ∀ k a, SmoothTransverseChart r δ K
        (Set.range (F' (hitDisc k a)).core) (Set.range (D k).core) (hitPt k a))
      -- Interior transverse disc neighborhoods on `ClosedD2` for punctured-dual replacement:
      (u : ∀ k, Fin (m k) → Euc 2) (ρ : ∀ k, Fin (m k) → ℝ)
      (hρ : ∀ k a, 0 < ρ k a)
      (hB_in_open : ∀ k a, Metric.closedBall (u k a) (ρ k a) ⊆ OpenD2)
      (hB_pw : ∀ k, Pairwise (fun a₁ a₂ =>
        Disjoint (Metric.closedBall (u k a₁) (ρ k a₁)) (Metric.closedBall (u k a₂) (ρ k a₂))))
      (hD_int_out : ∀ k (x : ClosedD2), (x : Euc 2) ∈ OpenD2 →
        (∀ a : Fin (m k), (x : Euc 2) ∉ Metric.ball (u k a) (ρ k a)) →
        (D k).core x ∉ K ∪ ⋃ i : ι, Set.range (F' i).core)
      (hD_bdy_chart : ∀ k (a : Fin (m k)) (z : BoundaryS1),
        let pt : ClosedD2 := ⟨u k a + ρ k a • (z : Euc 2),
          Metric.ball_subset_closedBall (hB_in_open k a (by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos (hρ k a), norm_eq_one_of_boundaryS1, mul_one]))⟩
        (D k).core pt ∈ (GD.chart (hitDisc k a)).chart.scaledEmbed ''
          {y : Euc4 | y ∈ Metric.closedBall (0 : Euc4) 1 ∧ y ∉ DiffTop.PlaneA}),
      ∃ (wtubes : ∀ k, Fin (m k) → Set M)
        (woff : ∀ k, Fin (m k) → ClosedD2)
        (D' : κ → C(ClosedD2, M)),
        let TubedW : κ → Set M := fun k =>
          Set.range (D k).framing ∪
          (⋃ a : Fin (m k), wtubes k a) ∪
          (⋃ a : Fin (m k),
            Set.range ((GD.dual (hitDisc k a)).parallelPushoff (woff k a)))
        let CoreTraceW : κ → Set M := fun k =>
          Set.range (D k).core ∪
          (⋃ a : Fin (m k), wtubes k a) ∪
          (⋃ a : Fin (m k),
            Set.range ((GD.dual (hitDisc k a)).parallelPushoff (woff k a)))
        (∀ k a, (woff k a : Euc 2) ≠ 0) ∧
        (∀ k, Function.Injective (woff k)) ∧
        (∀ k a, wtubes k a ⊆ (hitChart k a).chart.imgBall) ∧
        (∀ k a, Nonempty (wtubes k a ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1))) ∧
        (∀ k, Set.range (b_W k).map ⊆ TubedW k) ∧
        (∀ k, CoreTraceW k ⊆ TubedW k) ∧
        (∀ k, IsCompact (TubedW k)) ∧
        (∀ k, Disjoint (TubedW k) K) ∧
        (∀ k, IsSmooth2DTrace (CoreTraceW k)) ∧
        (∀ k, HasControlDiameter r η (TubedW k)) ∧
        LocallyFinite TubedW ∧
        -- Interior-disjoint continuous Whitney discs `D' k`:
        (∀ k z, D' k (boundaryS1ToD2 z) = (D k).core (boundaryS1ToD2 z)) ∧
        (∀ k, Disjoint (D' k '' {x : ClosedD2 | (x : Euc 2) ∈ OpenD2})
          (K ∪ ⋃ i : ι, Set.range (F' i).core)) ∧
        (∀ k, HasControlDiameter r η (Set.range (D' k))) ∧
        LocallyFinite (fun k => Set.range (D' k)) := by
  intro δ M _ _ _ _ r δ_in K ι κ P F' hF'_small GD b_W D hD_small hD_lf m hitDisc hitPt
    hhit_memD hhit_memF hitChart u ρ hρ hB_in_open hB_pw hD_int_out hD_bdy_chart
  classical
  -- Step 1: Build smooth annulus tubes `wtubes k a` inside `(hitChart k a).chart.imgBall`.
  have htube_one : ∀ (k : κ) (a : Fin (m k)),
      ∃ t : Set M,
        t ⊆ (hitChart k a).chart.imgBall ∧
        Disjoint t K ∧ IsCompact t ∧ IsSmooth2DTrace t ∧
        Nonempty (t ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1)) := by
    intro k a
    obtain ⟨_, _, ts, hsub, hdisj, hcpt, htr, _, _, hhom⟩ :=
      exists_parallel_smooth_annulus_tubes_in_chart (hitChart k a).chart 1
    exact ⟨ts 0, hsub 0, hdisj 0, hcpt 0, htr 0, hhom 0⟩
  choose wtubes hwt_sub hwt_disj hwt_cpt hwt_tr hwt_hom using htube_one
  let woff : ∀ k, Fin (m k) → ClosedD2 := fun k => distinctNonzeroOffsets (m k)
  -- Step 2: Build interior-disjoint continuous Whitney discs `D' k` via `surgical_disc_replacement_via_duals`!
  have hsurg : ∀ k : κ,
      ∃ D'k : C(ClosedD2, M),
        (∀ z : BoundaryS1, D'k (boundaryS1ToD2 z) = (D k).core (boundaryS1ToD2 z)) ∧
        Disjoint (D'k '' {x : ClosedD2 | (x : Euc 2) ∈ OpenD2})
          (K ∪ ⋃ i : ι, Set.range (F' i).core) ∧
        Set.range D'k ⊆ Set.range (D k).core ∪
          ⋃ a : Fin (m k), (GD.chart (hitDisc k a)).chart.imgBall ∪
            Set.range (GD.dual (hitDisc k a)).core ∧
        HasControlDiameter r η (Set.range D'k) := by
    intro k
    exact surgical_disc_replacement_via_duals F' GD (D k).core
      ((hD_small k).mono (D k).range_core_subset)
      {x : ClosedD2 | (x : Euc 2) ∈ OpenD2}
      (hitDisc k) (u k) (ρ k) (hρ k) (hB_in_open k) (hB_pw k)
      (hD_int_out k) (hD_bdy_chart k)
  choose D' hD'_bdy hD'_intDisj hD'_ran hD'_small using hsurg
  let TubedW : κ → Set M := fun k =>
    Set.range (D k).framing ∪
    (⋃ a : Fin (m k), wtubes k a) ∪
    (⋃ a : Fin (m k), Set.range ((GD.dual (hitDisc k a)).parallelPushoff (woff k a)))
  let CoreTraceW : κ → Set M := fun k =>
    Set.range (D k).core ∪
    (⋃ a : Fin (m k), wtubes k a) ∪
    (⋃ a : Fin (m k), Set.range ((GD.dual (hitDisc k a)).parallelPushoff (woff k a)))
  -- Step 3: 2-step bidirectional `< δ` hop from EVERY `x ∈ TubedW k` to `Set.range (D k).framing`!
  have h2hopW : ∀ (k : κ) (x : M), x ∈ TubedW k →
      ∃ b a : M, a ∈ Set.range (D k).framing ∧
        dist (r x) (r b) < δ (r x) ∧ dist (r b) (r x) < δ (r b) ∧
        dist (r b) (r a) < δ (r b) ∧ dist (r a) (r b) < δ (r a) := by
    intro k x hx
    rcases hx with (hxD | hxT) | hxP
    · exact ⟨x, x, hxD,
        by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _,
        by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _⟩
    · rcases mem_iUnion.mp hxT with ⟨a, ha⟩
      have hpa_chart : hitPt k a ∈ (hitChart k a).chart.imgBall :=
        (hitChart k a).center_mem_imgBall
      exact ⟨hitPt k a, hitPt k a, (D k).range_core_subset (hhit_memD k a),
        (hitChart k a).imgBall_small x (hwt_sub k a ha) (hitPt k a) hpa_chart,
        (hitChart k a).imgBall_small (hitPt k a) hpa_chart x (hwt_sub k a ha),
        by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _⟩
    · rcases mem_iUnion.mp hxP with ⟨a, ha⟩
      let j := hitDisc k a
      have hx_dual : x ∈ Set.range (GD.dual j).framing :=
        (GD.dual j).range_parallelPushoff_subset (woff k a) ha
      have hdualPt_dual : GD.hitPt j ∈ Set.range (GD.dual j).framing :=
        (GD.dual j).range_core_subset ⟨GD.pole j, GD.hitPt_eq_dual j⟩
      have hdualPt_F : GD.hitPt j ∈ Set.range (F' j).framing :=
        (F' j).range_core_subset (GD.hitPt_mem_disc j)
      have hhitPt_F : hitPt k a ∈ Set.range (F' j).framing :=
        (F' j).range_core_subset (hhit_memF k a)
      exact ⟨GD.hitPt j, hitPt k a, (D k).range_core_subset (hhit_memD k a),
        GD.dual_small j x hx_dual (GD.hitPt j) hdualPt_dual,
        GD.dual_small j (GD.hitPt j) hdualPt_dual x hx_dual,
        hF'_small j (GD.hitPt j) hdualPt_F (hitPt k a) hhitPt_F,
        hF'_small j (hitPt k a) hhitPt_F (GD.hitPt j) hdualPt_F⟩
  -- 2-step `< δ` hop from every `x ∈ Set.range (D' k)` to `Set.range (D k).framing` (for `LocallyFinite D'`)!
  have h2hopD' : ∀ (k : κ) (x : M), x ∈ Set.range (D' k) →
      ∃ b a : M, a ∈ Set.range (D k).framing ∧
        dist (r x) (r b) < δ (r x) ∧ dist (r b) (r a) < δ (r b) := by
    intro k x hx
    rcases hD'_ran k hx with hxD | hxU
    · exact ⟨x, x, (D k).range_core_subset hxD,
        by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _⟩
    · rcases mem_iUnion.mp hxU with ⟨a, hxa⟩
      let j := hitDisc k a
      have hdualPt_chart : GD.hitPt j ∈ (GD.chart j).chart.imgBall :=
        (GD.chart j).center_mem_imgBall
      have hdualPt_dual : GD.hitPt j ∈ Set.range (GD.dual j).framing :=
        (GD.dual j).range_core_subset ⟨GD.pole j, GD.hitPt_eq_dual j⟩
      have hdualPt_F : GD.hitPt j ∈ Set.range (F' j).framing :=
        (F' j).range_core_subset (GD.hitPt_mem_disc j)
      have hhitPt_F : hitPt k a ∈ Set.range (F' j).framing :=
        (F' j).range_core_subset (hhit_memF k a)
      rcases hxa with hxC | hxG
      · exact ⟨GD.hitPt j, hitPt k a, (D k).range_core_subset (hhit_memD k a),
          (GD.chart j).imgBall_small x hxC (GD.hitPt j) hdualPt_chart,
          hF'_small j (GD.hitPt j) hdualPt_F (hitPt k a) hhitPt_F⟩
      · exact ⟨GD.hitPt j, hitPt k a, (D k).range_core_subset (hhit_memD k a),
          GD.dual_small j x ((GD.dual j).range_core_subset hxG) (GD.hitPt j) hdualPt_dual,
          hF'_small j (GD.hitPt j) hdualPt_F (hitPt k a) hhitPt_F⟩
  have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine ⟨wtubes, woff, D',
    fun k => distinctNonzeroOffsets_ne_zero (m k),
    fun k => distinctNonzeroOffsets_injective (m k),
    hwt_sub,
    hwt_hom, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hD'_bdy, hD'_intDisj, hD'_small, ?_⟩
  · rintro k _ ⟨p, rfl⟩
    exact Or.inl (Or.inl ⟨p.1, (D k).agrees_boundary p⟩)
  · intro k x hx
    rcases hx with (hxD | hxT) | hxP
    · exact Or.inl (Or.inl ((D k).range_core_subset hxD))
    · exact Or.inl (Or.inr hxT)
    · exact Or.inr hxP
  · intro k
    exact ((isCompact_range (D k).framing.continuous).union (isCompact_iUnion (hwt_cpt k))).union
      (isCompact_iUnion fun a =>
        isCompact_range ((GD.dual (hitDisc k a)).parallelPushoff (woff k a)).continuous)
  · intro k
    exact Disjoint.union_left
      (Disjoint.union_left (D k).disjoint_K (disjoint_iUnion_left.mpr (hwt_disj k)))
      (disjoint_iUnion_left.mpr fun a => (GD.dual (hitDisc k a)).parallelPushoff_disjoint_K (woff k a))
  · intro k
    have htrT : IsSmooth2DTrace (⋃ a : Fin (m k), wtubes k a) := by
      have heq : (⋃ a : Fin (m k), wtubes k a) = ⋃ a ∈ (Finset.univ : Finset (Fin (m k))), wtubes k a := by
        ext x; simp
      rw [heq]
      exact isSmooth2DTrace_biUnion_finset Finset.univ fun a _ => hwt_tr k a
    have htrP : IsSmooth2DTrace (⋃ a : Fin (m k),
        Set.range ((GD.dual (hitDisc k a)).parallelPushoff (woff k a))) := by
      have heq : (⋃ a : Fin (m k),
          Set.range ((GD.dual (hitDisc k a)).parallelPushoff (woff k a))) =
          ⋃ a ∈ (Finset.univ : Finset (Fin (m k))),
            Set.range ((GD.dual (hitDisc k a)).parallelPushoff (woff k a)) := by ext x; simp
      rw [heq]
      exact isSmooth2DTrace_biUnion_finset Finset.univ fun a _ =>
        (GD.dual (hitDisc k a)).isSmooth2DTrace_parallelPushoff (woff k a)
    exact ((D k).isSmooth2DTrace_core.union htrT).union htrP
  · intro k
    refine hasControlDiameter_of_chain (N := 5) (by omega) fun x hx y hy => ?_
    obtain ⟨bx, ax, hax, hxbx, _, hbxax, _⟩ := h2hopW k x hx
    obtain ⟨by_, ay, hay, _, hbyy, _, hayby⟩ := h2hopW k y hy
    refine ⟨![x, bx, ax, ay, by_, y], rfl, rfl, fun j => ?_⟩
    fin_cases j
    · exact hxbx
    · exact hbxax
    · exact hD_small k ax hax ay hay
    · exact hayby
    · exact hbyy
  · refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r hD_lf ?_
    intro R
    obtain ⟨M₁, _, hM₁⟩ := exists_bound_controlRadius_on_Iic δ R
    obtain ⟨M₂, _, hM₂⟩ := exists_bound_controlRadius_on_Iic δ (R + M₁)
    refine ⟨R + M₁ + M₂, fun k x hx hxR => ?_⟩
    obtain ⟨b, a, ha, hxb, _, hba, _⟩ := h2hopW k x hx
    have hδx : δ (r x) ≤ M₁ := hM₁ (r x) hxR
    have hrb : (r b).1 ≤ R + M₁ := by
      have habs : |(r x).1 - (r b).1| < δ (r x) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hxb
      linarith [(abs_lt.mp habs).1]
    have hδb : δ (r b) ≤ M₂ := hM₂ (r b) hrb
    have hra : (r a).1 ≤ R + M₁ + M₂ := by
      have habs : |(r b).1 - (r a).1| < δ (r b) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hba
      linarith [(abs_lt.mp habs).1]
    exact ⟨a, ha, hra⟩
  · refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r hD_lf ?_
    intro R
    obtain ⟨M₁, _, hM₁⟩ := exists_bound_controlRadius_on_Iic δ R
    obtain ⟨M₂, _, hM₂⟩ := exists_bound_controlRadius_on_Iic δ (R + M₁)
    refine ⟨R + M₁ + M₂, fun k x hx hxR => ?_⟩
    obtain ⟨b, a, ha, hxb, hba⟩ := h2hopD' k x hx
    have hδx : δ (r x) ≤ M₁ := hM₁ (r x) hxR
    have hrb : (r b).1 ≤ R + M₁ := by
      have habs : |(r x).1 - (r b).1| < δ (r x) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hxb
      linarith [(abs_lt.mp habs).1]
    have hδb : δ (r b) ≤ M₂ := hM₂ (r b) hrb
    have hra : (r a).1 ≤ R + M₁ + M₂ := by
      have habs : |(r b).1 - (r a).1| < δ (r b) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hba
      linarith [(abs_lt.mp habs).1]
    exact ⟨a, ha, hra⟩

end ControlledWhitneyCirclesAndTubing

/-! ## Part 3 — Clifford Torus Capped Surfaces `Σ^c_k`, Symmetric Contraction `S_k`, & BKKPR Prop. 16.1(7)–(11) Assembly -/

section CliffordCappedSurfacesAndProp16_1Assembly

/-! ### 3.1 Algebraic Cancellation for `S_k`, Push-Off `W_k`, and Capped Surfaces `Σ^c_k` -/

/-- **BKKPR Proposition 16.1(7)–(11) Algebraic Cancellation Theorem (`prop16_1_algebraic_cancellation`)**:
Models ANY finite cluster of paired crossings (`μ`) and base discs `F'` (`β`) across the two
algebraic contraction stages of BKKPR Figs. 16.4–16.5:
1. **Stage A (Clifford tori `Σ_k` + caps tubed into `G'` → parallel symmetric contraction `S_k`)**:
   By `IntersectionPairing4D.clifford_torus_dual_sphere_vanishing`:
   - `λ(S_ℓ, W_m) = λ(W_m, S_ℓ) = δ_{ℓ,m}` (geometrically/algebraically dual to the Whitney discs!),
   - `λ(S_ℓ, S_m) = 0`, `μ(S_ℓ) = 0`, and `e(S_ℓ) = 0` (framed!),
   - `geomInterCount(S_ℓ, F'_i) = 0` (completely disjoint from all `F'_i`!).
2. **Stage B (Final capped surfaces `Σ^c_k` after pushing `D'_k` off `S_k` to `W_k` and tubing caps
   off `W_k` into `S_k` → contractions `C_k`)**:
   By `IntersectionPairing4D.symmetric_contraction_intersections`, the contractions `C_ℓ` satisfy:
   - `λ(C_ℓ, C_m) = 0`, `μ(C_ℓ) = 0`, and `e(C_ℓ) = 0`,
   - `λ(C_ℓ, W_m) = λ(Σ^c_ℓ, W_m)`! -/
theorem prop16_1_algebraic_cancellation
    {μ β : Type*} [DecidableEq μ] [DecidableEq β]
    -- Stage A: Clifford tori `Σ_k` with caps tubed into `G'` (disjoint from `F'_i`)
    (R_cl : IntersectionRecord (CappedSheet μ (HcobExternal μ β)))
    (hsys_cl : IsCappedSurfaceSystem R_cl)
    (hdual_W : ∀ ℓ m : μ,
      algInter R_cl (.body ℓ) (.other (.whitney m)) = if ℓ = m then 1 else 0)
    (hdisj_F : ∀ p ∈ R_cl.pts, ∀ (ℓ : μ) (i : β),
      p.isBetween (.body ℓ) (.other (.base i)) = false ∧
      p.isBetween (.capA ℓ) (.other (.base i)) = false ∧
      p.isBetween (.capB ℓ) (.other (.base i)) = false)
    -- Stage B: Capped surfaces `Σ^c_k` after pushing `D'_k` off `S_k` → `W_k` and tubing caps into `S_k`
    (R_final : IntersectionRecord (CappedSheet μ (HcobExternal μ β)))
    (hsys_final : IsCappedSurfaceSystem R_final) :
    let S := contractCapped R_cl
    let C := contractCapped R_final
    -- Stage A (`S_k` sphere-factory vanishing & duality with `W_k` & disjointness from `F'`):
    (∀ ℓ m : μ, algInter S (Sum.inl ℓ) (Sum.inr (.whitney m)) = if ℓ = m then 1 else 0) ∧
    (∀ ℓ m : μ, algInter S (Sum.inr (.whitney m)) (Sum.inl ℓ) = if ℓ = m then 1 else 0) ∧
    (∀ ℓ m : μ, algInter S (Sum.inl ℓ) (Sum.inl m) = 0) ∧
    (∀ ℓ : μ, selfInter S (Sum.inl ℓ) = 0) ∧
    (∀ ℓ : μ, S.euler (Sum.inl ℓ) = 0) ∧
    (∀ (ℓ : μ) (i : β), geomInterCount S (Sum.inl ℓ) (Sum.inr (.base i)) = 0) ∧
    -- Stage B (`C_ℓ` exact algebraic cancellation `λ(C_ℓ, C_m) = μ(C_ℓ) = e(C_ℓ) = 0`):
    (∀ ℓ m : μ, algInter C (Sum.inl ℓ) (Sum.inl m) = 0) ∧
    (∀ ℓ : μ, selfInter C (Sum.inl ℓ) = 0) ∧
    (∀ ℓ : μ, C.euler (Sum.inl ℓ) = 0) ∧
    (∀ ℓ m : μ, algInter C (Sum.inl ℓ) (Sum.inr (.whitney m)) =
      algInter R_final (.body ℓ) (.other (.whitney m))) := by
  obtain ⟨hSW, hWS, hSS, hmuS, heulS, hdisjSF⟩ :=
    clifford_torus_dual_sphere_vanishing R_cl hsys_cl hdual_W hdisj_F
  obtain ⟨hCC, hmuC, heulC, hCW, _, _⟩ :=
    symmetric_contraction_intersections R_final hsys_final
  exact ⟨hSW, hWS, hSS, hmuS, heulS, hdisjSF, hCC, hmuC, heulC, fun ℓ m => hCW ℓ (.whitney m)⟩

/-! ### 3.2 Single-Crossing Clifford Capped Surface, Dual Cap Tubing & Sphere-Factory Contraction -/

/-- **Single-Crossing Clifford Torus, Dual-Tubed Caps, & Parallel Symmetric Contraction
(`clifford_capped_surface_and_contraction_at_crossing`)** (BKKPR Figs. 16.4–16.5):
At a transverse crossing `T` between `(F' iA).core` and `(F' iB).core` (`p ∈ Base`), simultaneously:
1. Constructs the embedded Clifford torus `TC` + smooth 2D trace `torus2D` + normal `CInfFramedDisc`
   caps `capA, capB` (`KirbyGropeModel4D.resolve_crossing_with_clifford_caps`),
2. Contracts a parallel copy via `BKKPR16_1GeometricCasson4D.manifold_symmetric_contraction_with_smoothTrace`
   and executes `BKKPR16_1GeometricCasson4D.controlled_clifford_sphere_factory_tubing` (with `nTube`
   smooth annulus tubes for tubing caps off `W_k` into `S_k`),
3. Tubes `capA` into a nonzero parallel push-off of `GD.dual iA` and `capB` into a nonzero parallel
   push-off of `GD.dual iB` (avoiding `F'`),
proving compactness, `Disjoint K`, `IsSmooth2DTrace`, and exact `< η` control! -/
theorem clifford_capped_surface_and_contraction_at_crossing
    (η : ControlRadius) :
    let ε_fac : ControlRadius := chainControlRadius η 5 (by omega)
    let δ : ControlRadius := chainControlRadius ε_fac 4 (by omega)
    ∀ {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K Base : Set M} {ι : Type}
      {b : ι → FramedDiskBoundary M K}
      (F' : ∀ i : ι, CInfFramedDisc (b i))
      (hF'_small : ∀ i, HasControlDiameter r δ (Set.range (F' i).framing))
      (GD : GeometricDualSystem r δ K b F')
      (hBase_cpt : IsCompact Base)
      (hBase_disjK : Disjoint Base K)
      (hBase_trace : IsSmooth2DTrace Base)
      (hBase_small : HasControlDiameter r δ Base)
      (iA iB : ι) {p : M} (hpBase : p ∈ Base)
      (hpA : p ∈ Set.range (F' iA).core) (hpB : p ∈ Set.range (F' iB).core)
      (T : SmoothTransverseChart r δ K (Set.range (F' iA).core) (Set.range (F' iB).core) p)
      (nTube : ℕ),
      ∃ (TC : ManifoldCliffordTorusData T.chart)
        (torus2D : Set M)
        (bA bB : FramedDiskBoundary M K)
        (capA : CInfFramedDisc bA) (capB : CInfFramedDisc bB)
        (SC : ManifoldSymmetricContractionData T.chart)
        (ftubes : Fin nTube → Set M)
        (capATube capBTube : Set M)
        (offA offB : ClosedD2),
        let CappedConfig : Set M :=
          Base ∪
          closure torus2D ∪
          Set.range capA.framing ∪
          Set.range capB.framing ∪
          (SC.discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
          (SC.discImm '' Metric.closedBall (0 : Euc2) 1) ∪
          (⋃ j : Fin nTube, ftubes j) ∪
          capATube ∪ capBTube ∪
          Set.range ((GD.dual iA).parallelPushoff offA) ∪
          Set.range ((GD.dual iB).parallelPushoff offB)
        let CappedTrace : Set M :=
          Base ∪
          torus2D ∪
          Set.range capA.core ∪
          Set.range capB.core ∪
          (SC.discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
          (SC.discImm '' Metric.closedBall (0 : Euc2) 1) ∪
          (⋃ j : Fin nTube, ftubes j) ∪
          capATube ∪ capBTube ∪
          Set.range ((GD.dual iA).parallelPushoff offA) ∪
          Set.range ((GD.dual iB).parallelPushoff offB)
        TC.torus ⊆ T.chart.imgBall ∧
        (∃ xA : ClosedD2, capA.core xA ∈ Set.range (F' iA).core) ∧
        (∃ xB : ClosedD2, capB.core xB ∈ Set.range (F' iB).core) ∧
        Pairwise (fun j₁ j₂ => Disjoint (ftubes j₁) (ftubes j₂)) ∧
        (∀ j, Nonempty (ftubes j ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1))) ∧
        (offA : Euc 2) ≠ 0 ∧ (offB : Euc 2) ≠ 0 ∧
        Base ⊆ CappedConfig ∧
        CappedTrace ⊆ CappedConfig ∧
        IsCompact CappedConfig ∧
        Disjoint CappedConfig K ∧
        IsSmooth2DTrace CappedTrace ∧
        HasControlDiameter r η CappedConfig := by
  intro ε_fac δ M _ _ _ r K Base ι b F' hF'_small GD hBase_cpt hBase_disjK hBase_trace hBase_small
    iA iB p hpBase hpA hpB T nTube
  have hδ_le_fac : ∀ t : HalfLine, δ t ≤ ε_fac t := fun t => by
    have h := chainControlRadius_le ε_fac (N := 4) (by omega) t
    have hpos := ε_fac.pos t
    linarith
  -- Step 1: Invoke `controlled_clifford_sphere_factory_tubing ε_fac` on the single crossing `T`!
  obtain ⟨TCf, torf, bAf, bBf, capAf, capBf, SCf, ftubesf,
    hTC_sub, hhitA, hhitB, hft_pw, hft_hom, hBase_subF, hTr_subF, hFac_cpt, hFac_disjK, hFac_tr,
    hFac_small, _⟩ :=
    controlled_clifford_sphere_factory_tubing ε_fac hBase_cpt hBase_disjK hBase_trace hBase_small
      (m := 1) (fun _ => Set.range (F' iA).core) (fun _ => Set.range (F' iB).core)
      (fun _ => p) (fun _ => hpBase) (fun _ => T) (fun _ => nTube)
  -- Step 2: Build smooth annulus tubes for tubing `capA` into `GD.dual iA` and `capB` into `GD.dual iB`!
  obtain ⟨_, _, tAs, htA_sub, htA_disjK, htA_cpt, htA_tr, _, _, _⟩ :=
    exists_parallel_smooth_annulus_tubes_in_chart (GD.chart iA).chart 1
  obtain ⟨_, _, tBs, htB_sub, htB_disjK, htB_cpt, htB_tr, _, _, _⟩ :=
    exists_parallel_smooth_annulus_tubes_in_chart (GD.chart iB).chart 1
  let offA : ClosedD2 := distinctNonzeroOffsets 2 0
  let offB : ClosedD2 := distinctNonzeroOffsets 2 1
  have hoffA_ne : (offA : Euc 2) ≠ 0 := distinctNonzeroOffsets_ne_zero 2 0
  have hoffB_ne : (offB : Euc 2) ≠ 0 := distinctNonzeroOffsets_ne_zero 2 1
  -- Unwrap the `Fin 1` unions from `controlled_clifford_sphere_factory_tubing` cleanly!
  let FacC : Set M :=
    Base ∪
    (⋃ a : Fin 1, closure (torf a)) ∪
    (⋃ a : Fin 1, Set.range (capAf a).framing) ∪
    (⋃ a : Fin 1, Set.range (capBf a).framing) ∪
    (⋃ a : Fin 1, (SCf a).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
    (⋃ a : Fin 1, (SCf a).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
    (⋃ a : Fin 1, ⋃ j : Fin nTube, ftubesf a j)
  let FacT : Set M :=
    Base ∪
    (⋃ a : Fin 1, torf a) ∪
    (⋃ a : Fin 1, Set.range (capAf a).core) ∪
    (⋃ a : Fin 1, Set.range (capBf a).core) ∪
    (⋃ a : Fin 1, (SCf a).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
    (⋃ a : Fin 1, (SCf a).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
    (⋃ a : Fin 1, ⋃ j : Fin nTube, ftubesf a j)
  have hFacC_eq :
      Base ∪ closure (torf 0) ∪ Set.range (capAf 0).framing ∪ Set.range (capBf 0).framing ∪
      ((SCf 0).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
      ((SCf 0).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
      (⋃ j : Fin nTube, ftubesf 0 j) = FacC := by
    ext x
    simp only [FacC, mem_union, mem_iUnion]
    have h1 : ∀ P : Fin 1 → Prop, (∃ a : Fin 1, P a) ↔ P 0 := fun P =>
      ⟨fun ⟨a, ha⟩ => by rwa [Fin.eq_zero a] at ha, fun h => ⟨0, h⟩⟩
    simp only [h1]
  have hFacT_eq :
      Base ∪ torf 0 ∪ Set.range (capAf 0).core ∪ Set.range (capBf 0).core ∪
      ((SCf 0).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
      ((SCf 0).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
      (⋃ j : Fin nTube, ftubesf 0 j) = FacT := by
    ext x
    simp only [FacT, mem_union, mem_iUnion]
    have h1 : ∀ P : Fin 1 → Prop, (∃ a : Fin 1, P a) ↔ P 0 := fun P =>
      ⟨fun ⟨a, ha⟩ => by rwa [Fin.eq_zero a] at ha, fun h => ⟨0, h⟩⟩
    simp only [h1]
  refine ⟨TCf 0, torf 0, bAf 0, bBf 0, capAf 0, capBf 0, SCf 0, ftubesf 0, tAs 0, tBs 0, offA, offB,
    hTC_sub 0, hhitA 0, hhitB 0, hft_pw 0, hft_hom 0, hoffA_ne, hoffB_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Base ⊆ CappedConfig`
    rw [hFacC_eq]
    exact hBase_subF.trans (subset_union_left.trans (subset_union_left.trans
      (subset_union_left.trans subset_union_left)))
  · -- `CappedTrace ⊆ CappedConfig`
    rw [hFacT_eq, hFacC_eq]
    intro x hx
    rcases hx with (((hxF | hxA) | hxB) | hxPA) | hxPB
    · exact Or.inl (Or.inl (Or.inl (Or.inl (hTr_subF hxF))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hxA)))
    · exact Or.inl (Or.inl (Or.inr hxB))
    · exact Or.inl (Or.inr hxPA)
    · exact Or.inr hxPB
  · -- `IsCompact CappedConfig`
    rw [hFacC_eq]
    exact (((hFac_cpt.union (htA_cpt 0)).union (htB_cpt 0)).union
      (isCompact_range ((GD.dual iA).parallelPushoff offA).continuous)).union
      (isCompact_range ((GD.dual iB).parallelPushoff offB).continuous)
  · -- `Disjoint CappedConfig K`
    rw [hFacC_eq]
    exact Disjoint.union_left
      (Disjoint.union_left
        (Disjoint.union_left
          (Disjoint.union_left hFac_disjK (htA_disjK 0))
          (htB_disjK 0))
        ((GD.dual iA).parallelPushoff_disjoint_K offA))
      ((GD.dual iB).parallelPushoff_disjoint_K offB)
  · -- `IsSmooth2DTrace CappedTrace`
    rw [hFacT_eq]
    exact (((hFac_tr.union (htA_tr 0)).union (htB_tr 0)).union
      ((GD.dual iA).isSmooth2DTrace_parallelPushoff offA)).union
      ((GD.dual iB).isSmooth2DTrace_parallelPushoff offB)
  · -- `HasControlDiameter r η CappedConfig` via exact 5-step `< ε_fac`-chain!
    rw [hFacC_eq]
    -- Every `x` in the 5-way union has a 2-step `< ε_fac`-hop to `p ∈ Base ⊆ FacC`!
    have h2hop : ∀ x ∈ FacC ∪ tAs 0 ∪ tBs 0 ∪
        Set.range ((GD.dual iA).parallelPushoff offA) ∪
        Set.range ((GD.dual iB).parallelPushoff offB),
        ∃ bPt : M,
          dist (r x) (r bPt) < ε_fac (r x) ∧ dist (r bPt) (r x) < ε_fac (r bPt) ∧
          dist (r bPt) (r p) < ε_fac (r bPt) ∧ dist (r p) (r bPt) < ε_fac (r p) := by
      have hp_Fac : p ∈ FacC := hBase_subF hpBase
      have hpA_F : p ∈ Set.range (F' iA).framing := (F' iA).range_core_subset hpA
      have hpB_F : p ∈ Set.range (F' iB).framing := (F' iB).range_core_subset hpB
      have hdA_chart : GD.hitPt iA ∈ (GD.chart iA).chart.imgBall :=
        (GD.chart iA).center_mem_imgBall
      have hdB_chart : GD.hitPt iB ∈ (GD.chart iB).chart.imgBall :=
        (GD.chart iB).center_mem_imgBall
      have hdA_F : GD.hitPt iA ∈ Set.range (F' iA).framing :=
        (F' iA).range_core_subset (GD.hitPt_mem_disc iA)
      have hdB_F : GD.hitPt iB ∈ Set.range (F' iB).framing :=
        (F' iB).range_core_subset (GD.hitPt_mem_disc iB)
      have hdA_G : GD.hitPt iA ∈ Set.range (GD.dual iA).framing :=
        (GD.dual iA).range_core_subset ⟨GD.pole iA, GD.hitPt_eq_dual iA⟩
      have hdB_G : GD.hitPt iB ∈ Set.range (GD.dual iB).framing :=
        (GD.dual iB).range_core_subset ⟨GD.pole iB, GD.hitPt_eq_dual iB⟩
      intro x hx
      rcases hx with (((hxF | hxTA) | hxTB) | hxPA) | hxPB
      · exact ⟨p, hFac_small x hxF p hp_Fac, hFac_small p hp_Fac x hxF,
          by rw [dist_self]; exact ε_fac.pos _, by rw [dist_self]; exact ε_fac.pos _⟩
      · exact ⟨GD.hitPt iA,
          lt_of_lt_of_le ((GD.chart iA).imgBall_small x (htA_sub 0 hxTA) (GD.hitPt iA) hdA_chart) (hδ_le_fac _),
          lt_of_lt_of_le ((GD.chart iA).imgBall_small (GD.hitPt iA) hdA_chart x (htA_sub 0 hxTA)) (hδ_le_fac _),
          lt_of_lt_of_le (hF'_small iA (GD.hitPt iA) hdA_F p hpA_F) (hδ_le_fac _),
          lt_of_lt_of_le (hF'_small iA p hpA_F (GD.hitPt iA) hdA_F) (hδ_le_fac _)⟩
      · exact ⟨GD.hitPt iB,
          lt_of_lt_of_le ((GD.chart iB).imgBall_small x (htB_sub 0 hxTB) (GD.hitPt iB) hdB_chart) (hδ_le_fac _),
          lt_of_lt_of_le ((GD.chart iB).imgBall_small (GD.hitPt iB) hdB_chart x (htB_sub 0 hxTB)) (hδ_le_fac _),
          lt_of_lt_of_le (hF'_small iB (GD.hitPt iB) hdB_F p hpB_F) (hδ_le_fac _),
          lt_of_lt_of_le (hF'_small iB p hpB_F (GD.hitPt iB) hdB_F) (hδ_le_fac _)⟩
      · have hxG := (GD.dual iA).range_parallelPushoff_subset offA hxPA
        exact ⟨GD.hitPt iA,
          lt_of_lt_of_le (GD.dual_small iA x hxG (GD.hitPt iA) hdA_G) (hδ_le_fac _),
          lt_of_lt_of_le (GD.dual_small iA (GD.hitPt iA) hdA_G x hxG) (hδ_le_fac _),
          lt_of_lt_of_le (hF'_small iA (GD.hitPt iA) hdA_F p hpA_F) (hδ_le_fac _),
          lt_of_lt_of_le (hF'_small iA p hpA_F (GD.hitPt iA) hdA_F) (hδ_le_fac _)⟩
      · have hxG := (GD.dual iB).range_parallelPushoff_subset offB hxPB
        exact ⟨GD.hitPt iB,
          lt_of_lt_of_le (GD.dual_small iB x hxG (GD.hitPt iB) hdB_G) (hδ_le_fac _),
          lt_of_lt_of_le (GD.dual_small iB (GD.hitPt iB) hdB_G x hxG) (hδ_le_fac _),
          lt_of_lt_of_le (hF'_small iB (GD.hitPt iB) hdB_F p hpB_F) (hδ_le_fac _),
          lt_of_lt_of_le (hF'_small iB p hpB_F (GD.hitPt iB) hdB_F) (hδ_le_fac _)⟩
    refine hasControlDiameter_of_chain (N := 5) (by omega) fun x hx y hy => ?_
    obtain ⟨bx, hxbx, _, hbxp, _⟩ := h2hop x hx
    obtain ⟨by_, _, hbyy, _, hpby⟩ := h2hop y hy
    refine ⟨![x, bx, p, p, by_, y], rfl, rfl, fun j => ?_⟩
    fin_cases j
    · exact hxbx
    · exact hbxp
    · change dist (r p) (r p) < ε_fac (r p); rw [dist_self]; exact ε_fac.pos _
    · exact hpby
    · exact hbyy

/-! ### 3.3 Complete Controlled BKKPR Prop. 16.1(1)–(11) Assembly (`controlled_prop16_1_assembly_4d`) -/

/-- Input package for the complete BKKPR Proposition 16.1(1)–(11) geometric assembly at scale `δ`:
modified discs `F'`, geometrically dual spheres `GD`, Whitney pairs `κ` with crossing charts
`crossChart k` between `F' (sheetA k)` and `F' (sheetB k)`, smooth framed immersed Whitney discs
`D k` meeting `F'` transversely at finitely many interior points `a : Fin (m k)`, and sphere-factory
tube multiplicities `nTube k`. -/
structure Prop16_1AssemblyInput
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι) where
  F' : ∀ i : ι, CInfFramedDisc (P.boundary i)
  F'_small : ∀ i, HasControlDiameter r δ (Set.range (F' i).framing)
  GD : GeometricDualSystem r δ K P.boundary F'
  κ : Type
  sheetA : κ → ι
  sheetB : κ → ι
  crossPt : κ → M
  crossPt_memA : ∀ k, crossPt k ∈ Set.range (F' (sheetA k)).core
  crossPt_memB : ∀ k, crossPt k ∈ Set.range (F' (sheetB k)).core
  crossChart : ∀ k, SmoothTransverseChart r δ K
    (Set.range (F' (sheetA k)).core) (Set.range (F' (sheetB k)).core) (crossPt k)
  b_W : κ → FramedDiskBoundary M K
  D : ∀ k : κ, CInfFramedDisc (b_W k)
  D_small : ∀ k, HasControlDiameter r δ (Set.range (D k).framing)
  D_lf : LocallyFinite (fun k => Set.range (D k).framing)
  crossPt_memD : ∀ k, crossPt k ∈ Set.range (D k).core
  m : κ → ℕ
  hitDisc : ∀ k, Fin (m k) → ι
  hitPt : ∀ k, Fin (m k) → M
  hitPt_memD : ∀ k a, hitPt k a ∈ Set.range (D k).core
  hitPt_memF : ∀ k a, hitPt k a ∈ Set.range (F' (hitDisc k a)).core
  hitChart : ∀ k a, SmoothTransverseChart r δ K
    (Set.range (F' (hitDisc k a)).core) (Set.range (D k).core) (hitPt k a)
  u : ∀ k, Fin (m k) → Euc 2
  ρ : ∀ k, Fin (m k) → ℝ
  ρ_pos : ∀ k a, 0 < ρ k a
  B_in_open : ∀ k a, Metric.closedBall (u k a) (ρ k a) ⊆ OpenD2
  B_pw : ∀ k, Pairwise (fun a₁ a₂ =>
    Disjoint (Metric.closedBall (u k a₁) (ρ k a₁)) (Metric.closedBall (u k a₂) (ρ k a₂)))
  D_int_out : ∀ k (x : ClosedD2), (x : Euc 2) ∈ OpenD2 →
    (∀ a : Fin (m k), (x : Euc 2) ∉ Metric.ball (u k a) (ρ k a)) →
    (D k).core x ∉ K ∪ ⋃ i : ι, Set.range (F' i).core
  D_bdy_chart : ∀ k (a : Fin (m k)) (z : BoundaryS1),
    let pt : ClosedD2 := ⟨u k a + ρ k a • (z : Euc 2),
      Metric.ball_subset_closedBall (B_in_open k a (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos (ρ_pos k a), norm_eq_one_of_boundaryS1, mul_one]))⟩
    (D k).core pt ∈ (GD.chart (hitDisc k a)).chart.scaledEmbed ''
      {y : Euc4 | y ∈ Metric.closedBall (0 : Euc4) 1 ∧ y ∉ DiffTop.PlaneA}
  nTube : κ → ℕ

/-- Step 1 of the assembly below, for an arbitrary input radius `δ` that is small enough. As a statement about
arbitrary radii it spares the kernel comparing the explicit formulas for `δ` and `chainControlRadius η 5 _`. -/
private theorem whitney_tubing_of_assemblyInput
    (η δ : ControlRadius) (hδ_le_fac : ∀ t : HalfLine, δ t ≤ chainControlRadius η 5 (by omega) t)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι) (A : Prop16_1AssemblyInput P) :
      ∃ (wtubes : ∀ k : A.κ, Fin (A.m k) → Set M)
        (woff : ∀ k : A.κ, Fin (A.m k) → ClosedD2)
        (D' : A.κ → C(ClosedD2, M)),
        let TubedW : A.κ → Set M := fun k =>
          Set.range (A.D k).framing ∪
          (⋃ a : Fin (A.m k), wtubes k a) ∪
          (⋃ a : Fin (A.m k),
            Set.range ((A.GD.dual (A.hitDisc k a)).parallelPushoff (woff k a)))
        let CoreTraceW : A.κ → Set M := fun k =>
          Set.range (A.D k).core ∪
          (⋃ a : Fin (A.m k), wtubes k a) ∪
          (⋃ a : Fin (A.m k),
            Set.range ((A.GD.dual (A.hitDisc k a)).parallelPushoff (woff k a)))
        (∀ k a, (woff k a : Euc 2) ≠ 0) ∧
        (∀ k, Function.Injective (woff k)) ∧
        (∀ k a, wtubes k a ⊆ (A.hitChart k a).chart.imgBall) ∧
        (∀ k a, Nonempty (wtubes k a ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1))) ∧
        (∀ k, Set.range (A.b_W k).map ⊆ TubedW k) ∧
        (∀ k, CoreTraceW k ⊆ TubedW k) ∧
        (∀ k, IsCompact (TubedW k)) ∧
        (∀ k, Disjoint (TubedW k) K) ∧
        (∀ k, IsSmooth2DTrace (CoreTraceW k)) ∧
        (∀ k, HasControlDiameter r η (TubedW k)) ∧
        LocallyFinite TubedW ∧
        -- Interior-disjoint continuous Whitney discs `D' k`:
        (∀ k z, D' k (boundaryS1ToD2 z) = (A.D k).core (boundaryS1ToD2 z)) ∧
        (∀ k, Disjoint (D' k '' {x : ClosedD2 | (x : Euc 2) ∈ OpenD2})
          (K ∪ ⋃ i : ι, Set.range (A.F' i).core)) ∧
        (∀ k, HasControlDiameter r η (Set.range (D' k))) ∧
        LocallyFinite (fun k => Set.range (D' k)) := by
  let ε_fac : ControlRadius := chainControlRadius η 5 (by omega)
  -- Upgrade `A.GD` from scale `δ` to scale `ε_fac = chainControlRadius η 5 _` via monotonicity!
  let GD_fac : GeometricDualSystem r ε_fac K P.boundary A.F' :=
    { dual := A.GD.dual
      dual_small := fun i => hasControlDiameter_mono_radius hδ_le_fac (A.GD.dual_small i)
      pole := A.GD.pole
      hitPt := A.GD.hitPt
      hitPt_eq_dual := A.GD.hitPt_eq_dual
      hitPt_mem_disc := A.GD.hitPt_mem_disc
      chart := fun i =>
        { chart := (A.GD.chart i).chart
          center_eq := (A.GD.chart i).center_eq
          scale_four := (A.GD.chart i).scale_four
          imgBall_small := hasControlDiameter_mono_radius hδ_le_fac (A.GD.chart i).imgBall_small
          planeA_subset := (A.GD.chart i).planeA_subset
          planeB_subset := (A.GD.chart i).planeB_subset }
      chart_excl := A.GD.chart_excl
      unique_inter := A.GD.unique_inter
      latR := A.GD.latR
      latR_pos := A.GD.latR_pos
      merCenter := A.GD.merCenter
      merRad := A.GD.merRad
      merRad_pos := A.GD.merRad_pos
      mer_in_ball := A.GD.mer_in_ball
      meridian_match := A.GD.meridian_match }
  let hitChart_fac : ∀ k a, SmoothTransverseChart r ε_fac K
      (Set.range (A.F' (A.hitDisc k a)).core) (Set.range (A.D k).core) (A.hitPt k a) :=
    fun k a =>
      { (A.hitChart k a) with
        imgBall_small := hasControlDiameter_mono_radius hδ_le_fac (A.hitChart k a).imgBall_small }
  exact
    controlled_whitney_disc_tubing_off_F_prime η P A.F'
      (fun i => hasControlDiameter_mono_radius hδ_le_fac (A.F'_small i))
      GD_fac A.b_W A.D
      (fun k => hasControlDiameter_mono_radius hδ_le_fac (A.D_small k))
      A.D_lf A.m A.hitDisc A.hitPt A.hitPt_memD A.hitPt_memF hitChart_fac
      A.u A.ρ A.ρ_pos A.B_in_open A.B_pw A.D_int_out A.D_bdy_chart

set_option maxHeartbeats 400000 in
/-- **Complete Controlled BKKPR Proposition 16.1(1)–(11) 4D Assembly
(`controlled_prop16_1_assembly_4d`)**:
Given ANY target continuous positive control radius `η : ControlRadius`, sets the explicit linear
variable-radius input scale `ε_fac := chainControlRadius η 5 _` and
`δ := chainControlRadius ε_fac 4 _`. For ANY smooth metrizable second-countable 4-manifold `M`,
ANY `P : SmoothCInfDETInput r δ K ι`, and ANY `A : Prop16_1AssemblyInput P`, simultaneously executes:
1. Whitney-disc tubing off `F'` into parallel push-offs of `G'` (`controlled_whitney_disc_tubing_off_F_prime`),
   yielding interior-disjoint continuous Whitney discs `D'_k` avoiding `K ∪ ⋃ F'`,
2. Clifford-torus + normal meridional cap resolution (`KirbyGropeModel4D.resolve_crossing_with_clifford_caps`),
   symmetric contraction `S_k` (`manifold_symmetric_contraction_with_smoothTrace`), and sphere-factory
   tubing (`controlled_clifford_sphere_factory_tubing`) at EVERY paired crossing `k : A.κ`,
3. Tubing `capA_k, capB_k` into parallel push-offs of `G' (sheetA k), G' (sheetB k)` to avoid `F'`,
4. Packaging the complete Prop. 16.1(1)–(11) compact capped-surface configuration `SigmaC_Config k`
   and smooth 2D trace `SigmaC_Trace k`,
proving:
- `∀ k, Set.range (A.b_W k).map ⊆ SigmaC_Config k`,
- `∀ k, SigmaC_Trace k ⊆ SigmaC_Config k`,
- `∀ k, IsCompact (SigmaC_Config k)`,
- `∀ k, Disjoint (SigmaC_Config k) K`,
- `∀ k, IsSmooth2DTrace (SigmaC_Trace k)`,
- `∀ k, Disjoint (D' k '' {x : ClosedD2 | (x : Euc 2) ∈ OpenD2}) (K ∪ ⋃ i, Set.range (A.F' i).core)`,
- **UNCONDITIONAL** variable-radius **`∀ k, HasControlDiameter r η (SigmaC_Config k)`**,
- **UNCONDITIONAL** global **`LocallyFinite SigmaC_Config`**, AND
- Exact algebraic cancellation (`prop16_1_algebraic_cancellation`) `λ(S_ℓ, S_m) = μ(S_ℓ) = 0`,
  `λ(S_ℓ, W_m) = δ_{ℓ,m}`, `λ(C_ℓ, C_m) = μ(C_ℓ) = 0`! -/
theorem controlled_prop16_1_assembly_4d
    (η : ControlRadius) :
    let ε_fac : ControlRadius := chainControlRadius η 5 (by omega)
    let δ : ControlRadius := chainControlRadius ε_fac 4 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      (P : SmoothCInfDETInput r δ K ι)
      (A : Prop16_1AssemblyInput P),
      ∃ (wtubes : ∀ k : A.κ, Fin (A.m k) → Set M)
        (woff : ∀ k : A.κ, Fin (A.m k) → ClosedD2)
        (D' : A.κ → C(ClosedD2, M))
        (TC : ∀ k : A.κ, ManifoldCliffordTorusData (A.crossChart k).chart)
        (torus2D : A.κ → Set M)
        (bA bB : A.κ → FramedDiskBoundary M K)
        (capA : ∀ k, CInfFramedDisc (bA k))
        (capB : ∀ k, CInfFramedDisc (bB k))
        (SC : ∀ k : A.κ, ManifoldSymmetricContractionData (A.crossChart k).chart)
        (ftubes : ∀ k : A.κ, Fin (A.nTube k) → Set M)
        (capATube capBTube : A.κ → Set M)
        (offA offB : A.κ → ClosedD2),
        let SigmaC_Config : A.κ → Set M := fun k =>
          Set.range (A.D k).framing ∪
          (⋃ a : Fin (A.m k), wtubes k a) ∪
          (⋃ a : Fin (A.m k),
            Set.range ((A.GD.dual (A.hitDisc k a)).parallelPushoff (woff k a))) ∪
          closure (torus2D k) ∪
          Set.range (capA k).framing ∪
          Set.range (capB k).framing ∪
          ((SC k).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
          ((SC k).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
          (⋃ j : Fin (A.nTube k), ftubes k j) ∪
          capATube k ∪ capBTube k ∪
          Set.range ((A.GD.dual (A.sheetA k)).parallelPushoff (offA k)) ∪
          Set.range ((A.GD.dual (A.sheetB k)).parallelPushoff (offB k))
        let SigmaC_Trace : A.κ → Set M := fun k =>
          Set.range (A.D k).core ∪
          (⋃ a : Fin (A.m k), wtubes k a) ∪
          (⋃ a : Fin (A.m k),
            Set.range ((A.GD.dual (A.hitDisc k a)).parallelPushoff (woff k a))) ∪
          torus2D k ∪
          Set.range (capA k).core ∪
          Set.range (capB k).core ∪
          ((SC k).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
          ((SC k).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
          (⋃ j : Fin (A.nTube k), ftubes k j) ∪
          capATube k ∪ capBTube k ∪
          Set.range ((A.GD.dual (A.sheetA k)).parallelPushoff (offA k)) ∪
          Set.range ((A.GD.dual (A.sheetB k)).parallelPushoff (offB k))
        (∀ k, (TC k).torus ⊆ (A.crossChart k).chart.imgBall) ∧
        (∀ k, ∃ xA : ClosedD2, (capA k).core xA ∈ Set.range (A.F' (A.sheetA k)).core) ∧
        (∀ k, ∃ xB : ClosedD2, (capB k).core xB ∈ Set.range (A.F' (A.sheetB k)).core) ∧
        (∀ k, Set.range (A.b_W k).map ⊆ SigmaC_Config k) ∧
        (∀ k, SigmaC_Trace k ⊆ SigmaC_Config k) ∧
        (∀ k, IsCompact (SigmaC_Config k)) ∧
        (∀ k, Disjoint (SigmaC_Config k) K) ∧
        (∀ k, IsSmooth2DTrace (SigmaC_Trace k)) ∧
        (∀ k z, D' k (boundaryS1ToD2 z) = (A.D k).core (boundaryS1ToD2 z)) ∧
        (∀ k, Disjoint (D' k '' {x : ClosedD2 | (x : Euc 2) ∈ OpenD2})
          (K ∪ ⋃ i : ι, Set.range (A.F' i).core)) ∧
        (∀ k, HasControlDiameter r η (Set.range (D' k))) ∧
        (∀ k, HasControlDiameter r η (SigmaC_Config k)) ∧
        LocallyFinite SigmaC_Config ∧
        LocallyFinite (fun k => Set.range (D' k)) ∧
        -- Algebraic cancellation certification on any finite cluster `μ` with `IsCappedSurfaceSystem`:
        (∀ {μ β : Type} [DecidableEq μ] [DecidableEq β]
          (R_cl : IntersectionRecord (CappedSheet μ (HcobExternal μ β)))
          (_hsys_cl : IsCappedSurfaceSystem R_cl)
          (_hdual_W : ∀ ℓ m : μ,
            algInter R_cl (.body ℓ) (.other (.whitney m)) = if ℓ = m then 1 else 0)
          (_hdisj_F : ∀ p ∈ R_cl.pts, ∀ (ℓ : μ) (i : β),
            p.isBetween (.body ℓ) (.other (.base i)) = false ∧
            p.isBetween (.capA ℓ) (.other (.base i)) = false ∧
            p.isBetween (.capB ℓ) (.other (.base i)) = false)
          (R_final : IntersectionRecord (CappedSheet μ (HcobExternal μ β)))
          (_hsys_final : IsCappedSurfaceSystem R_final),
          let S := contractCapped R_cl
          let C := contractCapped R_final
          (∀ ℓ m : μ, algInter S (Sum.inl ℓ) (Sum.inr (.whitney m)) = if ℓ = m then 1 else 0) ∧
          (∀ ℓ m : μ, algInter S (Sum.inl ℓ) (Sum.inl m) = 0) ∧
          (∀ ℓ : μ, selfInter S (Sum.inl ℓ) = 0) ∧
          (∀ ℓ m : μ, algInter C (Sum.inl ℓ) (Sum.inl m) = 0) ∧
          (∀ ℓ : μ, selfInter C (Sum.inl ℓ) = 0)) := by
  intro ε_fac δ M _ _ _ _ r K ι P A
  classical
  have hδ_le_fac : ∀ t : HalfLine, δ t ≤ ε_fac t := fun t => by
    have h := chainControlRadius_le ε_fac (N := 4) (by omega) t
    linarith [ε_fac.pos t]
  -- Helper: any 3-step `< δ`-chain is a single `< ε_fac`-hop (since `δ = chainControlRadius ε_fac 4 _`)!
  have hhop3 : ∀ a b c d : M,
      dist (r a) (r b) < δ (r a) → dist (r b) (r c) < δ (r b) →
      dist (r c) (r d) < δ (r c) → dist (r a) (r d) < ε_fac (r a) := fun a b c d hab hbc hcd => by
    have hle := chainControlRadius_step_bound ε_fac (N := 4) (by omega) (k := 3) (by omega)
      ![r a, r b, r c, r d] (fun j => by fin_cases j <;> assumption)
    have hlt := chainControlRadius_mul_lt ε_fac (N := 4) (by omega) (r a)
    have hpos := δ.pos (r a)
    change dist (r a) (r d) ≤ (2 * (3 : ℝ)) * δ (r a) at hle
    change (2 * (4 : ℝ)) * δ (r a) < ε_fac (r a) at hlt
    linarith
  -- Step 1: Execute controlled Whitney-disc tubing off `F'` into parallel push-offs of `G'`!
  obtain ⟨wtubes, woff, D', _hwoff_ne, _hwoff_inj, hwt_sub, _hwt_hom,
    hW_bdy_sub, hW_tr_sub, hW_cpt, hW_disjK, hW_tr, _hW_small, _hW_lf,
    hD'_bdy, hD'_intDisj, hD'_small, hD'_lf⟩ :=
    whitney_tubing_of_assemblyInput η δ hδ_le_fac P A
  -- Step 2: At each paired crossing `k : A.κ`, run the Clifford torus + contraction sphere factory!
  have hfac_each : ∀ k : A.κ,
      ∃ (TCk : ManifoldCliffordTorusData (A.crossChart k).chart)
        (tork : Set M)
        (bAk bBk : FramedDiskBoundary M K)
        (capAk : CInfFramedDisc bAk) (capBk : CInfFramedDisc bBk)
        (SCk : ManifoldSymmetricContractionData (A.crossChart k).chart)
        (ftubesk : Fin (A.nTube k) → Set M),
        let FacCk : Set M :=
          Set.range (A.D k).core ∪ closure tork ∪
          Set.range capAk.framing ∪ Set.range capBk.framing ∪
          (SCk.discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
          (SCk.discImm '' Metric.closedBall (0 : Euc2) 1) ∪
          (⋃ j : Fin (A.nTube k), ftubesk j)
        let FacTk : Set M :=
          Set.range (A.D k).core ∪ tork ∪
          Set.range capAk.core ∪ Set.range capBk.core ∪
          (SCk.discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
          (SCk.discImm '' Metric.closedBall (0 : Euc2) 1) ∪
          (⋃ j : Fin (A.nTube k), ftubesk j)
        TCk.torus ⊆ (A.crossChart k).chart.imgBall ∧
        (∃ xA : ClosedD2, capAk.core xA ∈ Set.range (A.F' (A.sheetA k)).core) ∧
        (∃ xB : ClosedD2, capBk.core xB ∈ Set.range (A.F' (A.sheetB k)).core) ∧
        FacTk ⊆ FacCk ∧
        IsCompact FacCk ∧
        Disjoint FacCk K ∧
        IsSmooth2DTrace FacTk ∧
        HasControlDiameter r ε_fac FacCk := by
    intro k
    obtain ⟨TCf, torf, bAf, bBf, capAf, capBf, SCf, ftubesf,
      hTC_sub, hhitA, hhitB, _hft_pw, _hft_hom, _hBase_sub, hTr_sub, hCpt, hDisjK, hTr,
      hSmall, _⟩ :=
      controlled_clifford_sphere_factory_tubing ε_fac
        (isCompact_range (A.D k).core.continuous)
        ((A.D k).disjoint_K.mono_left (A.D k).range_core_subset)
        (A.D k).isSmooth2DTrace_core
        ((A.D_small k).mono (A.D k).range_core_subset)
        (m := 1) (fun _ => Set.range (A.F' (A.sheetA k)).core)
        (fun _ => Set.range (A.F' (A.sheetB k)).core)
        (fun _ => A.crossPt k) (fun _ => A.crossPt_memD k)
        (fun _ => A.crossChart k) (fun _ => A.nTube k)
    have hfin1 : ∀ Q : Fin 1 → Prop, (∃ a : Fin 1, Q a) ↔ Q 0 := fun Q =>
      ⟨fun ⟨a, ha⟩ => by rwa [Fin.eq_zero a] at ha, fun h => ⟨0, h⟩⟩
    have hFC_eq :
        Set.range (A.D k).core ∪ closure (torf 0) ∪
        Set.range (capAf 0).framing ∪ Set.range (capBf 0).framing ∪
        ((SCf 0).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
        ((SCf 0).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
        (⋃ j : Fin (A.nTube k), ftubesf 0 j) =
        Set.range (A.D k).core ∪
        (⋃ a : Fin 1, closure (torf a)) ∪
        (⋃ a : Fin 1, Set.range (capAf a).framing) ∪
        (⋃ a : Fin 1, Set.range (capBf a).framing) ∪
        (⋃ a : Fin 1, (SCf a).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
        (⋃ a : Fin 1, (SCf a).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
        (⋃ a : Fin 1, ⋃ j : Fin (A.nTube k), ftubesf a j) := by
      ext x; simp only [mem_union, mem_iUnion, hfin1]
    have hFT_eq :
        Set.range (A.D k).core ∪ torf 0 ∪
        Set.range (capAf 0).core ∪ Set.range (capBf 0).core ∪
        ((SCf 0).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
        ((SCf 0).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
        (⋃ j : Fin (A.nTube k), ftubesf 0 j) =
        Set.range (A.D k).core ∪
        (⋃ a : Fin 1, torf a) ∪
        (⋃ a : Fin 1, Set.range (capAf a).core) ∪
        (⋃ a : Fin 1, Set.range (capBf a).core) ∪
        (⋃ a : Fin 1, (SCf a).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
        (⋃ a : Fin 1, (SCf a).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
        (⋃ a : Fin 1, ⋃ j : Fin (A.nTube k), ftubesf a j) := by
      ext x; simp only [mem_union, mem_iUnion, hfin1]
    refine ⟨TCf 0, torf 0, bAf 0, bBf 0, capAf 0, capBf 0, SCf 0, ftubesf 0,
      hTC_sub 0, hhitA 0, hhitB 0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hFT_eq, hFC_eq]; exact hTr_sub
    · rw [hFC_eq]; exact hCpt
    · rw [hFC_eq]; exact hDisjK
    · rw [hFT_eq]; exact hTr
    · rw [hFC_eq]; exact hSmall
  choose TC torus2D bA bB capA capB SC ftubes
    hTC_sub hhitA hhitB hFac_tr_sub hFac_cpt hFac_disjK hFac_tr hFac_small using hfac_each
  -- Step 3: Build smooth annulus cap-tubing cylinders into `G' (sheetA k)` and `G' (sheetB k)`.
  have hcapA_tube : ∀ k : A.κ,
      ∃ t : Set M,
        t ⊆ (A.GD.chart (A.sheetA k)).chart.imgBall ∧
        Disjoint t K ∧ IsCompact t ∧ IsSmooth2DTrace t := by
    intro k
    obtain ⟨_, _, ts, hsub, hdisj, hcpt, htr, _, _, _⟩ :=
      exists_parallel_smooth_annulus_tubes_in_chart (A.GD.chart (A.sheetA k)).chart 1
    exact ⟨ts 0, hsub 0, hdisj 0, hcpt 0, htr 0⟩
  have hcapB_tube : ∀ k : A.κ,
      ∃ t : Set M,
        t ⊆ (A.GD.chart (A.sheetB k)).chart.imgBall ∧
        Disjoint t K ∧ IsCompact t ∧ IsSmooth2DTrace t := by
    intro k
    obtain ⟨_, _, ts, hsub, hdisj, hcpt, htr, _, _, _⟩ :=
      exists_parallel_smooth_annulus_tubes_in_chart (A.GD.chart (A.sheetB k)).chart 1
    exact ⟨ts 0, hsub 0, hdisj 0, hcpt 0, htr 0⟩
  choose capATube htA_sub htA_disjK htA_cpt htA_tr using hcapA_tube
  choose capBTube htB_sub htB_disjK htB_cpt htB_tr using hcapB_tube
  let offA : A.κ → ClosedD2 := fun _ => distinctNonzeroOffsets 2 0
  let offB : A.κ → ClosedD2 := fun _ => distinctNonzeroOffsets 2 1
  -- Set abbreviations matching the theorem's `SigmaC_Config` and `SigmaC_Trace`:
  let TubedW : A.κ → Set M := fun k =>
    Set.range (A.D k).framing ∪
    (⋃ a : Fin (A.m k), wtubes k a) ∪
    (⋃ a : Fin (A.m k), Set.range ((A.GD.dual (A.hitDisc k a)).parallelPushoff (woff k a)))
  let CoreTraceW : A.κ → Set M := fun k =>
    Set.range (A.D k).core ∪
    (⋃ a : Fin (A.m k), wtubes k a) ∪
    (⋃ a : Fin (A.m k), Set.range ((A.GD.dual (A.hitDisc k a)).parallelPushoff (woff k a)))
  let FacC : A.κ → Set M := fun k =>
    Set.range (A.D k).core ∪ closure (torus2D k) ∪
    Set.range (capA k).framing ∪ Set.range (capB k).framing ∪
    ((SC k).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
    ((SC k).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
    (⋃ j : Fin (A.nTube k), ftubes k j)
  let FacT : A.κ → Set M := fun k =>
    Set.range (A.D k).core ∪ torus2D k ∪
    Set.range (capA k).core ∪ Set.range (capB k).core ∪
    ((SC k).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
    ((SC k).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
    (⋃ j : Fin (A.nTube k), ftubes k j)
  let SigmaC_Config : A.κ → Set M := fun k =>
    Set.range (A.D k).framing ∪
    (⋃ a : Fin (A.m k), wtubes k a) ∪
    (⋃ a : Fin (A.m k), Set.range ((A.GD.dual (A.hitDisc k a)).parallelPushoff (woff k a))) ∪
    closure (torus2D k) ∪
    Set.range (capA k).framing ∪
    Set.range (capB k).framing ∪
    ((SC k).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
    ((SC k).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
    (⋃ j : Fin (A.nTube k), ftubes k j) ∪
    capATube k ∪ capBTube k ∪
    Set.range ((A.GD.dual (A.sheetA k)).parallelPushoff (offA k)) ∪
    Set.range ((A.GD.dual (A.sheetB k)).parallelPushoff (offB k))
  let SigmaC_Trace : A.κ → Set M := fun k =>
    Set.range (A.D k).core ∪
    (⋃ a : Fin (A.m k), wtubes k a) ∪
    (⋃ a : Fin (A.m k), Set.range ((A.GD.dual (A.hitDisc k a)).parallelPushoff (woff k a))) ∪
    torus2D k ∪
    Set.range (capA k).core ∪
    Set.range (capB k).core ∪
    ((SC k).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
    ((SC k).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
    (⋃ j : Fin (A.nTube k), ftubes k j) ∪
    capATube k ∪ capBTube k ∪
    Set.range ((A.GD.dual (A.sheetA k)).parallelPushoff (offA k)) ∪
    Set.range ((A.GD.dual (A.sheetB k)).parallelPushoff (offB k))
  have hUnion13 : ∀ {A₀ A₀' B₁ B₂ C₁ C₂ C₃ C₄ C₅ C₆ D₁ D₂ D₃ D₄ : Set M},
      A₀' ⊆ A₀ →
      A₀ ∪ B₁ ∪ B₂ ∪ C₁ ∪ C₂ ∪ C₃ ∪ C₄ ∪ C₅ ∪ C₆ ∪ D₁ ∪ D₂ ∪ D₃ ∪ D₄ =
      (A₀ ∪ B₁ ∪ B₂) ∪ (A₀' ∪ C₁ ∪ C₂ ∪ C₃ ∪ C₄ ∪ C₅ ∪ C₆) ∪ D₁ ∪ D₂ ∪ D₃ ∪ D₄ := by
    intro A₀ A₀' B₁ B₂ C₁ C₂ C₃ C₄ C₅ C₆ D₁ D₂ D₃ D₄ hsub
    have hW : (A₀ ∪ B₁ ∪ B₂) ∪ A₀' = A₀ ∪ B₁ ∪ B₂ :=
      Set.union_eq_left.mpr (hsub.trans (subset_union_left.trans subset_union_left))
    simp only [← Set.union_assoc, hW]
  have hSigmaC_eq : ∀ k, SigmaC_Config k =
      TubedW k ∪ FacC k ∪ capATube k ∪ capBTube k ∪
      Set.range ((A.GD.dual (A.sheetA k)).parallelPushoff (offA k)) ∪
      Set.range ((A.GD.dual (A.sheetB k)).parallelPushoff (offB k)) :=
    fun k => hUnion13 (A.D k).range_core_subset
  have hSigmaT_eq : ∀ k, SigmaC_Trace k =
      CoreTraceW k ∪ FacT k ∪ capATube k ∪ capBTube k ∪
      Set.range ((A.GD.dual (A.sheetA k)).parallelPushoff (offA k)) ∪
      Set.range ((A.GD.dual (A.sheetB k)).parallelPushoff (offB k)) :=
    fun _ => hUnion13 Subset.rfl
  -- Step 4: EVERY `x ∈ SigmaC_Config k` has a single bidirectional `< ε_fac`-hop to `A.crossPt k`!
  have h1hop : ∀ (k : A.κ) (x : M), x ∈ SigmaC_Config k →
      dist (r x) (r (A.crossPt k)) < ε_fac (r x) ∧
      dist (r (A.crossPt k)) (r x) < ε_fac (r (A.crossPt k)) := by
    intro k x hx
    rw [hSigmaC_eq k] at hx
    let p := A.crossPt k
    have hp_core : p ∈ Set.range (A.D k).core := A.crossPt_memD k
    have hp_fram : p ∈ Set.range (A.D k).framing := (A.D k).range_core_subset hp_core
    have hp_Fac : p ∈ FacC k := by
      simp only [FacC, mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hp_core)))))
    have hpA_F : p ∈ Set.range (A.F' (A.sheetA k)).framing :=
      (A.F' (A.sheetA k)).range_core_subset (A.crossPt_memA k)
    have hpB_F : p ∈ Set.range (A.F' (A.sheetB k)).framing :=
      (A.F' (A.sheetB k)).range_core_subset (A.crossPt_memB k)
    have hdA_chart : A.GD.hitPt (A.sheetA k) ∈ (A.GD.chart (A.sheetA k)).chart.imgBall :=
      (A.GD.chart (A.sheetA k)).center_mem_imgBall
    have hdB_chart : A.GD.hitPt (A.sheetB k) ∈ (A.GD.chart (A.sheetB k)).chart.imgBall :=
      (A.GD.chart (A.sheetB k)).center_mem_imgBall
    have hdA_F : A.GD.hitPt (A.sheetA k) ∈ Set.range (A.F' (A.sheetA k)).framing :=
      (A.F' (A.sheetA k)).range_core_subset (A.GD.hitPt_mem_disc (A.sheetA k))
    have hdB_F : A.GD.hitPt (A.sheetB k) ∈ Set.range (A.F' (A.sheetB k)).framing :=
      (A.F' (A.sheetB k)).range_core_subset (A.GD.hitPt_mem_disc (A.sheetB k))
    have hdA_G : A.GD.hitPt (A.sheetA k) ∈ Set.range (A.GD.dual (A.sheetA k)).framing :=
      (A.GD.dual (A.sheetA k)).range_core_subset
        ⟨A.GD.pole (A.sheetA k), A.GD.hitPt_eq_dual (A.sheetA k)⟩
    have hdB_G : A.GD.hitPt (A.sheetB k) ∈ Set.range (A.GD.dual (A.sheetB k)).framing :=
      (A.GD.dual (A.sheetB k)).range_core_subset
        ⟨A.GD.pole (A.sheetB k), A.GD.hitPt_eq_dual (A.sheetB k)⟩
    rcases hx with ((((hxW | hxF) | hxTA) | hxTB) | hxPA) | hxPB
    · rcases hxW with (hxD | hxWT) | hxWP
      · exact ⟨lt_of_lt_of_le (A.D_small k x hxD p hp_fram) (hδ_le_fac _),
          lt_of_lt_of_le (A.D_small k p hp_fram x hxD) (hδ_le_fac _)⟩
      · rcases mem_iUnion.mp hxWT with ⟨a, ha⟩
        have hpa_chart : A.hitPt k a ∈ (A.hitChart k a).chart.imgBall :=
          (A.hitChart k a).center_mem_imgBall
        have hpa_fram : A.hitPt k a ∈ Set.range (A.D k).framing :=
          (A.D k).range_core_subset (A.hitPt_memD k a)
        exact ⟨hhop3 x (A.hitPt k a) p p
            ((A.hitChart k a).imgBall_small x (hwt_sub k a ha) (A.hitPt k a) hpa_chart)
            (A.D_small k (A.hitPt k a) hpa_fram p hp_fram)
            (by rw [dist_self]; exact δ.pos _),
          hhop3 p (A.hitPt k a) x x
            (A.D_small k p hp_fram (A.hitPt k a) hpa_fram)
            ((A.hitChart k a).imgBall_small (A.hitPt k a) hpa_chart x (hwt_sub k a ha))
            (by rw [dist_self]; exact δ.pos _)⟩
      · rcases mem_iUnion.mp hxWP with ⟨a, ha⟩
        let j := A.hitDisc k a
        have hx_dual : x ∈ Set.range (A.GD.dual j).framing :=
          (A.GD.dual j).range_parallelPushoff_subset (woff k a) ha
        have hdj_dual : A.GD.hitPt j ∈ Set.range (A.GD.dual j).framing :=
          (A.GD.dual j).range_core_subset ⟨A.GD.pole j, A.GD.hitPt_eq_dual j⟩
        have hdj_F : A.GD.hitPt j ∈ Set.range (A.F' j).framing :=
          (A.F' j).range_core_subset (A.GD.hitPt_mem_disc j)
        have hpa_F : A.hitPt k a ∈ Set.range (A.F' j).framing :=
          (A.F' j).range_core_subset (A.hitPt_memF k a)
        have hpa_fram : A.hitPt k a ∈ Set.range (A.D k).framing :=
          (A.D k).range_core_subset (A.hitPt_memD k a)
        exact ⟨hhop3 x (A.GD.hitPt j) (A.hitPt k a) p
            (A.GD.dual_small j x hx_dual (A.GD.hitPt j) hdj_dual)
            (A.F'_small j (A.GD.hitPt j) hdj_F (A.hitPt k a) hpa_F)
            (A.D_small k (A.hitPt k a) hpa_fram p hp_fram),
          hhop3 p (A.hitPt k a) (A.GD.hitPt j) x
            (A.D_small k p hp_fram (A.hitPt k a) hpa_fram)
            (A.F'_small j (A.hitPt k a) hpa_F (A.GD.hitPt j) hdj_F)
            (A.GD.dual_small j (A.GD.hitPt j) hdj_dual x hx_dual)⟩
    · exact ⟨hFac_small k x hxF p hp_Fac, hFac_small k p hp_Fac x hxF⟩
    · exact ⟨hhop3 x (A.GD.hitPt (A.sheetA k)) p p
          ((A.GD.chart (A.sheetA k)).imgBall_small x (htA_sub k hxTA)
            (A.GD.hitPt (A.sheetA k)) hdA_chart)
          (A.F'_small (A.sheetA k) (A.GD.hitPt (A.sheetA k)) hdA_F p hpA_F)
          (by rw [dist_self]; exact δ.pos _),
        hhop3 p (A.GD.hitPt (A.sheetA k)) x x
          (A.F'_small (A.sheetA k) p hpA_F (A.GD.hitPt (A.sheetA k)) hdA_F)
          ((A.GD.chart (A.sheetA k)).imgBall_small (A.GD.hitPt (A.sheetA k)) hdA_chart
            x (htA_sub k hxTA))
          (by rw [dist_self]; exact δ.pos _)⟩
    · exact ⟨hhop3 x (A.GD.hitPt (A.sheetB k)) p p
          ((A.GD.chart (A.sheetB k)).imgBall_small x (htB_sub k hxTB)
            (A.GD.hitPt (A.sheetB k)) hdB_chart)
          (A.F'_small (A.sheetB k) (A.GD.hitPt (A.sheetB k)) hdB_F p hpB_F)
          (by rw [dist_self]; exact δ.pos _),
        hhop3 p (A.GD.hitPt (A.sheetB k)) x x
          (A.F'_small (A.sheetB k) p hpB_F (A.GD.hitPt (A.sheetB k)) hdB_F)
          ((A.GD.chart (A.sheetB k)).imgBall_small (A.GD.hitPt (A.sheetB k)) hdB_chart
            x (htB_sub k hxTB))
          (by rw [dist_self]; exact δ.pos _)⟩
    · have hxG := (A.GD.dual (A.sheetA k)).range_parallelPushoff_subset (offA k) hxPA
      exact ⟨hhop3 x (A.GD.hitPt (A.sheetA k)) p p
          (A.GD.dual_small (A.sheetA k) x hxG (A.GD.hitPt (A.sheetA k)) hdA_G)
          (A.F'_small (A.sheetA k) (A.GD.hitPt (A.sheetA k)) hdA_F p hpA_F)
          (by rw [dist_self]; exact δ.pos _),
        hhop3 p (A.GD.hitPt (A.sheetA k)) x x
          (A.F'_small (A.sheetA k) p hpA_F (A.GD.hitPt (A.sheetA k)) hdA_F)
          (A.GD.dual_small (A.sheetA k) (A.GD.hitPt (A.sheetA k)) hdA_G x hxG)
          (by rw [dist_self]; exact δ.pos _)⟩
    · have hxG := (A.GD.dual (A.sheetB k)).range_parallelPushoff_subset (offB k) hxPB
      exact ⟨hhop3 x (A.GD.hitPt (A.sheetB k)) p p
          (A.GD.dual_small (A.sheetB k) x hxG (A.GD.hitPt (A.sheetB k)) hdB_G)
          (A.F'_small (A.sheetB k) (A.GD.hitPt (A.sheetB k)) hdB_F p hpB_F)
          (by rw [dist_self]; exact δ.pos _),
        hhop3 p (A.GD.hitPt (A.sheetB k)) x x
          (A.F'_small (A.sheetB k) p hpB_F (A.GD.hitPt (A.sheetB k)) hdB_F)
          (A.GD.dual_small (A.sheetB k) (A.GD.hitPt (A.sheetB k)) hdB_G x hxG)
          (by rw [dist_self]; exact δ.pos _)⟩
  -- Step 5: Assemble all 15 conclusions!
  refine ⟨wtubes, woff, D', TC, torus2D, bA, bB, capA, capB, SC, ftubes, capATube, capBTube,
    offA, offB, hTC_sub, hhitA, hhitB, ?_, ?_, ?_, ?_, ?_, hD'_bdy, hD'_intDisj, hD'_small,
    ?_, ?_, hD'_lf, ?_⟩
  · -- `Set.range (A.b_W k).map ⊆ SigmaC_Config k`
    intro k
    change Set.range (A.b_W k).map ⊆ SigmaC_Config k
    rw [hSigmaC_eq k]
    exact (hW_bdy_sub k).trans (subset_union_left.trans (subset_union_left.trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left))))
  · -- `SigmaC_Trace k ⊆ SigmaC_Config k`
    intro k
    change SigmaC_Trace k ⊆ SigmaC_Config k
    rw [hSigmaT_eq k, hSigmaC_eq k]
    intro x hx
    rcases hx with ((((hxW | hxF) | hxTA) | hxTB) | hxPA) | hxPB
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hW_tr_sub k hxW)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hFac_tr_sub k hxF)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hxTA)))
    · exact Or.inl (Or.inl (Or.inr hxTB))
    · exact Or.inl (Or.inr hxPA)
    · exact Or.inr hxPB
  · -- `IsCompact (SigmaC_Config k)`
    intro k
    change IsCompact (SigmaC_Config k)
    rw [hSigmaC_eq k]
    exact (((((hW_cpt k).union (hFac_cpt k)).union (htA_cpt k)).union (htB_cpt k)).union
      (isCompact_range ((A.GD.dual (A.sheetA k)).parallelPushoff (offA k)).continuous)).union
      (isCompact_range ((A.GD.dual (A.sheetB k)).parallelPushoff (offB k)).continuous)
  · -- `Disjoint (SigmaC_Config k) K`
    intro k
    change Disjoint (SigmaC_Config k) K
    rw [hSigmaC_eq k]
    exact Disjoint.union_left
      (Disjoint.union_left
        (Disjoint.union_left
          (Disjoint.union_left
            (Disjoint.union_left (hW_disjK k) (hFac_disjK k))
            (htA_disjK k))
          (htB_disjK k))
        ((A.GD.dual (A.sheetA k)).parallelPushoff_disjoint_K (offA k)))
      ((A.GD.dual (A.sheetB k)).parallelPushoff_disjoint_K (offB k))
  · -- `IsSmooth2DTrace (SigmaC_Trace k)`
    intro k
    change IsSmooth2DTrace (SigmaC_Trace k)
    rw [hSigmaT_eq k]
    exact (((((hW_tr k).union (hFac_tr k)).union (htA_tr k)).union (htB_tr k)).union
      ((A.GD.dual (A.sheetA k)).isSmooth2DTrace_parallelPushoff (offA k))).union
      ((A.GD.dual (A.sheetB k)).isSmooth2DTrace_parallelPushoff (offB k))
  · -- UNCONDITIONAL `HasControlDiameter r η (SigmaC_Config k)`!
    intro k
    change HasControlDiameter r η (SigmaC_Config k)
    refine hasControlDiameter_of_chain (N := 5) (by omega) fun x hx y hy => ?_
    obtain ⟨hxp, _⟩ := h1hop k x hx
    obtain ⟨_, hpy⟩ := h1hop k y hy
    refine ⟨![x, A.crossPt k, y, y, y, y], rfl, rfl, fun j => ?_⟩
    fin_cases j
    · exact hxp
    · exact hpy
    · change dist (r y) (r y) < ε_fac (r y); rw [dist_self]; exact ε_fac.pos _
    · change dist (r y) (r y) < ε_fac (r y); rw [dist_self]; exact ε_fac.pos _
    · change dist (r y) (r y) < ε_fac (r y); rw [dist_self]; exact ε_fac.pos _
  · -- UNCONDITIONAL global `LocallyFinite SigmaC_Config`!
    change LocallyFinite SigmaC_Config
    have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r A.D_lf ?_
    intro R
    obtain ⟨M₁, _, hM₁⟩ := exists_bound_controlRadius_on_Iic ε_fac R
    refine ⟨R + M₁, fun k x hx hxR => ?_⟩
    obtain ⟨hxp, _⟩ := h1hop k x hx
    have hεx : ε_fac (r x) ≤ M₁ := hM₁ (r x) hxR
    have hrp : (r (A.crossPt k)).1 ≤ R + M₁ := by
      have habs : |(r x).1 - (r (A.crossPt k)).1| < ε_fac (r x) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hxp
      linarith [(abs_lt.mp habs).1]
    exact ⟨A.crossPt k, (A.D k).range_core_subset (A.crossPt_memD k), hrp⟩
  · -- Exact algebraic cancellation (`prop16_1_algebraic_cancellation`)!
    intro μ β _ _ R_cl hsys_cl hdual_W hdisj_F R_final hsys_final
    have h := prop16_1_algebraic_cancellation R_cl hsys_cl hdual_W hdisj_F R_final hsys_final
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

end CliffordCappedSurfacesAndProp16_1Assembly

/-! ## Part 4 — Explicit Non-Vacuity Witness on `ℝ⁴` -/

section ExplicitNonVacuityWitnessEuc4

/-! ### 4.1 Model Flat Disc & Bent Opposite-Sign Transverse Disc on `Euc4` -/

/-- Standard flat framed boundary `∂D² × D² ↪ ℝ⁴ \ ∅`. -/
def modelFlatBoundaryEuc4 : FramedDiskBoundary Euc4 (∅ : Set Euc4) where
  map p := handleToEuc4 p.1
  isEmbedding := isEmbedding_handleToEuc4.comp Topology.IsEmbedding.subtypeVal
  disjoint_obstacle := disjoint_empty _

/-- Standard flat `C^∞` framed disc `D² × D² ↪ ℝ⁴` (`extMap = id`). -/
def modelFlatDiscEuc4 : CInfFramedDisc modelFlatBoundaryEuc4 where
  framing := ⟨handleToEuc4, isEmbedding_handleToEuc4.continuous⟩
  agrees_boundary _ := rfl
  disjoint_K := disjoint_empty _
  locally_injective _ := ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h => isEmbedding_handleToEuc4.injective h⟩
  extMap := id
  contMDiff_extMap := contMDiff_id
  extMap_eq _ := rfl

/-- Explicit global `C^∞` polynomial diffeomorphism of `ℝ⁴` bending the flat disc so that it meets
`modelFlatDiscEuc4` transversely at the exact opposite-sign interior pair `(0, -1/2, 0, 0)` (sign `+1`)
and `(0, +1/2, 0, 0)` (sign `-1`). -/
def bentDiffeoEuc4 (x : Euc4) : Euc4 :=
  WithLp.toLp 2 ![x 0, x 1, x 1 ^ 2 - 1 / 4 + x 2, x 0 + x 3]

/-- Explicit global polynomial inverse of `bentDiffeoEuc4`. -/
def bentDiffeoInvEuc4 (y : Euc4) : Euc4 :=
  WithLp.toLp 2 ![y 0, y 1, y 2 - (y 1 ^ 2 - 1 / 4), y 3 - y 0]

lemma bentDiffeoInvEuc4_left (x : Euc4) : bentDiffeoInvEuc4 (bentDiffeoEuc4 x) = x := by
  ext i
  fin_cases i <;> simp [bentDiffeoEuc4, bentDiffeoInvEuc4]

lemma bentDiffeoEuc4_injective : Function.Injective bentDiffeoEuc4 :=
  Function.LeftInverse.injective bentDiffeoInvEuc4_left

lemma contDiff_bentDiffeoEuc4 : ContDiff ℝ ∞ bentDiffeoEuc4 := by
  have hpi : ContDiff ℝ ∞ (fun x : Euc4 =>
      fun i : Fin 4 => ![x 0, x 1, x 1 ^ 2 - 1 / 4 + x 2, x 0 + x 3] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2).sub contDiff_const).add
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.add
        (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

lemma contDiff_bentDiffeoInvEuc4 : ContDiff ℝ ∞ bentDiffeoInvEuc4 := by
  have hpi : ContDiff ℝ ∞ (fun y : Euc4 =>
      fun i : Fin 4 => ![y 0, y 1, y 2 - (y 1 ^ 2 - 1 / 4), y 3 - y 0] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.sub
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2).sub contDiff_const)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.sub
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

lemma isEmbedding_bentDiffeoEuc4 : Topology.IsEmbedding bentDiffeoEuc4 := by
  let hhomeo : Euc4 ≃ₜ Euc4 :=
    { toFun := bentDiffeoEuc4
      invFun := bentDiffeoInvEuc4
      left_inv := bentDiffeoInvEuc4_left
      right_inv := fun y => by
        ext i; fin_cases i <;> simp [bentDiffeoEuc4, bentDiffeoInvEuc4]
      continuous_toFun := contDiff_bentDiffeoEuc4.continuous
      continuous_invFun := contDiff_bentDiffeoInvEuc4.continuous }
  exact hhomeo.isEmbedding

/-- Bent framed boundary `∂D² × D² ↪ ℝ⁴ \ ∅`. -/
def modelBentBoundaryEuc4 : FramedDiskBoundary Euc4 (∅ : Set Euc4) where
  map p := bentDiffeoEuc4 (handleToEuc4 p.1)
  isEmbedding := isEmbedding_bentDiffeoEuc4.comp
    (isEmbedding_handleToEuc4.comp Topology.IsEmbedding.subtypeVal)
  disjoint_obstacle := disjoint_empty _

/-- Bent `C^∞` framed disc `D² × D² ↪ ℝ⁴` meeting `modelFlatDiscEuc4` transversely at two
opposite-sign interior points. -/
def modelBentDiscEuc4 : CInfFramedDisc modelBentBoundaryEuc4 where
  framing := ⟨fun p => bentDiffeoEuc4 (handleToEuc4 p),
    contDiff_bentDiffeoEuc4.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  agrees_boundary _ := rfl
  disjoint_K := disjoint_empty _
  locally_injective _ := ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
    isEmbedding_handleToEuc4.injective (bentDiffeoEuc4_injective h)⟩
  extMap := bentDiffeoEuc4
  contMDiff_extMap := contDiff_bentDiffeoEuc4.contMDiff
  extMap_eq _ := rfl

/-- Interior positive intersection preimage `(0, -1/2) ∈ OpenD2 ⊆ ClosedD2`. -/
def xPosEuc4 : ClosedD2 :=
  ⟨DiffTop.vec2 0 (-1 / 2), by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖DiffTop.vec2 0 (-1 / 2)‖ ^ 2 = 1 / 4 := by
      rw [euc2_norm_sq_realization]; simp; norm_num
    nlinarith only [hsq, norm_nonneg (DiffTop.vec2 0 (-1 / 2))]⟩

/-- Interior negative intersection preimage `(0, +1/2) ∈ OpenD2 ⊆ ClosedD2`. -/
def xNegEuc4 : ClosedD2 :=
  ⟨DiffTop.vec2 0 (1 / 2), by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖DiffTop.vec2 0 (1 / 2)‖ ^ 2 = 1 / 4 := by
      rw [euc2_norm_sq_realization]; simp; norm_num
    nlinarith only [hsq, norm_nonneg (DiffTop.vec2 0 (1 / 2))]⟩

lemma xPosEuc4_mem_openD2 : (xPosEuc4 : Euc 2) ∈ OpenD2 := by
  rw [OpenD2, mem_ball_zero_iff]
  have hsq : ‖(xPosEuc4 : Euc 2)‖ ^ 2 = 1 / 4 := by
    rw [euc2_norm_sq_realization]; simp [xPosEuc4]; norm_num
  nlinarith only [hsq, norm_nonneg (xPosEuc4 : Euc 2)]

lemma xNegEuc4_mem_openD2 : (xNegEuc4 : Euc 2) ∈ OpenD2 := by
  rw [OpenD2, mem_ball_zero_iff]
  have hsq : ‖(xNegEuc4 : Euc 2)‖ ^ 2 = 1 / 4 := by
    rw [euc2_norm_sq_realization]; simp [xNegEuc4]; norm_num
  nlinarith only [hsq, norm_nonneg (xNegEuc4 : Euc 2)]

/-- Exact double-point locus characterization: `modelFlatDiscEuc4.core` and
`modelBentDiscEuc4.core` intersect at **EXACTLY TWO** interior points `xPosEuc4` and `xNegEuc4`! -/
lemma modelFlat_inter_modelBent_exact (x y : ClosedD2) :
    modelFlatDiscEuc4.core x = modelBentDiscEuc4.core y ↔
      (x = xPosEuc4 ∧ y = xPosEuc4) ∨ (x = xNegEuc4 ∧ y = xNegEuc4) := by
  constructor
  · intro heq
    have h0 : (x : Euc 2) 0 = (y : Euc 2) 0 := by
      simpa [modelFlatDiscEuc4, modelBentDiscEuc4, FramedImmersedDisc.core, handleToEuc4,
        euc2ProdToEuc4, bentDiffeoEuc4] using congrArg (fun v : Euc4 => v 0) heq
    have h1 : (x : Euc 2) 1 = (y : Euc 2) 1 := by
      simpa [modelFlatDiscEuc4, modelBentDiscEuc4, FramedImmersedDisc.core, handleToEuc4,
        euc2ProdToEuc4, bentDiffeoEuc4] using congrArg (fun v : Euc4 => v 1) heq
    have h2 : (0 : ℝ) = (y : Euc 2) 1 ^ 2 - 1 / 4 := by
      simpa [modelFlatDiscEuc4, modelBentDiscEuc4, FramedImmersedDisc.core, handleToEuc4,
        euc2ProdToEuc4, bentDiffeoEuc4] using congrArg (fun v : Euc4 => v 2) heq
    have h3 : (0 : ℝ) = (y : Euc 2) 0 := by
      simpa [modelFlatDiscEuc4, modelBentDiscEuc4, FramedImmersedDisc.core, handleToEuc4,
        euc2ProdToEuc4, bentDiffeoEuc4] using congrArg (fun v : Euc4 => v 3) heq
    have hxy : x = y := Subtype.ext (by ext i; fin_cases i <;> assumption)
    have hy0 : (y : Euc 2) 0 = 0 := h3.symm
    have hy1_sq : ((y : Euc 2) 1 - 1 / 2) * ((y : Euc 2) 1 + 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.mp hy1_sq with hpos | hneg
    · right
      have hy1 : (y : Euc 2) 1 = 1 / 2 := by linarith
      have hy : y = xNegEuc4 := Subtype.ext (by
        ext i; fin_cases i
        · simpa [xNegEuc4] using hy0
        · simpa [xNegEuc4] using hy1)
      exact ⟨hxy.trans hy, hy⟩
    · left
      have hy1 : (y : Euc 2) 1 = -1 / 2 := by linarith
      have hy : y = xPosEuc4 := Subtype.ext (by
        ext i; fin_cases i
        · simpa [xPosEuc4] using hy0
        · simpa [xPosEuc4] using hy1)
      exact ⟨hxy.trans hy, hy⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · ext i; fin_cases i
      · simp [modelFlatDiscEuc4, modelBentDiscEuc4, FramedImmersedDisc.core, handleToEuc4,
          euc2ProdToEuc4, bentDiffeoEuc4, xPosEuc4]
      · simp [modelFlatDiscEuc4, modelBentDiscEuc4, FramedImmersedDisc.core, handleToEuc4,
          euc2ProdToEuc4, bentDiffeoEuc4, xPosEuc4]
      · simp [modelFlatDiscEuc4, modelBentDiscEuc4, FramedImmersedDisc.core, handleToEuc4,
          euc2ProdToEuc4, bentDiffeoEuc4, xPosEuc4]; norm_num
      · simp [modelFlatDiscEuc4, modelBentDiscEuc4, FramedImmersedDisc.core, handleToEuc4,
          euc2ProdToEuc4, bentDiffeoEuc4, xPosEuc4]
    · ext i; fin_cases i
      · simp [modelFlatDiscEuc4, modelBentDiscEuc4, FramedImmersedDisc.core, handleToEuc4,
          euc2ProdToEuc4, bentDiffeoEuc4, xNegEuc4]
      · simp [modelFlatDiscEuc4, modelBentDiscEuc4, FramedImmersedDisc.core, handleToEuc4,
          euc2ProdToEuc4, bentDiffeoEuc4, xNegEuc4]
      · simp [modelFlatDiscEuc4, modelBentDiscEuc4, FramedImmersedDisc.core, handleToEuc4,
          euc2ProdToEuc4, bentDiffeoEuc4, xNegEuc4]; norm_num
      · simp [modelFlatDiscEuc4, modelBentDiscEuc4, FramedImmersedDisc.core, handleToEuc4,
          euc2ProdToEuc4, bentDiffeoEuc4, xNegEuc4]

/-- Explicit 4×4 transverse tangent Jacobian matrix of `(modelFlatDiscEuc4.core, modelBentDiscEuc4.core)`
at `(0, y₁)`: determinant equals `-2 * y₁`, certifying sign `+1` at `y₁ = -1/2` and sign `-1` at `y₁ = +1/2`! -/
def modelTransverseDetMatrix (y₁ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, 1, 0],
    ![0, 1, 0, 1],
    ![0, 0, 0, 2 * y₁],
    ![0, 0, 1, 0]]

lemma modelTransverseDetMatrix_det (y₁ : ℝ) :
    (modelTransverseDetMatrix y₁).det = -2 * y₁ := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, modelTransverseDetMatrix]

/-! ### 4.2 Model Geometrically Dual Smooth Framed 2-Sphere `modelDualSphereEuc4` on `Euc4` -/

/-- Smooth bump function `φ(t) = 10 * expNegInvGlue (1/2 - t)`: identically `0` on `t ≥ 1/2`
(so the dual sphere is flat in `PlaneB` on the northern cap) and strictly `> 1` at `t = -1`
(so the southern pole strictly misses `modelFlatDiscEuc4.core`)! -/
def dualBump (t : ℝ) : ℝ := 10 * expNegInvGlue (1 / 2 - t)

lemma contDiff_dualBump : ContDiff ℝ ∞ dualBump :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

lemma contDiff_deriv_dualBump : ContDiff ℝ ∞ (deriv dualBump) := by
  rw [contDiff_infty]
  intro n
  exact (contDiff_succ_iff_deriv.mp (contDiff_infty.mp contDiff_dualBump (n + 1))).2.2

lemma dualBump_eq_zero_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : dualBump t = 0 := by
  unfold dualBump
  rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

lemma dualBump_nonneg (t : ℝ) : 0 ≤ dualBump t := by
  unfold dualBump
  by_cases h : 1 / 2 - t ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos h, mul_zero]
  · exact mul_nonneg (by norm_num) (expNegInvGlue.pos_of_pos (lt_of_not_ge h)).le

lemma dualBump_le_ten (t : ℝ) : dualBump t ≤ 10 := by
  unfold dualBump
  have hle1 : expNegInvGlue (1 / 2 - t) ≤ 1 := by
    unfold expNegInvGlue
    by_cases h : 1 / 2 - t ≤ 0
    · rw [ite_eq_left h]; norm_num
    · rw [ite_eq_right h]
      have hpos : 0 < 1 / 2 - t := lt_of_not_ge h
      have hneg : -((1 / 2 - t)⁻¹) ≤ 0 := neg_nonpos.mpr (inv_nonneg.mpr hpos.le)
      exact (Real.exp_le_one_iff.mpr hneg)
  linarith

lemma dualBump_neg_one_gt_one : 1 < dualBump (-1) := by
  unfold dualBump expNegInvGlue
  have hnot : ¬ (1 / 2 - (-1 : ℝ) ≤ 0) := by norm_num
  rw [ite_eq_right hnot]
  have hval : -((1 / 2 - (-1 : ℝ))⁻¹) = -(2 / 3 : ℝ) := by norm_num
  rw [hval]
  have hexp : (1 / 3 : ℝ) ≤ Real.exp (-(2 / 3 : ℝ)) := by
    have h := Real.add_one_le_exp (-(2 / 3 : ℝ))
    linarith
  linarith

lemma deriv_dualBump_zero_ne : deriv dualBump 0 ≠ 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 10 * Real.exp (-((1 / 2 : ℝ) - t)⁻¹)) (-40 * Real.exp (-2)) 0 := by
    have hsub : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) - t) (-1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_sub (1 / 2 : ℝ)
    have hinv : HasDerivAt (fun t : ℝ => ((1 / 2 : ℝ) - t)⁻¹) (-(-1) / (1 / 2 - 0) ^ 2) 0 :=
      hsub.inv (by norm_num)
    have hneg : HasDerivAt (fun t : ℝ => -((1 / 2 : ℝ) - t)⁻¹) (-(-(-1) / (1 / 2 - 0) ^ 2)) 0 :=
      hinv.neg
    have hmul := hneg.exp.const_mul (10 : ℝ)
    convert hmul using 1
    norm_num
    ring
  have hev : dualBump =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => 10 * Real.exp (-((1 / 2 : ℝ) - t)⁻¹)) := by
    have hopen : IsOpen {t : ℝ | (0 : ℝ) < 1 / 2 - t} :=
      isOpen_lt continuous_const (continuous_const.sub continuous_id)
    filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2 - 0)] with t ht
    unfold dualBump expNegInvGlue
    rw [ite_eq_right (not_le.mpr ht)]
  rw [(h1.congr_of_eventuallyEq hev).deriv]
  exact mul_ne_zero (by norm_num) (Real.exp_ne_zero _)

/-- Auxiliary 4D map used to certify `locally_injective` of the dual sphere framing via
`HasStrictFDerivAt.toOpenPartialHomeomorph` and compactness of `S²`. -/
private def dualSphereAuxE0 (p : Euc4) : Euc4 :=
  WithLp.toLp 2 ![dualBump (p 2) + p 3 * p 2,
    (1 / 2 + 2 * p 3 * deriv dualBump (p 2)) * p 0,
    (1 / 2 + 2 * p 3 * deriv dualBump (p 2)) * p 1,
    p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2]

private lemma contDiff_dualSphereAuxE0 : ContDiff ℝ ∞ dualSphereAuxE0 := by
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ (fun p : Euc4 => p i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hpi : ContDiff ℝ ∞ (fun p : Euc4 => fun i : Fin 4 =>
      ![dualBump (p 2) + p 3 * p 2,
        (1 / 2 + 2 * p 3 * deriv dualBump (p 2)) * p 0,
        (1 / 2 + 2 * p 3 * deriv dualBump (p 2)) * p 1,
        p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (contDiff_dualBump.comp (hc 2)).add ((hc 3).mul (hc 2))
    · exact (contDiff_const.add ((contDiff_const.mul (hc 3)).mul
        (contDiff_deriv_dualBump.comp (hc 2)))).mul (hc 0)
    · exact (contDiff_const.add ((contDiff_const.mul (hc 3)).mul
        (contDiff_deriv_dualBump.comp (hc 2)))).mul (hc 1)
    · exact (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

/-- Local injectivity ball radius around EVERY `(x, 0)` with `x ∈ SphereS2`, proved via the
Inverse Function Theorem (`HasStrictFDerivAt.toOpenPartialHomeomorph`)! -/
private lemma dualSphereAuxE0_local_inj_at_sphere (x : SphereS2) :
    ∃ r > 0, Set.InjOn dualSphereAuxE0
      (Metric.ball (WithLp.toLp 2 ![x.1 0, x.1 1, x.1 2, (0 : ℝ)] : Euc4) r) := by
  let p : Euc4 := WithLp.toLp 2 ![x.1 0, x.1 1, x.1 2, (0 : ℝ)]
  have hp0 : p 0 = x.1 0 := rfl
  have hp1 : p 1 = x.1 1 := rfl
  have hp2 : p 2 = x.1 2 := rfl
  have hp3 : p 3 = 0 := rfl
  let c : Fin 4 → (Euc4 →L[ℝ] ℝ) := fun i => EuclideanSpace.proj (𝕜 := ℝ) i
  let dφ : ℝ := deriv dualBump (x.1 2)
  let L0 : Euc4 →L[ℝ] ℝ := dφ • c 2 + (x.1 2) • c 3
  let L1 : Euc4 →L[ℝ] ℝ := (1 / 2 : ℝ) • c 0 + (2 * dφ * x.1 0) • c 3
  let L2 : Euc4 →L[ℝ] ℝ := (1 / 2 : ℝ) • c 1 + (2 * dφ * x.1 1) • c 3
  let L3 : Euc4 →L[ℝ] ℝ := (2 * x.1 0) • c 0 + (2 * x.1 1) • c 1 + (2 * x.1 2) • c 2
  let Lpi : Euc4 →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi ![L0, L1, L2, L3]
  let L : Euc4 →L[ℝ] Euc4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp Lpi
  have hcd_bump : DifferentiableAt ℝ dualBump (p 2) :=
    contDiff_dualBump.differentiable (by simp) (p 2)
  have hcd_dbump : DifferentiableAt ℝ (deriv dualBump) (p 2) :=
    contDiff_deriv_dualBump.differentiable (by simp) (p 2)
  have hcF : ∀ i : Fin 4, HasFDerivAt (fun q : Euc4 => q i) (c i) p := fun i => (c i).hasFDerivAt
  have hf0 : HasFDerivAt (fun q : Euc4 => dualBump (q 2) + q 3 * q 2) L0 p := by
    have ha : HasFDerivAt (dualBump ∘ fun q : Euc4 => q 2) (dφ • c 2) p :=
      (hcd_bump.hasDerivAt : HasDerivAt dualBump dφ (p 2)).comp_hasFDerivAt p (hcF 2)
    have hb_raw : HasFDerivAt (fun q : Euc4 => q 3 * q 2) (p 3 • c 2 + p 2 • c 3) p :=
      (hcF 3).mul (hcF 2)
    have hb_eq : p 3 • c 2 + p 2 • c 3 = (x.1 2) • c 3 := by
      ext v; simp [hp2, hp3, c]
    exact ha.add (hb_eq ▸ hb_raw)
  have hfac : HasFDerivAt (fun q : Euc4 => (1 / 2 : ℝ) + 2 * q 3 * deriv dualBump (q 2))
      ((2 * dφ) • c 3) p := by
    have hdb : HasFDerivAt ((deriv dualBump) ∘ fun q : Euc4 => q 2)
        ((deriv (deriv dualBump) (p 2)) • c 2) p :=
      (hcd_dbump.hasDerivAt : HasDerivAt (deriv dualBump) (deriv (deriv dualBump) (p 2)) (p 2)).comp_hasFDerivAt
        p (hcF 2)
    have h2q3 : HasFDerivAt (fun q : Euc4 => 2 * q 3) ((2 : ℝ) • c 3) p :=
      (hcF 3).const_mul 2
    have hmul_raw : HasFDerivAt (fun q : Euc4 => (2 * q 3) * deriv dualBump (q 2))
        ((2 * p 3) • ((deriv (deriv dualBump) (p 2)) • c 2) + (deriv dualBump (p 2)) • ((2 : ℝ) • c 3)) p :=
      h2q3.mul hdb
    have hmul_eq : (2 * p 3) • ((deriv (deriv dualBump) (p 2)) • c 2) +
        (deriv dualBump (p 2)) • ((2 : ℝ) • c 3) = (2 * dφ) • c 3 := by
      ext v; simp [hp2, hp3, dφ, c]; ring
    have hmul : HasFDerivAt (fun q : Euc4 => 2 * q 3 * deriv dualBump (q 2)) ((2 * dφ) • c 3) p :=
      hmul_eq ▸ hmul_raw
    have hadd_raw : HasFDerivAt (fun q : Euc4 => (1 / 2 : ℝ) + 2 * q 3 * deriv dualBump (q 2))
        ((0 : Euc4 →L[ℝ] ℝ) + (2 * dφ) • c 3) p :=
      (hasFDerivAt_const (1 / 2 : ℝ) p).add hmul
    simpa only [zero_add] using hadd_raw
  have hf1 : HasFDerivAt (fun q : Euc4 => (1 / 2 + 2 * q 3 * deriv dualBump (q 2)) * q 0) L1 p := by
    have hraw := hfac.mul (hcF 0)
    have heq : ((1 / 2 : ℝ) + 2 * p 3 * deriv dualBump (p 2)) • c 0 + p 0 • ((2 * dφ) • c 3) = L1 := by
      ext v; simp [L1, hp0, hp3, c]; ring
    exact heq ▸ hraw
  have hf2 : HasFDerivAt (fun q : Euc4 => (1 / 2 + 2 * q 3 * deriv dualBump (q 2)) * q 1) L2 p := by
    have hraw := hfac.mul (hcF 1)
    have heq : ((1 / 2 : ℝ) + 2 * p 3 * deriv dualBump (p 2)) • c 1 + p 1 • ((2 * dφ) • c 3) = L2 := by
      ext v; simp [L2, hp1, hp3, c]; ring
    exact heq ▸ hraw
  have hf3 : HasFDerivAt (fun q : Euc4 => q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) L3 p := by
    have hsq : ∀ i : Fin 4, HasFDerivAt (fun q : Euc4 => q i ^ 2) ((2 * p i) • c i) p := fun i => by
      have hraw := (hcF i).pow 2
      have heq : ((2 : ℕ) • p i ^ (2 - 1)) • c i = (2 * p i) • c i := by
        ext v; simp [c]
      exact heq ▸ hraw
    have hraw := ((hsq 0).add (hsq 1)).add (hsq 2)
    have heq : (2 * p 0) • c 0 + (2 * p 1) • c 1 + (2 * p 2) • c 2 = L3 := by
      simp [L3, hp0, hp1, hp2]
    exact heq ▸ hraw
  have hFDeriv : HasFDerivAt dualSphereAuxE0 L p := by
    have hpi : HasFDerivAt (fun q : Euc4 => fun i : Fin 4 =>
        ![dualBump (q 2) + q 3 * q 2,
          (1 / 2 + 2 * q 3 * deriv dualBump (q 2)) * q 0,
          (1 / 2 + 2 * q 3 * deriv dualBump (q 2)) * q 1,
          q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2] i) Lpi p := by
      refine hasFDerivAt_pi.mpr fun i => ?_
      fin_cases i
      · exact hf0
      · exact hf1
      · exact hf2
      · exact hf3
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp p hpi
  -- Certify `Function.Injective L` directly by linear algebra on `S²`!
  have hL_inj : Function.Injective L := by
    change Function.Injective L.toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro h hh
    have hzero : L h = 0 := hh
    have he0 : dφ * h 2 + x.1 2 * h 3 = 0 := by
      have := congrArg (fun v : Euc4 => v 0) hzero
      simpa [L, Lpi, L0, c] using this
    have he1 : (1 / 2 : ℝ) * h 0 + (2 * dφ * x.1 0) * h 3 = 0 := by
      have := congrArg (fun v : Euc4 => v 1) hzero
      simpa [L, Lpi, L1, c] using this
    have he2 : (1 / 2 : ℝ) * h 1 + (2 * dφ * x.1 1) * h 3 = 0 := by
      have := congrArg (fun v : Euc4 => v 2) hzero
      simpa [L, Lpi, L2, c] using this
    have he3 : (2 * x.1 0) * h 0 + (2 * x.1 1) * h 1 + (2 * x.1 2) * h 2 = 0 := by
      have := congrArg (fun v : Euc4 => v 3) hzero
      simpa [L, Lpi, L3, c] using this
    have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
      have h1 : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hcoeff_pos : 0 < 8 * dφ ^ 2 * (x.1 0 ^ 2 + x.1 1 ^ 2) + 2 * x.1 2 ^ 2 := by
      by_cases hz : x.1 2 = 0
      · have h01 : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by nlinarith only [hxsq, hz]
        have hdφ_ne : dφ ≠ 0 := by
          change deriv dualBump (x.1 2) ≠ 0
          rw [hz]; exact deriv_dualBump_zero_ne
        have hdφ_pos : 0 < dφ ^ 2 := sq_pos_of_ne_zero hdφ_ne
        nlinarith only [h01, hdφ_pos, hz]
      · have hz_pos : 0 < x.1 2 ^ 2 := sq_pos_of_ne_zero hz
        have hnn : 0 ≤ 8 * dφ ^ 2 * (x.1 0 ^ 2 + x.1 1 ^ 2) := by positivity
        linarith only [hz_pos, hnn]
    have hcomb : (8 * dφ ^ 2 * (x.1 0 ^ 2 + x.1 1 ^ 2) + 2 * x.1 2 ^ 2) * h 3 = 0 := by
      have hh0 : h 0 = -4 * dφ * x.1 0 * h 3 := by linarith
      have hh1 : h 1 = -4 * dφ * x.1 1 * h 3 := by linarith
      have hd2 : dφ * h 2 = -(x.1 2 * h 3) := by linarith
      have hsub3 : -8 * dφ * (x.1 0 ^ 2 + x.1 1 ^ 2) * h 3 + 2 * x.1 2 * h 2 = 0 := by
        rw [hh0, hh1] at he3; linarith
      calc (8 * dφ ^ 2 * (x.1 0 ^ 2 + x.1 1 ^ 2) + 2 * x.1 2 ^ 2) * h 3
          = -(dφ * (-8 * dφ * (x.1 0 ^ 2 + x.1 1 ^ 2) * h 3 + 2 * x.1 2 * h 2)) +
            2 * x.1 2 * (dφ * h 2 + x.1 2 * h 3) := by ring
        _ = 0 := by rw [hsub3, he0]; ring
    have hh3 : h 3 = 0 := (mul_eq_zero.mp hcomb).resolve_left hcoeff_pos.ne'
    have hh0 : h 0 = 0 := by rw [hh3] at he1; linarith
    have hh1 : h 1 = 0 := by rw [hh3] at he2; linarith
    have hh2 : h 2 = 0 := by
      rw [hh3] at he0; rw [hh0, hh1] at he3
      by_cases hz : x.1 2 = 0
      · have hdφ_ne : dφ ≠ 0 := by change deriv dualBump (x.1 2) ≠ 0; rw [hz]; exact deriv_dualBump_zero_ne
        exact (mul_eq_zero.mp (by linarith : dφ * h 2 = 0)).resolve_left hdφ_ne
      · exact (mul_eq_zero.mp (by linarith : (2 * x.1 2) * h 2 = 0)).resolve_left (mul_ne_zero (by norm_num) hz)
    ext i; fin_cases i <;> assumption
  have hL_bij : Function.Bijective L.toLinearMap :=
    ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  let eL : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  have heL_eq : (eL : Euc4 →L[ℝ] Euc4) = L := by ext v; rfl
  have hStrict : HasStrictFDerivAt dualSphereAuxE0 (eL : Euc4 →L[ℝ] Euc4) p := by
    have hs := (contDiff_dualSphereAuxE0.contDiffAt (x := p)).hasStrictFDerivAt_fderiv (by simp)
    have hf := hs.hasFDerivAt
    have hEq : fderiv ℝ dualSphereAuxE0 p = L := hf.unique hFDeriv
    rwa [heL_eq, ← hEq]
  let Φ := hStrict.toOpenPartialHomeomorph dualSphereAuxE0
  have hp_mem : p ∈ Φ.source := hStrict.mem_toOpenPartialHomeomorph_source
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Φ.open_source p hp_mem
  exact ⟨r, hr_pos, Φ.injOn.mono hr_sub⟩

/-- Uniform positive thickening scale `ε > 0` for `modelDualSphereEuc4` obtained by finite
subcover compactness of `SphereS2` over the IFT injectivity balls. -/
private lemma exists_uniform_dualSphere_scale :
    ∃ (ε : ℝ), 0 < ε ∧
      ∀ (x : SphereS2) (v : ClosedD2),
        ∃ (c : Euc4) (r : ℝ),
          (WithLp.toLp 2 ![x.1 0, x.1 1, x.1 2, ε * (v : Euc 2) 0] : Euc4) ∈ Metric.ball c r ∧
          Set.InjOn dualSphereAuxE0 (Metric.ball c r) := by
  choose rad hrad_pos hrad_inj using dualSphereAuxE0_local_inj_at_sphere
  let embed0 : SphereS2 → Euc4 := fun x => WithLp.toLp 2 ![x.1 0, x.1 1, x.1 2, (0 : ℝ)]
  have hembed0_cont : Continuous embed0 := by
    have hpi : Continuous (fun x : SphereS2 => fun i : Fin 4 => ![x.1 0, x.1 1, x.1 2, (0 : ℝ)] i) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).comp continuous_subtype_val
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).comp continuous_subtype_val
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).comp continuous_subtype_val
      · exact continuous_const
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp hpi
  let U : SphereS2 → Set SphereS2 := fun x₀ => embed0 ⁻¹' Metric.ball (embed0 x₀) (rad x₀ / 2)
  have hU_open : ∀ x₀, IsOpen (U x₀) := fun x₀ => Metric.isOpen_ball.preimage hembed0_cont
  have hU_cov : (Set.univ : Set SphereS2) ⊆ ⋃ x₀ : SphereS2, U x₀ := fun x _ =>
    mem_iUnion.mpr ⟨x, by simp [U, dist_self, half_pos (hrad_pos x)]⟩
  have hcpt : IsCompact (Set.univ : Set SphereS2) := by
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    exact isCompact_univ
  obtain ⟨F, hF_cov⟩ := hcpt.elim_finite_subcover U hU_open hU_cov
  have hF_ne : F.Nonempty := by
    rcases mem_iUnion₂.mp (hF_cov (mem_univ northPoleS2)) with ⟨x₀, hx₀F, _⟩
    exact ⟨x₀, hx₀F⟩
  let rMin : ℝ := F.inf' hF_ne rad
  have hrMin_pos : 0 < rMin := (Finset.lt_inf'_iff hF_ne).mpr fun x₀ _ => hrad_pos x₀
  refine ⟨rMin / 4, by linarith, fun x v => ?_⟩
  rcases mem_iUnion₂.mp (hF_cov (mem_univ x)) with ⟨x₀, hx₀F, hxU⟩
  refine ⟨embed0 x₀, rad x₀, ?_, hrad_inj x₀⟩
  have hr_le : rMin ≤ rad x₀ := Finset.inf'_le rad hx₀F
  have hd1 : dist (embed0 x) (embed0 x₀) < rad x₀ / 2 := hxU
  have hd2 : dist (WithLp.toLp 2 ![x.1 0, x.1 1, x.1 2, (rMin / 4) * (v : Euc 2) 0] : Euc4) (embed0 x) ≤
      rMin / 4 := by
    rw [dist_eq_norm]
    have hv0 : |(v : Euc 2) 0| ≤ 1 := by
      have h1 : ‖(v : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 v
      have hsq : (v : Euc 2) 0 ^ 2 ≤ 1 := by
        have := euc2_norm_sq_realization (v : Euc 2)
        nlinarith only [this, h1, norm_nonneg (v : Euc 2), sq_nonneg ((v : Euc 2) 1)]
      rw [← sq_abs] at hsq
      nlinarith only [hsq, abs_nonneg ((v : Euc 2) 0)]
    have hsq : ‖(WithLp.toLp 2 ![x.1 0, x.1 1, x.1 2, (rMin / 4) * (v : Euc 2) 0] : Euc4) - embed0 x‖ ^ 2 =
        ((rMin / 4) * (v : Euc 2) 0) ^ 2 := by
      rw [euc4_norm_sq_realization]
      simp [embed0]
    have hle_sq : ‖(WithLp.toLp 2 ![x.1 0, x.1 1, x.1 2, (rMin / 4) * (v : Euc 2) 0] : Euc4) - embed0 x‖ ^ 2 ≤
        (rMin / 4) ^ 2 := by
      rw [hsq, mul_pow]
      have hv0_sq : (v : Euc 2) 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hv0, abs_nonneg ((v : Euc 2) 0)]
      nlinarith only [hv0_sq, hrMin_pos]
    nlinarith only [hle_sq, norm_nonneg ((WithLp.toLp 2 ![x.1 0, x.1 1, x.1 2, (rMin / 4) * (v : Euc 2) 0] : Euc4) - embed0 x), hrMin_pos]
  rw [Metric.mem_ball]
  exact lt_of_le_of_lt (dist_triangle _ (embed0 x) (embed0 x₀)) (by linarith)

private def dualSphereScaleEuc4 : ℝ := Classical.choose exists_uniform_dualSphere_scale

private lemma dualSphereScaleEuc4_pos : 0 < dualSphereScaleEuc4 :=
  (Classical.choose_spec exists_uniform_dualSphere_scale).1

private lemma dualSphereScaleEuc4_cover (x : SphereS2) (v : ClosedD2) :
    ∃ (c : Euc4) (r : ℝ),
      (WithLp.toLp 2 ![x.1 0, x.1 1, x.1 2, dualSphereScaleEuc4 * (v : Euc 2) 0] : Euc4) ∈ Metric.ball c r ∧
      Set.InjOn dualSphereAuxE0 (Metric.ball c r) :=
  (Classical.choose_spec exists_uniform_dualSphere_scale).2 x v

/-- Smooth extension `ℝ³ × ℝ² → ℝ⁴` of the geometrically dual framed 2-sphere `modelDualSphereEuc4`. -/
def modelDualSphereExtEuc4 (p : Euc 3 × Euc 2) : Euc4 :=
  let ε := dualSphereScaleEuc4
  WithLp.toLp 2 ![dualBump (p.1 2) + (ε * p.2 0) * p.1 2,
    ε * p.2 1,
    (1 / 2 + 2 * (ε * p.2 0) * deriv dualBump (p.1 2)) * p.1 0,
    (1 / 2 + 2 * (ε * p.2 0) * deriv dualBump (p.1 2)) * p.1 1]

lemma contDiff_modelDualSphereExtEuc4 : ContDiff ℝ ∞ modelDualSphereExtEuc4 := by
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.1 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have hv : ∀ i : Fin 2, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.2 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  let ε := dualSphereScaleEuc4
  have hpi : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => fun i : Fin 4 =>
      ![dualBump (p.1 2) + (ε * p.2 0) * p.1 2,
        ε * p.2 1,
        (1 / 2 + 2 * (ε * p.2 0) * deriv dualBump (p.1 2)) * p.1 0,
        (1 / 2 + 2 * (ε * p.2 0) * deriv dualBump (p.1 2)) * p.1 1] i) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (contDiff_dualBump.comp (hx 2)).add ((contDiff_const.mul (hv 0)).mul (hx 2))
    · exact contDiff_const.mul (hv 1)
    · exact (contDiff_const.add ((contDiff_const.mul (contDiff_const.mul (hv 0))).mul
        (contDiff_deriv_dualBump.comp (hx 2)))).mul (hx 0)
    · exact (contDiff_const.add ((contDiff_const.mul (contDiff_const.mul (hv 0))).mul
        (contDiff_deriv_dualBump.comp (hx 2)))).mul (hx 1)
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

/-- Concrete `C^∞` framed 2-sphere `modelDualSphereEuc4 : CInfFramedSphere Euc4 ∅` geometrically
dual to `modelFlatDiscEuc4` (meeting `modelFlatDiscEuc4.core` transversely at the UNIQUE point `0`
and flat in `PlaneB` on the entire northern cap `x₂ ≥ 1/2`)! -/
def modelDualSphereEuc4 : CInfFramedSphere Euc4 (∅ : Set Euc4) where
  framing := ⟨fun p => modelDualSphereExtEuc4 (p.1.1, p.2.1),
    contDiff_modelDualSphereExtEuc4.continuous.comp
      (continuous_subtype_val.prodMap continuous_subtype_val)⟩
  disjoint_K := disjoint_empty _
  locally_injective p := by
    rcases p with ⟨x, v⟩
    obtain ⟨c, r, hmem, hinj⟩ := dualSphereScaleEuc4_cover x v
    let qMap : SphereS2 × ClosedD2 → Euc4 := fun q =>
      WithLp.toLp 2 ![q.1.1 0, q.1.1 1, q.1.1 2, dualSphereScaleEuc4 * (q.2 : Euc 2) 0]
    have hq_cont : Continuous qMap := by
      have hpi : Continuous (fun q : SphereS2 × ClosedD2 => fun i : Fin 4 =>
          ![q.1.1 0, q.1.1 1, q.1.1 2, dualSphereScaleEuc4 * (q.2 : Euc 2) 0] i) := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).comp (continuous_subtype_val.comp continuous_fst)
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).comp (continuous_subtype_val.comp continuous_fst)
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).comp (continuous_subtype_val.comp continuous_fst)
        · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).comp
            (continuous_subtype_val.comp continuous_snd)).const_mul dualSphereScaleEuc4
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp hpi
    refine ⟨qMap ⁻¹' Metric.ball c r, (Metric.isOpen_ball.preimage hq_cont).mem_nhds hmem, ?_⟩
    intro q₁ hq₁ q₂ hq₂ heq
    have hε_ne : dualSphereScaleEuc4 ≠ 0 := dualSphereScaleEuc4_pos.ne'
    have hv1 : (q₁.2 : Euc 2) 1 = (q₂.2 : Euc 2) 1 := by
      have h1 := congrArg (fun w : Euc4 => w 1) heq
      change dualSphereScaleEuc4 * (q₁.2 : Euc 2) 1 = dualSphereScaleEuc4 * (q₂.2 : Euc 2) 1 at h1
      exact mul_left_cancel₀ hε_ne h1
    have hE0_eq : dualSphereAuxE0 (qMap q₁) = dualSphereAuxE0 (qMap q₂) := by
      ext i
      fin_cases i
      · simpa [dualSphereAuxE0, qMap, modelDualSphereExtEuc4] using congrArg (fun w : Euc4 => w 0) heq
      · simpa [dualSphereAuxE0, qMap, modelDualSphereExtEuc4] using congrArg (fun w : Euc4 => w 2) heq
      · simpa [dualSphereAuxE0, qMap, modelDualSphereExtEuc4] using congrArg (fun w : Euc4 => w 3) heq
      · have hsq : ∀ s : SphereS2, s.1 0 ^ 2 + s.1 1 ^ 2 + s.1 2 ^ 2 = 1 := fun s => by
          have h1 : ‖s.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp s.2, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
          simpa [Real.norm_eq_abs, sq_abs] using h1
        change q₁.1.1 0 ^ 2 + q₁.1.1 1 ^ 2 + q₁.1.1 2 ^ 2 =
          q₂.1.1 0 ^ 2 + q₂.1.1 1 ^ 2 + q₂.1.1 2 ^ 2
        rw [hsq q₁.1, hsq q₂.1]
    have hq_eq : qMap q₁ = qMap q₂ := hinj hq₁ hq₂ hE0_eq
    have hx_eq : q₁.1 = q₂.1 := Subtype.ext (by
      ext i; fin_cases i
      · exact congrArg (fun w : Euc4 => w 0) hq_eq
      · exact congrArg (fun w : Euc4 => w 1) hq_eq
      · exact congrArg (fun w : Euc4 => w 2) hq_eq)
    have hv0 : (q₁.2 : Euc 2) 0 = (q₂.2 : Euc 2) 0 := by
      have h3 := congrArg (fun w : Euc4 => w 3) hq_eq
      change dualSphereScaleEuc4 * (q₁.2 : Euc 2) 0 = dualSphereScaleEuc4 * (q₂.2 : Euc 2) 0 at h3
      exact mul_left_cancel₀ hε_ne h3
    have hv_eq : q₁.2 = q₂.2 := Subtype.ext (by ext i; fin_cases i <;> assumption)
    exact Prod.ext hx_eq hv_eq
  extMap := modelDualSphereExtEuc4
  contMDiff_extMap := contDiff_modelDualSphereExtEuc4.contMDiff
  extMap_eq _ _ := rfl

lemma modelDualSphereEuc4_core_eq (x : SphereS2) :
    modelDualSphereEuc4.core x = WithLp.toLp 2 ![dualBump (x.1 2), (0 : ℝ), (1 / 2) * x.1 0, (1 / 2) * x.1 1] := by
  ext i
  fin_cases i <;> simp [modelDualSphereEuc4, FramedImmersedSphere.core, modelDualSphereExtEuc4]

lemma modelDualSphereEuc4_northPole : modelDualSphereEuc4.core northPoleS2 = 0 := by
  rw [modelDualSphereEuc4_core_eq]
  have h1 : dualBump (1 : ℝ) = 0 := dualBump_eq_zero_of_ge (by norm_num)
  ext i; fin_cases i <;> simp [northPoleS2, h1]

lemma modelDualSphereEuc4_unique_inter (x : SphereS2)
    (hx : modelDualSphereEuc4.core x ∈ Set.range modelFlatDiscEuc4.core) :
    x = northPoleS2 := by
  rcases hx with ⟨u, hu⟩
  rw [modelDualSphereEuc4_core_eq] at hu
  have hx0 : x.1 0 = 0 := by
    have h2 := congrArg (fun v : Euc4 => v 2) hu
    simp [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4] at h2
    exact h2
  have hx1 : x.1 1 = 0 := by
    have h3 := congrArg (fun v : Euc4 => v 3) hu
    simp [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4] at h3
    exact h3
  have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h1 : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have h2sq : (x.1 2 - 1) * (x.1 2 + 1) = 0 := by nlinarith only [hxsq, hx0, hx1]
  rcases mul_eq_zero.mp h2sq with hpos | hneg
  · have hx2 : x.1 2 = 1 := by linarith
    exact Subtype.ext (by ext i; fin_cases i <;> simp [northPoleS2, hx0, hx1, hx2])
  · have hx2 : x.1 2 = -1 := by linarith
    have hu0 : (u : Euc 2) 0 = dualBump (-1) := by
      have h0 := congrArg (fun v : Euc4 => v 0) hu
      simpa [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4, hx2] using h0
    have hle1 : |(u : Euc 2) 0| ≤ 1 := by
      have h1 : ‖(u : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 u
      have hsq : (u : Euc 2) 0 ^ 2 ≤ 1 := by
        have := euc2_norm_sq_realization (u : Euc 2)
        nlinarith only [this, h1, norm_nonneg (u : Euc 2), sq_nonneg ((u : Euc 2) 1)]
      rw [← sq_abs] at hsq
      nlinarith only [hsq, abs_nonneg ((u : Euc 2) 0)]
    have hgt1 := dualBump_neg_one_gt_one
    have hle1' : (u : Euc 2) 0 ≤ 1 := (abs_le.mp hle1).2
    linarith

/-! ### 4.3 Model Transverse Chart at `0 ∈ ℝ⁴` & Complete Non-Vacuity Theorem -/

/-- Concrete `SmoothChart4D Euc4 ∅` centered at `0` with `radius = 1/2`, `scale = 1/16`. -/
def modelChart4DEuc4 : SmoothChart4D Euc4 (∅ : Set Euc4) where
  e := OpenPartialHomeomorph.refl Euc4
  e_mem_atlas := IsManifold.subset_maximalAtlas (by simp)
  center := 0
  radius := 1 / 2
  radius_pos := by norm_num
  scale := 1 / 16
  scale_pos := by norm_num
  closedBall_subset_target := Set.subset_univ _
  disjoint_K := disjoint_empty _

lemma modelChart4DEuc4_scaledEmbed (w : Euc4) :
    modelChart4DEuc4.scaledEmbed w = (1 / 16 : ℝ) • w := by
  simp [SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine, modelChart4DEuc4]

/-- Concrete controlled `SmoothTransverseChart` between `modelFlatDiscEuc4.core` and
`modelDualSphereEuc4.core` at the unique intersection point `0 ∈ ℝ⁴`! -/
def modelTransverseChartEuc4 (δ : ControlRadius) (hδ : ∀ t : HalfLine, 10 ≤ δ t) :
    SmoothTransverseChart euc4Control δ (∅ : Set Euc4)
      (Set.range modelFlatDiscEuc4.core) (Set.range modelDualSphereEuc4.core) 0 where
  chart := modelChart4DEuc4
  center_eq := by rw [modelChart4DEuc4_scaledEmbed, smul_zero]
  scale_four := by norm_num [modelChart4DEuc4]
  imgBall_small := by
    intro x hx y hy
    have hx_le : ‖x‖ ≤ 1 / 2 := by
      rcases hx with ⟨w, hw, rfl⟩
      simpa [modelChart4DEuc4, mem_closedBall_zero_iff] using hw
    have hy_le : ‖y‖ ≤ 1 / 2 := by
      rcases hy with ⟨w, hw, rfl⟩
      simpa [modelChart4DEuc4, mem_closedBall_zero_iff] using hw
    have hdist : dist (euc4Control x) (euc4Control y) ≤ 1 := by
      change |‖x‖ - ‖y‖| ≤ 1
      rw [abs_le]
      constructor <;> linarith [norm_nonneg x, norm_nonneg y]
    exact lt_of_le_of_lt hdist (by linarith [hδ (euc4Control x)])
  planeA_subset := by
    rintro _ ⟨w, ⟨hwA, hwB⟩, rfl⟩
    rw [modelChart4DEuc4_scaledEmbed]
    have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hwB
    have hu_mem : DiffTop.vec2 ((1 / 16 : ℝ) * w 0) ((1 / 16 : ℝ) * w 1) ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖DiffTop.vec2 ((1 / 16 : ℝ) * w 0) ((1 / 16 : ℝ) * w 1)‖ ^ 2 ≤ 1 := by
        rw [euc2_norm_sq_realization]
        have hwsq := euc4_norm_sq_realization w
        have hwle : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 ≤ 1 := by
          rw [← hwsq]; nlinarith only [hw1, norm_nonneg w]
        simp
        nlinarith only [hwle, sq_nonneg (w 2), sq_nonneg (w 3)]
      nlinarith only [hsq, norm_nonneg (DiffTop.vec2 ((1 / 16 : ℝ) * w 0) ((1 / 16 : ℝ) * w 1))]
    refine ⟨⟨DiffTop.vec2 ((1 / 16 : ℝ) * w 0) ((1 / 16 : ℝ) * w 1), hu_mem⟩, ?_⟩
    ext i
    fin_cases i
    · simp [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4]
    · simp [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4]
    · simp [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4, hwA.1]
    · simp [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4, hwA.2]
  planeB_subset := by
    rintro _ ⟨w, ⟨hwB_plane, hwBall⟩, rfl⟩
    rw [modelChart4DEuc4_scaledEmbed]
    have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hwBall
    have hwsq : w 2 ^ 2 + w 3 ^ 2 ≤ 1 := by
      have h := euc4_norm_sq_realization w
      nlinarith only [h, hw1, norm_nonneg w, sq_nonneg (w 0), sq_nonneg (w 1)]
    let a : ℝ := (1 / 8 : ℝ) * w 2
    let b : ℝ := (1 / 8 : ℝ) * w 3
    have hab_le : a ^ 2 + b ^ 2 ≤ 1 / 64 := by
      dsimp [a, b]; nlinarith only [hwsq]
    let c : ℝ := Real.sqrt (1 - (a ^ 2 + b ^ 2))
    have hc_ge : 1 / 2 ≤ c := by
      dsimp [c]
      have h1 : (1 / 2 : ℝ) ^ 2 ≤ 1 - (a ^ 2 + b ^ 2) := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      simpa using h2
    let xS : SphereS2 := ⟨WithLp.toLp 2 ![a, b, c], by
      rw [SphereS2, mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![a, b, c] : Euc 3)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        change a ^ 2 + b ^ 2 + c ^ 2 = 1
        dsimp [c]
        rw [Real.sq_sqrt (by linarith)]
        ring
      nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![a, b, c] : Euc 3)]⟩
    refine ⟨xS, ?_⟩
    rw [modelDualSphereEuc4_core_eq]
    have hbump0 : dualBump (xS.1 2) = 0 := dualBump_eq_zero_of_ge hc_ge
    ext i
    fin_cases i
    · simp [hbump0, hwB_plane.1]
    · simp [hwB_plane.2]
    · change (1 / 2 : ℝ) * a = (1 / 16 : ℝ) * w 2; dsimp [a]; ring
    · change (1 / 2 : ℝ) * b = (1 / 16 : ℝ) * w 3; dsimp [b]; ring

/-- **Explicit Non-Vacuity Witness on `ℝ⁴` (`nonvacuity_bkkpr15_16_euc4`)**:
Constructs a completely concrete, non-empty (`ι = Fin 1`) geometric system on `ℝ⁴` instantiating:
1. Opposite-sign smooth transverse pair `(modelFlatDiscEuc4, modelBentDiscEuc4)` with exact 2-point
   intersection locus `{(xPosEuc4, xPosEuc4), (xNegEuc4, xNegEuc4)}` and explicit 4×4 transverse
   determinants `+1 > 0` and `-1 < 0`,
2. Controlled Whitney circle `γ_W : C(BoundaryS1, Euc4)` via
   `exists_controlled_whitney_circle_on_cinf_discs` passing through both crossings,
3. Controlled spanning disc `D_W : C(ClosedD2, Euc4)` for `γ_W` via
   `exists_controlled_spanning_disc_for_whitney_circle` and `isDeltaOneConnected_euc4_const`,
4. Framed embedded Clifford torus + normal meridional caps `(TC, torus2D, capA, capB)` at `0` via
   `KirbyGropeModel4D.resolve_crossing_with_clifford_caps`, AND
5. Genuine `π₁`-negligibility null-homotopy `H_mer : C(ClosedD2, Euc4)` for the non-trivial
   meridional loop `γ_mer` linking `modelFlatDiscEuc4` via `pi1_negligible_meridian_of_geometric_dual`
   using the smooth geometrically dual 2-sphere `modelDualSphereEuc4`! -/
theorem nonvacuity_bkkpr15_16_euc4 :
    let η : ControlRadius := ⟨fun _ => 1000, continuous_const, fun _ => by norm_num⟩
    let δ₂ : ControlRadius := chainControlRadius η 2 (by omega)
    ∃ (γ_W : C(BoundaryS1, Euc4)) (D_W : C(ClosedD2, Euc4))
      (T : SmoothTransverseChart euc4Control δ₂ (∅ : Set Euc4)
        (Set.range modelFlatDiscEuc4.core) (Set.range modelDualSphereEuc4.core) 0)
      (TC : ManifoldCliffordTorusData T.chart) (torus2D : Set Euc4)
      (bA bB : FramedDiskBoundary Euc4 (∅ : Set Euc4))
      (capA : CInfFramedDisc bA) (capB : CInfFramedDisc bB)
      (γ_mer : C(BoundaryS1, Euc4)) (H_mer : C(ClosedD2, Euc4)),
      -- 1. Opposite-sign exact 2-point transverse pair:
      (modelTransverseDetMatrix (-1 / 2)).det = 1 ∧
      (modelTransverseDetMatrix (1 / 2)).det = -1 ∧
      (∀ x y : ClosedD2, modelFlatDiscEuc4.core x = modelBentDiscEuc4.core y ↔
        (x = xPosEuc4 ∧ y = xPosEuc4) ∨ (x = xNegEuc4 ∧ y = xNegEuc4)) ∧
      -- 2. Controlled Whitney circle through both crossings & `< η`-controlled spanning disc:
      (∃ z₁ : BoundaryS1, γ_W z₁ = modelFlatDiscEuc4.core xPosEuc4) ∧
      (∃ z₂ : BoundaryS1, γ_W z₂ = modelFlatDiscEuc4.core xNegEuc4) ∧
      (∀ z : BoundaryS1, D_W (boundaryS1ToD2 z) = γ_W z) ∧
      HasControlDiameter euc4Control η (Set.range D_W) ∧
      -- 3. Framed Clifford torus + normal meridional caps meeting both dual sheets:
      TC.torus ⊆ T.chart.imgBall ∧
      IsSmooth2DTrace torus2D ∧
      (∃ xA : ClosedD2, capA.core xA ∈ Set.range modelFlatDiscEuc4.core) ∧
      (∃ xB : ClosedD2, capB.core xB ∈ Set.range modelDualSphereEuc4.core) ∧
      -- 4. Genuine `π₁`-negligibility null-homotopy for the linking meridian around `F' (0 : Fin 1)`:
      (∀ z : BoundaryS1, H_mer (boundaryS1ToD2 z) = γ_mer z) ∧
      Disjoint (Set.range H_mer)
        ((∅ : Set Euc4) ∪ ⋃ j : Fin 1, Set.range ((fun _ : Fin 1 => modelFlatDiscEuc4) j).core) ∧
      HasControlDiameter euc4Control η (Set.range H_mer) := by
  intro η δ₂
  have h100_le_δ₂ : ∀ t : HalfLine, 100 ≤ δ₂ t := by
    intro t
    unfold δ₂ chainControlRadius lipschitzControlRadius infConvFun
    refine le_ciInf fun z => ?_
    change (100 : ℝ) ≤ 1000 / (4 * (2 : ℝ)) + (1 / (4 * (2 : ℝ))) * dist t z
    have hd : 0 ≤ dist t z := dist_nonneg
    linarith
  have h10_le_δ₂ : ∀ t : HalfLine, 10 ≤ δ₂ t := fun t => by linarith [h100_le_δ₂ t]
  -- Norm bounds on `modelFlatDiscEuc4.core`, `modelBentDiscEuc4.core`, `modelDualSphereEuc4.core`:
  have hflat_norm : ∀ y ∈ Set.range modelFlatDiscEuc4.core, ‖y‖ ≤ 1 := by
    rintro _ ⟨x, rfl⟩
    have hx : ‖(x : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 x
    have hsq : ‖modelFlatDiscEuc4.core x‖ ^ 2 = ‖(x : Euc 2)‖ ^ 2 := by
      rw [euc4_norm_sq_realization, euc2_norm_sq_realization]
      simp [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4]
    nlinarith only [hsq, hx, norm_nonneg (x : Euc 2), norm_nonneg (modelFlatDiscEuc4.core x)]
  have hbent_norm : ∀ y ∈ Set.range modelBentDiscEuc4.core, ‖y‖ ≤ 3 := by
    rintro _ ⟨x, rfl⟩
    have hx : ‖(x : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 x
    have hxsq : (x : Euc 2) 0 ^ 2 + (x : Euc 2) 1 ^ 2 ≤ 1 := by
      rw [← euc2_norm_sq_realization]; nlinarith only [hx, norm_nonneg (x : Euc 2)]
    have hsq : ‖modelBentDiscEuc4.core x‖ ^ 2 ≤ 9 := by
      rw [euc4_norm_sq_realization]
      simp only [modelBentDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4,
        bentDiffeoEuc4, ContinuousMap.coe_mk]
      change (x : Euc 2) 0 ^ 2 + (x : Euc 2) 1 ^ 2 + ((x : Euc 2) 1 ^ 2 - 1 / 4 + 0) ^ 2 +
        ((x : Euc 2) 0 + 0) ^ 2 ≤ 9
      have h1 : (x : Euc 2) 1 ^ 2 ≤ 1 := by nlinarith only [hxsq, sq_nonneg ((x : Euc 2) 0)]
      have h2 : ((x : Euc 2) 1 ^ 2 - 1 / 4) ^ 2 ≤ 1 := by nlinarith only [h1, sq_nonneg ((x : Euc 2) 1)]
      nlinarith only [hxsq, h2, sq_nonneg ((x : Euc 2) 0)]
    nlinarith only [hsq, norm_nonneg (modelBentDiscEuc4.core x)]
  have hdual_norm : ∀ y ∈ Set.range modelDualSphereEuc4.core, ‖y‖ ≤ 11 := by
    rintro _ ⟨x, rfl⟩
    rw [modelDualSphereEuc4_core_eq]
    have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
      have h1 : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hb0 := dualBump_nonneg (x.1 2)
    have hb10 := dualBump_le_ten (x.1 2)
    have hsq : ‖(WithLp.toLp 2 ![dualBump (x.1 2), (0 : ℝ), (1 / 2) * x.1 0, (1 / 2) * x.1 1] : Euc4)‖ ^ 2 ≤ 121 := by
      rw [euc4_norm_sq_realization]
      change dualBump (x.1 2) ^ 2 + 0 ^ 2 + ((1 / 2) * x.1 0) ^ 2 + ((1 / 2) * x.1 1) ^ 2 ≤ 121
      nlinarith only [hb0, hb10, hxsq, sq_nonneg (x.1 2)]
    nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![dualBump (x.1 2), (0 : ℝ), (1 / 2) * x.1 0, (1 / 2) * x.1 1] : Euc4)]
  have hflat_small : HasControlDiameter euc4Control δ₂ (Set.range modelFlatDiscEuc4.core) := by
    intro x hx y hy
    have hd : dist (euc4Control x) (euc4Control y) ≤ 2 := by
      change |‖x‖ - ‖y‖| ≤ 2; rw [abs_le]
      constructor <;> linarith [hflat_norm x hx, hflat_norm y hy, norm_nonneg x, norm_nonneg y]
    exact lt_of_le_of_lt hd (by linarith [h100_le_δ₂ (euc4Control x)])
  have hbent_small : HasControlDiameter euc4Control δ₂ (Set.range modelBentDiscEuc4.core) := by
    intro x hx y hy
    have hd : dist (euc4Control x) (euc4Control y) ≤ 6 := by
      change |‖x‖ - ‖y‖| ≤ 6; rw [abs_le]
      constructor <;> linarith [hbent_norm x hx, hbent_norm y hy, norm_nonneg x, norm_nonneg y]
    exact lt_of_le_of_lt hd (by linarith [h100_le_δ₂ (euc4Control x)])
  have hdual_small : HasControlDiameter euc4Control δ₂ (Set.range modelDualSphereEuc4.core) := by
    intro x hx y hy
    have hd : dist (euc4Control x) (euc4Control y) ≤ 22 := by
      change |‖x‖ - ‖y‖| ≤ 22; rw [abs_le]
      constructor <;> linarith [hdual_norm x hx, hdual_norm y hy, norm_nonneg x, norm_nonneg y]
    exact lt_of_le_of_lt hd (by linarith [h100_le_δ₂ (euc4Control x)])
  -- 1. Build controlled Whitney circle `γ_W` via `exists_controlled_whitney_circle_on_cinf_discs`!
  have hpos_eq : modelFlatDiscEuc4.core xPosEuc4 = modelBentDiscEuc4.core xPosEuc4 :=
    (modelFlat_inter_modelBent_exact xPosEuc4 xPosEuc4).mpr (Or.inl ⟨rfl, rfl⟩)
  have hneg_eq : modelFlatDiscEuc4.core xNegEuc4 = modelBentDiscEuc4.core xNegEuc4 :=
    (modelFlat_inter_modelBent_exact xNegEuc4 xNegEuc4).mpr (Or.inr ⟨rfl, rfl⟩)
  have hdist_pn : modelFlatDiscEuc4.core xPosEuc4 ≠ modelFlatDiscEuc4.core xNegEuc4 := fun h => by
    have h1 := congrArg (fun v : Euc4 => v 1) h
    simp [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4,
      xPosEuc4, xNegEuc4] at h1
    linarith
  obtain ⟨_, _, γ_W, _, _, _, _, _, _, hγ_pos, hγ_neg, _, _, hγ_small⟩ :=
    exists_controlled_whitney_circle_on_cinf_discs modelFlatDiscEuc4 modelBentDiscEuc4
      hflat_small hbent_small xPosEuc4_mem_openD2 xNegEuc4_mem_openD2
      xPosEuc4_mem_openD2 xNegEuc4_mem_openD2 hpos_eq hneg_eq hdist_pn
      Set.finite_empty Set.finite_empty (Set.notMem_empty _) (Set.notMem_empty _)
      (Set.notMem_empty _) (Set.notMem_empty _)
  -- 2. Span `γ_W` via `isDeltaOneConnected_euc4_const`!
  obtain ⟨D_W, hDW_bdy, hDW_small⟩ :=
    isDeltaOneConnected_euc4_const (c := 1000) (by norm_num) γ_W hγ_small
  -- 3. Build transverse chart `T` and Clifford torus + meridional caps at `0`!
  let T := modelTransverseChartEuc4 δ₂ h10_le_δ₂
  obtain ⟨TC, torus2D, bA, bB, capA, capB, hTC_sub, _, _, htor_tr, _, _, _, _, _, hhitA, hhitB⟩ :=
    resolve_crossing_with_clifford_caps T
  -- 4. Build genuine linking meridional loop `γ_mer` and run `pi1_negligible_meridian_of_geometric_dual`!
  let γ_mer : C(BoundaryS1, Euc4) :=
    ⟨fun z => T.chart.scaledEmbed (euc2ProdToEuc4 ((0 : Euc 2), (1 / 2 : ℝ) • (z : Euc 2))), by
      have h1le : 1 * T.chart.scale ≤ T.chart.radius := by linarith [T.scale_four, T.chart.scale_pos]
      have hsub : ∀ z : BoundaryS1,
          euc2ProdToEuc4 ((0 : Euc 2), (1 / 2 : ℝ) • (z : Euc 2)) ∈ Metric.closedBall (0 : Euc4) 1 := by
        intro z
        rw [mem_closedBall_zero_iff]
        have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), (1 / 2 : ℝ) • (z : Euc 2))‖ ^ 2 = 1 / 4 := by
          rw [euc2ProdToEuc4_norm_sq, norm_zero, zero_pow two_ne_zero, zero_add,
            norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            norm_eq_one_of_boundaryS1 z]; norm_num
        nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), (1 / 2 : ℝ) • (z : Euc 2)))]
      exact (T.chart.scaledEmbed_continuousOn h1le).comp_continuous
        (continuous_euc2ProdToEuc4_realization.comp
          (continuous_const.prodMk (continuous_subtype_val.const_smul (1 / 2 : ℝ)))) hsub⟩
  have hT_sc : ∀ w : Euc4, T.chart.scaledEmbed w = (1 / 16 : ℝ) • w := modelChart4DEuc4_scaledEmbed
  have hchart_excl : (⋃ j : Fin 1, Set.range ((fun _ : Fin 1 => modelFlatDiscEuc4) j).core) ∩
      (T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1) ⊆
      T.chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1) := by
    rintro y ⟨hyF, ⟨w, hwB, rfl⟩⟩
    rcases mem_iUnion.mp hyF with ⟨_, u, hu⟩
    have h2 : w 2 = 0 := by
      have h := congrArg (fun v : Euc4 => v 2) hu
      rw [hT_sc] at h
      simp [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4] at h
      exact h
    have h3 : w 3 = 0 := by
      have h := congrArg (fun v : Euc4 => v 3) hu
      rw [hT_sc] at h
      simp [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4] at h
      exact h
    exact ⟨w, ⟨⟨h2, h3⟩, hwB⟩, rfl⟩
  have hunique : ∀ x : SphereS2,
      modelDualSphereEuc4.core x ∈
        (⋃ j : Fin 1, Set.range ((fun _ : Fin 1 => modelFlatDiscEuc4) j).core) →
      x = northPoleS2 := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨_, hmem⟩
    exact modelDualSphereEuc4_unique_inter x hmem
  have hR_pos : (0 : ℝ) < 1 / 32 := by norm_num
  have hr₀_pos : (0 : ℝ) < 512 / 1025 := by norm_num
  have har₀ : ‖(0 : Euc 2)‖ ^ 2 + (512 / 1025 : ℝ) ^ 2 ≤ 1 := by norm_num
  have hmeridian : ∀ z : BoundaryS1,
      modelDualSphereEuc4.core (puncturedSphereCap northPoleS2 hR_pos (boundaryS1ToD2 z)) =
        T.chart.scaledEmbed (euc2ProdToEuc4 ((0 : Euc 2), (512 / 1025 : ℝ) • (z : Euc 2))) := by
    intro z
    rw [modelDualSphereEuc4_core_eq, puncturedSphereCap_boundary]
    have hrefl : sphereReflectTo northPoleS2 (sphereS2HemispherePlus ((1 / 32 : ℝ) • (z : Euc 2))) =
        sphereS2HemispherePlus ((1 / 32 : ℝ) • (z : Euc 2)) := by
      unfold sphereReflectTo; simp
    rw [hrefl, hT_sc]
    have hz_sq : (z : Euc 2) 0 ^ 2 + (z : Euc 2) 1 ^ 2 = 1 := by
      have h1 : ‖(z : Euc 2)‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 z, one_pow]
      rw [euc2_norm_sq_realization] at h1; exact h1
    have hden : stereoDenom ((1 / 32 : ℝ) • (z : Euc 2)) = 1025 / 1024 := by
      unfold stereoDenom
      change 1 + ((1 / 32 : ℝ) * (z : Euc 2) 0) ^ 2 + ((1 / 32 : ℝ) * (z : Euc 2) 1) ^ 2 = 1025 / 1024
      nlinarith only [hz_sq]
    have hx2_ge : (1 / 2 : ℝ) ≤ (sphereS2HemispherePlus ((1 / 32 : ℝ) • (z : Euc 2))) 2 := by
      change (1 - ((1 / 32 : ℝ) * (z : Euc 2) 0) ^ 2 - ((1 / 32 : ℝ) * (z : Euc 2) 1) ^ 2) /
        stereoDenom ((1 / 32 : ℝ) • (z : Euc 2)) ≥ 1 / 2
      rw [hden]
      have hnum : 1 - ((1 / 32 : ℝ) * (z : Euc 2) 0) ^ 2 - ((1 / 32 : ℝ) * (z : Euc 2) 1) ^ 2 = 1023 / 1024 := by
        nlinarith only [hz_sq]
      rw [hnum]; norm_num
    have hbump0 : dualBump ((sphereS2HemispherePlus ((1 / 32 : ℝ) • (z : Euc 2))) 2) = 0 :=
      dualBump_eq_zero_of_ge hx2_ge
    ext i
    fin_cases i
    · change dualBump ((sphereS2HemispherePlus ((1 / 32 : ℝ) • (z : Euc 2))) 2) =
        (1 / 16 : ℝ) * (0 : ℝ)
      rw [hbump0, mul_zero]
    · simp [euc2ProdToEuc4]
    · change (1 / 2 : ℝ) * (2 * ((1 / 32 : ℝ) * (z : Euc 2) 0) / stereoDenom ((1 / 32 : ℝ) • (z : Euc 2))) =
        (1 / 16 : ℝ) * ((512 / 1025 : ℝ) * (z : Euc 2) 0)
      rw [hden]; ring
    · change (1 / 2 : ℝ) * (2 * ((1 / 32 : ℝ) * (z : Euc 2) 1) / stereoDenom ((1 / 32 : ℝ) • (z : Euc 2))) =
        (1 / 16 : ℝ) * ((512 / 1025 : ℝ) * (z : Euc 2) 1)
      rw [hden]; ring
  have hγ_mer_in : ∀ z : BoundaryS1,
      γ_mer z ∈ T.chart.scaledEmbed ''
        {x : Euc4 | x ∈ Metric.closedBall (0 : Euc4) 1 ∧ x ∉ DiffTop.PlaneA} := by
    intro z
    refine ⟨euc2ProdToEuc4 ((0 : Euc 2), (1 / 2 : ℝ) • (z : Euc 2)), ⟨?_, ?_⟩, rfl⟩
    · rw [mem_closedBall_zero_iff]
      have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), (1 / 2 : ℝ) • (z : Euc 2))‖ ^ 2 = 1 / 4 := by
        rw [euc2ProdToEuc4_norm_sq, norm_zero, zero_pow two_ne_zero, zero_add,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          norm_eq_one_of_boundaryS1 z]; norm_num
      nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), (1 / 2 : ℝ) • (z : Euc 2)))]
    · intro hA
      have hz0 : (z : Euc 2) 0 = 0 := by
        have h := hA.1; simp [euc2ProdToEuc4] at h; exact h
      have hz1 : (z : Euc 2) 1 = 0 := by
        have h := hA.2; simp [euc2ProdToEuc4] at h; exact h
      have h1 : ‖(z : Euc 2)‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 z, one_pow]
      rw [euc2_norm_sq_realization, hz0, hz1] at h1
      norm_num at h1
  obtain ⟨H_mer, hHmer_bdy, _, hHmer_disj, hHmer_small⟩ :=
    pi1_negligible_meridian_of_geometric_dual
      (fun _ : Fin 1 => modelFlatDiscEuc4) (0 : Fin 1) modelDualSphereEuc4 northPoleS2
      modelDualSphereEuc4_northPole T hdual_small hchart_excl hunique
      hR_pos (0 : Euc 2) hr₀_pos har₀ hmeridian γ_mer hγ_mer_in
  exact ⟨γ_W, D_W, T, TC, torus2D, bA, bB, capA, capB, γ_mer, H_mer,
    by rw [modelTransverseDetMatrix_det]; norm_num,
    by rw [modelTransverseDetMatrix_det]; norm_num,
    modelFlat_inter_modelBent_exact,
    hγ_pos, hγ_neg, hDW_bdy, hDW_small,
    hTC_sub, htor_tr, hhitA, hhitB,
    hHmer_bdy, hHmer_disj, hHmer_small⟩

end ExplicitNonVacuityWitnessEuc4

end Poincare4DModern.Core

