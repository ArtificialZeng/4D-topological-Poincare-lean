import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.KirbyGropeModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Full BKKPR Proposition 16.1 Multi-Crossing Resolution & Proposition 16.2 Disjoint Isolation
(Behrens–Kalmár–Kim–Powell–Ray 2021, Chapter 16; Freedman–Quinn §§5.7–5.8)

This module combines `Core.Prop16GeometricSurgery`, `Core.ControlRadiusArithmetic`, and
`Core.KirbyGropeModel4D` to prove two unconditional variable-radius theorems on ANY smooth
4-manifold `M` and ANY `P : SmoothCInfDETInput r δ K ι`:

1. **Part 1 — Unconditional Variable-Radius Prop. 16.1 Full Multi-Tubing & Clifford-Cap
   Resolution (`smooth_cinfDET_prop16_1_full_resolution`)**:
   - Given ANY target `ε : ControlRadius`, chooses the explicit linear-factor slowly-varying
     input scale `δ := chainControlRadius ε 3 _` (ZERO `d`-parameter assumptions!).
   - Starting from ONLY `P : SmoothCInfDETInput r δ K ι`, simultaneously executes:
     1. Parallel push-off tubing across ALL excess `f_i ∩ g_j` intersections
        (`smooth_cinfDET_tubing_all_excess_duals`),
     2. Simultaneous Clifford-torus & normal `CInfFramedDisc` cap resolution across ALL excess
        crossings (`resolve_crossing_with_clifford_caps`),
     producing for EVERY `i : ι` a compact Prop. 16.1 configuration `Config i ⊆ M \ K`
     containing `Set.range (P.boundary i).map`, `Set.range (P.discCInf i).framing`, all excess
     tubes, all tubed parallel duals, all Clifford tori closures, and all normal cap framings, with:
     - **UNCONDITIONAL `IsCompact (Config i)`**,
     - **UNCONDITIONAL `Disjoint (Config i) K`**,
     - **UNCONDITIONAL `IsSmooth2DTrace (CoreTrace i)`**,
     - **UNCONDITIONAL variable-radius `HasControlDiameter r ε (Config i)`**, and
     - **UNCONDITIONAL global `LocallyFinite Config`**!

2. **Part 2 — Unconditional Prop. 16.2 Disjoint Compact 4D Neighborhood Isolation**:
   - **`exists_disjoint_controlled_grope_nbhds`**: given ANY separated compact Prop. 16.2
     configurations `A : ι → Set M` (pairwise disjoint, locally finite, avoiding `K`,
     `HasControlDiameter r (chainControlRadius ε 3 _) (A i)`), unconditionally constructs
     **pairwise disjoint, locally finite, `ε`-controlled compact 4D neighborhoods `N i ⊆ M \ K`**
     with `A i ⊆ interior (N i)`!
   - **`controlledDETOutput_of_isolated_flat_embeddings`** and
     **`controlledDETOutput_of_isolated_general_kirby_skyscrapers`**: once each `P.boundary i` is
     isolated inside its own `N i`, independently constructing a `FlatFramedDiskEmbedding` or
     `GeneralKirbySkyscraper (P.boundary i)` inside EACH SINGLE `N i` AUTOMATICALLY yields a
     global `ControlledDETOutput P ε`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Part 1 — Unconditional Variable-Radius Prop. 16.1 Full Multi-Crossing Resolution -/

section FullProp16_1Resolution

/-- **Unconditional Variable-Radius BKKPR Prop. 16.1 Full Resolution**:
For ANY target continuous positive control radius `ε : ControlRadius`, let
`δ := chainControlRadius ε 3 _`. Then for ANY smooth metrizable second-countable 4-manifold `M`,
proper continuous `r : M → HalfLine`, closed obstacle `K`, index type `ι`, and ANY
`P : SmoothCInfDETInput r δ K ι`, unconditionally constructs:
- excess parallel push-off tubes `tubes i e` & nonzero distinct offsets `offs i e`,
- smooth 2D Clifford tori `torus2D i e`, and normal `CInfFramedDisc` caps
  `capA i e, capB i e` at EVERY excess crossing `e : ExcessDualInter P i`,
- total compact configuration `Config i ⊆ M \ K` containing `Set.range (P.boundary i).map`,
  all tubed duals, all Clifford tori closures, and all normal cap framings,
- total 2D smooth trace `CoreTrace i` (`IsSmooth2DTrace`),
with **UNCONDITIONAL variable-radius `HasControlDiameter r ε (Config i)`** and
**UNCONDITIONAL global `LocallyFinite Config`**! -/
theorem smooth_cinfDET_prop16_1_full_resolution
    (ε : ControlRadius) :
    let δ : ControlRadius := chainControlRadius ε 3 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      (P : SmoothCInfDETInput r δ K ι),
      ∃ (tubes : ∀ i, ExcessDualInter P i → Set M)
        (offs : ∀ i, ExcessDualInter P i → ClosedD2)
        (torus2D : ∀ i, ExcessDualInter P i → Set M)
        (bA bB : ∀ i, ExcessDualInter P i → FramedDiskBoundary M K)
        (capA : ∀ i e, CInfFramedDisc (bA i e))
        (capB : ∀ i e, CInfFramedDisc (bB i e)),
        let Config : ι → Set M := fun i =>
          Set.range (P.discCInf i).framing ∪
          (⋃ e : ExcessDualInter P i, tubes i e) ∪
          (⋃ e : ExcessDualInter P i,
            Set.range ((P.dualCInf e.dualIdx).parallelPushoff (offs i e))) ∪
          (⋃ e : ExcessDualInter P i, closure (torus2D i e)) ∪
          (⋃ e : ExcessDualInter P i, Set.range (capA i e).framing) ∪
          (⋃ e : ExcessDualInter P i, Set.range (capB i e).framing)
        let CoreTrace : ι → Set M := fun i =>
          Set.range (P.discCInf i).core ∪
          (⋃ e : ExcessDualInter P i,
            Set.range ((P.dualCInf e.dualIdx).parallelPushoff (offs i e))) ∪
          (⋃ e : ExcessDualInter P i, torus2D i e) ∪
          (⋃ e : ExcessDualInter P i, Set.range (capA i e).core) ∪
          (⋃ e : ExcessDualInter P i, Set.range (capB i e).core)
        (∀ i, Set.range (P.boundary i).map ⊆ Config i) ∧
        (∀ i, CoreTrace i ⊆ Config i) ∧
        (∀ i, IsCompact (Config i)) ∧
        (∀ i, Disjoint (Config i) K) ∧
        (∀ i, IsSmooth2DTrace (CoreTrace i)) ∧
        (∀ i, HasControlDiameter r ε (Config i)) ∧
        LocallyFinite Config := by
  intro δ M _ _ _ _ r K ι P
  classical
  -- Step 1: Unconditional global multi-dual tubing (`Prop16GeometricSurgery`)!
  obtain ⟨tubes, offs, htube_sub, htube_disjK, htube_cpt, _, _, _, _, _, _, _⟩ :=
    smooth_cinfDET_tubing_all_excess_duals P
  -- Step 2: Unconditional Clifford-torus & normal-cap resolution at EVERY excess crossing `e`!
  have hres : ∀ (i : ι) (e : ExcessDualInter P i),
      ∃ (tor : Set M)
        (bA bB : FramedDiskBoundary M K)
        (cA : CInfFramedDisc bA) (cB : CInfFramedDisc bB),
        tor ⊆ e.smoothChart.imgBall ∧
        IsSmooth2DTrace tor ∧
        Set.range cA.framing ⊆ e.smoothChart.imgBall ∧
        Set.range cB.framing ⊆ e.smoothChart.imgBall := by
    intro i e
    cases e with
    | diag p hp =>
      obtain ⟨_, tor, bA, bB, cA, cB, _, _, htor_sub, htor_tr, _, hcA_sub, hcB_sub, _, _, _, _⟩ :=
        resolve_crossing_with_clifford_caps (P.diag_charts i p)
      exact ⟨tor, bA, bB, cA, cB, htor_sub, htor_tr, hcA_sub, hcB_sub⟩
    | offDiag j hij p =>
      obtain ⟨_, tor, bA, bB, cA, cB, _, _, htor_sub, htor_tr, _, hcA_sub, hcB_sub, _, _, _, _⟩ :=
        resolve_crossing_with_clifford_caps (P.off_diag_charts i j hij p)
      exact ⟨tor, bA, bB, cA, cB, htor_sub, htor_tr, hcA_sub, hcB_sub⟩
  choose torus2D bA bB capA capB htor_sub htor_tr hcA_sub hcB_sub using hres
  let Config : ι → Set M := fun i =>
    Set.range (P.discCInf i).framing ∪
    (⋃ e : ExcessDualInter P i, tubes i e) ∪
    (⋃ e : ExcessDualInter P i,
      Set.range ((P.dualCInf e.dualIdx).parallelPushoff (offs i e))) ∪
    (⋃ e : ExcessDualInter P i, closure (torus2D i e)) ∪
    (⋃ e : ExcessDualInter P i, Set.range (capA i e).framing) ∪
    (⋃ e : ExcessDualInter P i, Set.range (capB i e).framing)
  let CoreTrace : ι → Set M := fun i =>
    Set.range (P.discCInf i).core ∪
    (⋃ e : ExcessDualInter P i,
      Set.range ((P.dualCInf e.dualIdx).parallelPushoff (offs i e))) ∪
    (⋃ e : ExcessDualInter P i, torus2D i e) ∪
    (⋃ e : ExcessDualInter P i, Set.range (capA i e).core) ∪
    (⋃ e : ExcessDualInter P i, Set.range (capB i e).core)
  -- Helper: every `closure (torus2D i e)` is compact and contained in `e.smoothChart.imgBall`.
  have hcl_tor_sub : ∀ i e, closure (torus2D i e) ⊆ e.smoothChart.imgBall := fun i e =>
    closure_minimal (htor_sub i e) e.smoothChart.isCompact_imgBall.isClosed
  have hcl_tor_cpt : ∀ i e, IsCompact (closure (torus2D i e)) := fun i e =>
    e.smoothChart.isCompact_imgBall.of_isClosed_subset isClosed_closure (hcl_tor_sub i e)
  -- Helper: every point `x ∈ Config i` has a `< δ` bidirectional hop to some `a ∈ range (discCInf i).framing`!
  have hhop : ∀ (i : ι) (x : M), x ∈ Config i →
      ∃ a ∈ Set.range (P.discCInf i).framing,
        dist (r x) (r a) < δ (r x) ∧ dist (r a) (r x) < δ (r a) := by
    intro i x hx
    have hchart_hop : ∀ (e : ExcessDualInter P i), x ∈ e.smoothChart.imgBall →
        ∃ a ∈ Set.range (P.discCInf i).framing,
          dist (r x) (r a) < δ (r x) ∧ dist (r a) (r x) < δ (r a) := by
      intro e hxe
      have hpe : e.point ∈ e.smoothChart.imgBall :=
        e.smoothChart.imgOpenBall_subset_imgBall
          (e.smoothChart_center ▸ e.smoothChart.center_mem_imgOpenBall)
      exact ⟨e.point, (P.discCInf i).range_core_subset e.point_mem_disc,
        e.smoothChart_small x hxe e.point hpe,
        e.smoothChart_small e.point hpe x hxe⟩
    rcases hx with ((((hxD | hxT) | hxP) | hxTor) | hxA) | hxB
    · exact ⟨x, hxD, by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _⟩
    · rcases mem_iUnion.mp hxT with ⟨e, he⟩
      exact hchart_hop e (htube_sub i e he)
    · rcases mem_iUnion.mp hxP with ⟨e, he⟩
      have hxe : x ∈ Set.range (P.dualCInf e.dualIdx).framing :=
        (P.dualCInf e.dualIdx).range_parallelPushoff_subset (offs i e) he
      have hpe : e.point ∈ Set.range (P.dualCInf e.dualIdx).framing :=
        (P.dualCInf e.dualIdx).range_core_subset ⟨e.spherePt, e.point_eq_dual_core.symm⟩
      exact ⟨e.point, (P.discCInf i).range_core_subset e.point_mem_disc,
        P.dual_small e.dualIdx x hxe e.point hpe,
        P.dual_small e.dualIdx e.point hpe x hxe⟩
    · rcases mem_iUnion.mp hxTor with ⟨e, he⟩
      exact hchart_hop e (hcl_tor_sub i e he)
    · rcases mem_iUnion.mp hxA with ⟨e, he⟩
      exact hchart_hop e (hcA_sub i e he)
    · rcases mem_iUnion.mp hxB with ⟨e, he⟩
      exact hchart_hop e (hcB_sub i e he)
  have h1 : ∀ i, Set.range (P.boundary i).map ⊆ Config i := by
    rintro i _ ⟨p, rfl⟩
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_))))
    exact ⟨p.1, (P.discCInf i).agrees_boundary p⟩
  have h2 : ∀ i, CoreTrace i ⊆ Config i := by
    intro i x hx
    rcases hx with (((hxD | hxP) | hxTor) | hxA) | hxB
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ((P.discCInf i).range_core_subset hxD)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hxP)))
    · rcases mem_iUnion.mp hxTor with ⟨e, he⟩
      exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨e, subset_closure he⟩)))
    · rcases mem_iUnion.mp hxA with ⟨e, he⟩
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨e, (capA i e).range_core_subset he⟩))
    · rcases mem_iUnion.mp hxB with ⟨e, he⟩
      exact Or.inr (mem_iUnion.mpr ⟨e, (capB i e).range_core_subset he⟩)
  have h3 : ∀ i, IsCompact (Config i) := by
    intro i
    have : Finite (ExcessDualInter P i) := ExcessDualInter.finite_type P i
    have hc1 : IsCompact (Set.range (P.discCInf i).framing) :=
      isCompact_range (P.discCInf i).framing.continuous
    have hc2 : IsCompact (⋃ e : ExcessDualInter P i, tubes i e) :=
      isCompact_iUnion (htube_cpt i)
    have hc3 : IsCompact (⋃ e : ExcessDualInter P i,
        Set.range ((P.dualCInf e.dualIdx).parallelPushoff (offs i e))) :=
      isCompact_iUnion fun e =>
        isCompact_range ((P.dualCInf e.dualIdx).parallelPushoff (offs i e)).continuous
    have hc4 : IsCompact (⋃ e : ExcessDualInter P i, closure (torus2D i e)) :=
      isCompact_iUnion (hcl_tor_cpt i)
    have hc5 : IsCompact (⋃ e : ExcessDualInter P i, Set.range (capA i e).framing) :=
      isCompact_iUnion fun e => isCompact_range (capA i e).framing.continuous
    have hc6 : IsCompact (⋃ e : ExcessDualInter P i, Set.range (capB i e).framing) :=
      isCompact_iUnion fun e => isCompact_range (capB i e).framing.continuous
    exact ((((hc1.union hc2).union hc3).union hc4).union hc5).union hc6
  have h4 : ∀ i, Disjoint (Config i) K := by
    intro i
    refine Disjoint.union_left
      (Disjoint.union_left
        (Disjoint.union_left
          (Disjoint.union_left
            (Disjoint.union_left (P.discCInf i).disjoint_K (disjoint_iUnion_left.mpr (htube_disjK i)))
            (disjoint_iUnion_left.mpr fun e => (P.dualCInf e.dualIdx).parallelPushoff_disjoint_K (offs i e)))
          (disjoint_iUnion_left.mpr fun e => e.smoothChart.disjoint_K.mono_left (hcl_tor_sub i e)))
        (disjoint_iUnion_left.mpr fun e => (capA i e).disjoint_K))
      (disjoint_iUnion_left.mpr fun e => (capB i e).disjoint_K)
  have h5 : ∀ i, IsSmooth2DTrace (CoreTrace i) := by
    intro i
    have : Finite (ExcessDualInter P i) := ExcessDualInter.finite_type P i
    let : Fintype (ExcessDualInter P i) := Fintype.ofFinite (ExcessDualInter P i)
    have htr_P : IsSmooth2DTrace (⋃ e : ExcessDualInter P i,
        Set.range ((P.dualCInf e.dualIdx).parallelPushoff (offs i e))) := by
      have hEq : (⋃ e : ExcessDualInter P i,
          Set.range ((P.dualCInf e.dualIdx).parallelPushoff (offs i e))) =
          ⋃ e ∈ (Finset.univ : Finset (ExcessDualInter P i)),
            Set.range ((P.dualCInf e.dualIdx).parallelPushoff (offs i e)) := by ext x; simp
      rw [hEq]
      exact isSmooth2DTrace_biUnion_finset Finset.univ fun e _ =>
        (P.dualCInf e.dualIdx).isSmooth2DTrace_parallelPushoff (offs i e)
    have htr_Tor : IsSmooth2DTrace (⋃ e : ExcessDualInter P i, torus2D i e) := by
      have hEq : (⋃ e : ExcessDualInter P i, torus2D i e) =
          ⋃ e ∈ (Finset.univ : Finset (ExcessDualInter P i)), torus2D i e := by ext x; simp
      rw [hEq]
      exact isSmooth2DTrace_biUnion_finset Finset.univ fun e _ => htor_tr i e
    have htr_A : IsSmooth2DTrace (⋃ e : ExcessDualInter P i, Set.range (capA i e).core) := by
      have hEq : (⋃ e : ExcessDualInter P i, Set.range (capA i e).core) =
          ⋃ e ∈ (Finset.univ : Finset (ExcessDualInter P i)), Set.range (capA i e).core := by
        ext x; simp
      rw [hEq]
      exact isSmooth2DTrace_biUnion_finset Finset.univ fun e _ => (capA i e).isSmooth2DTrace_core
    have htr_B : IsSmooth2DTrace (⋃ e : ExcessDualInter P i, Set.range (capB i e).core) := by
      have hEq : (⋃ e : ExcessDualInter P i, Set.range (capB i e).core) =
          ⋃ e ∈ (Finset.univ : Finset (ExcessDualInter P i)), Set.range (capB i e).core := by
        ext x; simp
      rw [hEq]
      exact isSmooth2DTrace_biUnion_finset Finset.univ fun e _ => (capB i e).isSmooth2DTrace_core
    exact ((((P.discCInf i).isSmooth2DTrace_core.union htr_P).union htr_Tor).union htr_A).union htr_B
  have h6 : ∀ i, HasControlDiameter r ε (Config i) := by
    intro i
    refine hasControlDiameter_of_chain (N := 3) (by omega) fun x hx y hy => ?_
    obtain ⟨ax, hax, hxa, _⟩ := hhop i x hx
    obtain ⟨ay, hay, _, hay'⟩ := hhop i y hy
    refine ⟨![x, ax, ay, y], rfl, rfl, fun k => ?_⟩
    fin_cases k
    · exact hxa
    · exact P.disc_small i ax hax ay hay
    · exact hay'
  have h7 : LocallyFinite Config := by
    have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r P.locally_finite ?_
    intro R
    obtain ⟨M₀, _, hM₀⟩ := exists_bound_controlRadius_on_Iic δ R
    refine ⟨R + M₀, fun i x hx hxR => ?_⟩
    obtain ⟨a, ha, hxa, _⟩ := hhop i x hx
    have hδx : δ (r x) ≤ M₀ := hM₀ (r x) hxR
    have hra : (r a).1 ≤ R + M₀ := by
      have habs : |(r x).1 - (r a).1| < δ (r x) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hxa
      linarith [(abs_lt.mp habs).1]
    exact ⟨a, Or.inl ha, hra⟩
  exact ⟨tubes, offs, torus2D, bA, bB, capA, capB, h1, h2, h3, h4, h5, h6, h7⟩

end FullProp16_1Resolution

/-! ## Part 2 — Prop. 16.2 Disjoint Compact 4D Neighborhood Isolation & Local DET Assembly -/

section DisjointIsolationAssembly

/-- **Unconditional Prop. 16.2 Disjoint Compact 4D Neighborhood Isolation**:
Given ANY separated compact Prop. 16.2 configurations `A : ι → Set M` (pairwise disjoint, locally
finite, `Set.range (P.boundary i).map ⊆ A i`, `Disjoint (A i) K`,
`HasControlDiameter r (chainControlRadius ε 3 _) (A i)`), constructs **pairwise disjoint, locally
finite, `ε`-controlled compact 4D neighborhoods `N : ι → Set M`** inside `M \ K` with
`A i ⊆ interior (N i)`! -/
theorem exists_disjoint_controlled_grope_nbhds
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι)
    {A : ι → Set M}
    (hA_bdy : ∀ i, Set.range (P.boundary i).map ⊆ A i)
    (hA_cpt : ∀ i, IsCompact (A i))
    (hA_disjK : ∀ i, Disjoint (A i) K)
    (hA_pw : Pairwise (Disjoint on A))
    (hA_lf : LocallyFinite A)
    (hA_small : ∀ i, HasControlDiameter r (chainControlRadius ε 3 (by omega)) (A i)) :
    ∃ N : ι → Set M,
      (∀ i, IsCompact (N i)) ∧
      (∀ i, A i ⊆ interior (N i)) ∧
      (∀ i, Set.range (P.boundary i).map ⊆ interior (N i)) ∧
      (∀ i, Disjoint (N i) K) ∧
      Pairwise (Disjoint on N) ∧
      LocallyFinite N ∧
      (∀ i, HasControlDiameter r ε (N i)) := by
  have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  obtain ⟨N, hN_cpt, hN_int, hN_disjK, hN_pw, hN_lf, hN_small⟩ :=
    exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r P.isClosed_K
      hA_cpt hA_disjK hA_pw hA_lf hA_small
  exact ⟨N, hN_cpt, hN_int, fun i => (hA_bdy i).trans (hN_int i), hN_disjK, hN_pw, hN_lf, hN_small⟩

/-- **Local-to-Global DET Output Assembly from Isolated Neighborhoods**:
Once the boundaries `P.boundary i` are isolated inside pairwise disjoint, locally finite,
`ε`-controlled compact neighborhoods `N i ⊆ M \ K`, constructing a `FlatFramedDiskEmbedding (P.boundary i)`
independently inside EACH SINGLE `N i` immediately yields a global `ControlledDETOutput P ε`! -/
theorem controlledDETOutput_of_isolated_flat_embeddings
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι)
    {N : ι → Set M}
    (hN_pw : Pairwise (Disjoint on N))
    (hN_lf : LocallyFinite N)
    (hN_small : ∀ i, HasControlDiameter r ε (N i))
    (F : ∀ i, FlatFramedDiskEmbedding (P.boundary i))
    (hF_sub : ∀ i, Set.range (F i).map ⊆ N i) :
    Nonempty (ControlledDETOutput P.toControlledSmoothFramedDETInput.toControlledDETInput ε) := by
  refine ⟨{
    embedding := F
    pairwise_disjoint := fun i j hij => (hN_pw hij).mono (hF_sub i) (hF_sub j)
    locally_finite := hN_lf.subset hF_sub
    small := fun i => (hN_small i).mono (hF_sub i) }⟩

/-- **Local-to-Global DET Output Assembly from Isolated `GeneralKirbySkyscraper`s**:
Once the boundaries `P.boundary i` are isolated inside pairwise disjoint, locally finite,
`ε`-controlled compact neighborhoods `N i ⊆ M \ K`, constructing a `GeneralKirbySkyscraper (P.boundary i)`
independently inside EACH SINGLE `N i` (via BKKPR Ch. 17–18 + Ch. 28) IMMEDIATELY yields a global
`ControlledDETOutput P ε` via `SmoothSurfaceSurgery4D.controlledDETOutput_of_cinf_general_kirby_skyscrapers`! -/
theorem controlledDETOutput_of_isolated_general_kirby_skyscrapers
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι)
    {N : ι → Set M}
    (hN_pw : Pairwise (Disjoint on N))
    (hN_lf : LocallyFinite N)
    (hN_small : ∀ i, HasControlDiameter r ε (N i))
    (S : ∀ i, GeneralKirbySkyscraper (P.boundary i))
    (hS_sub : ∀ i, Set.range (S i).embedSky.embed ⊆ N i) :
    Nonempty (ControlledDETOutput P.toControlledSmoothFramedDETInput.toControlledDETInput ε) :=
  controlledDETOutput_of_cinf_general_kirby_skyscrapers P S
    (fun i j hij => (hN_pw hij).mono (hS_sub i) (hS_sub j))
    (hN_lf.subset hS_sub)
    (fun i => (hN_small i).mono (hS_sub i))

end DisjointIsolationAssembly

end Poincare4DModern.Core
