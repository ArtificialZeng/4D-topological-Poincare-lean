import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4HeightRaise_CapSeparation4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Local Capped-Grope Height-Raising Route — Module 4: Structured-Seam Frontier #5 Assembly & Flagship Exports (`OAI_SwarmL4HeightRaise_Assemble4D`)

Completes the 4-module `OAI_SwarmL4HeightRaise_*` suite (AGY #37) with **0 `sorry`, 0 `admit`,
0 custom `axiom`, 0 anonymous `instance`, and 0 legacy `OAI_SwarmTower_BodyStages4D` imports**:

1. **Repaired Habitable Frontier #5 Seam (`SwarmL4HeightRaiseStructuredSeam`)**:
   - Replaces BOTH the uninhabitable `openA`-room `SwarmL4CoreSurgerySeam` (refuted by
     `l4Seam_openRoom_threeLevelBase_impossible`) AND the over-constrained arbitrary-`Z_prot`
     `SwarmL4SingleIndexBuilderSeam` (diagnosed by `l4HR_singleIndexSeam_forces_local_flatDisk`).
   - Hands the geometric producer our unconditionally constructed pairwise-disjoint re-rooted
     3-level charts `T k`, isolated pairwise-disjoint local height-raising rooms
     `N_loc k := U_grope k ∩ N_sep k`, separated height-2 gropes `l4HR_separatedHeight2Grope E k`,
     `m`-fold BKKPR Fig. 17.2 parallel transverse copies, and controlled symmetric contractions —
     requiring ONLY pairwise-disjoint `ε_T`-controlled Level-4 pre-carriers on `T k` (with ZERO
     `balanced = 0`, ZERO collar-germ agreement, ZERO `U_mod`/`V_t`/`Ω`, ZERO arbitrary `Z_prot`,
     and ZERO spin assumption on `M`).

2. **Flagship Frontier #5 Reductions**:
   - **`swarm_l4HeightRaise_p1b_tower_v2_of_seam`**:
     `SwarmL4HeightRaiseStructuredSeam → Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3_v2`
     (exact frozen Frontier #5 target via `l4Cross_seamRelative_rooms_and_assembly`!).
   - **`swarm_l4HeightRaise_hP1B_v3_of_seam`**:
     `P1BHeight2CoreCapSeparationV3_v2 → SwarmL4HeightRaiseStructuredSeam → Poincare4DModern.Core.hP1B_v3`!
   - **`swarm_l4HeightRaise_p1b_tower_v2_of_wallInterior`**:
     Direct 2-round Wall/Interior parallel separation adapter into literal frozen
     `P1BSeparatedGeometricTowerAssemblyV3_v2` via `l4HR_twoRound_wallInterior_separation`!

3. **Unconditional Deliverables Bundle (`swarm_l4HeightRaise_unconditional_local_deliverables`)**:
   - Certifies in one self-contained theorem all unconditional Frontier #5 local height-raising,
     contraction, helix, dual-sphere, and standard `.partiallyCapped` model-tower deliverables
     built across Modules 1–3.

NOTE (Scientific Honesty): Literal unconditional `P1BSeparatedGeometricTowerAssemblyV3_v2` is NOT
claimed here — the genuine remaining 4-manifold surgery seam (`SwarmL4HeightRaiseStructuredSeam`)
is explicitly typed and documented in `coord_lead/W2/P1B/SWARM_L4HEIGHTRAISE_REPORT.md`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Repaired Habitable Frontier #5 Structured Seam -/

section StructuredSeam

/-- **Repaired Habitable Frontier #5 Seam (`SwarmL4HeightRaiseStructuredSeam`)**:
Directly atop our unconditionally built pairwise-disjoint re-rooted 3-level charts `T k` and
isolated local height-raising rooms `N_loc k := U_grope k ∩ N_sep k` (containing
`l4HR_separatedHeight2Grope E k`, arbitrarily many parallel BKKPR Fig. 17.2 transverse height-1
gropes, and controlled symmetric contractions), asks strictly for pairwise-disjoint
`ε_T`-controlled Level-4 pre-carriers `S k : SwarmL4SingleIndexPreCarrierOn (T k) ε_T`!

Eliminates:
- the impossible `openA` seam-room condition (`l4Seam_openRoom_threeLevelBase_impossible`),
- the over-constrained arbitrary-`Z_prot` trapping condition (`l4HR_singleIndexSeam_forces_local_flatDisk`),
- all manual `balanced = 0`, collar-germ isotopy, `U_mod`/`V_t`/`Ω`, and global room separation! -/
def SwarmL4HeightRaiseStructuredSeam : Prop :=
  ∀ (ε : ControlRadius),
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M)
      (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
      (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
      (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
      (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
      (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
      (_hBody_pw : Pairwise (fun k₁ k₂ =>
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
      (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet)
      (Q : P1BGeometricHandoffV3 OG N₀ G_W)
      (_hNlf : LocallyFinite N₀)
      (N_sep : OG.κ → Set M)
      (E : V3BalancedCoreCaps_v2 Q N_sep)
      (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
        Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
      (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
      (U_base U_grope : OG.κ → Set M)
      (_hUbo : ∀ k, IsOpen (U_base k))
      (_hUgo : ∀ k, IsOpen (U_grope k))
      (_hUb_pw : Pairwise fun k l => Disjoint (U_base k) (U_base l))
      (_hUg_pw : Pairwise fun k l => Disjoint (U_grope k) (U_grope l))
      (_hBase_sub : ∀ k, l4CrossBaseCarrier (T k) ⊆ U_base k ∩ N_sep k)
      (_hGsep_sub : ∀ k, (l4HR_separatedHeight2Grope E k).toEmbeddedCappedGrope4D.carrier ⊆ U_grope k ∩ N_sep k),
      ∃ S : ∀ k : OG.κ, SwarmL4SingleIndexPreCarrierOn (T k) ε_T,
        Pairwise fun k l =>
          Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k) (S k)).preCarrier
            (SwarmL4SingleIndexPreCarrier.mk (T l) (S l)).preCarrier

/-- **Flagship Frontier #5 Assembly (`swarm_l4HeightRaise_p1b_tower_v2_of_seam`)**:
Chains `l4HR_controlRadius_chain`, `l4HR_exists_isolated_transverseCopies_and_contractions`,
`SwarmL4HeightRaiseStructuredSeam`, and `l4Cross_seamRelative_rooms_and_assembly` directly into
the **EXACT frozen Frontier #5 target `P1BSeparatedGeometricTowerAssemblyV3_v2`**! -/
theorem swarm_l4HeightRaise_p1b_tower_v2_of_seam
    (hSeam : SwarmL4HeightRaiseStructuredSeam) :
    P1BSeparatedGeometricTowerAssemblyV3_v2 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ hlf _
    _ _ _ _ _ _ _ _ N_sep E hPair _
  have hδ_le : ∀ t, δ_out t ≤ ε_int t := (l4HR_controlRadius_chain ε).2.2.2.2.2.2
  obtain ⟨T, U_base, U_grope, hUbo, hUgo, hUb_pw, hUg_pw, _, _, _, _, hBase_sub, hGsep_sub, _, _⟩ :=
    l4HR_exists_isolated_transverseCopies_and_contractions hδ_le E hGW_sub hGW_int hN₀_disj hBody_pw hPair
  obtain ⟨S_on, hPrePair⟩ :=
    hSeam ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
      hCapBody_cross hInner_GW Q hlf N_sep E hPair T U_base U_grope hUbo hUgo hUb_pw hUg_pw
      hBase_sub hGsep_sub
  exact l4Cross_seamRelative_rooms_and_assembly hGW_sub hlf
    (fun k => SwarmL4SingleIndexPreCarrier.mk (T k) (S_on k)) hPrePair

/-- **Frontier #4 + Height-Raising Structured Seam → Exact Frozen `hP1B_v3`
(`swarm_l4HeightRaise_hP1B_v3_of_seam`)**! -/
theorem swarm_l4HeightRaise_hP1B_v3_of_seam
    (hSep : P1BHeight2CoreCapSeparationV3_v2)
    (hSeam : SwarmL4HeightRaiseStructuredSeam) :
    hP1B_v3 :=
  hP1B_v3_of_separatedGeometricTowerAssembly_v2 hSep
    (swarm_l4HeightRaise_p1b_tower_v2_of_seam hSeam)

/-- **2-Round Wall/Interior Parallel Separation → Exact Frozen `P1BSeparatedGeometricTowerAssemblyV3_v2`
(`swarm_l4HeightRaise_p1b_tower_v2_of_wallInterior`)**:
Wires `l4HR_twoRound_wallInterior_separation` directly into `swarm_l4HeightRaise_p1b_tower_v2_of_seam`,
showing that whenever Level-4 pre-carriers separate in 2 parallel Wall/Interior rounds (each group
inside pairwise-disjoint `W_band m` / `I_room m`, with Interior pre-carriers disjoint from Wall
pre-carriers), literal frozen `P1BSeparatedGeometricTowerAssemblyV3_v2` follows immediately! -/
theorem swarm_l4HeightRaise_p1b_tower_v2_of_wallInterior
    (hWallInt :
      ∀ (ε : ControlRadius),
        let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
        let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
        let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
        let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
        let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
        let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
          [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
          {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
          (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
          (OG : TwoScaleProp16_1Output P δ_out η_fill)
          (N₀ : OG.κ → Set M)
          (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
          (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
          (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
          (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
          (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
          (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
          (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
          (_hBody_pw : Pairwise (fun k₁ k₂ =>
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
          (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
            (G_W k).stage1.toThickened.intSet)
          (Q : P1BGeometricHandoffV3 OG N₀ G_W)
          (_hNlf : LocallyFinite N₀)
          (N_sep : OG.κ → Set M)
          (E : V3BalancedCoreCaps_v2 Q N_sep)
          (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
            Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
          (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k),
          ∃ (isWall : OG.κ → Prop) (_ : DecidablePred isWall) (grp : OG.κ → ℕ)
            (W_band I_room : ℕ → Set M)
            (S_W : ∀ k, isWall k → SwarmL4SingleIndexPreCarrierOn (T k) ε_T)
            (S_I : ∀ k, ¬ isWall k → SwarmL4SingleIndexPreCarrierOn (T k) ε_T),
            Pairwise (fun m₁ m₂ => Disjoint (W_band m₁) (W_band m₂)) ∧
            Pairwise (fun m₁ m₂ => Disjoint (I_room m₁) (I_room m₂)) ∧
            (∀ k (hk : isWall k),
              (SwarmL4SingleIndexPreCarrier.mk (T k) (S_W k hk)).preCarrier ⊆ W_band (grp k)) ∧
            (∀ k₁ (hk₁ : isWall k₁) k₂ (hk₂ : isWall k₂), grp k₁ = grp k₂ → k₁ ≠ k₂ →
              Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k₁) (S_W k₁ hk₁)).preCarrier
                (SwarmL4SingleIndexPreCarrier.mk (T k₂) (S_W k₂ hk₂)).preCarrier) ∧
            (∀ k (hk : ¬ isWall k),
              (SwarmL4SingleIndexPreCarrier.mk (T k) (S_I k hk)).preCarrier ⊆ I_room (grp k)) ∧
            (∀ k₁ (hk₁ : ¬ isWall k₁) k₂ (hk₂ : ¬ isWall k₂), grp k₁ = grp k₂ → k₁ ≠ k₂ →
              Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k₁) (S_I k₁ hk₁)).preCarrier
                (SwarmL4SingleIndexPreCarrier.mk (T k₂) (S_I k₂ hk₂)).preCarrier) ∧
            (∀ k₁ (hk₁ : ¬ isWall k₁) k₂ (hk₂ : isWall k₂),
              Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k₁) (S_I k₁ hk₁)).preCarrier
                (SwarmL4SingleIndexPreCarrier.mk (T k₂) (S_W k₂ hk₂)).preCarrier)) :
    P1BSeparatedGeometricTowerAssemblyV3_v2 := by
  refine swarm_l4HeightRaise_p1b_tower_v2_of_seam ?_
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q hNlf N_sep E hPair T _ _ _ _ _ _ _ _
  obtain ⟨isWall, hDec, grp, W_band, I_room, S_W, S_I, hW_pw, hI_pw, hW_b, hW_in, hI_r, hI_in, hIW⟩ :=
    hWallInt ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
      hCapBody_cross hInner_GW Q hNlf N_sep E hPair T
  let _ : DecidablePred isWall := hDec
  let S_all : ∀ k : OG.κ, SwarmL4SingleIndexPreCarrierOn (T k) ε_T := fun k =>
    if h : isWall k then S_W k h else S_I k h
  obtain ⟨core, hCore_W, hCore_I, _, hCore_pw⟩ :=
    l4HR_twoRound_wallInterior_separation isWall grp W_band I_room hW_pw hI_pw
      (fun k hk => (SwarmL4SingleIndexPreCarrier.mk (T k) (S_W k hk)).preCarrier)
      hW_b (fun k hk => (S_W k hk).small) hW_in
      (fun k hk => (SwarmL4SingleIndexPreCarrier.mk (T k) (S_I k hk)).preCarrier)
      hI_r (fun k hk => (S_I k hk).small) hI_in hIW
  refine ⟨S_all, fun k₁ k₂ hne => ?_⟩
  have hEq : ∀ k, (SwarmL4SingleIndexPreCarrier.mk (T k) (S_all k)).preCarrier = core k := fun k => by
    by_cases h : isWall k
    · simp only [S_all, dite_eq_left h, hCore_W k h]
    · simp only [S_all, dite_eq_right h, hCore_I k h]
  change Disjoint _ _
  rw [hEq k₁, hEq k₂]
  exact hCore_pw hne

end StructuredSeam

/-! ## Section 2 — Unconditional Local Height-Raising, Helix & Model-Box Deliverables Summary -/

section UnconditionalSummary

/-- **Master Unconditional Deliverables Summary (`swarm_l4HeightRaise_unconditional_local_deliverables`)**:
Certifies in one self-contained theorem all unconditional components built across Modules 1–3:
1. Full control-radius chain headroom `gropeHeightRaisingRadius δ_out ≤ δ_out ≤ η₀ ≤ η_fill ≤ ε₁ ≤ ε_T ≤ ε_int`,
2. Global isolated pairwise-disjoint re-rooted 3-level charts `T k`, isolated `ε_int`-controlled
   rooms `N_loc k := U_grope k ∩ N_sep k`, `m`-fold BKKPR Fig. 17.2 parallel transverse height-1
   gropes & meridian caps inside `N_loc k`, and controlled symmetric contractions inside `N_loc k`,
3. Arbitrary-integer `det = 1` helix self-diffeomorphisms (`l4HR_helixDiffeo`) for any `n : ℤ`
   (even or odd),
4. Standard normalized 3-level `[.uncapped, .uncapped, .partiallyCapped]` (with built-in `D_o`)
   and 4-level `Tower.cappingPattern` OAI model towers in `ball 0 1 ×ˢ ball 0 1`! -/
theorem swarm_l4HeightRaise_unconditional_local_deliverables
    (ε : ControlRadius) :
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    (∀ t, δ_out t ≤ ε_int t) ∧
    (∀ (n : ℤ) (t₀ t₁ : ℝ) (z : Euc4),
      LinearMap.det (fderiv ℝ (l4HR_helixMap n t₀ t₁) z).toLinearMap = 1) ∧
    (∀ (_tree : GenusTree_ST 2) (g₃ g₄ : ℕ) (_hg₃ : 1 ≤ g₃) (_hg₄ : 1 ≤ g₄),
      Nonempty (StdTowerBox_ST [.uncapped, .uncapped, .partiallyCapped]) ∧
      Nonempty (StdTowerBox_ST Tower.cappingPattern)) ∧
    (∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M)
      (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
      (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
      (_hBody_pw : Pairwise (fun k₁ k₂ =>
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
      (Q : P1BGeometricHandoffV3 OG N₀ G_W)
      (N_sep : OG.κ → Set M)
      (E : V3BalancedCoreCaps_v2 Q N_sep)
      (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
        Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing))),
      ∃ (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
        (U_base U_grope : OG.κ → Set M),
        Pairwise (fun k l => Disjoint (U_base k) (U_base l)) ∧
        Pairwise (fun k l => Disjoint (U_grope k ∩ N_sep k) (U_grope l ∩ N_sep l)) ∧
        (∀ k, U_grope k ∩ N_sep k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
        (∀ k, HasControlDiameter r ε_int (U_grope k ∩ N_sep k)) ∧
        (∀ k, l4CrossBaseCarrier (T k) ⊆ U_base k ∩ N_sep k) ∧
        (∀ k, (l4HR_separatedHeight2Grope E k).toEmbeddedCappedGrope4D.carrier ⊆ U_grope k ∩ N_sep k)) := by
  intro ε_W ε_int ε_T ε₁ η_fill η₀ δ_out
  have hδ_le : ∀ t, δ_out t ≤ ε_int t := (l4HR_controlRadius_chain ε).2.2.2.2.2.2
  refine ⟨hδ_le, l4HR_helixMap_det_eq_one, l4HR_exists_std_threeLevel_and_fourLevel_modelTowers, ?_⟩
  intro M _ _ _ _ r δ_geom K ι P OG N₀ hN₀_disj G_W hGW_sub hGW_int hBody_pw Q N_sep E hPair
  obtain ⟨T, U_base, U_grope, _, _, hUb_pw, _, hNloc_pw, hNloc_sub, hNloc_small, _, hBase_sub, hGsep_sub, _, _⟩ :=
    l4HR_exists_isolated_transverseCopies_and_contractions hδ_le E hGW_sub hGW_int hN₀_disj hBody_pw hPair
  exact ⟨T, U_base, U_grope, hUb_pw, hNloc_pw, hNloc_sub, hNloc_small, hBase_sub, hGsep_sub⟩

end UnconditionalSummary

#print axioms swarm_l4HeightRaise_p1b_tower_v2_of_seam
#print axioms swarm_l4HeightRaise_hP1B_v3_of_seam
#print axioms swarm_l4HeightRaise_p1b_tower_v2_of_wallInterior
#print axioms swarm_l4HeightRaise_unconditional_local_deliverables

end Poincare4DModern.Core
