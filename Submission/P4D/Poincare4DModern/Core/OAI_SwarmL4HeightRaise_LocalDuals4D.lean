import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4HeightRaise_ObstructionAndHelix4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4CrossNoPingPong_Shells4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_StandardBodyTower4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18Height2TransverseCopies4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18ControlledGropeContraction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Local Capped-Grope Height-Raising Route — Module 2: Isolated Local Transverse Copies, Controlled Contractions & Standard `.partiallyCapped` Model Boxes (`OAI_SwarmL4HeightRaise_LocalDuals4D`)

Building directly on Module 1 (`OAI_SwarmL4HeightRaise_ObstructionAndHelix4D`),
`OAI_SwarmL4CrossNoPingPong_Shells4D`, `OAI_SwarmTower_StandardBodyTower4D`,
`BKKPR17_18Height2TransverseCopies4D`, and `BKKPR17_18ControlledGropeContraction4D`,
this module delivers two unconditional geometric engines:

1. **Section 1 — Separated Height-2 Grope & Globally Pairwise-Disjoint Local Transverse-Copy / Contraction Factory Inside Isolated Open Rooms `U_base k ⊆ N_sep k`**:
   - `l4HR_separatedHeight2Grope`: swaps the top caps of `(G_W k)` for the Frontier #4 separated,
     balanced, triple-free V2 caps `E.cap k`, producing an honest `SmoothModelHeight2Grope4D (OG.b_W k)`
     with identical body whose **full carrier** lies inside `U_base k ∩ N_sep k` and is **100%
     pairwise disjoint** across all `k ≠ l`!
   - `l4HR_exists_isolated_transverseCopies_and_contractions`: directly from the frozen V2 inputs,
     unconditionally builds pairwise-disjoint open rooms `U_base k`, re-rooted 3-level charts `T k`,
     AND inside each isolated `N_loc k := U_base k ∩ N_sep k` (automatically allowed, `ε_int`-controlled,
     and **pairwise disjoint across all `k ≠ l`**!):
     - for every Stage-1 handle `j` and every `m : ℕ`: `m` pairwise body-disjoint parallel height-1
       punctured transverse gropes `T_par k j i` and pairwise frame-disjoint meridian caps `D_par k j i`
       (via BKKPR Fig. 17.2 `SmoothModelGrope4D.exists_heightTwo_transverse_copies`),
     - controlled symmetric contractions `CA k j, CB k j` of every Stage-2 upper branch AND a full
       sequentially contracted smooth cap `C_bot k : SmoothCap4D (OG.b_W k)` (via
       `SmoothModelHeight2Grope4D.contract_upperStages_controlled` and
       `contract_to_smooth_cap_controlled`).

2. **Section 2 — Standard `.partiallyCapped` OAI Stage & Tower Boxes with Built-In Embedded Model Outlet Disks `D_o`**:
   - `StdPartiallyCappedStageBox_ST` & `l4HR_exists_std_partiallyCapped_stage_box_ST`: upgrades
     `exists_std_uncapped_stage_box_ST` by capping every `(p, .first)` outlet via
     `empty_framedSurface (B.D_diffeo _)`, producing a normalized `TowerStage .partiallyCapped` inside
     `ball 0 1 ×ˢ ball 0 1` with **built-in pairwise-disjoint embedded model outlet disks `D_o`**
     and thickened diffeomorphic boxes on every `.second` outlet!
   - `StdTowerBox_ST` & `l4HR_graft_partiallyCapped_stage`: grafts `StdPartiallyCappedStageBox_ST`
     onto ANY normalized `StdTowerBox_ST pat` (appending `.partiallyCapped` to `pat`), yielding
     **`l4HR_exists_std_threeLevel_and_fourLevel_modelTowers`**: both a normalized 3-level
     `[.uncapped, .uncapped, .partiallyCapped]` OAI tower with built-in `D_o` on every Level-3
     `.second` terminal, AND a normalized 4-level `Tower.cappingPattern` OAI tower in
     `ball 0 1 ×ˢ ball 0 1`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Separated Height-2 Gropes & Isolated Pairwise-Disjoint Local Dual/Contraction Factory -/

section IsolatedLocalFactory

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}

omit [SecondCountableTopology M] in
private lemma l4HR_smoothCap_dp_open
    {Obs : Set M} {b : FramedDiskBoundary M Obs} (C : SmoothCap4D b)
    (x y : ClosedD2) (hne : x ≠ y) (hEq : C.disc.core x = C.disc.core y) :
    (x : Euc2) ∈ OpenD2 ∧ (y : Euc2) ∈ OpenD2 := by
  have hmem_open : ∀ u : ClosedD2, (u : Euc2) ∉ OpenD2 → C.disc.core u ∈ range b.map := by
    intro u hu
    have hnorm : ‖(u : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp u.2)
        (le_of_not_gt fun hlt => hu (mem_ball_zero_iff.mpr hlt))
    let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hnorm⟩
    exact ⟨q, (C.disc.agrees_boundary q).symm⟩
  have hx_open : (x : Euc2) ∈ OpenD2 := by
    by_contra hx
    by_cases hy : (y : Euc2) ∈ OpenD2
    · have hy_mem : C.disc.core y ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
        ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hy, rfl⟩
      exact disjoint_left.mp C.open_disj_bdy hy_mem (hEq ▸ hmem_open x hx)
    · have hnx : ‖(x : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp x.2)
          (le_of_not_gt fun hlt => hx (mem_ball_zero_iff.mpr hlt))
      have hny : ‖(y : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp y.2)
          (le_of_not_gt fun hlt => hy (mem_ball_zero_iff.mpr hlt))
      let qx : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hnx⟩
      let qy : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hny⟩
      have hbEq : b.map qx = b.map qy := by
        rw [← C.disc.agrees_boundary qx, ← C.disc.agrees_boundary qy]
        exact hEq
      have hqEq := b.isEmbedding.injective hbEq
      exact hne (congrArg (fun q : attachingRegion => q.1.1) hqEq)
  have hy_open : (y : Euc2) ∈ OpenD2 := by
    by_contra hy
    have hx_mem : C.disc.core x ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
      ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx_open, rfl⟩
    exact disjoint_left.mp C.open_disj_bdy hx_mem (hEq.symm ▸ hmem_open y hy)
  exact ⟨hx_open, hy_open⟩

/-- **Separated Height-2 Grope Model (`l4HR_separatedHeight2Grope`)**:
Replaces the original caps of `G_W k` by the Frontier #4 pairwise-disjoint balanced V2 caps
`E.cap k` while preserving `stage1`, `stage2A`, and `stage2B` identically! -/
def l4HR_separatedHeight2Grope (E : V3BalancedCoreCaps_v2 Q N_sep) (k : OG.κ) :
    SmoothModelHeight2Grope4D (OG.b_W k) where
  stage1 := (G_W k).stage1
  stage2A := (G_W k).stage2A
  stage2B := (G_W k).stage2B
  stage2A_inter_stage1 := (G_W k).stage2A_inter_stage1
  stage2B_inter_stage1 := (G_W k).stage2B_inter_stage1
  stage2_pw_disjoint := (G_W k).stage2_pw_disjoint
  capAA := fun j l => (E.cap k ⟨.inl j, .inl l⟩).disc
  capAB := fun j l => (E.cap k ⟨.inl j, .inr l⟩).disc
  capBA := fun j l => (E.cap k ⟨.inr j, .inl l⟩).disc
  capBB := fun j l => (E.cap k ⟨.inr j, .inr l⟩).disc
  cap_open_disjoint_body :=
    ⟨fun j l => E.cap_open_body k ⟨.inl j, .inl l⟩ k,
     fun j l => E.cap_open_body k ⟨.inl j, .inr l⟩ k,
     fun j l => E.cap_open_body k ⟨.inr j, .inl l⟩ k,
     fun j l => E.cap_open_body k ⟨.inr j, .inr l⟩ k⟩
  cap_bij_fderiv :=
    ⟨fun j l p => (E.cap k ⟨.inl j, .inl l⟩).bij_fderiv p,
     fun j l p => (E.cap k ⟨.inl j, .inr l⟩).bij_fderiv p,
     fun j l p => (E.cap k ⟨.inr j, .inl l⟩).bij_fderiv p,
     fun j l p => (E.cap k ⟨.inr j, .inr l⟩).bij_fderiv p⟩
  cap_dp_open :=
    ⟨fun j l x y hne hEq => l4HR_smoothCap_dp_open (E.cap k ⟨.inl j, .inl l⟩) x y hne hEq,
     fun j l x y hne hEq => l4HR_smoothCap_dp_open (E.cap k ⟨.inl j, .inr l⟩) x y hne hEq,
     fun j l x y hne hEq => l4HR_smoothCap_dp_open (E.cap k ⟨.inr j, .inl l⟩) x y hne hEq,
     fun j l x y hne hEq => l4HR_smoothCap_dp_open (E.cap k ⟨.inr j, .inr l⟩) x y hne hEq⟩
  cap_finite_dp :=
    ⟨fun j l => E.cap_finite k ⟨.inl j, .inl l⟩,
     fun j l => E.cap_finite k ⟨.inl j, .inr l⟩,
     fun j l => E.cap_finite k ⟨.inr j, .inl l⟩,
     fun j l => E.cap_finite k ⟨.inr j, .inr l⟩⟩

lemma l4HR_separatedHeight2Grope_bodyCarrier_eq
    (E : V3BalancedCoreCaps_v2 Q N_sep) (k : OG.κ) :
    (l4HR_separatedHeight2Grope E k).toEmbeddedCappedGrope4D.bodyCarrier =
      (G_W k).toEmbeddedCappedGrope4D.bodyCarrier := rfl

lemma l4HR_separatedHeight2Grope_carrier_eq
    (E : V3BalancedCoreCaps_v2 Q N_sep) (k : OG.κ) :
    (l4HR_separatedHeight2Grope E k).toEmbeddedCappedGrope4D.carrier =
      (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ∪
        ⋃ i : Height2CapIndex (G_W k), range (E.cap k i).disc.framing := by
  ext x
  constructor
  · rintro ((h1 | h2A) | h2B)
    · exact Or.inl (Or.inl (Or.inl h1))
    · rcases mem_iUnion.mp h2A with ⟨j, (hbody | hcapA) | hcapB⟩
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hbody⟩)))
      · rcases mem_iUnion.mp hcapA with ⟨l, hl⟩
        exact Or.inr (mem_iUnion.mpr ⟨⟨.inl j, .inl l⟩, hl⟩)
      · rcases mem_iUnion.mp hcapB with ⟨l, hl⟩
        exact Or.inr (mem_iUnion.mpr ⟨⟨.inl j, .inr l⟩, hl⟩)
    · rcases mem_iUnion.mp h2B with ⟨j, (hbody | hcapA) | hcapB⟩
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hbody⟩))
      · rcases mem_iUnion.mp hcapA with ⟨l, hl⟩
        exact Or.inr (mem_iUnion.mpr ⟨⟨.inr j, .inl l⟩, hl⟩)
      · rcases mem_iUnion.mp hcapB with ⟨l, hl⟩
        exact Or.inr (mem_iUnion.mpr ⟨⟨.inr j, .inr l⟩, hl⟩)
  · rintro (((h1 | h2A) | h2B) | hcap)
    · exact Or.inl (Or.inl h1)
    · rcases mem_iUnion.mp h2A with ⟨j, hj⟩
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl hj)⟩))
    · rcases mem_iUnion.mp h2B with ⟨j, hj⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl hj)⟩)
    · rcases mem_iUnion.mp hcap with ⟨⟨a, b⟩, hab⟩
      cases a with
      | inl j =>
        cases b with
        | inl l => exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hab⟩))⟩))
        | inr l => exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, hab⟩)⟩))
      | inr j =>
        cases b with
        | inl l => exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hab⟩))⟩)
        | inr l => exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, hab⟩)⟩)

/-- **Pairwise-Disjoint Full Carriers of `l4HR_separatedHeight2Grope E`** across all `k ≠ l`! -/
theorem l4HR_separatedHeight2Grope_carrier_pairwise
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hBody_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing))) :
    Pairwise fun k l =>
      Disjoint (l4HR_separatedHeight2Grope E k).toEmbeddedCappedGrope4D.carrier
        (l4HR_separatedHeight2Grope E l).toEmbeddedCappedGrope4D.carrier := by
  intro k l hkl
  rw [l4HR_separatedHeight2Grope_carrier_eq, l4HR_separatedHeight2Grope_carrier_eq]
  refine Disjoint.union_left
    (Disjoint.union_right (hBody_pw hkl)
      (disjoint_iUnion_right.mpr fun j => (E.cap_foreign_body l j k hkl.symm).symm))
    (Disjoint.union_right
      (disjoint_iUnion_left.mpr fun i => E.cap_foreign_body k i l hkl)
      (disjoint_iUnion_left.mpr fun i => disjoint_iUnion_right.mpr fun j =>
        hPair (show (⟨k, i⟩ : Σ m, Height2CapIndex (G_W m)) ≠ ⟨l, j⟩ from
          fun h => hkl (congrArg Sigma.fst h))))

/-- **Unconditional Isolated Local Height-Raising Transverse-Copy & Contraction Factory
(`l4HR_exists_isolated_transverseCopies_and_contractions`)**:
Directly from the frozen V2 Frontier #5 inputs (`E`, `hGW`, `hGW_int`, `hN₀_disj`, `hBody_pw`,
`hPair`), constructs:
1. Pairwise-disjoint open rooms `U_base k` and isolated neighborhoods `N_loc k := U_base k ∩ N_sep k`
   (all pairwise disjoint across `k ≠ l`, `N_loc k ⊆ N₀ k ∪ OG.obstacleWExtᶜ`, `Disjoint (N_loc k) OG.obstacleW`,
   and `HasControlDiameter r ε_int (N_loc k)` whenever `δ_out ≤ ε_int`),
2. Pairwise-disjoint re-rooted 3-level charts `T k : SwarmActualRerootedThreeLevel_ST N₀ N_sep k`
   with `l4CrossBaseCarrier (T k) ⊆ N_loc k`,
3. Inside EVERY isolated `N_loc k`, for EVERY Stage-1 handle `j` and EVERY multiplicity `m : ℕ`:
   `m` pairwise body-disjoint parallel height-1 punctured transverse gropes `T_par` and pairwise
   frame-disjoint meridian caps `D_par` (BKKPR Fig. 17.2) **strictly inside `N_loc k`** — hence
   **100% pairwise disjoint across all `k ≠ l`**!
4. Inside EVERY isolated `N_loc k`: controlled symmetric contractions `CA k j, CB k j` of every
   Stage-2 upper branch AND a full sequentially contracted smooth cap `C_bot k : SmoothCap4D (OG.b_W k)`
   **strictly inside `N_loc k`** — again **100% pairwise disjoint across all `k ≠ l`**! -/
theorem l4HR_exists_isolated_transverseCopies_and_contractions
    {ε_int : ControlRadius} (hδ_le : ∀ t, δ_out t ≤ ε_int t)
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hBody_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing))) :
    ∃ (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
      (U_base U_grope : OG.κ → Set M),
      let N_loc : OG.κ → Set M := fun k => U_grope k ∩ N_sep k
      (∀ k, IsOpen (U_base k)) ∧
      (∀ k, IsOpen (U_grope k)) ∧
      Pairwise (fun k l => Disjoint (U_base k) (U_base l)) ∧
      Pairwise (fun k l => Disjoint (U_grope k) (U_grope l)) ∧
      Pairwise (fun k l => Disjoint (N_loc k) (N_loc l)) ∧
      (∀ k, N_loc k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
      (∀ k, HasControlDiameter r ε_int (N_loc k)) ∧
      (∀ k, Disjoint (N_loc k) OG.obstacleW) ∧
      (∀ k, l4CrossBaseCarrier (T k) ⊆ U_base k ∩ N_sep k) ∧
      (∀ k, (l4HR_separatedHeight2Grope E k).toEmbeddedCappedGrope4D.carrier ⊆ N_loc k) ∧
      -- BKKPR Fig. 17.2 arbitrarily many parallel transverse height-1 gropes inside isolated `N_loc k`:
      (∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus) (m : ℕ),
        ∃ (α ρ : ℝ) (hα0 : 0 < α) (hα : α ≤ gropeShiftBound 1)
          (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4),
          let hα16 : α ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 1)).trans (by norm_num)
          let b_link := linkAnnMeridBdry (G_W k).stage1 j hα0 hα16 hρ0 hρ
          ∃ (β : Fin m → ℝ) (s : ℝ) (hβ : ∀ i, |β i| ≤ gropeShiftBound 1)
            (hs0 : 0 < s) (hs32 : s ≤ 1 / 32)
            (T_par : ∀ i, SmoothModelGrope4D (b_link.subDisc
              (((hβ i).trans (gropeShiftBound_le_200 1)).trans (by norm_num)) hs0 hs32) 1)
            (D_par : ∀ i, SmoothCap4D (b_link.subDisc
              (((hβ i).trans (gropeShiftBound_le_200 1)).trans (by norm_num)) hs0 hs32)),
            Pairwise (fun i i' =>
              Disjoint (SmoothModelGrope4D.bodyCarrier (h := 1) (T_par i))
                (SmoothModelGrope4D.bodyCarrier (h := 1) (T_par i'))) ∧
            Pairwise (fun i i' =>
              Disjoint (range (D_par i).disc.framing) (range (D_par i').disc.framing)) ∧
            (∀ i, SmoothModelGrope4D.carrier (h := 1) (T_par i) ⊆ N_loc k) ∧
            (∀ i, range (D_par i).disc.framing ⊆ N_loc k)) ∧
      -- Controlled symmetric contractions of Stage-2 upper branches and full height-2 grope inside `N_loc k`:
      (∀ k : OG.κ,
        ∃ (CA : ∀ j : Fin (G_W k).stage1.toThickened.genus, SmoothCap4D ((G_W k).stage1.toThickened.basisA j))
          (CB : ∀ j : Fin (G_W k).stage1.toThickened.genus, SmoothCap4D ((G_W k).stage1.toThickened.basisB j))
          (C_bot : SmoothCap4D (OG.b_W k)),
          (∀ j, range (CA j).disc.framing ⊆ N_loc k) ∧
          (∀ j, range (CB j).disc.framing ⊆ N_loc k) ∧
          (∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G_W k).stage1.toThickened.thickening) ∧
          (∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G_W k).stage1.toThickened.thickening) ∧
          range C_bot.disc.framing ⊆ N_loc k) := by
  classical
  obtain ⟨T, U_base, hUbo, _, _, hBaseUb, hUb_pw, _, hBaseNsep⟩ :=
    l4Cross_exists_pairwiseDisjoint_rerootedThreeLevel E hGW hGW_int hN₀_disj hBody_pw hPair
  let K₃ (k : OG.κ) : Set M :=
    (l4HR_separatedHeight2Grope E k).toEmbeddedCappedGrope4D.carrier
  have hK₃_eq : ∀ k, K₃ k =
      (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ∪
        ⋃ i : Height2CapIndex (G_W k), range (E.cap k i).disc.framing :=
    l4HR_separatedHeight2Grope_carrier_eq E
  have hK₃_cpt : ∀ k, IsCompact (K₃ k) := fun k => by
    rw [hK₃_eq k]
    let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (G_W k).isCompact_bodyCarrier_v2.union
      (isCompact_iUnion fun i => isCompact_range (E.cap k i).disc.framing.continuous)
  have hK₃_sub : ∀ k, K₃ k ⊆ N_sep k := fun k => by
    rw [hK₃_eq k]
    exact union_subset
      ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans ((hGW k).trans (E.N_sep_sup k)))
      (iUnion_subset fun i => E.cap_sub k i)
  have hK₃_lf : LocallyFinite K₃ := E.N_sep_lf.subset hK₃_sub
  have hK₃_pw : Pairwise (fun k l => Disjoint (K₃ k) (K₃ l)) :=
    l4HR_separatedHeight2Grope_carrier_pairwise E hBody_pw hPair
  obtain ⟨U_grope, hUgo, hK₃U, _, hUg_pw⟩ :=
    sepLocallyFinite_disjointOpen K₃ (fun _ => univ) hK₃_cpt hK₃_lf hK₃_pw
      (fun _ => isOpen_univ) (fun _ => subset_univ _)
  let N_loc : OG.κ → Set M := fun k => U_grope k ∩ N_sep k
  have hGsep_sub : ∀ k, K₃ k ⊆ N_loc k := fun k => subset_inter (hK₃U k) (hK₃_sub k)
  have hGsep_int : ∀ k, K₃ k \ range (OG.b_W k).map ⊆ interior (N_loc k) := by
    intro k x ⟨hxK, hxnB⟩
    rw [interior_inter, (hUgo k).interior_eq]
    refine ⟨hK₃U k hxK, ?_⟩
    rw [hK₃_eq k] at hxK
    rcases hxK with hxBody | hxCap
    · exact interior_mono (E.N_sep_sup k)
        (hGW_int k ⟨(G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier hxBody, hxnB⟩)
    · rcases mem_iUnion.mp hxCap with ⟨i, hi⟩
      rcases hi with ⟨p, rfl⟩
      by_cases hp : (p.1 : Euc2) ∈ OpenD2
      · exact E.cap_open_int k i ⟨p, hp, rfl⟩
      · have hpn : ‖(p.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
            (le_of_not_gt fun hlt => hp (mem_ball_zero_iff.mpr hlt))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
        have hmem_body : (E.cap k i).disc.framing p ∈ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier := by
          have hb : (E.cap k i).disc.framing p = (height2CapBoundary (G_W k) i).map q :=
            (E.cap k i).disc.agrees_boundary q
          rw [hb]
          exact height2CapBoundary_subset_body (G_W k) i ⟨q, rfl⟩
        exact interior_mono (E.N_sep_sup k)
          (hGW_int k ⟨(G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier hmem_body, hxnB⟩)
  have hNloc_disj : ∀ k, Disjoint (N_loc k) OG.obstacleW := fun k =>
    (E.N_sep_disj k).mono_left inter_subset_right
  refine ⟨T, U_base, U_grope, hUbo, hUgo, hUb_pw, hUg_pw,
    fun k l hkl => (hUg_pw hkl).mono inter_subset_left inter_subset_left,
    fun k => (l4HR_N_sep_allowed_and_small E hGW hδ_le k inter_subset_right).1,
    fun k => (l4HR_N_sep_allowed_and_small E hGW hδ_le k inter_subset_right).2,
    hNloc_disj, fun k => subset_inter (hBaseUb k) (hBaseNsep k), hGsep_sub, ?_, ?_⟩
  · intro k j m
    let Gsep := l4HR_separatedHeight2Grope E k
    have hcar_sub : SmoothModelGrope4D.carrier (h := 2) Gsep.toSmoothModelGrope2 ⊆ N_loc k :=
      Gsep.toSmoothModelGrope2_carrier_subset.trans (hGsep_sub k)
    have hcar_int : SmoothModelGrope4D.carrier (h := 2) Gsep.toSmoothModelGrope2 \ range (OG.b_W k).map ⊆
        interior (N_loc k) :=
      (sdiff_subset_sdiff_left Gsep.toSmoothModelGrope2_carrier_subset).trans (hGsep_int k)
    obtain ⟨α, ρ, hα0, hα, hρ0, hρ, T₀, _, _, _, _, β, s, hβ, hs0, hs32, T_par, D_par,
        _, _, _, _, hTPW, hDPW, hT_N, hD_N⟩ :=
      Gsep.toSmoothModelGrope2.exists_heightTwo_transverse_copies hcar_sub hcar_int
        (hNloc_disj k) j m
    exact ⟨α, ρ, hα0, hα, hρ0, hρ, β, s, hβ, hs0, hs32, T_par, D_par, hTPW, hDPW, hT_N, hD_N⟩
  · intro k
    let Gsep := l4HR_separatedHeight2Grope E k
    obtain ⟨CA, CB, hCA_N, hCB_N, hCA_d, hCB_d, _, _⟩ :=
      Gsep.contract_upperStages_controlled (hGsep_sub k) (hGsep_int k) (hNloc_disj k)
    obtain ⟨C_bot, _, _, _, hCbot_N, _⟩ :=
      Gsep.contract_to_smooth_cap_controlled (hGsep_sub k) (hGsep_int k) (hNloc_disj k)
    exact ⟨CA, CB, C_bot, hCA_N, hCB_N, hCA_d, hCB_d, hCbot_N⟩

end IsolatedLocalFactory

/-! ## Section 2 — Standard `.partiallyCapped` Stage & Tower Boxes with Built-In Model Outlet Disks `D_o` -/

section StandardPartiallyCappedModelBoxes

/-- A normalized `.partiallyCapped` OAI `TowerStage` inside `ball 0 1 ×ˢ ball 0 1` with exact
`oaiHandleSites_scaled_A9 g hg (1/8)` sites, `id` attaching germ, embedded zero-framed `.first`
caps, AND built-in pairwise-disjoint embedded framed `.second` outlet disks `D o` carrying thickened
open diffeomorphic boxes `D o '' (ball 0 1 ×ˢ ball 0 ε_o)` disjoint from `r.support` and from each other! -/
structure StdPartiallyCappedStageBox_ST (g : ℕ) (hg : 1 ≤ g) where
  r : TowerStage .partiallyCapped
  sites_eq : r.surface.sites = oaiHandleSites_scaled_A9 g hg (1 / 8) (by norm_num) (by norm_num)
  attaching_germ : SameBoundaryGerm r.surface.attachingBoundary.chart id
  interior_sub_box : r.interiorSupport ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1
  interior_flat_outer : ∀ p ∈ r.interiorSupport, 15 / 16 < ‖p.1‖ → p.2 = 0
  D : r.Outlet → ambientSelfMap
  D_diffeo : ∀ o, DiffeoOn (D o) (zeroSlice closedUnitDisk)
  D_germ : ∀ o, SameBoundaryGerm (D o) (r.outletCircle o).chart
  δ_o : ℝ
  ε_o : ℝ
  δ_o_pos : 0 < δ_o
  ε_o_pos : 0 < ε_o
  D_ld : ∀ o, ∀ x ∈ ball (0 : ℂ) (1 + δ_o) ×ˢ ball (0 : ℂ) ε_o, LocalDiffeoAt (D o) x
  D_inj : ∀ o, InjOn (D o) (ball (0 : ℂ) (1 + δ_o) ×ˢ ball (0 : ℂ) ε_o)
  D_box_sub_half : ∀ o, D o '' (ball (0 : ℂ) (1 + δ_o) ×ˢ ball (0 : ℂ) ε_o) ⊆ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) 1
  D_box_disj_supp : ∀ o, Disjoint (D o '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o)) r.support
  D_box_pw_disj : Pairwise fun o₁ o₂ : r.Outlet =>
    Disjoint (D o₁ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o))
      (D o₂ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o))

/-- **Existence of Standard `.partiallyCapped` Stage Box with Built-In `D_o`
(`l4HR_exists_std_partiallyCapped_stage_box_ST`)**:
Caps every `(p, .first)` outlet of `exists_std_uncapped_stage_box_ST g hg` by `empty_framedSurface`
applied to `B.D (p, .first)`, retaining `B.D (p, .second)` as built-in embedded model outlet disks `D_o`! -/
theorem l4HR_exists_std_partiallyCapped_stage_box_ST (g : ℕ) (hg : 1 ≤ g) :
    Nonempty (StdPartiallyCappedStageBox_ST g hg) := by
  classical
  obtain ⟨B⟩ := exists_std_uncapped_stage_box_ST g hg
  let out1 (p : B.r.surface.sites.sites) : B.r.Outlet := ⟨(p, .first), Or.inl rfl⟩
  let out2 (p : B.r.surface.sites.sites) : B.r.Outlet := ⟨(p, .second), Or.inl rfl⟩
  have hcap_ex : ∀ p : B.r.surface.sites.sites,
      ∃ t : FramedSurface,
        t.sites.sites = ∅ ∧
        SameBoundaryGerm t.attachingBoundary.chart (B.D (out1 p)) ∧
        t.image = B.D (out1 p) '' zeroSlice closedUnitDisk :=
    fun p => empty_framedSurface (B.D_diffeo (out1 p))
  choose capVal hcap_empty hcap_germ hcap_img using hcap_ex
  obtain ⟨t_def, _, _, _⟩ := empty_framedSurface (DiffeoOn.id (zeroSlice closedUnitDisk))
  let capFn : ScaledDisk → FramedSurface := fun p =>
    if h : p ∈ B.r.surface.sites.sites then capVal ⟨p, h⟩ else t_def
  have hcap_int_sub_box : ∀ p : B.r.surface.sites.sites,
      (capVal p).interiorImage ⊆ B.D (out1 p) '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B.ε_o) := by
    intro p x hx
    have hmem : x ∈ B.D (out1 p) '' zeroSlice closedUnitDisk := hcap_img p ▸ hx.1
    rcases hmem with ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw0 : w = 0 := hw
    subst hw0
    have hz_le : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
    have hz_lt : ‖z‖ < 1 := by
      rcases hz_le.eq_or_lt with hz1 | hzlt
      · exfalso
        apply hx.2
        change B.D (out1 p) (z, 0) ∈ (capVal p).attachingBoundary.chart '' attachingCircle
        rw [(hcap_germ p).image_attachingCircle_eq]
        exact mem_image_of_mem _ (attachingCircle_iff.mpr ⟨hz1, rfl⟩)
      · exact hzlt
    exact ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hz_lt, mem_ball_zero_iff.mpr (by rw [norm_zero]; exact B.ε_o_pos)⟩, rfl⟩
  let r_pc : TowerStage .partiallyCapped :=
    { surface := B.r.surface
      freeFactorUntwisted := fun i _ => B.r.freeFactorUntwisted i (Or.inl rfl)
      cap := capFn
      capsHaveNoSites := fun _ p hp => by simp only [capFn, dite_eq_left hp]; exact hcap_empty ⟨p, hp⟩
      boundaryMatches := fun _ p => by
        simp only [capFn, dite_eq_left p.2]
        exact (hcap_germ p).trans (B.D_germ (out1 p))
      disjointCaps := fun _ p₁ hp₁ p₂ hp₂ hne => by
        change Disjoint (capFn p₁).interiorImage (capFn p₂).interiorImage
        simp only [capFn, dite_eq_left hp₁, dite_eq_left hp₂]
        have ho_ne : out1 ⟨p₁, hp₁⟩ ≠ out1 ⟨p₂, hp₂⟩ := fun h =>
          hne (congrArg (fun o : B.r.Outlet => o.1.1.1) h)
        exact (B.D_box_pw_disj ho_ne).mono (hcap_int_sub_box ⟨p₁, hp₁⟩) (hcap_int_sub_box ⟨p₂, hp₂⟩)
      disjointFromSurface := fun _ p hp => by
        simp only [capFn, dite_eq_left hp]
        exact (B.D_box_disj_supp (out1 ⟨p, hp⟩)).symm.mono B.r.body (hcap_int_sub_box ⟨p, hp⟩) }
  let hO_map : r_pc.Outlet → B.r.Outlet := fun o => ⟨o.1, Or.inl rfl⟩
  have hO_inj : Function.Injective hO_map := fun o₁ o₂ h =>
    Subtype.ext (congrArg (fun o : B.r.Outlet => o.1) h)
  have hO_snd : ∀ o : r_pc.Outlet, o.1.2 = .second := fun o => by
    cases h : o.1.2 with
    | first => have ho2 := o.2; simp [IsFreeFactor, h] at ho2
    | second => rfl
  refine ⟨{
    r := r_pc
    sites_eq := B.sites_eq
    attaching_germ := B.attaching_germ
    interior_sub_box := by
      rintro x (hxS | ⟨_, p, hp, hxc⟩)
      · exact B.interior_sub_box (Or.inl hxS)
      · simp only [r_pc, capFn, dite_eq_left hp] at hxc
        have hbox : x ∈ B.D (out1 ⟨p, hp⟩) '' (ball (0 : ℂ) (1 + B.δ_o) ×ˢ ball (0 : ℂ) B.ε_o) := by
          rcases hcap_int_sub_box ⟨p, hp⟩ hxc with ⟨q, hq, rfl⟩
          exact ⟨q, ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hq.1, B.δ_o_pos]), hq.2⟩, rfl⟩
        have hhalf := B.D_box_sub_half (out1 ⟨p, hp⟩) hbox
        exact ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hhalf.1]), hhalf.2⟩
    interior_flat_outer := fun x hx h15 => by
      rcases hx with hxS | ⟨_, p, hp, hxc⟩
      · exact B.interior_flat_outer x (Or.inl hxS) h15
      · simp only [r_pc, capFn, dite_eq_left hp] at hxc
        have hbox : x ∈ B.D (out1 ⟨p, hp⟩) '' (ball (0 : ℂ) (1 + B.δ_o) ×ˢ ball (0 : ℂ) B.ε_o) := by
          rcases hcap_int_sub_box ⟨p, hp⟩ hxc with ⟨q, hq, rfl⟩
          exact ⟨q, ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hq.1, B.δ_o_pos]), hq.2⟩, rfl⟩
        have hhalf := B.D_box_sub_half (out1 ⟨p, hp⟩) hbox
        have hlt : ‖x.1‖ < 1 / 2 := mem_ball_zero_iff.mp hhalf.1
        linarith
    D := fun o => B.D (hO_map o)
    D_diffeo := fun o => B.D_diffeo (hO_map o)
    D_germ := fun o => B.D_germ (hO_map o)
    δ_o := B.δ_o
    ε_o := B.ε_o
    δ_o_pos := B.δ_o_pos
    ε_o_pos := B.ε_o_pos
    D_ld := fun o => B.D_ld (hO_map o)
    D_inj := fun o => B.D_inj (hO_map o)
    D_box_sub_half := fun o => B.D_box_sub_half (hO_map o)
    D_box_disj_supp := fun o => by
      rw [TowerStage.support, disjoint_union_right]
      refine ⟨(B.D_box_disj_supp (hO_map o)).mono_right B.r.body, ?_⟩
      rw [Set.disjoint_left]
      rintro x hx ⟨_, p, hp, hxc⟩
      simp only [r_pc, capFn, dite_eq_left hp] at hxc
      have hne : hO_map o ≠ out1 ⟨p, hp⟩ := by
        intro hEq
        have hf : o.1.2 = .first := congrArg (fun u : B.r.Outlet => u.1.2) hEq
        have h2 : o.1.2 = .second := hO_snd o
        rw [h2] at hf
        cases hf
      exact disjoint_left.mp (B.D_box_pw_disj hne) hx (hcap_int_sub_box ⟨p, hp⟩ hxc)
    D_box_pw_disj := fun o₁ o₂ hne => B.D_box_pw_disj (fun h => hne (hO_inj h))
  }⟩

/-- A normalized arbitrary-pattern OAI tower box `StdTowerBox_ST pat` in `ball 0 1 ×ˢ ball 0 1`
carrying built-in pairwise-disjoint embedded model outlet disks `D o` and thickened open boxes
on EVERY terminal outlet! -/
structure StdTowerBox_ST (pat : List StageType) where
  tower : Tower
  admissible : tower.Admissible
  hasLevels : tower.HasLevels pat
  attaching_germ : SameBoundaryGerm tower.attachingBoundary.chart id
  interior_sub_box : tower.interiorSupport ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1
  interior_flat_outer : ∀ p ∈ tower.interiorSupport, 15 / 16 < ‖p.1‖ → p.2 = 0
  terminal_nonempty : Nonempty tower.Terminal
  D : tower.Terminal → ambientSelfMap
  D_diffeo : ∀ t, DiffeoOn (D t) (zeroSlice closedUnitDisk)
  D_germ : ∀ t, SameBoundaryGerm (D t) (tower.terminalBoundary t).chart
  δ_o : ℝ
  ε_o : ℝ
  δ_o_pos : 0 < δ_o
  ε_o_pos : 0 < ε_o
  D_ld : ∀ t, ∀ x ∈ ball (0 : ℂ) (1 + δ_o) ×ˢ ball (0 : ℂ) ε_o, LocalDiffeoAt (D t) x
  D_inj : ∀ t, InjOn (D t) (ball (0 : ℂ) (1 + δ_o) ×ˢ ball (0 : ℂ) ε_o)
  D_box_sub_half : ∀ t, D t '' (ball (0 : ℂ) (1 + δ_o) ×ˢ ball (0 : ℂ) ε_o) ⊆ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) 1
  D_box_disj_supp : ∀ t, Disjoint (D t '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o)) tower.support
  D_box_pw_disj : Pairwise fun t₁ t₂ : tower.Terminal =>
    Disjoint (D t₁ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o))
      (D t₂ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o))

/-- Lift any `StdUncappedTowerBox_ST tree` into `StdTowerBox_ST (List.replicate d .uncapped)`. -/
def StdUncappedTowerBox_ST.toStdTowerBox {d : ℕ} {tree : GenusTree_ST d}
    (B : StdUncappedTowerBox_ST tree) : StdTowerBox_ST (List.replicate d .uncapped) where
  tower := B.tower
  admissible := B.admissible
  hasLevels := B.hasLevels
  attaching_germ := B.attaching_germ
  interior_sub_box := B.interior_sub_box
  interior_flat_outer := B.interior_flat_outer
  terminal_nonempty := B.terminal_nonempty
  D := B.D
  D_diffeo := B.D_diffeo
  D_germ := B.D_germ
  δ_o := B.δ_o
  ε_o := B.ε_o
  δ_o_pos := B.δ_o_pos
  ε_o_pos := B.ε_o_pos
  D_ld := B.D_ld
  D_inj := B.D_inj
  D_box_sub_half := B.D_box_sub_half
  D_box_disj_supp := B.D_box_disj_supp
  D_box_pw_disj := B.D_box_pw_disj

/-- Lift any `StdPartiallyCappedStageBox_ST g hg` into a 1-level `StdTowerBox_ST [.partiallyCapped]`. -/
def StdPartiallyCappedStageBox_ST.toStdTowerBox {g : ℕ} {hg : 1 ≤ g}
    (B : StdPartiallyCappedStageBox_ST g hg) : StdTowerBox_ST [.partiallyCapped] := by
  let T : Tower := .attach B.r (fun o => .terminal (B.r.outletCircle o))
  have hT_supp : T.support = B.r.support := by
    rw [Tower.support]; apply union_eq_left.mpr
    exact iUnion_subset fun o => (B.r.tips o).trans B.r.nostrict
  have hT_int : T.interiorSupport = B.r.interiorSupport := by
    rw [Tower.interiorSupport, B.r.interiorSupport_eq, hT_supp]; rfl
  have hT_adm : T.Admissible :=
    Tower.Admissible.make (fun _ => trivial) (fun _ => SameBoundaryGerm.refl)
      (fun _ => by simp [Tower.interior_leaf]) (fun _ _ _ => by simp [Tower.interior_leaf])
  have hT_lev : T.HasLevels [.partiallyCapped] :=
    Tower.depth_attach.mpr ⟨rfl, fun _ => rfl⟩
  let o₀ : B.r.Outlet :=
    ⟨(⟨oaiHandleSite_scaled_A9 g hg (1 / 8) (by norm_num) ⟨0, hg⟩,
        by rw [B.sites_eq]; exact ⟨⟨0, hg⟩, rfl⟩⟩, .second), Or.inr rfl⟩
  exact
    { tower := T
      admissible := hT_adm
      hasLevels := hT_lev
      attaching_germ := B.attaching_germ
      interior_sub_box := hT_int ▸ B.interior_sub_box
      interior_flat_outer := fun p hp => B.interior_flat_outer p (hT_int ▸ hp)
      terminal_nonempty := ⟨⟨o₀, ()⟩⟩
      D := fun t => B.D t.1
      D_diffeo := fun t => B.D_diffeo t.1
      D_germ := fun t => B.D_germ t.1
      δ_o := B.δ_o
      ε_o := B.ε_o
      δ_o_pos := B.δ_o_pos
      ε_o_pos := B.ε_o_pos
      D_ld := fun t => B.D_ld t.1
      D_inj := fun t => B.D_inj t.1
      D_box_sub_half := fun t => B.D_box_sub_half t.1
      D_box_disj_supp := fun t => hT_supp ▸ B.D_box_disj_supp t.1
      D_box_pw_disj := fun ⟨o₁, u₁⟩ ⟨o₂, u₂⟩ hne => by
        have ho : o₁ ≠ o₂ := fun h => hne (by subst h; cases u₁; cases u₂; rfl)
        exact B.D_box_pw_disj ho }

private def l4HR_extendTerminalEquiv :
    ∀ (T : Tower) (kid : T.Terminal → Tower),
      (T.extend kid).Terminal ≃ Σ t : T.Terminal, (kid t).Terminal
  | .terminal _, kid =>
      { toFun := fun u => ⟨(), u⟩
        invFun := fun p => p.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨(), _⟩ => rfl }
  | .attach _ a, kid =>
      { toFun := fun ⟨i, s⟩ =>
          let p := l4HR_extendTerminalEquiv (a i) (fun t => kid ⟨i, t⟩) s
          ⟨⟨i, p.1⟩, p.2⟩
        invFun := fun ⟨⟨i, t⟩, u⟩ =>
          ⟨i, (l4HR_extendTerminalEquiv (a i) (fun t' => kid ⟨i, t'⟩)).symm ⟨t, u⟩⟩
        left_inv := fun ⟨i, s⟩ => by
          dsimp only
          rw [(l4HR_extendTerminalEquiv (a i) (fun t => kid ⟨i, t⟩)).symm_apply_apply]
        right_inv := fun ⟨⟨i, t⟩, u⟩ => by
          dsimp only
          rw [(l4HR_extendTerminalEquiv (a i) (fun t' => kid ⟨i, t'⟩)).apply_symm_apply] }

private lemma l4HR_extendTerminalChart :
    ∀ (T : Tower) (kid : T.Terminal → Tower) (s : (T.extend kid).Terminal),
      ((T.extend kid).terminalBoundary s).chart =
        ((kid (l4HR_extendTerminalEquiv T kid s).1).terminalBoundary
          (l4HR_extendTerminalEquiv T kid s).2).chart
  | .terminal _, _, _ => rfl
  | .attach _ a, kid, ⟨i, s⟩ => l4HR_extendTerminalChart (a i) (fun t => kid ⟨i, t⟩) s

private lemma l4HR_extendAttachingChart {m : StageType} {rest : List StageType} :
    ∀ (T : Tower) (kid : T.Terminal → Tower),
      T.HasLevels (m :: rest) →
      (T.extend kid).attachingBoundary = T.attachingBoundary
  | .terminal _, _, h => by cases h
  | .attach _ _, _, _ => rfl

private lemma l4HR_extendSupport :
    ∀ (T : Tower) (kid : T.Terminal → Tower),
      (∀ t : T.Terminal, SameBoundaryGerm (kid t).attachingBoundary.chart (T.terminalBoundary t).chart) →
      (T.extend kid).support = T.support ∪ ⋃ t : T.Terminal, (kid t).interiorSupport
  | .terminal g, kid, hg => by
      change (kid ()).support = g.support ∪ ⋃ t : (Tower.terminal g).Terminal, (kid t).interiorSupport
      rw [(kid ()).support_eq_union, (hg ()).framedCircle_image_eq]
      ext x
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro (h | h)
        · exact Or.inr ⟨(), h⟩
        · exact Or.inl h
      · rintro (h | ⟨⟨⟩, h⟩)
        · exact Or.inr h
        · exact Or.inl h
  | .attach r a, kid, hg => by
      change r.support ∪ ⋃ i : r.Outlet, ((a i).extend (fun t => kid ⟨i, t⟩)).support =
        (r.support ∪ ⋃ i : r.Outlet, (a i).support) ∪ ⋃ p : (Tower.attach r a).Terminal, (kid p).interiorSupport
      have hih : ∀ i : r.Outlet,
          ((a i).extend (fun t => kid ⟨i, t⟩)).support =
            (a i).support ∪ ⋃ t : (a i).Terminal, (kid ⟨i, t⟩).interiorSupport := fun i =>
        l4HR_extendSupport (a i) (fun t => kid ⟨i, t⟩) (fun t => hg ⟨i, t⟩)
      simp_rw [hih, iUnion_union_distrib, union_assoc]
      congr 2
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i, t, hx⟩; exact ⟨⟨i, t⟩, hx⟩
      · rintro ⟨⟨i, t⟩, hx⟩; exact ⟨i, t, hx⟩

/-- **Generic Partially-Capped Stage Grafting (`l4HR_graft_partiallyCapped_stage`)**:
Given ANY normalized `StdTowerBox_ST pat` (with `pat ≠ []`) and any per-terminal genus choice
`g : B.tower.Terminal → ℕ` (`1 ≤ g t`), grafts a `StdPartiallyCappedStageBox_ST (g t) (hg t)`
into every terminal outlet box of `B`, producing a normalized `StdTowerBox_ST (pat ++ [.partiallyCapped])`
with built-in pairwise-disjoint embedded model outlet disks `D_o` on EVERY new `.second` terminal! -/
theorem l4HR_graft_partiallyCapped_stage
    {m : StageType} {rest : List StageType}
    (B : StdTowerBox_ST (m :: rest))
    (g : B.tower.Terminal → ℕ) (hg : ∀ t, 1 ≤ g t) :
    Nonempty (StdTowerBox_ST ((m :: rest) ++ [.partiallyCapped])) := by
  classical
  let BcOf : ∀ t : B.tower.Terminal, StdTowerBox_ST [.partiallyCapped] := fun t =>
    (l4HR_exists_std_partiallyCapped_stage_box_ST (g t) (hg t)).some.toStdTowerBox
  let s_sq : ℝ := min (1 / 2) (B.ε_o / 2)
  have hs_pos : 0 < s_sq := lt_min (by norm_num) (half_pos B.ε_o_pos)
  have hs_le1 : s_sq ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hs_lt_ε : s_sq < B.ε_o := (min_le_right _ _).trans_lt (half_lt_self B.ε_o_pos)
  let sq : ambientSelfMap := squeezeNormalOuter_ST s_sq
  have hsq_dif : IsDiffeomorphism sq := isDiffeomorphism_squeezeNormalOuter_ST hs_pos hs_le1
  have hsq_germ : SameBoundaryGerm sq id := squeezeNormalOuter_ST_sameBoundaryGerm s_sq
  have hsq_maps_int : ∀ t : B.tower.Terminal,
      sq '' (BcOf t).tower.interiorSupport ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B.ε_o := by
    intro t; rintro _ ⟨p, hp, rfl⟩
    have hbox := (BcOf t).interior_sub_box hp
    refine ⟨hbox.1, mem_ball_zero_iff.mpr ?_⟩
    change ‖squeezeFactorOuter_ST s_sq p.1 • p.2‖ < B.ε_o
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (squeezeFactorOuter_ST_pos hs_pos hs_le1 p.1)]
    by_cases h15 : ‖p.1‖ ≤ 15 / 16
    · rw [squeezeFactorOuter_ST_eq_s_of_le s_sq h15]
      have hp2 : ‖p.2‖ < 1 := mem_ball_zero_iff.mp hbox.2
      nlinarith
    · push Not at h15
      rw [(BcOf t).interior_flat_outer p hp h15, norm_zero, mul_zero]; exact B.ε_o_pos
  have hsq_maps_half : ∀ p ∈ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) 1,
      sq p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B.ε_o := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hz1 : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    refine ⟨mem_ball_zero_iff.mpr (by change ‖z‖ < 1; linarith), mem_ball_zero_iff.mpr ?_⟩
    change ‖squeezeFactorOuter_ST s_sq z • w‖ < B.ε_o
    rw [squeezeFactorOuter_ST_eq_s_of_le s_sq (by linarith), norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    nlinarith
  let O_root : Set complexTwoSpace := ball (0 : ℂ) (1 + B.δ_o) ×ˢ ball (0 : ℂ) B.ε_o
  have hO_conv : Convex ℝ O_root := (convex_ball _ _).prod (convex_ball _ _)
  have h0_O : (0 : complexTwoSpace) ∈ O_root :=
    ⟨mem_ball_self (by linarith [B.δ_o_pos]), mem_ball_self B.ε_o_pos⟩
  have hBox_sub_O : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B.ε_o ⊆ O_root := fun p hp =>
    ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hp.1, B.δ_o_pos]), hp.2⟩
  let T_sq : B.tower.Terminal → Tower := fun t =>
    towerMapOnConvexOpen_ST (BcOf t).tower convex_univ (mem_univ (0 : complexTwoSpace))
      (fun x _ => hsq_dif.localDiffeoAt x) hsq_dif.bijective.1.injOn (subset_univ _)
  have hTsq_supp_O : ∀ t, (T_sq t).support ⊆ O_root := fun t => by
    rw [towerMapOnConvexOpen_ST_support, (BcOf t).tower.support_eq_union, image_union]
    refine union_subset ((hsq_maps_int t).trans hBox_sub_O) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hatt : p ∈ attachingCircle := by
      have h := (BcOf t).attaching_germ.image_attachingCircle_eq
      change (BcOf t).tower.attachingBoundary.chart '' attachingCircle = id '' attachingCircle at h
      rw [image_id] at h
      exact h ▸ hp
    rw [hsq_germ.eqOn_attachingCircle hatt]
    rw [attachingCircle_iff] at hatt
    change p ∈ O_root
    exact ⟨mem_ball_zero_iff.mpr (by linarith [hatt.1, B.δ_o_pos]),
      mem_ball_zero_iff.mpr (by rw [hatt.2, norm_zero]; exact B.ε_o_pos)⟩
  let kid : B.tower.Terminal → Tower := fun t =>
    towerMapOnConvexOpen_ST (T_sq t) hO_conv h0_O (B.D_ld t) (B.D_inj t) (hTsq_supp_O t)
  have hkid_int : ∀ t, (kid t).interiorSupport = B.D t '' (sq '' (BcOf t).tower.interiorSupport) := fun t => by
    rw [towerMapOnConvexOpen_ST_interiorSupport, towerMapOnConvexOpen_ST_interiorSupport]
  have hkid_int_sub : ∀ t, (kid t).interiorSupport ⊆ B.D t '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B.ε_o) := fun t => by
    rw [hkid_int t]; exact image_mono (hsq_maps_int t)
  have hkid_germ : ∀ t, SameBoundaryGerm (kid t).attachingBoundary.chart (B.tower.terminalBoundary t).chart := fun t => by
    rw [towerMapOnConvexOpen_ST_attachingChart, towerMapOnConvexOpen_ST_attachingChart]
    exact ((((BcOf t).attaching_germ.fun_comp sq).trans hsq_germ).fun_comp (B.D t)).trans (B.D_germ t)
  have hdisjExt : B.tower.DisjointExtensions kid :=
    ⟨B.admissible,
     fun t => towerMapOnConvexOpen_ST_admissible _
       (towerMapOnConvexOpen_ST_admissible _ (BcOf t).admissible _ _ _ _ _) _ _ _ _ _,
     hkid_germ,
     fun t => (B.D_box_disj_supp t).mono_left (hkid_int_sub t),
     fun t₁ t₂ hne => (B.D_box_pw_disj hne).mono (hkid_int_sub t₁) (hkid_int_sub t₂)⟩
  let T_new : Tower := B.tower.extend kid
  have hTnew_adm : T_new.Admissible := hdisjExt.admissible_graft
  have hTnew_lev : T_new.HasLevels ((m :: rest) ++ [.partiallyCapped]) :=
    Tower.depth_graft B.hasLevels (fun t =>
      towerMapOnConvexOpen_ST_hasLevels _
        (towerMapOnConvexOpen_ST_hasLevels _ (BcOf t).hasLevels _ _ _ _ _) _ _ _ _ _)
  have hTnew_supp : T_new.support = B.tower.support ∪ ⋃ t, (kid t).interiorSupport :=
    l4HR_extendSupport B.tower kid hkid_germ
  have hTnew_int : T_new.interiorSupport = B.tower.interiorSupport ∪ ⋃ t, (kid t).interiorSupport := by
    rw [Tower.interiorSupport, hTnew_supp, l4HR_extendAttachingChart B.tower kid B.hasLevels,
      union_sdiff_distrib]
    have hd : Disjoint (⋃ t, (kid t).interiorSupport) B.tower.attachingBoundary.support :=
      disjoint_iUnion_left.mpr fun t =>
        (B.D_box_disj_supp t).mono (hkid_int_sub t) B.tower.inlet_subset
    rw [sdiff_eq_left.mpr hd]
    rfl
  let tEquiv : ∀ t : B.tower.Terminal, (kid t).Terminal ≃ (BcOf t).tower.Terminal := fun t =>
    (towerMapOnConvexOpen_ST_terminalEquiv (T_sq t) hO_conv h0_O (B.D_ld t) (B.D_inj t) (hTsq_supp_O t)).trans
      (towerMapOnConvexOpen_ST_terminalEquiv (BcOf t).tower convex_univ (mem_univ _) _ _ _)
  let sEquiv := l4HR_extendTerminalEquiv B.tower kid
  have : Finite B.tower.Terminal := inferInstance
  let _ : Fintype B.tower.Terminal := Fintype.ofFinite B.tower.Terminal
  have : Nonempty B.tower.Terminal := B.terminal_nonempty
  let δ_new : ℝ := (Finset.univ : Finset B.tower.Terminal).inf' Finset.univ_nonempty (fun t => (BcOf t).δ_o)
  let ε_new : ℝ := (Finset.univ : Finset B.tower.Terminal).inf' Finset.univ_nonempty (fun t => (BcOf t).ε_o)
  have hδn_pos : 0 < δ_new := by rw [Finset.lt_inf'_iff]; intro t _; exact (BcOf t).δ_o_pos
  have hεn_pos : 0 < ε_new := by rw [Finset.lt_inf'_iff]; intro t _; exact (BcOf t).ε_o_pos
  have hδn_le : ∀ t, δ_new ≤ (BcOf t).δ_o := fun t => Finset.inf'_le _ (Finset.mem_univ t)
  have hεn_le : ∀ t, ε_new ≤ (BcOf t).ε_o := fun t => Finset.inf'_le _ (Finset.mem_univ t)
  let D_new : T_new.Terminal → ambientSelfMap := fun s =>
    let p := sEquiv s
    B.D p.1 ∘ sq ∘ (BcOf p.1).D (tEquiv p.1 p.2)
  have hDnew_into_O : ∀ s : T_new.Terminal,
      (sq ∘ (BcOf (sEquiv s).1).D (tEquiv (sEquiv s).1 (sEquiv s).2)) ''
          (ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new) ⊆
        ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B.ε_o := by
    intro s; rintro _ ⟨x, hx, rfl⟩
    let t := (sEquiv s).1
    have hx' : x ∈ ball (0 : ℂ) (1 + (BcOf t).δ_o) ×ˢ ball (0 : ℂ) (BcOf t).ε_o :=
      ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1, hδn_le t]),
       mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx.2).trans_le (hεn_le t))⟩
    exact hsq_maps_half _ ((BcOf t).D_box_sub_half _ ⟨x, hx', rfl⟩)
  have hDnew_ld : ∀ s : T_new.Terminal, ∀ x ∈ ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new,
      LocalDiffeoAt (D_new s) x := by
    intro s x hx
    let t := (sEquiv s).1
    let u := (sEquiv s).2
    have hx' : x ∈ ball (0 : ℂ) (1 + (BcOf t).δ_o) ×ˢ ball (0 : ℂ) (BcOf t).ε_o :=
      ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1, hδn_le t]),
       mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx.2).trans_le (hεn_le t))⟩
    exact (((BcOf t).D_ld (tEquiv t u) x hx').join (hsq_dif.localDiffeoAt _)).join
      (B.D_ld t _ (hBox_sub_O (hDnew_into_O s ⟨x, hx, rfl⟩)))
  have hDnew_inj : ∀ s : T_new.Terminal,
      InjOn (D_new s) (ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new) := by
    intro s x₁ hx₁ x₂ hx₂ hEq
    let t := (sEquiv s).1
    let u := (sEquiv s).2
    have h1 := hBox_sub_O (hDnew_into_O s ⟨x₁, hx₁, rfl⟩)
    have h2 := hBox_sub_O (hDnew_into_O s ⟨x₂, hx₂, rfl⟩)
    have hsqEq := hsq_dif.bijective.1 (B.D_inj t h1 h2 hEq)
    have hx₁' : x₁ ∈ ball (0 : ℂ) (1 + (BcOf t).δ_o) ×ˢ ball (0 : ℂ) (BcOf t).ε_o :=
      ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx₁.1, hδn_le t]),
       mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx₁.2).trans_le (hεn_le t))⟩
    have hx₂' : x₂ ∈ ball (0 : ℂ) (1 + (BcOf t).δ_o) ×ˢ ball (0 : ℂ) (BcOf t).ε_o :=
      ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx₂.1, hδn_le t]),
       mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx₂.2).trans_le (hεn_le t))⟩
    exact (BcOf t).D_inj (tEquiv t u) hx₁' hx₂' hsqEq
  have hsub_box : ∀ s : T_new.Terminal,
      D_new s '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_new) ⊆
        B.D (sEquiv s).1 '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B.ε_o) := by
    intro s; rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new :=
      ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1, hδn_pos]), hx.2⟩
    exact ⟨_, hDnew_into_O s ⟨x, hx', rfl⟩, rfl⟩
  let t₀ := B.terminal_nonempty.some
  refine ⟨{
    tower := T_new
    admissible := hTnew_adm
    hasLevels := hTnew_lev
    attaching_germ := (l4HR_extendAttachingChart B.tower kid B.hasLevels).symm ▸ B.attaching_germ
    interior_sub_box := by
      rw [hTnew_int]
      refine union_subset B.interior_sub_box (iUnion_subset fun t => ?_)
      exact (hkid_int_sub t).trans ((image_mono hBox_sub_O).trans
        ((B.D_box_sub_half t).trans fun p hp =>
          ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hp.1]), hp.2⟩))
    interior_flat_outer := fun p hp h15 => by
      rw [hTnew_int] at hp
      rcases hp with hpB | hpk
      · exact B.interior_flat_outer p hpB h15
      · rcases mem_iUnion.mp hpk with ⟨t, ht⟩
        have hhalf := B.D_box_sub_half t (image_mono hBox_sub_O (hkid_int_sub t ht))
        have hlt : ‖p.1‖ < 1 / 2 := mem_ball_zero_iff.mp hhalf.1
        linarith
    terminal_nonempty := ⟨sEquiv.symm ⟨t₀, (tEquiv t₀).symm (BcOf t₀).terminal_nonempty.some⟩⟩
    D := D_new
    D_diffeo := fun s => by
      have hsub : zeroSlice closedUnitDisk ⊆ ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new := by
        rintro ⟨z, w⟩ ⟨hz, rfl⟩
        exact ⟨mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hz, hδn_pos]),
          mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hεn_pos)⟩
      exact ⟨fun x hx => hDnew_ld s x (hsub hx), (hDnew_inj s).mono hsub⟩
    D_germ := fun s => by
      rw [l4HR_extendTerminalChart]
      change SameBoundaryGerm (B.D (sEquiv s).1 ∘ sq ∘ (BcOf (sEquiv s).1).D (tEquiv (sEquiv s).1 (sEquiv s).2)) _
      rw [towerMapOnConvexOpen_ST_terminalChart, towerMapOnConvexOpen_ST_terminalChart]
      exact ((BcOf (sEquiv s).1).D_germ (tEquiv (sEquiv s).1 (sEquiv s).2)).fun_comp (B.D (sEquiv s).1 ∘ sq)
    δ_o := δ_new
    ε_o := ε_new
    δ_o_pos := hδn_pos
    ε_o_pos := hεn_pos
    D_ld := hDnew_ld
    D_inj := hDnew_inj
    D_box_sub_half := fun s => by
      rintro _ ⟨x, hx, rfl⟩
      exact B.D_box_sub_half (sEquiv s).1 ⟨_, hBox_sub_O (hDnew_into_O s ⟨x, hx, rfl⟩), rfl⟩
    D_box_disj_supp := fun s => by
      rw [hTnew_supp, disjoint_union_right]
      refine ⟨(B.D_box_disj_supp (sEquiv s).1).mono_left (hsub_box s),
        disjoint_iUnion_right.mpr fun t' => ?_⟩
      by_cases ht : (sEquiv s).1 = t'
      · subst ht
        rw [hkid_int, Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ ⟨_, ⟨z, hz, rfl⟩, hEq⟩
        have hx' : x ∈ ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new :=
          ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1, hδn_pos]), hx.2⟩
        have h1 := hBox_sub_O (hDnew_into_O s ⟨x, hx', rfl⟩)
        have h2 := hBox_sub_O (hsq_maps_int (sEquiv s).1 ⟨z, hz, rfl⟩)
        have hzEq := hsq_dif.bijective.1 (B.D_inj (sEquiv s).1 h2 h1 hEq)
        have hx_c : x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) (BcOf (sEquiv s).1).ε_o :=
          ⟨hx.1, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx.2).trans_le (hεn_le (sEquiv s).1))⟩
        exact disjoint_left.mp ((BcOf (sEquiv s).1).D_box_disj_supp (tEquiv (sEquiv s).1 (sEquiv s).2))
          ⟨x, hx_c, rfl⟩ (hzEq ▸ (BcOf (sEquiv s).1).tower.nostrict hz)
      · exact (B.D_box_pw_disj ht).mono (hsub_box s) (hkid_int_sub t')
    D_box_pw_disj := fun s₁ s₂ hne => by
      change Disjoint (D_new s₁ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_new))
        (D_new s₂ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_new))
      have hne' : sEquiv s₁ ≠ sEquiv s₂ := fun h => hne (sEquiv.injective h)
      have hD_eq : ∀ (s : T_new.Terminal) (t : B.tower.Terminal) (u : (kid t).Terminal),
          sEquiv s = ⟨t, u⟩ → D_new s = B.D t ∘ sq ∘ (BcOf t).D (tEquiv t u) := by
        intro s t u hs; dsimp only [D_new]; rw [hs]
      rcases hs1 : sEquiv s₁ with ⟨t₁, u₁⟩
      rcases hs2 : sEquiv s₂ with ⟨t₂, u₂⟩
      by_cases ht : t₁ = t₂
      · subst ht
        have hu_ne : u₁ ≠ u₂ := fun hu => hne' (by rw [hs1, hs2, hu])
        have hteq_ne : tEquiv t₁ u₁ ≠ tEquiv t₁ u₂ := fun h => hu_ne ((tEquiv t₁).injective h)
        rw [hD_eq s₁ t₁ u₁ hs1, hD_eq s₂ t₁ u₂ hs2, Set.disjoint_left]
        rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
        have hx₁' : x₁ ∈ ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new :=
          ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx₁.1, hδn_pos]), hx₁.2⟩
        have hx₂' : x₂ ∈ ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new :=
          ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx₂.1, hδn_pos]), hx₂.2⟩
        have hD_into : ∀ (s : T_new.Terminal) (t : B.tower.Terminal) (u : (kid t).Terminal)
            (x : complexTwoSpace), sEquiv s = ⟨t, u⟩ →
            x ∈ ball (0 : ℂ) (1 + δ_new) ×ˢ ball (0 : ℂ) ε_new →
            sq ((BcOf t).D (tEquiv t u) x) ∈ O_root := fun s t u x hs hx => by
          have h := hBox_sub_O (hDnew_into_O s ⟨x, hx, rfl⟩)
          revert h; rw [hs]; exact id
        have h1 : sq ((BcOf t₁).D (tEquiv t₁ u₁) x₁) ∈ O_root := hD_into s₁ t₁ u₁ x₁ hs1 hx₁'
        have h2 : sq ((BcOf t₁).D (tEquiv t₁ u₂) x₂) ∈ O_root := hD_into s₂ t₁ u₂ x₂ hs2 hx₂'
        have hDEq := hsq_dif.bijective.1 (B.D_inj t₁ h2 h1 hEq)
        have hx₁_c : x₁ ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) (BcOf t₁).ε_o :=
          ⟨hx₁.1, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx₁.2).trans_le (hεn_le t₁))⟩
        have hx₂_c : x₂ ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) (BcOf t₁).ε_o :=
          ⟨hx₂.1, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hx₂.2).trans_le (hεn_le t₁))⟩
        exact disjoint_left.mp ((BcOf t₁).D_box_pw_disj hteq_ne) ⟨x₁, hx₁_c, rfl⟩ ⟨x₂, hx₂_c, hDEq⟩
      · exact (B.D_box_pw_disj ht).mono (by simpa only [hs1] using hsub_box s₁)
          (by simpa only [hs2] using hsub_box s₂)
  }⟩

/-- **Standard 3-Level `[.uncapped, .uncapped, .partiallyCapped]` & 4-Level `Tower.cappingPattern`
Model Towers with Built-In Embedded Model Outlet Disks `D_o`
(`l4HR_exists_std_threeLevel_and_fourLevel_modelTowers`)**:
For ANY height-2 genus tree `tree : GenusTree_ST 2` and positive Stage-3 / Stage-4 genera, constructs:
1. A normalized 3-level `[.uncapped, .uncapped, .partiallyCapped]` OAI tower box in `ball 0 1 ×ˢ ball 0 1`
   carrying built-in pairwise-disjoint embedded model outlet disks `D_o` on EVERY Level-3 `.second` terminal,
2. A normalized 4-level `Tower.cappingPattern = [.uncapped, .uncapped, .partiallyCapped, .partiallyCapped]`
   OAI tower box in `ball 0 1 ×ˢ ball 0 1`! -/
theorem l4HR_exists_std_threeLevel_and_fourLevel_modelTowers
    (tree : GenusTree_ST 2) (g₃ g₄ : ℕ) (hg₃ : 1 ≤ g₃) (hg₄ : 1 ≤ g₄) :
    Nonempty (StdTowerBox_ST [.uncapped, .uncapped, .partiallyCapped]) ∧
    Nonempty (StdTowerBox_ST Tower.cappingPattern) := by
  obtain ⟨B2⟩ := exists_std_uncapped_tower_box_ST tree
  have hB3 : Nonempty (StdTowerBox_ST [.uncapped, .uncapped, .partiallyCapped]) :=
    l4HR_graft_partiallyCapped_stage B2.toStdTowerBox (fun _ => g₃) (fun _ => hg₃)
  obtain ⟨B3⟩ := hB3
  have hB4 : Nonempty (StdTowerBox_ST Tower.cappingPattern) :=
    l4HR_graft_partiallyCapped_stage B3 (fun _ => g₄) (fun _ => hg₄)
  exact ⟨⟨B3⟩, hB4⟩

end StandardPartiallyCappedModelBoxes

#print axioms l4HR_separatedHeight2Grope_carrier_pairwise
#print axioms l4HR_exists_isolated_transverseCopies_and_contractions
#print axioms l4HR_exists_std_partiallyCapped_stage_box_ST
#print axioms l4HR_graft_partiallyCapped_stage
#print axioms l4HR_exists_std_threeLevel_and_fourLevel_modelTowers

end Poincare4DModern.Core
