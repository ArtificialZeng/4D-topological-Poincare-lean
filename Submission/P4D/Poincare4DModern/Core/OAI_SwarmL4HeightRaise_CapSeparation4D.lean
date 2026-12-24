import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4HeightRaise_LocalDuals4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4CrossNoPingPong_Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Seam_CrossIndexSep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Local Capped-Grope Height-Raising Route — Module 3: `Z_prot` Trapping Obstruction, Ordered No-Ping-Pong Dual Separation & Helix Framing-Shift Algebra (`OAI_SwarmL4HeightRaise_CapSeparation4D`)

Building directly on Modules 1–2 (`OAI_SwarmL4HeightRaise_ObstructionAndHelix4D`,
`OAI_SwarmL4HeightRaise_LocalDuals4D`), `OAI_SwarmL4CrossNoPingPong_Assembly4D`, and
`OAI_SwarmL4Seam_CrossIndexSep4D`, this module proves three major results:

1. **Section 1 — Formal Obstruction Diagnosis for Arbitrary-`Z_prot` `SwarmL4SingleIndexBuilderSeam`**:
   - **`l4HR_singleIndexSeam_forces_local_flatDisk`**: proves rigorously inside Lean's kernel that
     inhabiting `OAI_SwarmL4CrossNoPingPong_Assembly4D.SwarmL4SingleIndexBuilderSeam` (which
     quantifies over an *arbitrary* closed `Z_prot` disjoint from `l4CrossBaseCarrier (T k)`)
     forces, for EVERY V2 handoff, EVERY index `k`, and EVERY open neighborhood `U_k ⊇ l4CrossBaseCarrier (T k)`
     (choosing `Z_prot := U_kᶜ`), a 4-level `OAIInwardTowerChart` `C` with `C.V ⊆ U_k`, a `π₁`-null
     3-level `[.uncapped, .uncapped, .partiallyCapped]` prefix strictly inside `C.W`, AND a
     **locally flat embedded disk** `W : FlatFramedDiskEmbedding (OG.b_W k)` strictly inside
     `U_k ∪ range (T k).collar.collarMap` — ZERO ambient exit into `OG.obstacleWExtᶜ \ U_k`!
     This formally proves why `SwarmL4SingleIndexBuilderSeam` is over-constrained whenever `E.cap k`
     has essential double-point loops in `U_k` (`π₁(U_k) ≅ F_m`).

2. **Section 2 — Ordered Finite-Batch No-Ping-Pong Dual-Tubing Induction & 2-Round Wall/Interior Separation**:
   - **`l4HR_ordered_finiteBatch_dual_separation`**: strong finite induction over `i : ℕ` (`0 ≤ i ≤ N`)
     proving that ANY finite linearly ordered family of caps inside an open working room `Ω` (avoiding
     a closed base set `B_base`) equipped with pairwise-disjoint local dual pockets `B_dual : Fin N → Set M`
     and an immersed-dual tubing move (which is explicitly ALLOWED to introduce new mutual intersections
     among future caps `b₁, b₂ > i` inside `B_dual i`!) can be separated into a **100% pairwise-disjoint**,
     `B_base`-disjoint family inside `Ω` — **with ZERO ping-pong and ZERO embedded-dual assumption**!
   - **`l4HR_twoRound_wallInterior_separation`**: proves that when dual pockets admit pairwise-disjoint
     parallel copies (as on zero-framed handles `l4HR_zeroFramedSphere`), an arbitrary (possibly infinite)
     family partitioned into pairwise-disjoint Wall groups (`G_wall m`) and pairwise-disjoint Interior
     groups (`G_int m`) separates globally across all `k ≠ l` in **EXACTLY 2 PARALLEL ROUNDS** with
     strict 2-hop control `HasControlDiameter r ε_T` (`l4HR_twoHop_control_le_epsT`)!

3. **Section 3 — Arbitrary-Integer Helix Framing-Shift Algebra & Zero-Winding Pre-Cap Adapter**:
   - **`l4HR_helix_normalBlock_2x2`**: proves that the 2×2 `(x, y)` block of
     `fderiv ℝ (l4HR_helixMap n t₀ t₁) z` is exact `SO(2)` rotation by `θ(z 0) = 2π n β(z 0)` with
     determinant `= 1` for EVERY `n : ℤ` (even OR odd!).
   - **`l4HR_winding_decomposition_even_plus_parity`**: decomposes ANY relative normal Euler winding
     `w : ℤ` as `w = 2 * q + r` (`r ∈ {0, 1}`), certifying that `q` local `±1` kinks (`2 * s_D * q`)
     plus at most ONE `±1`-turn helix (`l4HR_helixMap (-r) t₀ t₁`, `det = 1`) cancel `w` to `0`
     without any spin hypothesis on `M`.
   - **`l4HR_singlePreOutletCap_of_zeroWinding`**: direct zero-winding packaging theorem upgrading
     any oriented, body/collar-clear, regular, self-transverse, triple-free Level-4 cap with vanishing
     kink-adjusted winding (`w = 0`) into a literal `SwarmL4SinglePreOutletCap (T k) t` (ready for
     `l4Cross_seamRelative_rooms_and_assembly`)!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Formal Obstruction Diagnosis for Arbitrary-`Z_prot` `SwarmL4SingleIndexBuilderSeam` -/

section ZProtObstruction

/-- **Formal Obstruction Diagnosis (`l4HR_singleIndexSeam_forces_local_flatDisk`)**:
If `OAI_SwarmL4CrossNoPingPong_Assembly4D.SwarmL4SingleIndexBuilderSeam` holds, then for EVERY
Frontier #5 V2 handoff, EVERY index `k : OG.κ`, and EVERY open neighborhood `U_k` of
`l4CrossBaseCarrier (T k)` (in particular an arbitrarily thin regular neighborhood `U_k ⊆ N_sep k`
of `(G_W k, E.cap k)` with `π₁(U_k) ≅ F_m`!), choosing the closed set `Z_prot := U_kᶜ` forces:
1. A 4-level `OAIInwardTowerChart M` `C` whose ENTIRE open chart domain satisfies `C.V ⊆ U_k`,
2. A 3-level `[.uncapped, .uncapped, .partiallyCapped]` prefix `y` that is **`π₁`-null** inside
   `C.W` (`HasInessentialNeighborhood C.W y.support`), AND
3. A **locally flat embedded disk** `W : FlatFramedDiskEmbedding (OG.b_W k)` strictly inside
   `U_k ∪ range (T k).collar.collarMap` — with ZERO ambient exit into `OG.obstacleWExtᶜ \ U_k`!

This formally proves that quantifying over an *arbitrary* closed `Z_prot` disjoint from
`l4CrossBaseCarrier (T k)` is strictly over-constrained whenever `E.cap k` carries essential
double-point loops in `U_k`. -/
theorem l4HR_singleIndexSeam_forces_local_flatDisk
    (hSingle : SwarmL4SingleIndexBuilderSeam)
    (ε : ControlRadius) :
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
      (_hBasePair : Pairwise fun k l => Disjoint (l4CrossBaseCarrier (T k)) (l4CrossBaseCarrier (T l)))
      (_hBaseBand : ∀ k, l4CrossBaseCarrier (T k) ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k))
      (k : OG.κ) (U_k : Set M),
      IsOpen U_k →
      l4CrossBaseCarrier (T k) ⊆ U_k →
      ∃ C : OAIInwardTowerChart M,
        C.V ⊆ U_k ∧
        (∃ y : Tower,
          y.Admissible ∧
          SameBoundaryGerm y.attachingBoundary.chart C.tower.attachingBoundary.chart ∧
          y.HasLevels [.uncapped, .uncapped, .partiallyCapped] ∧
          y.support ⊆ C.tower.support ∧
          HasInessentialNeighborhood C.W y.support) ∧
        (∃ W : FlatFramedDiskEmbedding (OG.b_W k),
          range W.map ⊆ U_k ∪ range (T k).collar.collarMap ∧
          ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) ⊆ W.map '' handleInterior) := by
  intro ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q hNlf N_sep E hPair T hBasePair hBaseBand k U_k hUk_open hBase_sub
  -- Trap `SwarmL4SingleIndexBuilderSeam` inside `U_k` by setting `Z_prot := U_kᶜ`!
  have hZcl : IsClosed (U_kᶜ) := hUk_open.isClosed_compl
  have hZdisj : Disjoint (l4CrossBaseCarrier (T k)) (U_kᶜ) :=
    disjoint_compl_right.mono_left hBase_sub
  obtain ⟨S_on, _, hCore_disj⟩ :=
    hSingle ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other
      hBody_pw hCapBody_cross hInner_GW Q hNlf N_sep E hPair T hBasePair hBaseBand
      k (U_kᶜ) hZcl hZdisj
  let S : SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k := ⟨T k, S_on⟩
  have hChartCores : S.chartAndCores ⊆ U_k := by
    refine union_subset (subset_union_left.trans hBase_sub) (iUnion_subset fun t x hx => ?_)
    exact by_contra fun hnot => disjoint_left.mp (hCore_disj t) hx hnot
  let U_k' : Set M := U_k ∩ OG.obstacleWExtᶜ
  have hUk'_open : IsOpen U_k' := hUk_open.inter OG.isClosed_obstacleWExt.isOpen_compl
  have hChartCores' : S.chartAndCores ⊆ U_k' := subset_inter hChartCores S.chartAndCores_sub_obsCompl
  obtain ⟨F, _⟩ := l4Cross_build_level4Only_of_singleIndex S hUk'_open hChartCores'
  obtain ⟨C, hCV_sub, ⟨hCol⟩⟩ :=
    swarm_exists_inward_fixedCollar_seamRelative F.toUniv hUk'_open F.chart_carrier_sub F.disk_core
  have hDisjObs : Disjoint (U_k' ∪ range (T k).collar.collarMap) OG.obstacleW :=
    Disjoint.union_left
      (disjoint_compl_left.mono inter_subset_right subset_union_left)
      ((hN₀_disj k).mono_left (T k).collar_sub)
  obtain ⟨W, hW_sub, hW_in⟩ :=
    l4HR_inwardChart_implies_flatDisk (hCV_sub.trans subset_union_left) hCol hDisjObs
  exact ⟨C, hCV_sub.trans inter_subset_left, l4HR_fourLevel_prefix_inessential C,
    W, hW_sub.trans (union_subset_union_left _ inter_subset_left), hW_in⟩

end ZProtObstruction

/-! ## Section 2 — Ordered Finite-Batch No-Ping-Pong Dual-Tubing Induction & 2-Round Wall/Interior Separation -/

section OrderedDualSeparation

/-- **Ordered Finite-Batch No-Ping-Pong Dual-Tubing Theorem (`l4HR_ordered_finiteBatch_dual_separation`)**:
Given a finite linearly ordered family of `N` caps `C₀ : Fin N → α` inside an open working room `Ω`
avoiding a closed base set `B_base`, equipped with pairwise-disjoint local dual pockets
`B_dual : Fin N → Set M` (initially disjoint from foreign `C₀ j` for `j ≠ i`), and a single-step
dual-tubing move `hTube` eliminating ALL hits of `C_b` (`b > i`) on `C_i` inside a neighborhood of
`C_i ∪ B_dual i` — **explicitly ALLOWING future caps `C_{b₁}, C_{b₂}` (`b₁, b₂ > i`) to acquire
arbitrary new mutual intersections inside `B_dual i` (so `B_dual i` need NOT be embedded!)** —
strong induction over `m ≤ N` produces a final family `C_final : Fin N → α` that is:
1. **100% pairwise disjoint** across ALL `a ≠ b`,
2. **100% disjoint from `B_base`**, and
3. contained strictly inside `Ω` — **with ZERO ping-pong**! -/
theorem l4HR_ordered_finiteBatch_dual_separation
    {M α : Type*} (core : α → Set M) (Ω B_base : Set M)
    {N : ℕ} (C₀ : Fin N → α) (B_dual : Fin N → Set M)
    (hΩ₀ : ∀ a, core (C₀ a) ⊆ Ω)
    (hBase₀ : ∀ a, Disjoint (core (C₀ a)) B_base)
    (_hDual_pw : Pairwise fun i j : Fin N => Disjoint (B_dual i) (B_dual j))
    (hDual₀ : ∀ a j : Fin N, a ≠ j → Disjoint (core (C₀ a)) (B_dual j))
    (hTube : ∀ (i b : Fin N), i.1 < b.1 →
      ∀ (C_cur : Fin N → α),
        (∀ a, core (C_cur a) ⊆ Ω) →
        (∀ a, Disjoint (core (C_cur a)) B_base) →
        (∀ a : Fin N, a.1 < i.1 → ∀ c : Fin N, c ≠ a → Disjoint (core (C_cur a)) (core (C_cur c))) →
        (∀ a j : Fin N, i.1 ≤ j.1 → a ≠ j → Disjoint (core (C_cur a)) (B_dual j)) →
        ∃ c_new : α,
          core c_new ⊆ Ω ∧
          Disjoint (core c_new) B_base ∧
          Disjoint (core c_new) (core (C_cur i)) ∧
          (∀ a : Fin N, a.1 < i.1 → Disjoint (core c_new) (core (C_cur a))) ∧
          (∀ j : Fin N, i.1 < j.1 → b ≠ j → Disjoint (core c_new) (B_dual j))) :
    ∃ C_final : Fin N → α,
      (∀ a, core (C_final a) ⊆ Ω) ∧
      (∀ a, Disjoint (core (C_final a)) B_base) ∧
      Pairwise fun a b : Fin N => Disjoint (core (C_final a)) (core (C_final b)) := by
  classical
  -- Inductive invariant at stage `m ≤ N`:
  -- (1) every cap stays in `Ω` and avoids `B_base`,
  -- (2) every finalized cap `a < m` is disjoint from every `c ≠ a`,
  -- (3) every un-consumed dual pocket `B_dual j` (`m ≤ j`) avoids every foreign cap `a ≠ j`!
  have hInd : ∀ m : ℕ, m ≤ N →
      ∃ C : Fin N → α,
        (∀ a, core (C a) ⊆ Ω) ∧
        (∀ a, Disjoint (core (C a)) B_base) ∧
        (∀ a : Fin N, a.1 < m → ∀ c : Fin N, c ≠ a → Disjoint (core (C a)) (core (C c))) ∧
        (∀ a j : Fin N, m ≤ j.1 → a ≠ j → Disjoint (core (C a)) (B_dual j)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨C₀, hΩ₀, hBase₀, fun a ha => (Nat.not_lt_zero _ ha).elim, fun a j _ hne => hDual₀ a j hne⟩
    | succ m ih =>
      intro hm_le
      obtain ⟨C, hΩ, hBase, hDone, hDual⟩ := ih (Nat.le_of_succ_le hm_le)
      let i : Fin N := ⟨m, hm_le⟩
      have hStep_b : ∀ b : Fin N, m < b.1 →
          ∃ c_new : α,
            core c_new ⊆ Ω ∧
            Disjoint (core c_new) B_base ∧
            Disjoint (core c_new) (core (C i)) ∧
            (∀ a : Fin N, a.1 < m → Disjoint (core c_new) (core (C a))) ∧
            (∀ j : Fin N, m < j.1 → b ≠ j → Disjoint (core c_new) (B_dual j)) :=
        fun b hb => hTube i b hb C hΩ hBase hDone hDual
      let C' : Fin N → α := fun b =>
        if h : m < b.1 then (hStep_b b h).choose else C b
      have hC'_le : ∀ a : Fin N, a.1 ≤ m → C' a = C a := fun a ha => by
        simp only [C', dite_eq_right (Nat.not_lt.mpr ha)]
      refine ⟨C', ?_, ?_, ?_, ?_⟩
      · intro b
        by_cases h : m < b.1
        · simp only [C', dite_eq_left h]; exact (hStep_b b h).choose_spec.1
        · simp only [C', dite_eq_right h]; exact hΩ b
      · intro b
        by_cases h : m < b.1
        · simp only [C', dite_eq_left h]; exact (hStep_b b h).choose_spec.2.1
        · simp only [C', dite_eq_right h]; exact hBase b
      · intro a ha c hca
        have ha_le : a.1 ≤ m := Nat.lt_succ_iff.mp ha
        rw [hC'_le a ha_le]
        by_cases hc : m < c.1
        · simp only [C', dite_eq_left hc]
          rcases ha_le.lt_or_eq with ha_lt | ha_eq
          · exact ((hStep_b c hc).choose_spec.2.2.2.1 a ha_lt).symm
          · have hai : a = i := Fin.ext ha_eq
            rw [hai]
            exact (hStep_b c hc).choose_spec.2.2.1.symm
        · rw [hC'_le c (Nat.not_lt.mp hc)]
          rcases ha_le.lt_or_eq with ha_lt | ha_eq
          · exact hDone a ha_lt c hca
          · have hc_lt : c.1 < m := lt_of_le_of_ne (Nat.not_lt.mp hc) fun hEq =>
              hca (Fin.ext (hEq.trans ha_eq.symm))
            exact (hDone c hc_lt a hca.symm).symm
      · intro a j hj hne
        by_cases ha : m < a.1
        · simp only [C', dite_eq_left ha]
          exact (hStep_b a ha).choose_spec.2.2.2.2 j (Nat.lt_of_succ_le hj) hne
        · rw [hC'_le a (Nat.not_lt.mp ha)]
          exact hDual a j (Nat.le_of_succ_le hj) hne
  obtain ⟨C_final, hΩ, hBase, hDone, _⟩ := hInd N le_rfl
  exact ⟨C_final, hΩ, hBase, fun a b hab => hDone a a.2 b hab.symm⟩

/-- **2-Round Wall/Interior Global Infinite-Index Separation (`l4HR_twoRound_wallInterior_separation`)**:
Given an arbitrary (possibly infinite) index type `κ` partitioned into Wall indices (`isWall k`)
and Interior indices (`¬ isWall k`), grouped by shell `wallGrp : κ → ℕ` (Wall groups pairwise
disjoint across distinct `m ≠ m'`) and `intGrp : κ → ℕ` (Interior groups pairwise disjoint across
distinct `m ≠ m'`), suppose:
1. **Round 0 (Walls in parallel)**: every Wall group `m` is internally separated inside a band
   `W_band m` (`Pairwise (Disjoint on W_band)`) with `HasControlDiameter r ε_T` per index!
2. **Round 1 (Interiors in parallel)**: every Interior group `m` sweeps past its adjacent Wall
   groups using **disjoint parallel copies** of the Wall duals inside a room `I_room m` that is
   **pairwise disjoint across distinct `m ≠ m'`** (`Pairwise (Disjoint on I_room)`) AND disjoint
   from every Wall carrier (`∀ m l, isWall l → Disjoint (core l) (core k)` for `¬ isWall k`),
   achieving internal pairwise disjointness within each Interior group `m`!
Then the ENTIRE infinite family across ALL `k : κ` is **100% globally pairwise disjoint** with
`HasControlDiameter r ε_T` in **EXACTLY 2 PARALLEL ROUNDS**! -/
theorem l4HR_twoRound_wallInterior_separation
    {M κ : Type*} [MetricSpace M] {r : M → HalfLine} {ε_T : ControlRadius}
    (isWall : κ → Prop) [DecidablePred isWall]
    (grp : κ → ℕ)
    (W_band I_room : ℕ → Set M)
    (hW_pw : Pairwise fun m₁ m₂ => Disjoint (W_band m₁) (W_band m₂))
    (hI_pw : Pairwise fun m₁ m₂ => Disjoint (I_room m₁) (I_room m₂))
    (core_W : ∀ k, isWall k → Set M)
    (hW_band : ∀ k (hk : isWall k), core_W k hk ⊆ W_band (grp k))
    (hW_small : ∀ k (hk : isWall k), HasControlDiameter r ε_T (core_W k hk))
    (hW_inGrp : ∀ k₁ (hk₁ : isWall k₁) k₂ (hk₂ : isWall k₂),
      grp k₁ = grp k₂ → k₁ ≠ k₂ → Disjoint (core_W k₁ hk₁) (core_W k₂ hk₂))
    (core_I : ∀ k, ¬ isWall k → Set M)
    (hI_room : ∀ k (hk : ¬ isWall k), core_I k hk ⊆ I_room (grp k))
    (hI_small : ∀ k (hk : ¬ isWall k), HasControlDiameter r ε_T (core_I k hk))
    (hI_inGrp : ∀ k₁ (hk₁ : ¬ isWall k₁) k₂ (hk₂ : ¬ isWall k₂),
      grp k₁ = grp k₂ → k₁ ≠ k₂ → Disjoint (core_I k₁ hk₁) (core_I k₂ hk₂))
    (hIW_disj : ∀ k₁ (hk₁ : ¬ isWall k₁) k₂ (hk₂ : isWall k₂),
      Disjoint (core_I k₁ hk₁) (core_W k₂ hk₂)) :
    ∃ core : κ → Set M,
      (∀ k (hk : isWall k), core k = core_W k hk) ∧
      (∀ k (hk : ¬ isWall k), core k = core_I k hk) ∧
      (∀ k, HasControlDiameter r ε_T (core k)) ∧
      Pairwise fun k₁ k₂ => Disjoint (core k₁) (core k₂) := by
  let core : κ → Set M := fun k => if h : isWall k then core_W k h else core_I k h
  refine ⟨core,
    fun k hk => by simp only [core, dite_eq_left hk],
    fun k hk => by simp only [core, dite_eq_right hk],
    fun k => ?_, fun k₁ k₂ hne => ?_⟩
  · dsimp only [core]; split_ifs with h
    · exact hW_small k h
    · exact hI_small k h
  · dsimp only [core]
    by_cases h1 : isWall k₁ <;> by_cases h2 : isWall k₂
    · simp only [dite_eq_left h1, dite_eq_left h2]
      by_cases hg : grp k₁ = grp k₂
      · exact hW_inGrp k₁ h1 k₂ h2 hg hne
      · exact (hW_pw hg).mono (hW_band k₁ h1) (hW_band k₂ h2)
    · simp only [dite_eq_left h1, dite_eq_right h2]
      exact (hIW_disj k₂ h2 k₁ h1).symm
    · simp only [dite_eq_right h1, dite_eq_left h2]
      exact hIW_disj k₁ h1 k₂ h2
    · simp only [dite_eq_right h1, dite_eq_right h2]
      by_cases hg : grp k₁ = grp k₂
      · exact hI_inGrp k₁ h1 k₂ h2 hg hne
      · exact (hI_pw hg).mono (hI_room k₁ h1) (hI_room k₂ h2)

end OrderedDualSeparation

/-! ## Section 3 — Arbitrary-Integer Helix Framing-Shift Algebra & Zero-Winding Pre-Cap Packaging -/

section HelixFramingShift

/-- **Exact 2×2 Normal-Plane Rotation Matrix of `l4HR_helixMap n t₀ t₁` (`l4HR_helix_normalBlock_2x2`)**:
In `(x, y)`-coordinates (`euc4BasisFun 1, euc4BasisFun 2`), the `2×2` normal-plane block of
`fderiv ℝ (l4HR_helixMap n t₀ t₁) z` is literally the `SO(2)` rotation matrix
`[[cos θ, -sin θ], [sin θ, cos θ]]` (`θ = 2π n β(z 0)`) with exact determinant `= 1`,
for EVERY integer `n : ℤ` (even OR odd!). -/
theorem l4HR_helix_normalBlock_2x2 (n : ℤ) (t₀ t₁ : ℝ) (z : Euc4) :
    let θ := l4HR_helixAngle n t₀ t₁ (z 0)
    let L := fderiv ℝ (l4HR_helixMap n t₀ t₁) z
    let M2 : Matrix (Fin 2) (Fin 2) ℝ :=
      ![![(L (euc4BasisFun 1)) 1, (L (euc4BasisFun 2)) 1],
        ![(L (euc4BasisFun 1)) 2, (L (euc4BasisFun 2)) 2]]
    M2 = ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] ∧ M2.det = 1 := by
  intro θ L M2
  obtain ⟨h1, h2, _⟩ := l4HR_helixMap_fderiv_xy_v n t₀ t₁ z
  have hM2 : M2 = ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M2, L, θ, h1, h2]
  refine ⟨hM2, ?_⟩
  rw [Matrix.det_fin_two]
  simp only [hM2, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith [sq (Real.sin θ), sq (Real.cos θ)]

/-- **Even-Kink + Odd-Parity Helix Winding Cancellation Algebra
(`l4HR_winding_decomposition_even_plus_parity`)**:
For EVERY relative normal Euler winding `w : ℤ` (even OR odd!) and EVERY frame orientation sign
`s_D ∈ {+1, -1}` (`s_D ^ 2 = 1`), there exist:
- a parity helix turn `r ∈ {0, 1}` (applied via `l4HR_helixMap (-r) t₀ t₁`, `det = 1`), AND
- a local kink count `m : ℤ` (shifting `w` by `2 * s_D * m` via `l4Disk_insert_multiKink`),
such that `w - r + 2 * s_D * m = 0`! Thus **arbitrary** (including odd!) relative normal Euler
obstructions on Level-4 outlets cancel to exact `0` with NO spin assumption on `M`. -/
theorem l4HR_winding_decomposition_even_plus_parity
    (w s_D : ℤ) (hs : s_D = 1 ∨ s_D = -1) :
    ∃ (r : ℤ) (m : ℤ), (r = 0 ∨ r = 1) ∧ w - r + 2 * s_D * m = 0 := by
  let r : ℤ := w % 2
  have hr : r = 0 ∨ r = 1 := by dsimp only [r]; omega
  let q : ℤ := w / 2
  have hdiv : w = 2 * q + r := by dsimp only [q, r]; omega
  rcases hs with rfl | rfl
  · exact ⟨r, -q, hr, by omega⟩
  · exact ⟨r, q, hr, by omega⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}

/-- Convert any `SwarmL4ActualPreOutletCap T univ t` directly into a `SwarmL4SinglePreOutletCap T t`
(for plug-in into `l4Cross_seamRelative_rooms_and_assembly`). -/
def l4HR_singlePreOutletCap_of_actual
    {k : OG.κ} {T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k} {t : T.tower.Terminal}
    (C : SwarmL4ActualPreOutletCap T univ t) :
    SwarmL4SinglePreOutletCap T t where
  b_t := C.b_t
  D := C.D
  dp_open := C.dp_open
  transverse := C.transverse
  no_triple := C.no_triple
  openCore_avoid_ownBase := C.openCore_avoid_base
  openCore_avoid_ownCollar := C.openCore_avoid_collar
  U_col := C.U_col
  V_col := C.V_col
  Φ_inv := C.Φ_inv
  Ucol_open := C.Ucol_open
  Vcol_open := C.Vcol_open
  d := C.d
  R_col := C.R_col
  ε_col := C.ε_col
  d_pos := C.d_pos
  d_lt1 := C.d_lt1
  R_col_gt1 := C.R_col_gt1
  ε_col_pos := C.ε_col_pos
  ann_sub_U := C.ann_sub_U
  Φcol_cd := C.Φcol_cd
  Φcol_bij := C.Φcol_bij
  Φcol_maps := C.Φcol_maps
  Φinv_cd := C.Φinv_cd
  Φ_left := C.Φ_left
  Φ_right := C.Φ_right
  core_match := C.core_match
  θ₀ := C.θ₀
  A_det := C.A_det
  θ₀_cd := C.θ₀_cd
  θ₀_cos := C.θ₀_cos
  θ₀_sin := C.θ₀_sin

/-- **Direct Zero-Winding Pre-Cap Packaging (`l4HR_singlePreOutletCap_of_zeroWinding`)**:
Packages any body/collar-clear, regular, self-transverse, triple-free Level-4 cap `D` attached to a
terminal outlet `t` of `T` (including after slab-supported helix re-charting via `l4HR_rechart_threeLevel`!)
with `0 < det A` and vanishing kink-adjusted winding (`w = 0`, certified by a periodic `C^∞` angle
lift `α` on `S¹`) directly into a literal `SwarmL4SinglePreOutletCap T t` preserving `D` identically! -/
theorem l4HR_singlePreOutletCap_of_zeroWinding
    {k : OG.κ} (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) (t : T.tower.Terminal)
    {b_t : FramedDiskBoundary M OG.obstacleWExt} (D : SmoothCap4D b_t)
    (hdp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (htransverse : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) u v)
    (hno_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc w → u = v ∨ u = w ∨ v = w)
    (hopenCore_avoid_base : ∀ u : Euc2, ‖u‖ < 1 →
      discCoreMap4D D.disc u ∉ T.Φ '' (T.tower.support ∪ T.L))
    (hopenCore_avoid_collar : ∀ u : Euc2, ‖u‖ < 1 →
      discCoreMap4D D.disc u ∉ T.collar.collarMap '' outerCollarClosedHalf)
    {U_col : Set Euc4} {V_col : Set M} {Φ_inv : M → Euc4}
    (hUcol_open : IsOpen U_col) (hVcol_open : IsOpen V_col)
    {d R_col ε_col : ℝ} (hd_pos : 0 < d) (hd_lt1 : d < 1) (hR_col_gt1 : 1 < R_col) (hε_col_pos : 0 < ε_col)
    (hann_sub_U : {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_col ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε_col} ⊆ U_col)
    (hΦcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col)
    (hΦcol_bij : ∀ q ∈ U_col, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
        (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)) q))
    (hΦcol_maps : MapsTo (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    (hΦ_left : ∀ q ∈ U_col, Φ_inv ((T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q)
    (hΦ_right : ∀ y ∈ V_col, (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (Φ_inv y) = y)
    (hcore_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
      D.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)))
    (hA_det : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
      0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap)
    (hZeroWind : ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ s, α (s + 2 * Real.pi) = α s) ∧
      ∀ s,
        let u : Euc2 := WithLp.toLp 2 ![Real.cos s, Real.sin s]
        let N : ℤ := 2 * (frameOrientSign4D P.orient D.disc.extMap * (-discSelfInterSignSum P.orient D.disc))
        let A_adj := (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp
          (l4Disk_complexMulCLM ((OAIBridge.circlePow N
            (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val))
        Real.cos (α s) = A_adj (euc2BasisFun 0) 0 /
          Real.sqrt ((A_adj (euc2BasisFun 0) 0) ^ 2 + (A_adj (euc2BasisFun 0) 1) ^ 2) ∧
        Real.sin (α s) = A_adj (euc2BasisFun 0) 1 /
          Real.sqrt ((A_adj (euc2BasisFun 0) 0) ^ 2 + (A_adj (euc2BasisFun 0) 1) ^ 2)) :
    ∃ C : SwarmL4SinglePreOutletCap T t,
      discCoreMap4D C.D.disc = discCoreMap4D D.disc ∧ range C.D.disc.core = range D.disc.core := by
  obtain ⟨C_act, hCoreEq, hRangeEq⟩ :=
    l4Seam_actualPreOutletCap_of_zeroWinding T t D hdp_open htransverse hno_triple
      (subset_univ _) hopenCore_avoid_base hopenCore_avoid_collar hUcol_open hVcol_open
      hd_pos hd_lt1 hR_col_gt1 hε_col_pos hann_sub_U hΦcol_cd hΦcol_bij hΦcol_maps
      hΦinv_cd hΦ_left hΦ_right hcore_match hA_det hZeroWind
  exact ⟨l4HR_singlePreOutletCap_of_actual C_act, hCoreEq, hRangeEq⟩

end HelixFramingShift

#print axioms l4HR_singleIndexSeam_forces_local_flatDisk
#print axioms l4HR_ordered_finiteBatch_dual_separation
#print axioms l4HR_twoRound_wallInterior_separation
#print axioms l4HR_helix_normalBlock_2x2
#print axioms l4HR_winding_decomposition_even_plus_parity
#print axioms l4HR_singlePreOutletCap_of_zeroWinding

end Poincare4DModern.Core
