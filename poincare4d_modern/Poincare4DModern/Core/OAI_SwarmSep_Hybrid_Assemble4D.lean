import Poincare4DModern.Core.OAI_SwarmSep_Hybrid_Balance4D
import Poincare4DModern.Core.OAI_SwarmSep_CrossShell_GlobalSep4D
import Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_GlobalSep4D

/-!
# Hybrid ThinBody + Exterior + CrossShell Assembly (`OAI_SwarmSep_Hybrid_Assemble4D`)

Connects `OAI_SwarmSep_Hybrid_Balance4D` (built on `OAI_SwarmSep_Hybrid_CrossOffset4D`,
`OAI_SwarmSep_Hybrid_HandleCross4D`, `OAI_SwarmSep_AltBdyTwist_SingleGrope4D`,
`OAI_SwarmSep_ExteriorCollar4D`, `OAI_SwarmSep_ExteriorTorus4D`, `OAI_SwarmSep_ThinBodyHandoff4D`,
and `OAI_SwarmSep_ThinBodySep4D`) with the gated infinite-shell schedulers in
`OAI_SwarmSep_CrossShell_GlobalSep4D` and `OAI_SwarmSep_V2Assembly_GlobalSep4D`:

## Part 1 — Unconditional Balanced Core Separation Inside `sepSurgeryOpen Q_thin`
1. **`hybrid_thinBody_batchedBalancedCorePush_in_surgeryOpen`**: Upgrades AGY #6's
   `thinBody_batchedCorePush_in_surgeryOpen` from unbalanced to **fully balanced
   (`discSelfInterSignSum = 0`)**: on ANY finite cross-grope label batch `S : Set OG.κ`, produces
   smooth caps `F j` at the original attaching boundaries `height2CapBoundary (G_W k) i` that are
   simultaneously **pairwise core-disjoint**, **algebraically balanced (`discSelfInterSignSum = 0`)**,
   **self-transverse**, **finite**, **self-triple-free**, and **full-frame contained in
   `⋃ k ∈ S, sepSurgeryOpen Q_thin k`** (avoiding `OG.obstacleWExt`, ALL thinned bodies, and ALL
   dual framings `Q_thin.dual l`).
2. **`hybrid_thinBody_evenWindow_balancedCorePush_in_surgeryOpen`**: Specializes to every finite
   even-round overlap window `sepEvenRoundLabels OG q` (shells `{2q - 1, 2q, 2q + 1}`).
3. **`hybrid_thinBody_globalSameParity_origCaps_balancedSep`**: **Global infinite-family
   same-parity separation + balance!** Simultaneously across ALL infinitely many `k` of a fixed
   shell parity (`par = 0` even shells `2q`, or `par = 1` odd shells `2q + 1`), produces original-boundary
   caps `F k i` that are **globally pairwise core-disjoint**, **algebraically balanced
   (`discSelfInterSignSum = 0`)**, self-transverse, finite, self-triple-free, and full-frame
   contained in `sepSurgeryOpen Q_thin k ∩ ⋃_{shell l = shell k} interior (N₀ l)`.
4. **`hybrid_thinBody_singleGrope_balanced_coreSep_stage1Clear`**: Directly on `G_W_thin`'s
   **thinned** boundaries `height2CapBoundary (G_W_thin k) i`, unconditionally produces for every
   `k : OG.κ` pairwise core-disjoint, **balanced (`discSelfInterSignSum = 0`)**, self-transverse,
   finite, triple-free caps inside `interior (N₀ k) ∩ OG.obstacleWExtᶜ`, avoiding
   `(G_W_thin k).stage1.thickening`, ALL foreign thinned bodies `(G_W_thin l).bodyCarrier` (`l ≠ k`),
   and ALL duals `(Q_thin.dual l).framing`.

## Part 2 — Conditional Frontier #4 & Unchanged Frozen `hP1B_v3` Bridges
Because **Gap 3 (`discSelfInterSignSum = 0`)** and **Gap 1 exterior-collar standardization** are
100% unconditionally discharged in `OAI_SwarmSep_Hybrid_Balance4D`, `V3BalancedCoreCaps_v2 Q_thin N_sep`,
literal `P1BHeight2CoreCapSeparationV3_v2`, and the **unchanged frozen `Poincare4DModern.Core.hP1B_v3`**
reduce strictly to balance-preserving *geometric* core separation:
- `swarm_hybrid_p1b_sep_thinBody` (direct wrapper over `thinBody_evenOdd_balancedAssembly` on `Q_thin`)
- `swarm_hybrid_hP1B_v3_of_thinBody_threePass` (`hP1B_v3_of_thinBody_v2` + `CrossShellThreePassBalancedSepHyp Q_thin`)
- `swarm_hybrid_hP1B_v3_of_thinBody_coreLevel` (`hP1B_v3_of_thinBody_v2` + `CrossShellEvenOnlyCoreSepHyp Q_thin`)
- `swarm_hybrid_hP1B_v3_of_thinBody_isolatedCrossings` (`hP1B_v3_of_thinBody_v2` + `CrossShellIsolatedMultiCrossings`)
- `swarm_hybrid_p1b_sep_v2_of_withinAndCrossSep` (literal `P1BHeight2CoreCapSeparationV3_v2` starting from
  our already-balanced single-grope families!)

## Part 3 — Honest Residual Formal Obstruction Bundle
- `hybrid_residual_obstructions_bundle`: explicitly pairs the two proved geometric obstructions
  explaining why unconditional geometric separation of arbitrary immersed caps on fixed height-2
  bodies remains open (`thinBody_thinnedBoundary_nativeExit_persists` +
  `hybrid_parallelOffset_selfDP_collision_obstruction`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff BigOperators

section HybridUnconditionalPush

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- Helper: run `exists_tripleFree_transverse_balanced_capFamily_4d` +
`swarm_crossShell_finiteCorePush_preserves_balance` on a finite batch of already-balanced original
caps inside any open room `U_room ⊆ OG.obstacleWExtᶜ`. -/
private theorem hybAsm_finiteBalancedCorePush_in_open
    {D_orig : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i)}
    (hD_body_self : ∀ k i, Disjoint ((D_orig k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W k).toEmbeddedCappedGrope4D.bodyCarrier)
    (hD_for : ∀ k i l, k ≠ l → Disjoint (range (D_orig k i).disc.framing)
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hD_sign : ∀ k i (x y : ClosedD2), x ≠ y → (D_orig k i).disc.core x = (D_orig k i).disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D (D_orig k i).disc)
        (discCoreMap4D (D_orig k i).disc) x.1 y.1 ≠ 0)
    (hD_fin : ∀ k i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (D_orig k i).disc.core p.1 = (D_orig k i).disc.core p.2}.Finite)
    (hD_bal : ∀ k i, discSelfInterSignSum P.orient (D_orig k i).disc = 0)
    (S : Set OG.κ) (hS_fin : S.Finite)
    (U_room : Set M) (hU_open : IsOpen U_room) (hU_K : Disjoint U_room OG.obstacleW)
    (hD_in_U : ∀ k ∈ S, ∀ i, range (D_orig k i).disc.framing ⊆ U_room) :
    let J := Σ k : S, Height2CapIndex (G_W k.1)
    ∃ F : ∀ j : J, SmoothCap4D (height2CapBoundary (G_W j.1.1) j.2),
      Pairwise (fun j j' => Disjoint (range (F j).disc.core) (range (F j').disc.core)) ∧
      (∀ j, range (F j).disc.framing ⊆ U_room) ∧
      (∀ j (u v : ClosedD2), u ≠ v → (F j).disc.core u = (F j).disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D (F j).disc)
          (discCoreMap4D (F j).disc) u.1 v.1 ≠ 0) ∧
      (∀ j, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (F j).disc.core p.1 = (F j).disc.core p.2}.Finite) ∧
      (∀ j (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (F j).disc.core x = (F j).disc.core y → (F j).disc.core x ≠ (F j).disc.core z) ∧
      (∀ j, discSelfInterSignSum P.orient (F j).disc = 0) := by
  classical
  let _ : Finite S := hS_fin.to_subtype
  let J := Σ k : S, Height2CapIndex (G_W k.1)
  let _ : Finite J := inferInstance
  let bJ : J → FramedDiskBoundary M OG.obstacleW := fun j => height2CapBoundary (G_W j.1.1) j.2
  let CJ : ∀ j : J, SmoothCap4D (bJ j) := fun j => D_orig j.1.1 j.2
  have hBdy : ∀ j₁ j₂ : J, j₁ ≠ j₂ → Disjoint (range (CJ j₁).disc.framing) (range (bJ j₂).map) := by
    intro j₁ j₂ hne
    by_cases hk : j₁.1 = j₂.1
    · rcases j₁ with ⟨k₁, i₁⟩; rcases j₂ with ⟨k₂, i₂⟩
      dsimp only at hk; subst hk
      have hi : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hb
      by_cases hp : (p.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp (hD_body_self k₁.1 i₁) ⟨p, hp, rfl⟩
          (height2CapBoundary_subset_body (G_W k₁.1) i₂ hb)
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
        let qa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Set.disjoint_left.mp (height2CapBoundaries_pairwise (G_W k₁.1) hi)
          ⟨qa, ((D_orig k₁.1 i₁).disc.agrees_boundary qa).symm⟩ hb
    · exact (hD_for j₁.1.1 j₁.2 j₂.1.1 (fun h => hk (Subtype.ext h))).mono_right
        (height2CapBoundary_subset_body (G_W j₂.1.1) j₂.2)
  obtain ⟨E, hE_rng, _hE_open, hE_sign, hE_fin, hE_no3, hE_balEq⟩ :=
    exists_tripleFree_transverse_balanced_capFamily_4d P.orient bJ CJ hBdy
      (fun j => hD_sign j.1.1 j.2) (fun j => hD_fin j.1.1 j.2)
  have hE_in_U : ∀ j : J, range (E j).disc.framing ⊆ U_room :=
    fun j => (hE_rng j).trans (hD_in_U j.1.1 j.1.2 j.2)
  have hE_bdy_core : ∀ j₁ j₂ : J, j₁ ≠ j₂ →
      Disjoint (range (E j₁).disc.core) (range (bJ j₂).map) :=
    fun j₁ j₂ hne => (hBdy j₁ j₂ hne).mono_left ((E j₁).disc.range_core_subset.trans (hE_rng j₁))
  have hSelfFin : ∀ j : J, {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      (E j).zeroSheetPush u = (E j).zeroSheetPush v}.Finite := fun j => by
    refine ((hE_fin j j).image fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2)).subset ?_
    rintro u ⟨hu, v, hv, hvu, hEq⟩
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩),
      ⟨fun h => hvu (congrArg (fun q : J × ClosedD2 => (q.2 : Euc2)) h).symm, ?_⟩, rfl⟩
    rw [← (E j).zeroSheetPush_eq_core ⟨u, hu⟩, ← (E j).zeroSheetPush_eq_core ⟨v, hv⟩]; exact hEq
  have hCrossFin : ∀ i j : J, i ≠ j → {u : Euc2 | u ∈ ClosedD2 ∧
      (E i).zeroSheetPush u ∈ range (E j).disc.core}.Finite := fun i j hij => by
    refine ((hE_fin i j).image fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2)).subset ?_
    rintro u ⟨hu, ⟨v, hvEq⟩⟩
    refine ⟨(⟨u, hu⟩, v), ⟨fun h => hij (congrArg Prod.fst h), ?_⟩, rfl⟩
    rw [← (E i).zeroSheetPush_eq_core ⟨u, hu⟩]; exact hvEq.symm
  have hSingle : ∀ i j : J, i ≠ j → ∀ u ∈ ClosedD2, (E i).zeroSheetPush u ∈ range (E j).disc.core →
      ∀ v ∈ ClosedD2, (E i).zeroSheetPush u = (E i).zeroSheetPush v → v = u := by
    intro i j hij u hu ⟨w, hwEq⟩ v hv hEq
    by_contra hvu
    exact hE_no3 i i j ⟨u, hu⟩ ⟨v, hv⟩ w
      (fun h => hvu (congrArg (fun q : J × ClosedD2 => (q.2 : Euc2)) h).symm)
      (fun h => hij (congrArg Prod.fst h))
      (fun h => hij (congrArg Prod.fst h))
      (by rw [← (E i).zeroSheetPush_eq_core, ← (E i).zeroSheetPush_eq_core]; exact hEq)
      (by rw [← (E i).zeroSheetPush_eq_core]; exact hwEq.symm)
  have hNoTriple : ∀ i j l : J, i ≠ j → i ≠ l → j ≠ l →
      Disjoint (range (E i).disc.core ∩ range (E j).disc.core) (range (E l).disc.core) := by
    intro i j l hij hil hjl
    rw [Set.disjoint_left]; rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩ ⟨z, hz⟩
    exact hE_no3 i j l x y z
      (fun h => hij (congrArg Prod.fst h))
      (fun h => hil (congrArg Prod.fst h))
      (fun h => hjl (congrArg Prod.fst h)) hy.symm hz.symm
  obtain ⟨F, _, hF_pw, hF_U, _, _, hF_sign, hF_fin, hF_nt, hF_bal⟩ :=
    swarm_crossShell_finiteCorePush_preserves_balance P.orient bJ E hU_open hU_K hE_in_U
      hE_bdy_core hSelfFin hCrossFin hSingle hNoTriple
      (fun j u v huv hEq => hE_sign j j u v (fun h => huv (congrArg Prod.snd h)) hEq)
      (fun j => (hE_fin j j).subset fun p hp => ⟨fun h => hp.1 (congrArg Prod.snd h), hp.2⟩)
      (fun j x y z h12 h13 h23 hEq => hE_no3 j j j x y z
        (fun h => h12 (congrArg Prod.snd h))
        (fun h => h13 (congrArg Prod.snd h))
        (fun h => h23 (congrArg Prod.snd h)) hEq)
      (fun j => (hE_balEq j).trans (hD_bal j.1.1 j.2))
  exact ⟨F, hF_pw, hF_U, hF_sign, hF_fin, hF_nt, hF_bal⟩

/-- **Unconditional Balanced Batched Cross-Grope Core Push-Down Inside `sepSurgeryOpen Q_thin`
(`hybrid_thinBody_batchedBalancedCorePush_in_surgeryOpen`)**:
Upgrades AGY #6's `thinBody_batchedCorePush_in_surgeryOpen` from unbalanced to **fully algebraically
balanced (`discSelfInterSignSum = 0`)**: on ANY finite cross-grope batch `S : Set OG.κ`, produces
pairwise core-disjoint, balanced, self-transverse, finite, self-triple-free smooth caps at the
original attaching boundaries whose entire full frames sit strictly inside
`⋃ k ∈ S, sepSurgeryOpen Q_thin k` (avoiding `OG.obstacleWExt`, ALL thinned bodies, and ALL duals)! -/
theorem hybrid_thinBody_batchedBalancedCorePush_in_surgeryOpen
    {G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin)
    (hThin_sub : ∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (D_orig : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i))
    (hOrig_open : ∀ k i, range (D_orig k i).disc.framing ⊆ sepSurgeryOpen Q_thin k)
    (hD_body_self : ∀ k i, Disjoint ((D_orig k i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W k).toEmbeddedCappedGrope4D.bodyCarrier)
    (hD_for : ∀ k i l, k ≠ l → Disjoint (range (D_orig k i).disc.framing)
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hD_sign : ∀ k i (x y : ClosedD2), x ≠ y → (D_orig k i).disc.core x = (D_orig k i).disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D (D_orig k i).disc)
        (discCoreMap4D (D_orig k i).disc) x.1 y.1 ≠ 0)
    (hD_fin : ∀ k i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (D_orig k i).disc.core p.1 = (D_orig k i).disc.core p.2}.Finite)
    (hD_bal : ∀ k i, discSelfInterSignSum P.orient (D_orig k i).disc = 0)
    (S : Set OG.κ) (hS_fin : S.Finite) :
    let J := Σ k : S, Height2CapIndex (G_W k.1)
    let U_S := ⋃ k ∈ S, sepSurgeryOpen Q_thin k
    ∃ F : ∀ j : J, SmoothCap4D (height2CapBoundary (G_W j.1.1) j.2),
      Pairwise (fun j j' => Disjoint (range (F j).disc.core) (range (F j').disc.core)) ∧
      (∀ j, range (F j).disc.framing ⊆ U_S) ∧
      (∀ j, Disjoint (range (F j).disc.framing) OG.obstacleWExt) ∧
      (∀ j l, Disjoint (range (F j).disc.framing) (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ j l, Disjoint (range (F j).disc.framing) (range (Q_thin.dual l).framing)) ∧
      (∀ j (u v : ClosedD2), u ≠ v → (F j).disc.core u = (F j).disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D (F j).disc)
          (discCoreMap4D (F j).disc) u.1 v.1 ≠ 0) ∧
      (∀ j, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (F j).disc.core p.1 = (F j).disc.core p.2}.Finite) ∧
      (∀ j (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (F j).disc.core x = (F j).disc.core y → (F j).disc.core x ≠ (F j).disc.core z) ∧
      (∀ j, discSelfInterSignSum P.orient (F j).disc = 0) := by
  let U_S : Set M := ⋃ k ∈ S, sepSurgeryOpen Q_thin k
  have hUS_open : IsOpen U_S :=
    isOpen_biUnion fun k _ => isOpen_sepSurgeryOpen Q_thin hThin_sub hNlf k
  have hUS_obs : Disjoint U_S OG.obstacleWExt :=
    disjoint_iUnion₂_left.mpr fun k _ => Set.disjoint_left.mpr fun _ hx hE => hx.1.2 hE
  have hUS_body : ∀ l, Disjoint U_S (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier := fun l =>
    disjoint_iUnion₂_left.mpr fun k _ => Set.disjoint_left.mpr fun _ hx hB =>
      hx.2 (Or.inl (mem_iUnion.mpr ⟨l, hB⟩))
  have hUS_dual : ∀ l, Disjoint U_S (range (Q_thin.dual l).framing) := fun l =>
    disjoint_iUnion₂_left.mpr fun k _ => Set.disjoint_left.mpr fun _ hx hD =>
      hx.2 (Or.inr (mem_iUnion.mpr ⟨l, hD⟩))
  obtain ⟨F, hPw, hFU, hSgn, hFin, hNt, hBal⟩ :=
    hybAsm_finiteBalancedCorePush_in_open hD_body_self hD_for hD_sign hD_fin hD_bal S hS_fin
      U_S hUS_open (hUS_obs.mono_right subset_union_left)
      (fun k hk i => (hOrig_open k i).trans (subset_biUnion_of_mem hk))
  exact ⟨F, hPw, hFU,
    fun j => hUS_obs.mono_left (hFU j),
    fun j l => (hUS_body l).mono_left (hFU j),
    fun j l => (hUS_dual l).mono_left (hFU j),
    hSgn, hFin, hNt, hBal⟩

/-- **Balanced Even-Round Window Core Push-Down (`hybrid_thinBody_evenWindow_balancedCorePush_in_surgeryOpen`)**:
End-to-end unconditional specialization from ANY V3 handoff `(G_W, Q)` (requiring NO pre-balanced
input!): builds `(G_W_thin, Q_thin, D_orig)` via `hybrid_thinBody_origCaps_balanced_in_surgeryOpen`
and separates every finite `sepEvenRoundLabels OG q` overlap window with exact `discSelfInterSignSum = 0`! -/
theorem hybrid_thinBody_evenWindow_balancedCorePush_in_surgeryOpen
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hCapBody_cross : ∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (hNlf : LocallyFinite N₀) :
    ∃ (G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin),
      (∀ k, Q_thin.dual k = Q.dual k) ∧
      ∀ q : ℕ,
        let S := sepEvenRoundLabels OG q
        let J := Σ k : S, Height2CapIndex (G_W k.1)
        let U_S := ⋃ k ∈ S, sepSurgeryOpen Q_thin k
        ∃ F : ∀ j : J, SmoothCap4D (height2CapBoundary (G_W j.1.1) j.2),
          Pairwise (fun j j' => Disjoint (range (F j).disc.core) (range (F j').disc.core)) ∧
          (∀ j, range (F j).disc.framing ⊆ U_S) ∧
          (∀ j, Disjoint (range (F j).disc.framing) OG.obstacleWExt) ∧
          (∀ j l, Disjoint (range (F j).disc.framing) (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
          (∀ j l, Disjoint (range (F j).disc.framing) (range (Q_thin.dual l).framing)) ∧
          (∀ j (u v : ClosedD2), u ≠ v → (F j).disc.core u = (F j).disc.core v →
            manifoldTransverseSign4D P.orient (discCoreMap4D (F j).disc)
              (discCoreMap4D (F j).disc) u.1 v.1 ≠ 0) ∧
          (∀ j, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (F j).disc.core p.1 = (F j).disc.core p.2}.Finite) ∧
          (∀ j (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
            (F j).disc.core x = (F j).disc.core y → (F j).disc.core x ≠ (F j).disc.core z) ∧
          (∀ j, discSelfInterSignSum P.orient (F j).disc = 0) := by
  obtain ⟨G_W_thin, Q_thin, D_orig, hT_sub, _, _, _, _, hT_dual, hOrig_open, _, _,
      hD_body, hD_for, hD_sign, hD_fin, _, hD_bal⟩ :=
    hybrid_thinBody_origCaps_balanced_in_surgeryOpen Q hN₀_disj hN₀_small hGW_sub hGW_int
      hN₀_outer hN₀_other hBody_pw hCapBody_cross hInner_GW hNlf
  refine ⟨G_W_thin, Q_thin, hT_dual, fun q =>
    hybrid_thinBody_batchedBalancedCorePush_in_surgeryOpen Q_thin hT_sub hNlf D_orig hOrig_open
      (fun k i => hD_body k i k) hD_for
      (fun k i x y hxy hEq => hD_sign k i i x y (fun h => hxy (congrArg Prod.snd h)) hEq)
      (fun k i => (hD_fin k i i).subset fun p hp => ⟨fun h => hp.1 (congrArg Prod.snd h), hp.2⟩)
      hD_bal (sepEvenRoundLabels OG q) (sepEvenRoundLabels_finite hGW_sub hNlf q)⟩

/-- **UNCONDITIONAL Global Infinite-Family Same-Parity Balanced Core Separation on `b_orig`
(`hybrid_thinBody_globalSameParity_origCaps_balancedSep`)**:
Given ANY V3 handoff `(G_W, Q)` and either shell parity `par : Fin 2` (`0` = all even shells `2q`,
`1` = all odd shells `2q + 1`), simultaneously across **ALL infinitely many `k` with
`sepGropeShell OG k % 2 = par.1`**, produces original-boundary caps `F k i` that are:
- **globally pairwise core-disjoint** across all infinitely many same-parity labels and all indices,
- **globally algebraically balanced** (`∀ k i, discSelfInterSignSum P.orient (F k i).disc = 0`),
- **self-transverse, finite, and self-triple-free**,
- **full-frame contained in `sepSurgeryOpen Q_thin k`** (including attaching boundaries `{‖u‖ = 1}`!),
- **100% disjoint from `OG.obstacleWExt`, ALL thinned bodies `(G_W_thin l).bodyCarrier`, and ALL
  dual framings `(Q_thin.dual l).framing`**! -/
theorem hybrid_thinBody_globalSameParity_origCaps_balancedSep
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hCapBody_cross : ∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (hNlf : LocallyFinite N₀) :
    ∃ (G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin),
      (∀ k, Q_thin.dual k = Q.dual k) ∧
      ∀ par : Fin 2,
        let K_par := {k : OG.κ // sepGropeShell OG k % 2 = par.1}
        ∃ F : ∀ k : K_par, ∀ i : Height2CapIndex (G_W k.1), SmoothCap4D (height2CapBoundary (G_W k.1) i),
          Pairwise (fun j j' : Σ k : K_par, Height2CapIndex (G_W k.1) =>
            Disjoint (range (F j.1 j.2).disc.core) (range (F j'.1 j'.2).disc.core)) ∧
          (∀ k i, range (F k i).disc.framing ⊆ sepSurgeryOpen Q_thin k.1) ∧
          (∀ k i, Disjoint (range (F k i).disc.framing) OG.obstacleWExt) ∧
          (∀ k i l, Disjoint (range (F k i).disc.framing) (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
          (∀ k i l, Disjoint (range (F k i).disc.framing) (range (Q_thin.dual l).framing)) ∧
          (∀ k i (u v : ClosedD2), u ≠ v → (F k i).disc.core u = (F k i).disc.core v →
            manifoldTransverseSign4D P.orient (discCoreMap4D (F k i).disc)
              (discCoreMap4D (F k i).disc) u.1 v.1 ≠ 0) ∧
          (∀ k i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (F k i).disc.core p.1 = (F k i).disc.core p.2}.Finite) ∧
          (∀ k i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
            (F k i).disc.core x = (F k i).disc.core y → (F k i).disc.core x ≠ (F k i).disc.core z) ∧
          (∀ k i, discSelfInterSignSum P.orient (F k i).disc = 0) := by
  classical
  obtain ⟨G_W_thin, Q_thin, D_orig, hT_sub, _, _, _, _, hT_dual, hOrig_open, hOrig_int, _,
      hD_body, hD_for, hD_sign, hD_fin, _, hD_bal⟩ :=
    hybrid_thinBody_origCaps_balanced_in_surgeryOpen Q hN₀_disj hN₀_small hGW_sub hGW_int
      hN₀_outer hN₀_other hBody_pw hCapBody_cross hInner_GW hNlf
  -- Note `sepSurgeryOpen Q_thin k` depends on `k` ONLY through `sepGropeShell OG k`!
  have hSurg_eq : ∀ {k₁ k₂ : OG.κ}, sepGropeShell OG k₁ = sepGropeShell OG k₂ →
      sepSurgeryOpen Q_thin k₁ = sepSurgeryOpen Q_thin k₂ := fun h => by
    unfold sepSurgeryOpen; rw [h]
  -- Independent finite shell push inside `W m := ⋃_{shell k = m} (interior (N₀ k) ∩ sepSurgeryOpen Q_thin k)`!
  let S_fib (m : ℕ) : Set OG.κ := {k : OG.κ | sepGropeShell OG k = m}
  let W_fib (m : ℕ) : Set M := ⋃ k ∈ S_fib m, (interior (N₀ k) ∩ sepSurgeryOpen Q_thin k)
  have hW_disj : ∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ → m₁ % 2 = m₂ % 2 → Disjoint (W_fib m₁) (W_fib m₂) := by
    intro m₁ m₂ hne hpar
    rw [Set.disjoint_left]
    rintro y hy1 hy2
    rcases mem_iUnion₂.mp hy1 with ⟨k₁, hk1, hy1N, _⟩
    rcases mem_iUnion₂.mp hy2 with ⟨k₂, hk2, hy2N, _⟩
    have hdiff := shellIdx_diff_le_one_of_inter (hN₀_small k₁) (hN₀_small k₂)
      (hGW_sub k₁ (sepGropeAnchor_mem_carrier G_W k₁))
      (hGW_sub k₂ (sepGropeAnchor_mem_carrier G_W k₂))
      (interior_subset hy1N) (interior_subset hy2N)
    change sepGropeShell OG k₁ ≤ sepGropeShell OG k₂ + 1 ∧
      sepGropeShell OG k₂ ≤ sepGropeShell OG k₁ + 1 at hdiff
    have h1 : sepGropeShell OG k₁ = m₁ := hk1
    have h2 : sepGropeShell OG k₂ = m₂ := hk2
    omega
  have hShell : ∀ m : ℕ,
      ∃ Fm : ∀ j : Σ k : S_fib m, Height2CapIndex (G_W k.1),
          SmoothCap4D (height2CapBoundary (G_W j.1.1) j.2),
        Pairwise (fun j j' => Disjoint (range (Fm j).disc.core) (range (Fm j').disc.core)) ∧
        (∀ j, range (Fm j).disc.framing ⊆ W_fib m) ∧
        (∀ j (u v : ClosedD2), u ≠ v → (Fm j).disc.core u = (Fm j).disc.core v →
          manifoldTransverseSign4D P.orient (discCoreMap4D (Fm j).disc)
            (discCoreMap4D (Fm j).disc) u.1 v.1 ≠ 0) ∧
        (∀ j, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Fm j).disc.core p.1 = (Fm j).disc.core p.2}.Finite) ∧
        (∀ j (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
          (Fm j).disc.core x = (Fm j).disc.core y → (Fm j).disc.core x ≠ (Fm j).disc.core z) ∧
        (∀ j, discSelfInterSignSum P.orient (Fm j).disc = 0) := fun m => by
    have hWm_open : IsOpen (W_fib m) :=
      isOpen_biUnion fun k _ => isOpen_interior.inter (isOpen_sepSurgeryOpen Q_thin hT_sub hNlf k)
    have hWm_K : Disjoint (W_fib m) OG.obstacleW :=
      disjoint_iUnion₂_left.mpr fun k _ =>
        Set.disjoint_left.mpr fun _ hx hK => hx.2.1.2 (Or.inl hK)
    exact hybAsm_finiteBalancedCorePush_in_open (fun k i => hD_body k i k) hD_for
      (fun k i x y hxy hEq => hD_sign k i i x y (fun h => hxy (congrArg Prod.snd h)) hEq)
      (fun k i => (hD_fin k i i).subset fun p hp => ⟨fun h => hp.1 (congrArg Prod.snd h), hp.2⟩)
      hD_bal (S_fib m) (sepGropeShell_fiber_finite hGW_sub hNlf m) (W_fib m)
      hWm_open hWm_K (fun k hk i x hx =>
        mem_biUnion hk ⟨hOrig_int k i hx, hOrig_open k i hx⟩)
  choose Fm hFm_pw hFm_W hFm_sign hFm_fin hFm_nt hFm_bal using hShell
  refine ⟨G_W_thin, Q_thin, hT_dual, fun par => ?_⟩
  let F : ∀ k : {k : OG.κ // sepGropeShell OG k % 2 = par.1},
      ∀ i : Height2CapIndex (G_W k.1), SmoothCap4D (height2CapBoundary (G_W k.1) i) :=
    fun k i => Fm (sepGropeShell OG k.1) ⟨⟨k.1, rfl⟩, i⟩
  have hF_surg : ∀ k i, range (F k i).disc.framing ⊆ sepSurgeryOpen Q_thin k.1 := by
    intro k i x hx
    rcases mem_iUnion₂.mp (hFm_W (sepGropeShell OG k.1) ⟨⟨k.1, rfl⟩, i⟩ hx) with ⟨l, hl, _, hxS⟩
    rwa [hSurg_eq hl] at hxS
  refine ⟨F, ?_, hF_surg,
    fun k i => Set.disjoint_left.mpr fun _ hx hE => (hF_surg k i hx).1.2 hE,
    fun k i l => Set.disjoint_left.mpr fun _ hx hB => (hF_surg k i hx).2 (Or.inl (mem_iUnion.mpr ⟨l, hB⟩)),
    fun k i l => Set.disjoint_left.mpr fun _ hx hD => (hF_surg k i hx).2 (Or.inr (mem_iUnion.mpr ⟨l, hD⟩)),
    fun k i => hFm_sign (sepGropeShell OG k.1) ⟨⟨k.1, rfl⟩, i⟩,
    fun k i => hFm_fin (sepGropeShell OG k.1) ⟨⟨k.1, rfl⟩, i⟩,
    fun k i => hFm_nt (sepGropeShell OG k.1) ⟨⟨k.1, rfl⟩, i⟩,
    fun k i => hFm_bal (sepGropeShell OG k.1) ⟨⟨k.1, rfl⟩, i⟩⟩
  intro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne
  by_cases hm : sepGropeShell OG k₁.1 = sepGropeShell OG k₂.1
  · have hcast : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (a : S_fib m₁) (b : S_fib m₂)
        (ia : Height2CapIndex (G_W a.1)) (ib : Height2CapIndex (G_W b.1)),
        (⟨a.1, ia⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨b.1, ib⟩ →
        Disjoint (range (Fm m₁ ⟨a, ia⟩).disc.core) (range (Fm m₂ ⟨b, ib⟩).disc.core) := by
      rintro m₁ _ rfl a b ia ib hab
      exact hFm_pw m₁ fun heq => hab (by
        cases heq; rfl)
    exact hcast _ _ hm ⟨k₁.1, rfl⟩ ⟨k₂.1, rfl⟩ i₁ i₂ fun h => hne (by
      rcases k₁ with ⟨x₁, hx1⟩; rcases k₂ with ⟨x₂, hx2⟩
      cases h; rfl)
  · exact (hW_disj hm (k₁.2.trans k₂.2.symm)).mono
      ((F k₁ i₁).disc.range_core_subset.trans (hFm_W _ _))
      ((F k₂ i₂).disc.range_core_subset.trans (hFm_W _ _))

/-- **Unconditional Single-Grope Balanced + Pairwise Core-Separated Caps on `G_W_thin` (Stage-1 Clear)
(`hybrid_thinBody_singleGrope_balanced_coreSep_stage1Clear`)**:
Directly on the **thinned** attaching boundaries `height2CapBoundary (G_W_thin k) i`, every
grope `k : OG.κ` unconditionally admits a pairwise core-disjoint, algebraically balanced
(`discSelfInterSignSum = 0`), self-transverse, finite, self-triple-free cap family inside
`interior (N₀ k) ∩ OG.obstacleWExtᶜ`, disjoint from `(G_W_thin k).stage1.thickening`, ALL foreign
thinned bodies `(G_W_thin l).bodyCarrier` (`l ≠ k`), and ALL dual framings `(Q_thin.dual l).framing`! -/
theorem hybrid_thinBody_singleGrope_balanced_coreSep_stage1Clear
    {G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hThin_sub : ∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hThin_int : ∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hThin_body_pw : Pairwise (fun k l => Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hThin_capBody : ∀ k l, k ≠ l → Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.capsCarrier
      (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hNlf : LocallyFinite N₀) (k : OG.κ) :
    ∃ E : ∀ i : Height2CapIndex (G_W_thin k), SmoothCap4D (height2CapBoundary (G_W_thin k) i),
      Pairwise (fun i i' => Disjoint (range (E i).disc.core) (range (E i').disc.core)) ∧
      (∀ i, range (E i).disc.framing ⊆ N₀ k) ∧
      (∀ i, (E i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)) ∧
      (∀ i, (E i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ) ∧
      (∀ i, Disjoint (range (E i).disc.framing) (G_W_thin k).stage1.toThickened.thickening) ∧
      (∀ i l, k ≠ l → Disjoint (range (E i).disc.framing) (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ i l, Disjoint (range (E i).disc.framing) (range (Q_thin.dual l).framing)) ∧
      (∀ i (u v : ClosedD2), u ≠ v → (E i).disc.core u = (E i).disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D (E i).disc) (discCoreMap4D (E i).disc) u.1 v.1 ≠ 0) ∧
      (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (E i).disc.core p.1 = (E i).disc.core p.2}.Finite) ∧
      (∀ i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (E i).disc.core x = (E i).disc.core y → (E i).disc.core x ≠ (E i).disc.core z) ∧
      (∀ i, discSelfInterSignSum P.orient (E i).disc = 0) := by
  let Cg := Classical.choice (Q_thin.exists_preparedTransverseCaps
    hN₀_disj hN₀_outer hN₀_other hThin_sub hThin_int hThin_capBody hNlf k)
  let Ct := Classical.choice Cg.exists_preparedTripleFreeCaps
  exact exists_v3_singleGrope_balanced_and_localCoreSeparated_4d Q_thin hN₀_disj hN₀_outer
    hN₀_other hThin_sub hThin_int hThin_body_pw hNlf k Cg Ct

end HybridUnconditionalPush

/-! ## Part 2 — Exact Conditional Bridges to `V3BalancedCoreCaps_v2`, `P1BHeight2CoreCapSeparationV3_v2`, and Frozen `hP1B_v3` -/

section HybridFrozenBridges

/-- **Hybrid Within-Grope Balance-Preserving Geometric Core Separation Obligation**:
Given a single grope `G_W k` whose Stage-2 caps `D i` have **ALREADY been unconditionally balanced**
(`∀ i, discSelfInterSignSum = 0`, body-clear, dual-clear, obstacle-clear, jointly transverse,
finite, triple-free inside `altBdySingleGropeRoom Q k`), separate `D i` from `D j` (`i ≠ j`)
inside `altBdySingleGropeRoom Q k` while keeping Stage-2 open-base body clearance and
`discSelfInterSignSum = 0`! -/
def HybridWithinGropeGeomSepHyp : Prop :=
  ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    (D : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i)),
    (∀ i, range (D i).disc.framing ⊆ altBdySingleGropeRoom Q k) →
    (∀ i l, Disjoint ((D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) →
    (∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) → (D i).disc.core x = (D j).disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D (D i).disc) (discCoreMap4D (D j).disc) x.1 y.1 ≠ 0) →
    (∀ i j, {p : ClosedD2 × ClosedD2 | (i, p.1) ≠ (j, p.2) ∧
      (D i).disc.core p.1 = (D j).disc.core p.2}.Finite) →
    (∀ i j l (x y z : ClosedD2), (i, x) ≠ (j, y) → (i, x) ≠ (l, z) → (j, y) ≠ (l, z) →
      (D i).disc.core x = (D j).disc.core y → (D i).disc.core x ≠ (D l).disc.core z) →
    (∀ i, discSelfInterSignSum P.orient (D i).disc = 0) →
    ∃ E : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i),
      (∀ i, range (E i).disc.framing ⊆ altBdySingleGropeRoom Q k) ∧
      (∀ i, Disjoint ((E i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W k).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Pairwise (fun i i' => Disjoint (range (E i).disc.core) (range (E i').disc.core)) ∧
      (∀ i (u v : ClosedD2), u ≠ v → (E i).disc.core u = (E i).disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D (E i).disc) (discCoreMap4D (E i).disc) u.1 v.1 ≠ 0) ∧
      (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (E i).disc.core p.1 = (E i).disc.core p.2}.Finite) ∧
      (∀ i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (E i).disc.core x = (E i).disc.core y → (E i).disc.core x ≠ (E i).disc.core z) ∧
      (∀ i, discSelfInterSignSum P.orient (E i).disc = 0)

/-- Package `hybrid_thinBody_allCaps_balanced_jointGeneric_ST` + `HybridWithinGropeGeomSepHyp`
directly into `∀ k, Nonempty (SwarmSepSingleGropeBalancedCaps Q_thin k)`. -/
theorem swarm_hybrid_singleGropeBalancedCaps_of_geomSep
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hCapBody : ∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hNlf : LocallyFinite N₀)
    (hWithin : HybridWithinGropeGeomSepHyp) :
    ∀ k, Nonempty (SwarmSepSingleGropeBalancedCaps Q k) := by
  classical
  obtain ⟨D, hRoom, _, _, _, _, hBody, _, _, hSign, hFin, hNt, hBal⟩ :=
    hybrid_thinBody_allCaps_balanced_jointGeneric_ST Q hN₀_disj hN₀_small hN₀_outer hN₀_other
      hGW_sub hGW_int hBody_pw hCapBody hNlf
  intro k
  exact exists_swarmSepSingleGropeBalancedCaps_of_withinBodyClearSep_4d Q hBody_pw k
    (hWithin Q k (D k) (hRoom k) (hBody k) (hSign k) (hFin k) (hNt k) (hBal k))

/-- **Literal Frontier #4 (`P1BHeight2CoreCapSeparationV3_v2`) via Hybrid Balancing + Geometric Sep
(`swarm_hybrid_p1b_sep_v2_of_withinAndCrossSep`)**:
Discharges Gap 3 (`discSelfInterSignSum = 0`) and exterior-collar standardization unconditionally,
reducing literal `P1BHeight2CoreCapSeparationV3_v2` strictly to pure balance-preserving within-grope
and three-pass cross-shell geometric core separation! -/
theorem swarm_hybrid_p1b_sep_v2_of_withinAndCrossSep
    (hWithin : HybridWithinGropeGeomSepHyp)
    (hCross : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q : P1BGeometricHandoffV3 OG N₀ G_W),
      CrossShellThreePassBalancedSepHyp Q) :
    P1BHeight2CoreCapSeparationV3_v2 := by
  intro M _ _ _ _ r δ_geom δ_out η_fill K ι P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int
    hN₀_outer hN₀_other hBody_pw hCapBody hInner_GW Q hNlf _Cgen _Ctf _Ncopy _ _ _
  let B k := Classical.choice (swarm_hybrid_singleGropeBalancedCaps_of_geomSep Q
    hN₀_disj hN₀_small hN₀_outer hN₀_other hGW_sub hGW_int hBody_pw hCapBody hNlf hWithin k)
  exact ⟨sepEnlargedNhd OG N₀ G_W,
    swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope Q hN₀_disj hN₀_small hGW_sub
      hN₀_outer hN₀_other hBody_pw hInner_GW hNlf B (hCross OG N₀ G_W Q)⟩

/-- **ThinBody Hybrid Route → `V3BalancedCoreCaps_v2 Q_thin (sepEnlargedNhd OG N₀ G_W_thin)`
(`swarm_hybrid_p1b_sep_thinBody`)**:
Composes `hybrid_thinBody_allCaps_balanced_jointGeneric_ST` + `HybridWithinGropeGeomSepHyp` +
`CrossShellThreePassBalancedSepHyp Q_thin` on the radially thinned handoff `(G_W_thin, Q_thin)`. -/
theorem swarm_hybrid_p1b_sep_thinBody
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hThin_sub : ∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hThin_int : ∀ k, (G_W_thin k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hThin_body_pw : Pairwise (fun k l => Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hThin_capBody : ∀ k l, k ≠ l → Disjoint (G_W_thin k).toEmbeddedCappedGrope4D.capsCarrier
      (G_W_thin l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hThin_inner : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W_thin k).stage1.toThickened.intSet)
    (hNlf : LocallyFinite N₀)
    (hWithin : HybridWithinGropeGeomSepHyp)
    (hCross : CrossShellThreePassBalancedSepHyp Q_thin) :
    Nonempty (V3BalancedCoreCaps_v2 Q_thin (sepEnlargedNhd OG N₀ G_W_thin)) := by
  let B k := Classical.choice (swarm_hybrid_singleGropeBalancedCaps_of_geomSep Q_thin
    hN₀_disj hN₀_small hN₀_outer hN₀_other hThin_sub hThin_int hThin_body_pw hThin_capBody hNlf hWithin k)
  exact swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope Q_thin hN₀_disj hN₀_small hThin_sub
    hN₀_outer hN₀_other hThin_body_pw hThin_inner hNlf B hCross

/-- **ThinBody Hybrid Three-Pass Route → Unchanged Frozen `Poincare4DModern.Core.hP1B_v3`
(`swarm_hybrid_hP1B_v3_of_thinBody_threePass`)**:
Feeds `swarm_hybrid_p1b_sep_thinBody` directly into AGY #6's gated `hP1B_v3_of_thinBody_v2` +
unchanged `P1BSeparatedGeometricTowerAssemblyV3_v2` → exact unchanged frozen `hP1B_v3`! -/
theorem swarm_hybrid_hP1B_v3_of_thinBody_threePass
    (hWithin : HybridWithinGropeGeomSepHyp)
    (hCross : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin),
      CrossShellThreePassBalancedSepHyp Q_thin)
    (hAssembly : P1BSeparatedGeometricTowerAssemblyV3_v2) : hP1B_v3 :=
  hP1B_v3_of_thinBody_v2
    (fun OG N₀ hN₀_disj hN₀_small _G_W _ _ hN₀_outer hN₀_other _ _ _Q hNlf _Cgen
        G_W_thin Q_thin hThin_sub hThin_int hThin_body_pw hThin_capBody hThin_inner _ _ =>
      ⟨sepEnlargedNhd OG N₀ G_W_thin,
        swarm_hybrid_p1b_sep_thinBody Q_thin hN₀_disj hN₀_small hN₀_outer hN₀_other
          hThin_sub hThin_int hThin_body_pw hThin_capBody hThin_inner hNlf
          hWithin (hCross OG N₀ G_W_thin Q_thin)⟩)
    hAssembly

/-- **ThinBody Hybrid Two-Round Core-Level Route → Unchanged Frozen `Poincare4DModern.Core.hP1B_v3`
(`swarm_hybrid_hP1B_v3_of_thinBody_coreLevel`)**:
Two-round core-level even-only variant (`CrossShellEvenOnlyCoreSepHyp Q_thin`) feeding
`hP1B_v3_of_thinBody_v2` with automatic exterior collar standardization and `ProperThin4D`. -/
theorem swarm_hybrid_hP1B_v3_of_thinBody_coreLevel
    (hWithin : HybridWithinGropeGeomSepHyp)
    (hCore : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin),
      CrossShellEvenOnlyCoreSepHyp Q_thin)
    (hAssembly : P1BSeparatedGeometricTowerAssemblyV3_v2) : hP1B_v3 :=
  hP1B_v3_of_thinBody_v2
    (fun OG N₀ hN₀_disj hN₀_small _G_W _ _ hN₀_outer hN₀_other _ _ _Q hNlf _Cgen
        G_W_thin Q_thin hThin_sub hThin_int hThin_body_pw hThin_capBody hThin_inner _ _ =>
      let B k := Classical.choice (swarm_hybrid_singleGropeBalancedCaps_of_geomSep Q_thin
        hN₀_disj hN₀_small hN₀_outer hN₀_other hThin_sub hThin_int hThin_body_pw hThin_capBody
        hNlf hWithin k)
      ⟨sepEnlargedNhd OG N₀ G_W_thin,
        swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope_coreLevel Q_thin hN₀_disj hN₀_small
          hThin_sub hThin_int hN₀_outer hN₀_other hThin_body_pw hThin_inner hNlf B
          (hCore OG N₀ G_W_thin Q_thin)⟩)
    hAssembly

/-- **ThinBody Hybrid Isolated Multi-Crossing Route → Unchanged Frozen `Poincare4DModern.Core.hP1B_v3`
(`swarm_hybrid_hP1B_v3_of_thinBody_isolatedCrossings`)**:
When a thinned family supplies balanced single-grope caps with isolated arbitrary-multiplicity
transverse cross-grope crossings (`CrossShellIsolatedMultiCrossings`) and clean dual contraction
oracles (`CrossShellCleanDualOracle`), resolves ALL infinitely many `r`-shells simultaneously and
feeds directly into `hP1B_v3_of_thinBody_v2` → unchanged frozen `hP1B_v3`! -/
theorem swarm_hybrid_hP1B_v3_of_thinBody_isolatedCrossings
    (hIso : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin),
      ∃ (B : ∀ k, SwarmSepSingleGropeBalancedCaps Q_thin k)
        (X : CrossShellIsolatedMultiCrossings Q_thin B),
        ∀ d (hd : X.isCross d) (W : Set M),
          IsOpen W →
          ((B (X.target d hd).1).cap (X.target d hd).2).disc.core ''
            {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ⊆ W →
          ∀ Z : Set M, IsClosed Z →
            Disjoint Z (range (height2CapBoundary (G_W_thin (X.target d hd).1) (X.target d hd).2).map) →
            CrossShellCleanDualOracle P.orient ((B (X.target d hd).1).cap (X.target d hd).2) W Z)
    (hAssembly : P1BSeparatedGeometricTowerAssemblyV3_v2) : hP1B_v3 :=
  hP1B_v3_of_thinBody_v2
    (fun OG N₀ hN₀_disj hN₀_small _G_W _ _ hN₀_outer hN₀_other _ _ _Q hNlf _Cgen
        G_W_thin Q_thin hThin_sub _ hThin_body_pw _ hThin_inner _ _ =>
      let ⟨B, X, hOracle⟩ := hIso OG N₀ G_W_thin Q_thin
      ⟨sepEnlargedNhd OG N₀ G_W_thin,
        swarm_crossShell_v3BalancedCoreCaps_v2_of_isolatedCrossings Q_thin hN₀_disj hN₀_small
          hThin_sub hN₀_outer hN₀_other hThin_body_pw hThin_inner hNlf B X hOracle⟩)
    hAssembly

end HybridFrozenBridges

/-! ## Part 3 — Honest Residual Formal Obstruction Bundle -/

section HybridObstructions

/-- **Formal Bundle of the Two Remaining Geometric Obstructions (`hybrid_residual_obstructions_bundle`)**:
1. **Gap 1 residual (`thinBody_thinnedBoundary_nativeExit_persists`)**: Any preconnected normal-chart
   path crossing a *thinned* attaching circle `‖u‖ = 1` with `‖v‖ ≤ 1` hits `(G_W_thin l).bodyCarrier`
   and cannot stay inside `sepSurgeryOpen Q_thin k`.
2. **Gap 2 residual (`hybrid_parallelOffset_selfDP_collision_obstruction`)**: Whenever an immersed
   cap `D` carries at least one transverse self-double-point, EVERY sufficiently small normal pushoff
   `discOffsetCore4D D.disc w` (`‖w‖ < ε`) intersects `range D.disc.core` — blocking naive dual-cap
   parallel tubing from achieving geometric disjointness against non-embedded dual caps `D_dual`. -/
theorem hybrid_residual_obstructions_bundle
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin)
    (Cgen_thin : ∀ k, V3PreparedTransverseCaps Q_thin k) :
    (∀ (k l : OG.κ) (i : Height2CapIndex (G_W_thin l)) (L : Set Euc4),
      IsPreconnected L →
      (∃ z ∈ L, ‖(euc4ToEuc2Prod z).1‖ < 1) →
      (∃ z ∈ L, 1 < ‖(euc4ToEuc2Prod z).1‖) →
      (∀ z ∈ L, ‖(euc4ToEuc2Prod z).2‖ ≤ 1) →
      ¬ ((Cgen_thin l).cap i).disc.extMap '' L ⊆ sepSurgeryOpen Q_thin k) ∧
    (∀ {K₀ : Set M} {b : FramedDiskBoundary M K₀} (D : SmoothCap4D b),
      (∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
        ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1) →
      (∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0) →
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite →
      (∃ a c : ClosedD2, a ≠ c ∧ D.disc.core a = D.disc.core c) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ w : Euc2, ‖w‖ < ε →
        ¬ Disjoint (discOffsetCore4D D.disc w '' ClosedD2) (range D.disc.core)) :=
  ⟨fun k l i L hL hIn hOut hNorm =>
      thinBody_thinnedBoundary_nativeExit_persists Q_thin Cgen_thin k l i L hL hIn hOut hNorm,
   fun D hint htr hfin hdp =>
      hybrid_parallelOffset_selfDP_collision_obstruction P.orient D hint htr hfin hdp⟩

end HybridObstructions

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.hybrid_thinBody_batchedBalancedCorePush_in_surgeryOpen
#print axioms Poincare4DModern.Core.hybrid_thinBody_evenWindow_balancedCorePush_in_surgeryOpen
#print axioms Poincare4DModern.Core.hybrid_thinBody_globalSameParity_origCaps_balancedSep
#print axioms Poincare4DModern.Core.hybrid_thinBody_singleGrope_balanced_coreSep_stage1Clear
#print axioms Poincare4DModern.Core.swarm_hybrid_singleGropeBalancedCaps_of_geomSep
#print axioms Poincare4DModern.Core.swarm_hybrid_p1b_sep_v2_of_withinAndCrossSep
#print axioms Poincare4DModern.Core.swarm_hybrid_p1b_sep_thinBody
#print axioms Poincare4DModern.Core.swarm_hybrid_hP1B_v3_of_thinBody_threePass
#print axioms Poincare4DModern.Core.swarm_hybrid_hP1B_v3_of_thinBody_coreLevel
#print axioms Poincare4DModern.Core.swarm_hybrid_hP1B_v3_of_thinBody_isolatedCrossings
#print axioms Poincare4DModern.Core.hybrid_residual_obstructions_bundle
