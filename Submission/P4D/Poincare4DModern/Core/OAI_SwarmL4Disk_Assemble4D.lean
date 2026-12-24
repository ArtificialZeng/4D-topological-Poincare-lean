import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_PushDownAndKinks4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ShellBatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Level-4 Outlet Disks — Module 3: Cross-Index Separation & Frontier #5 Route (b) Assembly

Building on Modules 1–2 (`OAI_SwarmL4Disk_SmoothApprox4D`, `OAI_SwarmL4Disk_PushDownAndKinks4D`,
both 0 `sorry`) and the compiled `OAI_SwarmTower_RouteB4D` / `OAI_SwarmSep_ProperThin4D` /
`OAI_SwarmSep_ShellBatch4D` / `ControlRadiusArithmetic` engines, this module proves:

1. **Single-Index `SwarmRouteBLocalPreparation` Builder (`l4Disk_build_localPreparation_of_preCaps`)**:
   From a 3-level collared tower base (`SwarmL4ThreeLevelBase`, Item 1) and unbalanced, regular,
   self-transverse, triple-free, pairwise open-core-disjoint pre-outlet caps carrying the exact
   4D relative Euler/kink angle lift (`e + 2 s_D k = 0`), automatically constructs:
   - separated model outlet rooms `U_mod` (`l4Disk_separated_modelRooms_of_outletDisks`),
   - separated manifold outlet rooms `V_t ⊆ A` (`exists_separated_open_nbhds_of_closure_disjoint_A8`),
   - simultaneous `±1` kink-balanced + Gram–Schmidt/arctan collar-blended literal
     `SwarmLevel4OutletDisk`s (`l4Disk_kinkBalanced_outletDisk_of_twistedAngleLift`) whose open
     interiors stay inside `V_t` (using `open_disj_bdy`), and
   - a literal `SwarmRouteBLocalPreparation orient b oldInner A Obs`!
2. **Control-Radius Chain Arithmetic & Locally Finite Controlled Open Rooms**:
   - `l4Disk_controlRadius_chain_bounds`: proves every scale inequality in the Frontier #5 V2 chain.
   - `l4Disk_locallyFinite_of_controlled_meeting`: propagates `LocallyFinite` from any anchored
     locally finite family (`N_sep` / `N₀`) via `locallyFinite_of_proper_r_proximity`.
   - `l4Disk_disjoint_controlled_openRooms_of_preCarriers`: upgrades pairwise-disjoint `ε_T`-controlled
     compact pre-carriers inside open ambient rooms `A₀ k ⊆ N₀ k ∪ Obsᶜ` into pairwise-disjoint,
     `ε_int`-controlled, locally finite open rooms `Ω k ⊆ A₀ k ⊆ N₀ k ∪ Obsᶜ` via
     `ControlRadiusArithmetic.exists_disjoint_controlled_compact_nbhds`.
3. **Cross-Index Proper Thinning & Pairwise-Disjoint Carrier Separation**:
   - `l4Disk_properThin_level4_cap`: thins any Level-4 cap into an arbitrary open room `V` preserving
     core map, double points, transversality, triple-freeness, `discSelfInterSignSum`, and outer
     collar framing (`OAI_SwarmSep_ProperThin4D`).
   - `l4Disk_crossIndex_room_separation_of_preCarriers`: runs cross-index controlled room separation
     FIRST and performs kink balancing + collar blending strictly INSIDE each disjoint room `Ω k`,
     guaranteeing `Pairwise (fun k l => Disjoint (T k).carrier (T l).carrier)` automatically!
4. **Honest Frontier #5 Route (b) Packaging (`SwarmL4CoreSurgerySeam`)**:
   - `l4Disk_P1B_preparation_of_coreSeam`: proves the exact conclusion of
     `P1BSeparatedGeometricTowerPreparationV3_v2_ST` from `SwarmL4CoreSurgerySeam` (which isolates
     ONLY Codex #3's Item 1 3-level base + pre-balanced, core-separated Level-4 cores with
     `e + 2 s_D k = 0` — ZERO `SwarmLevel4OutletDisk`, ZERO `balanced`, ZERO `collar` germ,
     ZERO `U_mod`/`V_t`/`Ω`, ZERO `SwarmRouteBLocalPreparation` assumed!).
   - `l4Disk_P1B_assembly_of_coreSeam`: chains into `swarm_routeB_assembly_of_prepared_carriers` to
     prove the literal `P1BSeparatedGeometricTowerAssemblyV3_v2`.
   - `l4Disk_hP1B_v3_of_coreSeam`: chains with `P1BHeight2CoreCapSeparationV3_v2` into the frozen
     `hP1B_v3`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Single-Index `SwarmRouteBLocalPreparation` Builder -/

section LocalPreparationBuilder

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Item 1 three-level collared tower base with compact root collar guard and pairwise-disjoint
embedded model outlet disks `D_o` (zero Level-4 outlet disks, zero `U_mod`, zero `V_t`). -/
structure SwarmL4ThreeLevelBase
    {K : Set M} (b : FramedDiskBoundary M K) (oldInner A Obs : Set M) where
  tower : Tower
  admissible : tower.Admissible
  levels : tower.HasLevels [.uncapped, .uncapped, .partiallyCapped]
  W₀ : Set complexTwoSpace
  ψ : complexTwoSpace → M
  openW : IsOpen W₀
  smooth : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ ψ W₀
  regular : ∀ z ∈ W₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (ψ z) ∘ ψ) z)
  inj : InjOn ψ W₀
  L : Set complexTwoSpace
  compactL : IsCompact L
  base_sub : tower.support ∪ L ⊆ W₀
  image_sub : ψ '' W₀ ⊆ A
  openA : IsOpen A
  innerBoundary : FramedDiskBoundary M K
  collar : OuterWhitneyCollar4D innerBoundary b
  collar_sub : range collar.collarMap ⊆ A
  R : ℝ
  R_pos : 0 < R
  t₀ : ℝ
  t₀_lt : t₀ < 1 / 2
  product_eq : ∀ p : outerCollarAnnulus, t₀ ≤ ‖(p.1.1 : Euc2)‖ →
    ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 →
    let z := tower.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R • oaiEuc2Iso p.1.2.1)
    z ∈ L ∧ ψ z = collar.collarMap p
  old_inner_far : oldInner ⊆ collar.collarMap '' {p : outerCollarAnnulus |
    (3 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ ∧ ‖(p.1.1 : Euc2)‖ < 1 ∧ ‖(p.1.2 : Euc2)‖ < 1}
  base_clear : Disjoint (ψ '' tower.interiorSupport) (collar.collarMap '' outerCollarClosedHalf)
  D_o : tower.Terminal → ambientSelfMap
  D_diffeo : ∀ t, DiffeoOn (D_o t) (zeroSlice closedUnitDisk)
  D_germ : ∀ t, SameBoundaryGerm (D_o t) (tower.terminalBoundary t).chart
  D_avoid : ∀ t, Disjoint (D_o t '' zeroSlice (Metric.ball (0 : ℂ) 1)) (tower.support ∪ L)
  D_pair : Pairwise fun t₁ t₂ =>
    Disjoint (D_o t₁ '' zeroSlice (Metric.ball (0 : ℂ) 1))
      (D_o t₂ '' zeroSlice (Metric.ball (0 : ℂ) 1))

/-- Compact base carrier (`ψ '' (tower.support ∪ L) ∪ range collar.collarMap`) of a 3-level base. -/
def SwarmL4ThreeLevelBase.baseCarrier {K : Set M} {b : FramedDiskBoundary M K}
    {oldInner A Obs : Set M} (B : SwarmL4ThreeLevelBase b oldInner A Obs) : Set M :=
  B.ψ '' (B.tower.support ∪ B.L) ∪ range B.collar.collarMap

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma SwarmL4ThreeLevelBase.isCompact_baseCarrier {K : Set M} {b : FramedDiskBoundary M K}
    {oldInner A Obs : Set M} (B : SwarmL4ThreeLevelBase b oldInner A Obs) :
    IsCompact B.baseCarrier := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace outerCollarAnnulus := by
    have hc : IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    let : CompactSpace StandardHandle := inferInstanceAs (CompactSpace (ClosedD2 × ClosedD2))
    exact isCompact_iff_compactSpace.mp hc.isCompact
  exact ((B.tower.compact_support.union B.compactL).image_of_continuousOn
    (B.smooth.continuousOn.mono B.base_sub)).union (isCompact_range B.collar.isEmbedding.continuous)

/-- Restrict a `SwarmL4ThreeLevelBase` to any smaller open room `A'` containing its compact
`baseCarrier`. -/
def SwarmL4ThreeLevelBase.restrictRoom {K : Set M} {b : FramedDiskBoundary M K}
    {oldInner A Obs : Set M} (B : SwarmL4ThreeLevelBase b oldInner A Obs)
    {A' : Set M} (hA' : IsOpen A') (hBase : B.baseCarrier ⊆ A') :
    SwarmL4ThreeLevelBase b oldInner A' Obs where
  tower := B.tower
  admissible := B.admissible
  levels := B.levels
  W₀ := B.W₀ ∩ B.ψ ⁻¹' A'
  ψ := B.ψ
  openW := B.smooth.continuousOn.isOpen_inter_preimage B.openW hA'
  smooth := B.smooth.mono inter_subset_left
  regular := fun z hz => B.regular z hz.1
  inj := B.inj.mono inter_subset_left
  L := B.L
  compactL := B.compactL
  base_sub := fun z hz => ⟨B.base_sub hz, hBase (Or.inl (mem_image_of_mem _ hz))⟩
  image_sub := by rintro _ ⟨z, hz, rfl⟩; exact hz.2
  openA := hA'
  innerBoundary := B.innerBoundary
  collar := B.collar
  collar_sub := fun _ hx => hBase (Or.inr hx)
  R := B.R
  R_pos := B.R_pos
  t₀ := B.t₀
  t₀_lt := B.t₀_lt
  product_eq := B.product_eq
  old_inner_far := B.old_inner_far
  base_clear := B.base_clear
  D_o := B.D_o
  D_diffeo := B.D_diffeo
  D_germ := B.D_germ
  D_avoid := B.D_avoid
  D_pair := B.D_pair

/-- Pre-balanced, regular, self-transverse, triple-free Level-4 cap at one terminal outlet `t` of
a 3-level base `B`:
- NOT required to be algebraically balanced (`discSelfInterSignSum` may be arbitrary `k : ℤ`),
- NOT required to have exact collar germ agreement `ψ ∘ g.chart =ᶠ[𝓝ˢ attachingCircle] ...`,
- Carries core matching on an open annulus `{d < ‖u‖ < R_col}`, local collar chart inverse, and
  the kink-adjusted normal-block angle lift `θ₀` (expressing `e(νD, Φ_col) + 2 s_D k(D) = 0`). -/
structure SwarmL4PreOutletCap
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    {oldInner A Obs : Set M} (B : SwarmL4ThreeLevelBase b oldInner A Obs)
    (t : B.tower.Terminal) where
  b_t : FramedDiskBoundary M Obs
  D : SmoothCap4D b_t
  dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
    discCoreMap4D D.disc u = discCoreMap4D D.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1
  transverse : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
    discCoreMap4D D.disc u = discCoreMap4D D.disc v →
    IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) u v
  no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
    discCoreMap4D D.disc u = discCoreMap4D D.disc v →
    discCoreMap4D D.disc u = discCoreMap4D D.disc w → u = v ∨ u = w ∨ v = w
  core_sub_A : range D.disc.core ⊆ A
  openCore_avoid_base : ∀ u : Euc2, ‖u‖ < 1 →
    discCoreMap4D D.disc u ∉ B.ψ '' (B.tower.support ∪ B.L)
  openCore_avoid_collar : ∀ u : Euc2, ‖u‖ < 1 →
    discCoreMap4D D.disc u ∉ B.collar.collarMap '' outerCollarClosedHalf
  U_col : Set Euc4
  V_col : Set M
  Φ_inv : M → Euc4
  Ucol_open : IsOpen U_col
  Vcol_open : IsOpen V_col
  d : ℝ
  R_col : ℝ
  ε_col : ℝ
  d_pos : 0 < d
  d_lt1 : d < 1
  R_col_gt1 : 1 < R_col
  ε_col_pos : 0 < ε_col
  ann_sub_U : {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_col ∧
    ‖(euc4ToEuc2Prod q).2‖ < ε_col} ⊆ U_col
  Φcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
    (B.ψ ∘ (B.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col
  Φcol_bij : ∀ q ∈ U_col, Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((B.ψ ∘ (B.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
      (B.ψ ∘ (B.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)) q)
  Φcol_maps : MapsTo (B.ψ ∘ (B.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col
  Φinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col
  Φ_left : ∀ q ∈ U_col, Φ_inv ((B.ψ ∘ (B.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q
  Φ_right : ∀ y ∈ V_col, (B.ψ ∘ (B.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (Φ_inv y) = y
  core_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
    D.disc.extMap (euc2ProdToEuc4 (u, 0)) =
      (B.ψ ∘ (B.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0))
  θ₀ : Euc2 → ℝ
  A_det : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
    0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap
  θ₀_cd : ContDiffOn ℝ ∞ θ₀ {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R_col}
  θ₀_cos : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
    let N : ℤ := 2 * (frameOrientSign4D orient D.disc.extMap * (-discSelfInterSignSum orient D.disc))
    let A_adj := (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp
      (l4Disk_complexMulCLM ((OAIBridge.circlePow N
        (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val))
    Real.cos (θ₀ u) = A_adj (euc2BasisFun 0) 0 /
      Real.sqrt ((A_adj (euc2BasisFun 0) 0) ^ 2 + (A_adj (euc2BasisFun 0) 1) ^ 2)
  θ₀_sin : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
    let N : ℤ := 2 * (frameOrientSign4D orient D.disc.extMap * (-discSelfInterSignSum orient D.disc))
    let A_adj := (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp
      (l4Disk_complexMulCLM ((OAIBridge.circlePow N
        (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val))
    Real.sin (θ₀ u) = A_adj (euc2BasisFun 0) 1 /
      Real.sqrt ((A_adj (euc2BasisFun 0) 0) ^ 2 + (A_adj (euc2BasisFun 0) 1) ^ 2)

/-- Restrict a `SwarmL4PreOutletCap` to any smaller open room `A'` containing `B.baseCarrier` and
`range P_cap.D.disc.core`. -/
def SwarmL4PreOutletCap.restrictRoom
    {orient : SmoothOrientation4D M} {K : Set M} {b : FramedDiskBoundary M K}
    {oldInner A Obs : Set M} {B : SwarmL4ThreeLevelBase b oldInner A Obs}
    {t : B.tower.Terminal} (C : SwarmL4PreOutletCap orient B t)
    {A' : Set M} (hA' : IsOpen A') (hBase : B.baseCarrier ⊆ A')
    (hCore : range C.D.disc.core ⊆ A') :
    SwarmL4PreOutletCap orient (B.restrictRoom hA' hBase) t where
  b_t := C.b_t
  D := C.D
  dp_open := C.dp_open
  transverse := C.transverse
  no_triple := C.no_triple
  core_sub_A := hCore
  openCore_avoid_base := C.openCore_avoid_base
  openCore_avoid_collar := C.openCore_avoid_collar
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

/-- Compact pre-carrier `B.baseCarrier ∪ ⋃ t, range (P_cap t).D.disc.core` before kink balancing
and collar blending. -/
def swarmL4PreCarrier {orient : SmoothOrientation4D M} {K : Set M} {b : FramedDiskBoundary M K}
    {oldInner A Obs : Set M} (B : SwarmL4ThreeLevelBase b oldInner A Obs)
    (P_cap : ∀ t : B.tower.Terminal, SwarmL4PreOutletCap orient B t) : Set M :=
  B.baseCarrier ∪ ⋃ t : B.tower.Terminal, range (P_cap t).D.disc.core

omit [SecondCountableTopology M] in
lemma isCompact_swarmL4PreCarrier {orient : SmoothOrientation4D M} {K : Set M}
    {b : FramedDiskBoundary M K} {oldInner A Obs : Set M}
    (B : SwarmL4ThreeLevelBase b oldInner A Obs)
    (P_cap : ∀ t : B.tower.Terminal, SwarmL4PreOutletCap orient B t) :
    IsCompact (swarmL4PreCarrier B P_cap) := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact B.isCompact_baseCarrier.union
    (isCompact_iUnion fun t => isCompact_range (P_cap t).D.disc.core.continuous)

omit [SecondCountableTopology M] in
/-- **Single-Index `SwarmRouteBLocalPreparation` Builder (`l4Disk_build_localPreparation_of_preCaps`)**:
Takes a 3-level collared base `B` and unbalanced, self-transverse, triple-free, pairwise
open-core-disjoint pre-caps `P_cap` with kink-adjusted angle lifts (`e + 2 s_D k = 0`), and
automatically constructs:
1. Separated open model rooms `U_mod` (`l4Disk_separated_modelRooms_of_outletDisks`),
2. Separated open manifold rooms `V_t ⊆ A` (`exists_separated_open_nbhds_of_closure_disjoint_A8`),
3. Simultaneous `±1` kink-balanced + collar-blended literal `SwarmLevel4OutletDisk`s inside each
   `V_t t` (`l4Disk_kinkBalanced_outletDisk_of_twistedAngleLift`),
4. A literal `SwarmRouteBLocalPreparation orient b oldInner A Obs`! -/
theorem l4Disk_build_localPreparation_of_preCaps
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    {oldInner A Obs : Set M} (hObs : IsClosed Obs)
    (B : SwarmL4ThreeLevelBase b oldInner A Obs)
    (P_cap : ∀ t : B.tower.Terminal, SwarmL4PreOutletCap orient B t)
    (hCorePair : Pairwise fun t₁ t₂ =>
      Disjoint (discCoreMap4D (P_cap t₁).D.disc '' OpenD2)
        (discCoreMap4D (P_cap t₂).D.disc '' OpenD2)) :
    Nonempty (SwarmRouteBLocalPreparation orient b oldInner A Obs) := by
  classical
  -- Step 1: Separated model outlet rooms `U_mod`:
  obtain ⟨U_mod, hU_open, hU_avoid, hU_pair, hU_disk⟩ :=
    l4Disk_separated_modelRooms_of_outletDisks B.tower B.L B.compactL B.D_o
      B.D_diffeo B.D_germ B.D_avoid B.D_pair
  -- Step 2: Separated manifold outlet rooms `V_t ⊆ A` avoiding base, outer collar half, and `Obs`:
  let K_base : Set M :=
    (B.ψ '' (B.tower.support ∪ B.L) ∪ B.collar.collarMap '' outerCollarClosedHalf) ∪ Obs
  have hKbase_closed : IsClosed K_base := by
    have h1 : IsCompact (B.ψ '' (B.tower.support ∪ B.L)) :=
      (B.tower.compact_support.union B.compactL).image_of_continuousOn
        (B.smooth.continuousOn.mono B.base_sub)
    have h2 : IsCompact (B.collar.collarMap '' outerCollarClosedHalf) :=
      isCompact_outerCollarClosedHalf.image B.collar.isEmbedding.continuous
    exact ((h1.union h2).isClosed).union hObs
  let A_M : B.tower.Terminal → Set M := fun t => discCoreMap4D (P_cap t).D.disc '' OpenD2
  have hAM_avoid : ∀ t, Disjoint (A_M t) K_base := by
    intro t
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ((h1 | h2) | h3)
    · exact (P_cap t).openCore_avoid_base u (mem_ball_zero_iff.mp hu) h1
    · exact (P_cap t).openCore_avoid_collar u (mem_ball_zero_iff.mp hu) h2
    · have hmem : discCoreMap4D (P_cap t).D.disc u ∈ range (P_cap t).D.disc.framing := by
        let p : StandardHandle := (⟨u, Metric.ball_subset_closedBall hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact ⟨p, ((P_cap t).D.disc.extMap_eq p).symm⟩
      exact disjoint_left.mp (P_cap t).D.disc.disjoint_K hmem h3
  have hAM_cl : ∀ t, closure (A_M t) ⊆ range (P_cap t).D.disc.core := by
    intro t
    let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcpt : IsCompact (range (P_cap t).D.disc.core) :=
      isCompact_range (P_cap t).D.disc.core.continuous
    refine closure_minimal ?_ hcpt.isClosed
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨u, Metric.ball_subset_closedBall hu⟩,
      (discCoreMap4D_eq_core (P_cap t).D.disc ⟨u, Metric.ball_subset_closedBall hu⟩).symm⟩
  have hAM_AA : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (closure (A_M t₁)) (A_M t₂) := by
    intro t₁ t₂ hne
    refine (Set.disjoint_left.mpr ?_).mono_left (hAM_cl t₁)
    rintro _ ⟨u, rfl⟩ hy₂
    have hu_le : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    rcases hu_le.eq_or_lt with hu1 | hult
    · -- On `‖u‖ = 1`, `core_match` places `D(u, 0)` on `ψ '' (terminalBoundary t₁).support ⊆ K_base`!
      have hcm := (P_cap t₁).core_match u.1 (hu1 ▸ (P_cap t₁).d_lt1) (hu1 ▸ (P_cap t₁).R_col_gt1)
      rw [← discCoreMap4D_eq_core (P_cap t₁).D.disc u] at hy₂
      have hmem_base : discCoreMap4D (P_cap t₁).D.disc u.1 ∈ K_base := by
        change (P_cap t₁).D.disc.extMap (euc2ProdToEuc4 (u.1, 0)) ∈ K_base
        rw [hcm]
        have hatt : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u.1, 0)) ∈ attachingCircle := by
          rw [attachingCircle_iff]
          simp [complexToEuc2CLE_A8_symm_norm, hu1]
        have hsupp : (B.tower.terminalBoundary t₁).chart (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u.1, 0))) ∈
            B.tower.support :=
          B.tower.outlet_subset t₁ (mem_image_of_mem _ hatt)
        exact Or.inl (Or.inl (mem_image_of_mem B.ψ (Or.inl hsupp)))
      exact Set.disjoint_left.mp (hAM_avoid t₂) hy₂ hmem_base
    · have hmem1 : (P_cap t₁).D.disc.core u ∈ A_M t₁ :=
        ⟨u.1, mem_ball_zero_iff.mpr hult, discCoreMap4D_eq_core (P_cap t₁).D.disc u⟩
      exact Set.disjoint_left.mp (hCorePair hne) hmem1 hy₂
  obtain ⟨V₀, hV₀_open, hV₀_sub, hV₀_avoid, hV₀_pair⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hKbase_closed A_M hAM_avoid hAM_AA
  let V_t : B.tower.Terminal → Set M := fun t => V₀ t ∩ A
  have hVt_open : ∀ t, IsOpen (V_t t) := fun t => (hV₀_open t).inter B.openA
  have hVt_sub : ∀ t, A_M t ⊆ V_t t := fun t _ hx => by
    refine ⟨hV₀_sub t hx, ?_⟩
    rcases hx with ⟨u, hu, rfl⟩
    rw [discCoreMap4D_eq_core (P_cap t).D.disc ⟨u, Metric.ball_subset_closedBall hu⟩]
    exact (P_cap t).core_sub_A (mem_range_self _)
  have hVt_avoid_base : ∀ t, Disjoint (V_t t) (B.ψ '' (B.tower.support ∪ B.L)) := fun t =>
    ((hV₀_avoid t).mono_left inter_subset_left).mono_right (subset_union_left.trans subset_union_left)
  have hVt_avoid_col : ∀ t, Disjoint (V_t t) (B.collar.collarMap '' outerCollarClosedHalf) := fun t =>
    ((hV₀_avoid t).mono_left inter_subset_left).mono_right (subset_union_right.trans subset_union_left)
  have hVt_avoid_obs : ∀ t, Disjoint (V_t t) Obs := fun t =>
    ((hV₀_avoid t).mono_left inter_subset_left).mono_right subset_union_right
  have hVt_pair : Pairwise (fun t s => Disjoint (V_t t) (V_t s)) := fun _ _ h =>
    (hV₀_pair h).mono inter_subset_left inter_subset_left
  -- Step 3: Simultaneously kink-balance and collar-blend every outlet disk strictly inside `V_t t`!
  let Ω_clean : Set M := A ∩ Obsᶜ
  have hΩclean_open : IsOpen Ω_clean := B.openA.inter hObs.isOpen_compl
  have hΩclean_disj : Disjoint Ω_clean Obs := disjoint_left.mpr fun _ hx ho => hx.2 ho
  have hOutlet : ∀ t : B.tower.Terminal,
      ∃ F : SwarmLevel4OutletDisk orient Obs (B.tower.terminalBoundary t) B.ψ (B.D_o t) (U_mod t),
        range F.disc.disc.core ⊆ A ∧
        (∀ u : Euc2, ‖u‖ < 1 → F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_t t) := by
    intro t
    have hcore_clean : range (P_cap t).D.disc.core ⊆ Ω_clean := fun x hx =>
      ⟨(P_cap t).core_sub_A hx, fun ho =>
        disjoint_left.mp (P_cap t).D.disc.disjoint_K ((P_cap t).D.disc.range_core_subset hx) ho⟩
    have hFree : ∃ u : Euc2, ‖u‖ < (P_cap t).d ∧ discCoreMap4D (P_cap t).D.disc u ∉ (V_t t)ᶜ :=
      ⟨0, by simpa using (P_cap t).d_pos, not_not.mpr (hVt_sub t ⟨0, mem_ball_zero_iff.mpr (by norm_num), rfl⟩)⟩
    obtain ⟨F, hOut_F, hCore_sub_F, _⟩ :=
      l4Disk_kinkBalanced_outletDisk_of_twistedAngleLift orient hObs (P_cap t).D
        (B.tower.terminalBoundary t) B.ψ (B.D_o t) (U_mod t)
        (B.D_diffeo t) (B.D_germ t) (hU_open t) (hU_disk t)
        (P_cap t).dp_open (P_cap t).transverse (P_cap t).no_triple
        (P_cap t).Ucol_open (P_cap t).Vcol_open (P_cap t).d_pos (P_cap t).d_lt1
        (P_cap t).R_col_gt1 (P_cap t).ε_col_pos (P_cap t).ann_sub_U
        (P_cap t).Φcol_cd (P_cap t).Φcol_bij (P_cap t).Φcol_maps (P_cap t).Φinv_cd
        (P_cap t).Φ_left (P_cap t).Φ_right (P_cap t).core_match (P_cap t).θ₀
        (P_cap t).A_det (P_cap t).θ₀_cd (P_cap t).θ₀_cos (P_cap t).θ₀_sin
        hΩclean_open hΩclean_disj hcore_clean (hVt_open t).isClosed_compl hFree
    refine ⟨F, ?_, ?_⟩
    · refine hCore_sub_F.trans (union_subset (P_cap t).core_sub_A ?_)
      rintro x ⟨hxΩ, _⟩; exact hxΩ.1
    · intro u hu1
      have hu_in : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hu1.le
      have hmem : F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ range (P_cap t).D.disc.core ∪ (Ω_clean \ (V_t t)ᶜ) :=
        hCore_sub_F ⟨⟨u, hu_in⟩, (discCoreMap4D_eq_core F.disc.disc ⟨u, hu_in⟩).symm⟩
      rcases hmem with ⟨v, hv⟩ | ⟨_, hv⟩
      · have hv_le : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
        rcases hv_le.eq_or_lt with hv1 | hvlt
        · -- Impossible by `F.disc.open_disj_bdy`: `D.core v` (`‖v‖ = 1`) lies on `range F.b.map`!
          exfalso
          have hFeq : discCoreMap4D F.disc.disc v.1 = discCoreMap4D (P_cap t).D.disc v.1 :=
            hOut_F v.1 v.2 (hv1 ▸ (P_cap t).d_lt1.le)
          let p_bdy : attachingRegion :=
            ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
          have hmem_bdy : F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ range F.b.map := by
            refine ⟨p_bdy, ?_⟩
            rw [← F.disc.disc.agrees_boundary p_bdy]
            change F.disc.disc.core v = F.disc.disc.extMap (euc2ProdToEuc4 (u, 0))
            rw [← discCoreMap4D_eq_core F.disc.disc v, hFeq, discCoreMap4D_eq_core (P_cap t).D.disc v, hv]
          let p_int : StandardHandle := (⟨u, hu_in⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hmem_int : F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈
              F.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
            ⟨p_int, mem_ball_zero_iff.mpr hu1, (F.disc.disc.extMap_eq p_int).symm⟩
          exact disjoint_left.mp F.disc.open_disj_bdy hmem_int hmem_bdy
        · rw [← hv]
          exact hVt_sub t ⟨v.1, mem_ball_zero_iff.mpr hvlt, discCoreMap4D_eq_core (P_cap t).D.disc v⟩
      · exact not_not.mp hv
  choose F hF_core hF_int using hOutlet
  -- Step 4: Package the literal `SwarmRouteBLocalPreparation`:
  exact ⟨{
    tower := B.tower
    admissible := B.admissible
    levels := B.levels
    W₀ := B.W₀
    ψ := B.ψ
    openW := B.openW
    smooth := B.smooth
    regular := B.regular
    inj := B.inj
    L := B.L
    compactL := B.compactL
    base_sub := B.base_sub
    image_sub := B.image_sub
    openA := B.openA
    innerBoundary := B.innerBoundary
    collar := B.collar
    collar_sub := B.collar_sub
    R := B.R
    R_pos := B.R_pos
    t₀ := B.t₀
    t₀_lt := B.t₀_lt
    product_eq := B.product_eq
    old_inner_far := B.old_inner_far
    base_clear := B.base_clear
    D_o := B.D_o
    U_mod := U_mod
    V_t := V_t
    model_open := hU_open
    model_avoid := hU_avoid
    model_pair := hU_pair
    room_open := hVt_open
    room_avoid := hVt_avoid_base
    room_pair := hVt_pair
    room_collar := hVt_avoid_col
    room_obstacle := hVt_avoid_obs
    F := F
    disk_core := hF_core
    disk_interior := hF_int
    δ := fun _ => 1
    ε := fun _ => 1
    δ_pos := fun _ => zero_lt_one
    ε_pos := fun _ => zero_lt_one
  }⟩

end LocalPreparationBuilder

/-! ## Section 2 — Control-Radius Chain Arithmetic & Locally Finite Controlled Open Rooms -/

section ControlAndLocallyFinite

/-- Exact Frontier #5 V2 control-radius chain inequalities (proving every monotonicity step
needed by `exists_secondLayer_controlledFills_of_threeLevel_v2_ST` and
`exists_disjoint_controlled_compact_nbhds`). -/
theorem l4Disk_controlRadius_chain_bounds (ε : ControlRadius) :
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    (∀ t, gropeHeightRaisingRadius δ_out t ≤ δ_out t) ∧
    (∀ t, δ_out t ≤ chainControlRadius ε_T 3 (by omega) t) ∧
    (∀ t, η_fill t ≤ chainControlRadius ε_T 3 (by omega) t) ∧
    (∀ t, ε_T t ≤ chainControlRadius ε_int 3 (by omega) t) ∧
    (∀ t, ε_T t ≤ ε_int t) := by
  intro ε_W ε_int ε_T ε₁ η_fill η₀ δ_out
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun _ => le_rfl,
    fun t => chainControlRadius_le_self ε_int (by omega) t⟩
  · exact (gropeHeightRaisingRadius_le_div20 δ_out t).trans
      ((div_le_self ((sepBaseRadius δ_out).pos t).le (by norm_num)).trans
        ((sepBaseRadius_le_div64 δ_out t).trans
          (div_le_self (δ_out.pos t).le (by norm_num))))
  · exact (chainControlRadius_le_self η₀ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        ((chainControlRadius_le_self η_fill (by omega) t).trans
          (chainControlRadius_le_self ε₁ (by omega) t)))
  · exact chainControlRadius_le_self ε₁ (by omega) t

/-- Any family `A : J → Set M` with bounded control diameter `HasControlDiameter r δ (A k)` that
intersects a locally finite family `F : J → Set M` (`(A k ∩ F k).Nonempty`) is AUTOMATICALLY
`LocallyFinite` on a locally compact space with proper continuous `r : M → HalfLine`! -/
theorem l4Disk_locallyFinite_of_controlled_meeting
    {M J : Type*} [TopologicalSpace M] [LocallyCompactSpace M]
    {r : M → HalfLine} (hr_cont : Continuous r)
    (hr_prop : Tendsto r (cocompact M) (cocompact HalfLine))
    {δ : ControlRadius} {F A : J → Set M}
    (hF_lf : LocallyFinite F)
    (hA_small : ∀ k, HasControlDiameter r δ (A k))
    (hMeet : ∀ k, (A k ∩ F k).Nonempty) :
    LocallyFinite A := by
  refine locallyFinite_of_proper_r_proximity hr_cont hr_prop hF_lf ?_
  intro R
  obtain ⟨M₀, _, hM₀⟩ := exists_bound_controlRadius_on_Iic δ R
  refine ⟨R + M₀, fun k x hxA hxR => ?_⟩
  obtain ⟨y, hyA, hyF⟩ := hMeet k
  have hdist : dist (r x) (r y) < δ (r x) := hA_small k x hxA y hyA
  have hδx : δ (r x) ≤ M₀ := hM₀ (r x) hxR
  have habs : |(r x).1 - (r y).1| < δ (r x) := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hdist
  exact ⟨y, hyF, by linarith [(abs_lt.mp habs).1]⟩

/-- **Cross-Index Disjoint Controlled Open Rooms from Compact Pre-Carriers**:
Given ANY pairwise-disjoint family of compact `ε_T`-controlled (`ε_T = chainControlRadius ε_int 3 _`)
sets `K_pre : J → Set M` sitting inside open ambient rooms `A₀ k ⊆ N₀ k ∪ Obsᶜ` and anchored to a
locally finite family `F : J → Set M` (`(K_pre k ∩ F k).Nonempty`), unconditionally constructs
**pairwise-disjoint**, **`ε_int`-controlled**, **locally finite** open rooms `Ω : J → Set M` with
`K_pre k ⊆ Ω k ⊆ A₀ k ⊆ N₀ k ∪ Obsᶜ`! -/
theorem l4Disk_disjoint_controlled_openRooms_of_preCarriers
    {M J : Type*} [MetricSpace M] [LocallyCompactSpace M]
    {r : M → HalfLine} (hr_cont : Continuous r)
    (hr_prop : Tendsto r (cocompact M) (cocompact HalfLine))
    {ε_int : ControlRadius} {Obs : Set M}
    {N₀ F A₀ K_pre : J → Set M}
    (hF_lf : LocallyFinite F)
    (hA₀_open : ∀ k, IsOpen (A₀ k))
    (hA₀_sub : ∀ k, A₀ k ⊆ N₀ k ∪ Obsᶜ)
    (hK_cpt : ∀ k, IsCompact (K_pre k))
    (hK_sub : ∀ k, K_pre k ⊆ A₀ k)
    (hK_pw : Pairwise (Disjoint on K_pre))
    (hK_small : ∀ k, HasControlDiameter r (chainControlRadius ε_int 3 (by omega)) (K_pre k))
    (hK_meet : ∀ k, (K_pre k ∩ F k).Nonempty) :
    ∃ Ω : J → Set M,
      (∀ k, IsOpen (Ω k)) ∧
      (∀ k, K_pre k ⊆ Ω k) ∧
      (∀ k, Ω k ⊆ A₀ k) ∧
      (∀ k, Ω k ⊆ N₀ k ∪ Obsᶜ) ∧
      (∀ k, HasControlDiameter r ε_int (Ω k)) ∧
      LocallyFinite Ω ∧
      Pairwise (fun k l => Disjoint (Ω k) (Ω l)) := by
  have hK_lf : LocallyFinite K_pre :=
    l4Disk_locallyFinite_of_controlled_meeting hr_cont hr_prop hF_lf hK_small hK_meet
  obtain ⟨N_cpt, _, hN_int, _, hN_pw, hN_lf, hN_small⟩ :=
    exists_disjoint_controlled_compact_nbhds hr_cont hr_prop isClosed_empty hK_cpt
      (fun _ => disjoint_empty _) hK_pw hK_lf hK_small
  let Ω : J → Set M := fun k => interior (N_cpt k) ∩ A₀ k
  refine ⟨Ω, fun k => isOpen_interior.inter (hA₀_open k),
    fun k x hx => ⟨hN_int k hx, hK_sub k hx⟩,
    fun _ => inter_subset_right,
    fun k => inter_subset_right.trans (hA₀_sub k),
    fun k => (hN_small k).mono (inter_subset_left.trans interior_subset),
    hN_lf.subset (fun k => inter_subset_left.trans interior_subset),
    fun k l hkl => (hN_pw hkl).mono (inter_subset_left.trans interior_subset)
      (inter_subset_left.trans interior_subset)⟩

end ControlAndLocallyFinite

/-! ## Section 3 — Proper Thinning & Cross-Index Carrier Separation -/

section CrossIndexSeparation

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- **Proper Thinning of a Level-4 Cap Preserving All Invariants (`l4Disk_properThin_level4_cap`)**:
Applies `OAI_SwarmSep_ProperThin4D.SmoothCap4D.sep_thinProperIntoOpen` and
`l4Disk_preserve_dp_invariants_of_eqCore` so that any Level-4 cap whose open core and outer open
collar lie in an open room `V` (e.g. a cross-index `r`-shell window) thins its ENTIRE open-base
framing into `V` while preserving `discCoreMap4D` identically, `dp_open`, `transverse`,
`no_triple`, `discSelfInterSignSum`, and the outer collar framing identically for `R ≤ ‖u‖`! -/
theorem l4Disk_properThin_level4_cap
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {V : Set M} (hVo : IsOpen V)
    (hCore : ∀ u : ClosedD2, (u : Euc2) ∈ OpenD2 → C.disc.core u ∈ V)
    (r_col : ℝ) (hrcol : r_col < 1)
    (hCollar : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
      (p.1 : Euc2) ∈ OpenD2 → C.disc.framing p ∈ V)
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    ∃ D : SmoothCap4D b,
      range D.disc.framing ⊆ range C.disc.framing ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V ∧
      discCoreMap4D D.disc = discCoreMap4D C.disc ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D D.disc u = discCoreMap4D D.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D D.disc u = discCoreMap4D D.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D D.disc u = discCoreMap4D D.disc v →
        discCoreMap4D D.disc u = discCoreMap4D D.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient D.disc = discSelfInterSignSum orient C.disc ∧
      ∃ R : ℝ, R < 1 ∧ ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc2)‖ →
        D.disc.framing p = C.disc.framing p := by
  obtain ⟨D, hsub, hV, hCoreEq, _, R, hR1, hColEq⟩ :=
    C.sep_thinProperIntoOpen hVo hCore r_col hrcol hCollar
  obtain ⟨hdp, htr, hnt, hSign⟩ :=
    l4Disk_preserve_dp_invariants_of_eqCore orient C D (fun u _ => congrFun hCoreEq u)
      h_dp_open h_tr h_no_triple
  exact ⟨D, hsub, hV, hCoreEq, hdp, htr, hnt, hSign, R, hR1, hColEq⟩

omit [SecondCountableTopology M] in
/-- **Cross-Index Separation & Full Route (b) Preparation from Pre-Carriers**:
First separates the pairwise-disjoint `ε_T`-controlled compact pre-carriers into pairwise-disjoint,
`ε_int`-controlled, locally finite open rooms `Ω k ⊆ N₀ k ∪ Obsᶜ` via
`l4Disk_disjoint_controlled_openRooms_of_preCarriers`; then restricts each 3-level base and pre-cap
family into `Ω k` and runs `l4Disk_build_localPreparation_of_preCaps` strictly inside `Ω k`!
Because `(T k).carrier ⊆ Ω k` and `Pairwise (Disjoint on Ω)`, cross-index carrier disjointness
`Pairwise (fun k l => Disjoint (T k).carrier (T l).carrier)` holds AUTOMATICALLY with zero
cross-index kink interference! -/
theorem l4Disk_crossIndex_room_separation_of_preCarriers
    {r : M → HalfLine} (hr_cont : Continuous r)
    (hr_prop : Tendsto r (cocompact M) (cocompact HalfLine))
    {ε_int : ControlRadius} {K Obs : Set M} (hObs : IsClosed Obs) {J : Type}
    (orient : SmoothOrientation4D M)
    (b : J → FramedDiskBoundary M K) (oldInner N₀ F A₀ : J → Set M)
    (hF_lf : LocallyFinite F)
    (hA₀_sub : ∀ k, A₀ k ⊆ N₀ k ∪ Obsᶜ)
    (B : ∀ k, SwarmL4ThreeLevelBase (b k) (oldInner k) (A₀ k) Obs)
    (P_cap : ∀ k (t : (B k).tower.Terminal), SwarmL4PreOutletCap orient (B k) t)
    (hCorePair : ∀ k, Pairwise fun t₁ t₂ =>
      Disjoint (discCoreMap4D (P_cap k t₁).D.disc '' OpenD2)
        (discCoreMap4D (P_cap k t₂).D.disc '' OpenD2))
    (hPrePair : Pairwise fun k l =>
      Disjoint (swarmL4PreCarrier (B k) (P_cap k)) (swarmL4PreCarrier (B l) (P_cap l)))
    (hPreSmall : ∀ k, HasControlDiameter r (chainControlRadius ε_int 3 (by omega))
      (swarmL4PreCarrier (B k) (P_cap k)))
    (hPreMeet : ∀ k, (swarmL4PreCarrier (B k) (P_cap k) ∩ F k).Nonempty) :
    ∃ Ω : J → Set M,
      (∀ k, Ω k ⊆ N₀ k ∪ Obsᶜ) ∧
      (∀ k, HasControlDiameter r ε_int (Ω k)) ∧
      LocallyFinite Ω ∧
      ∃ T : ∀ k, SwarmRouteBLocalPreparation orient (b k) (oldInner k) (Ω k) Obs,
        Pairwise (fun k l => Disjoint (T k).carrier (T l).carrier) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hPreSub : ∀ k, swarmL4PreCarrier (B k) (P_cap k) ⊆ A₀ k := fun k =>
    union_subset
      (union_subset ((image_mono (B k).base_sub).trans (B k).image_sub) (B k).collar_sub)
      (iUnion_subset fun t => (P_cap k t).core_sub_A)
  obtain ⟨Ω, hΩ_open, hPre_Ω, _, hΩ_sub, hΩ_small, hΩ_lf, hΩ_pair⟩ :=
    l4Disk_disjoint_controlled_openRooms_of_preCarriers hr_cont hr_prop hF_lf
      (fun k => (B k).openA) hA₀_sub
      (fun k => isCompact_swarmL4PreCarrier (B k) (P_cap k))
      hPreSub hPrePair hPreSmall hPreMeet
  have hT_ex : ∀ k, Nonempty (SwarmRouteBLocalPreparation orient (b k) (oldInner k) (Ω k) Obs) := by
    intro k
    let B' := (B k).restrictRoom (hΩ_open k) (subset_union_left.trans (hPre_Ω k))
    let P_cap' : ∀ t : B'.tower.Terminal, SwarmL4PreOutletCap orient B' t := fun t =>
      (P_cap k t).restrictRoom (hΩ_open k) (subset_union_left.trans (hPre_Ω k))
        ((subset_iUnion (fun s => range (P_cap k s).D.disc.core) t).trans
          (subset_union_right.trans (hPre_Ω k)))
    exact l4Disk_build_localPreparation_of_preCaps orient hObs B' P_cap' (hCorePair k)
  let T : ∀ k, SwarmRouteBLocalPreparation orient (b k) (oldInner k) (Ω k) Obs :=
    fun k => Classical.choice (hT_ex k)
  refine ⟨Ω, hΩ_sub, hΩ_small, hΩ_lf, T, fun k l hkl => ?_⟩
  exact (hΩ_pair hkl).mono (T k).carrier_sub (T l).carrier_sub

/-- Helper: `chainControlRadius` is antitone in the chain length `N`: `N₁ ≤ N₂ → chainControlRadius ε N₂ ≤ chainControlRadius ε N₁`. -/
lemma l4Disk_chainControlRadius_antitone (ε : ControlRadius) {N₁ N₂ : ℕ}
    (h1 : 1 ≤ N₁) (h2 : 1 ≤ N₂) (h12 : N₁ ≤ N₂) (x : HalfLine) :
    chainControlRadius ε N₂ h2 x ≤ chainControlRadius ε N₁ h1 x := by
  have hN₁ : (0 : ℝ) < 4 * (N₁ : ℝ) := by positivity
  have hN₂ : (0 : ℝ) < 4 * (N₂ : ℝ) := by positivity
  have hle : (4 * (N₁ : ℝ)) ≤ 4 * (N₂ : ℝ) := by
    have hcast : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr h12
    linarith
  refine le_ciInf fun z => ?_
  calc infConvFun ε (4 * (N₂ : ℝ)) (1 / (4 * (N₂ : ℝ))) x
      ≤ ε z / (4 * (N₂ : ℝ)) + (1 / (4 * (N₂ : ℝ))) * dist x z :=
        infConvFun_le ε hN₂ (by positivity) x z
    _ ≤ ε z / (4 * (N₁ : ℝ)) + (1 / (4 * (N₁ : ℝ))) * dist x z := by
        apply add_le_add
        · exact div_le_div_of_nonneg_left (ε.pos z).le hN₁ hle
        · exact mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le hN₁ hle) dist_nonneg

/-- **End-to-End Within-Tower Core Separation from Module 1 (`l4Disk_withinTower_coreSeparated_caps_of_threeLevel`)**:
Chains Module 1's `l4Disk_joint_tripleFree_caps_of_threeLevel` → `ControlRadiusArithmetic` star-union
+ controlled open room → Module 2's `l4Disk_pushDown_separate_within_tower` to produce, for ANY
actual 3-level collared tower chart `C`, a **pairwise core-disjoint**, `OG.obstacleWExt`-avoiding,
`ε_int`-controlled family of smooth framed Level-4 caps `F : ∀ j, SmoothCap4D (b j)` filling EVERY
terminal `.second` outlet circle of `C` simultaneously! -/
theorem l4Disk_withinTower_coreSeparated_caps_of_threeLevel
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps_v2 Q N_sep) (k : OG.κ)
    {U_body Ω_c : Set M} {B : OAIBodyStagesWithOutletDisks_A8 (G_W k) U_body}
    (C : A8ThreeLevelCollaredChart (G_W k) U_body Ω_c (interior (N_sep k) ∩ OG.obstacleWExtᶜ) B)
    (ε_int : ControlRadius)
    (hδ : ∀ t, δ_out t ≤ chainControlRadius (chainControlRadius (chainControlRadius ε_int 3 (by omega)) 3 (by omega)) 3 (by omega) t)
    (hη : ∀ t, η_fill t ≤ chainControlRadius (chainControlRadius (chainControlRadius ε_int 3 (by omega)) 3 (by omega)) 3 (by omega) t) :
    ∃ (b : C.ct.tower.Terminal → FramedDiskBoundary M OG.obstacleWExt)
      (F : ∀ j, SmoothCap4D (b j)),
      (∀ j (z : BoundaryS1), (F j).disc.core (boundaryS1ToD2 z) =
        C.Φ ((C.ct.tower.terminalBoundary j).circle (l4BoundaryUnit_A8 z))) ∧
      Pairwise (fun i j => Disjoint (range (F i).disc.core) (range (F j).disc.core)) ∧
      HasControlDiameter r ε_int (⋃ j, range (F j).disc.framing) := by
  classical
  let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
  let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
  obtain ⟨b, D, hBdyEq, hCtrl, hBdyDisj, _, hSign, _, _⟩ :=
    l4Disk_joint_tripleFree_caps_of_threeLevel E k C ε₁ hδ hη
  -- All framings meet `N_sep k` at their boundary circles, so `K_all := ⋃ j, range (D j).disc.framing`
  -- has `HasControlDiameter r ε_T` by 3-step star-union!
  let K_all : Set M := ⋃ j, range (D j).disc.framing
  have hKall_cpt : IsCompact K_all := by
    let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let : CompactSpace StandardHandle := inferInstanceAs (CompactSpace (ClosedD2 × ClosedD2))
    exact isCompact_iUnion fun j => isCompact_range (D j).disc.framing.continuous
  have hKall_obs : Disjoint K_all OG.obstacleWExt :=
    disjoint_iUnion_left.mpr fun j => (D j).disc.disjoint_K
  have hNsep_small : HasControlDiameter r ε₁ (N_sep k) :=
    hasControlDiameter_mono_radius
      (fun t => (hδ t).trans (chainControlRadius_le_self ε₁ (by omega) t)) (E.N_sep_small k)
  have hMeet_Nsep : ∀ j : C.ct.tower.Terminal, (N_sep k ∩ range (D j).disc.framing).Nonempty := by
    intro j
    let x := (D j).disc.core (boundaryS1ToD2 basePointS1)
    have hx_fr : x ∈ range (D j).disc.framing :=
      (D j).disc.range_core_subset (mem_range_self _)
    have hx_out : x ∈ C.Φ '' (C.ct.tower.terminalBoundary j).support := by
      dsimp only [x]
      rw [hBdyEq j basePointS1]
      exact mem_image_of_mem C.Φ (FramedCircle.circle_mem_image _ _)
    exact ⟨x, interior_subset (C.terminal_outlets_sub j hx_out).1, hx_fr⟩
  have hKall_small : HasControlDiameter r ε_T K_all :=
    (hasControlDiameter_star_union hNsep_small hCtrl hMeet_Nsep).mono subset_union_right
  -- Build a single `ε_int`-controlled open room `N` avoiding `OG.obstacleWExt` and containing `K_all`:
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  obtain ⟨N_cpt, _, hN_int, hN_obs, _, _, hN_small⟩ :=
    exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r OG.isClosed_obstacleWExt
      (A := fun _ : Unit => K_all) (fun _ => hKall_cpt) (fun _ => hKall_obs)
      (fun a b h => (h (Subsingleton.elim a b)).elim) (locallyFinite_of_finite _) (fun _ => hKall_small)
  let N_room : Set M := interior (N_cpt ())
  have hN_open : IsOpen N_room := isOpen_interior
  have hN_disj : Disjoint N_room OG.obstacleWExt := (hN_obs ()).mono_left interior_subset
  have hDN : ∀ j, range (D j).disc.framing ⊆ N_room := fun j =>
    (subset_iUnion (fun i => range (D i).disc.framing) j).trans (hN_int ())
  obtain ⟨_, F, _, _, hPw, hFN, _, _, _, _, _⟩ :=
    l4Disk_pushDown_separate_within_tower P.orient b D hN_open hN_disj hDN hBdyDisj
      (fun j x y hne hEq => hSign j j x y (fun h => hne (congrArg Prod.snd h)) hEq)
  refine ⟨b, F, fun j z => ?_, hPw, (hN_small ()).mono ((iUnion_subset hFN).trans interior_subset)⟩
  let p : attachingRegion := ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩
  have h1 : (F j).disc.core (boundaryS1ToD2 z) = (b j).map p := (F j).disc.agrees_boundary p
  have h2 : (D j).disc.core (boundaryS1ToD2 z) = (b j).map p := (D j).disc.agrees_boundary p
  rw [h1, ← h2, hBdyEq j z]

end CrossIndexSeparation

/-! ## Section 4 — Frontier #5 Route (b) Packaging (`SwarmL4CoreSurgerySeam`) -/

section Frontier5Packaging

/-- **Minimal Geometric Core-Surgery Seam (`SwarmL4CoreSurgerySeam`)**:
Exact remaining geometric bridge seam between Codex #3's Item 1 (`RerootedThreeLevel4D` /
`BalancedDual4D` / cross-index dual-tubed body-clear core surgery) and our Modules 1–3.
Assumes ONLY:
1. Per-index open ambient rooms `A₀ k ⊆ N₀ k ∪ OG.obstacleWExtᶜ` and 3-level collared bases
   `B k : SwarmL4ThreeLevelBase ...` (Item 1),
2. Unbalanced, regular, self-transverse, triple-free, body/collar/obstacle-clear pre-caps
   `P_cap k t` with kink-adjusted angle lifts (`e + 2 s_D k = 0`),
3. Within-index pairwise open-core disjointness and cross-index pairwise disjointness of the
   `ε_T`-controlled compact pre-carriers anchored to `N_sep k`.

Assumes ZERO `SwarmLevel4OutletDisk`, ZERO `balanced = 0`, ZERO `collar` germ matching,
ZERO `U_mod`, ZERO `V_t`, ZERO disjoint `Ω`, ZERO `SwarmRouteBLocalPreparation` — all of which
are unconditionally constructed by Modules 1–3! -/
def SwarmL4CoreSurgerySeam : Prop :=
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
      (H : OG.κ → C(ClosedD2 × ClosedD2, M))
      (_hH_bdy : ∀ k (z : BoundaryS1) (v : ClosedD2),
        H k (boundaryS1ToD2 z, v) =
          (G_W k).stage1.baseMap
            (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1, z.1)))
      (_hH_sub : ∀ k, range (H k) ⊆ interior (N₀ k))
      (_hH_obs : ∀ k, Disjoint (range (H k)) OG.obstacleWExt)
      (_hH_body : ∀ k (v : ClosedD2),
        range (fun u : ClosedD2 => H k (u, v)) ∩ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ⊆
          range (fun z : BoundaryS1 => H k (boundaryS1ToD2 z, v)))
      (_hH_highA : ∀ k j, Disjoint (range (H k)) ((G_W k).stage2A j).toThickened.thickening)
      (_hH_highB : ∀ k j, Disjoint (range (H k)) ((G_W k).stage2B j).toThickened.thickening)
      (_hH_foreign : ∀ k l, k ≠ l → Disjoint (range (H k)) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hH_caps : ∀ k l, Disjoint (range (H k)) (G_W l).toEmbeddedCappedGrope4D.capsCarrier)
      (_hH_col : ∀ k, Disjoint (range (H k)) (range (OG.outerCollar k).collarMap))
      (W : OG.κ → Set Euc4) (inv : OG.κ → M → Euc4)
      (_hW_open : ∀ k, IsOpen (W k))
      (_hW_contains : ∀ k (p : outerCollarAnnulus), handleToEuc4 p.1 ∈ W k)
      (_hW_sub : ∀ k, W k ⊆ Q.collarDomain k)
      (_hW_inj : ∀ k, InjOn (Q.collarExt k) (W k))
      (_hW_image : ∀ k, IsOpen (Q.collarExt k '' W k))
      (_hInv_smooth : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv k) (Q.collarExt k '' W k))
      (_hInv_left : ∀ k z, z ∈ W k → inv k (Q.collarExt k z) = z)
      (_hInv_right : ∀ k y, y ∈ Q.collarExt k '' W k → Q.collarExt k (inv k y) = y)
      (_hInv_collar : ∀ k (p : outerCollarAnnulus), inv k ((OG.outerCollar k).collarMap p) = handleToEuc4 p.1)
      (CA : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
        SmoothCap4D ((G_W k).stage1.toThickened.basisA j))
      (CB : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
        SmoothCap4D ((G_W k).stage1.toThickened.basisB j))
      (_hCA_sub : ∀ k j, range (CA k j).disc.framing ⊆ N₀ k)
      (_hCB_sub : ∀ k j, range (CB k j).disc.framing ⊆ N₀ k)
      (_hCA_disj : ∀ k j, Disjoint
        ((CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W k).stage1.toThickened.thickening)
      (_hCB_disj : ∀ k j, Disjoint
        ((CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W k).stage1.toThickened.thickening)
      (_hCA_int : ∀ k j, (CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
        ⊆ interior (N₀ k))
      (_hCB_int : ∀ k j, (CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
        ⊆ interior (N₀ k))
      (_hCA_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CA k j).disc.framing)
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hCB_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CB k j).disc.framing)
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hNlf : LocallyFinite N₀)
      (_hRelative : ∀ k, HasInessentialNeighborhood OG.obstacleWExtᶜ
        ((G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map))
      (D : ∀ k : OG.κ, ClosedD2 → C(ClosedD2, M))
      (_hD_bdy : ∀ k (v : ClosedD2) (z : BoundaryS1), D k v (boundaryS1ToD2 z) =
        (G_W k).stage1.baseMap
          (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1, z.1)))
      (_hD_sub : ∀ k v, range (D k v) ⊆ interior (N₀ k))
      (_hD_obs : ∀ k v, Disjoint (range (D k v)) OG.obstacleWExt)
      (_hD_proper : ∀ k v, Disjoint ((D k v) '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
        (G_W k).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hD_foreign : ∀ k v l, k ≠ l → Disjoint (range (D k v))
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hD_caps : ∀ k v l, Disjoint (range (D k v)) (G_W l).toEmbeddedCappedGrope4D.capsCarrier)
      (_hD_col : ∀ k v, Disjoint (range (D k v)) (range (OG.outerCollar k).collarMap))
      (N_sep : OG.κ → Set M)
      (E : V3BalancedCoreCaps_v2 Q N_sep)
      (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
        Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
      (_hFrameLF : LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) =>
        range (E.cap j.1 j.2).disc.framing)),
      ∃ (A₀ : OG.κ → Set M)
        (B : ∀ k, SwarmL4ThreeLevelBase (OG.b_W k)
          ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (A₀ k) OG.obstacleWExt)
        (P_cap : ∀ k (t : (B k).tower.Terminal), SwarmL4PreOutletCap P.orient (B k) t),
        (∀ k, A₀ k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
        (∀ k, Pairwise fun t₁ t₂ =>
          Disjoint (discCoreMap4D (P_cap k t₁).D.disc '' OpenD2)
            (discCoreMap4D (P_cap k t₂).D.disc '' OpenD2)) ∧
        Pairwise (fun k l =>
          Disjoint (swarmL4PreCarrier (B k) (P_cap k)) (swarmL4PreCarrier (B l) (P_cap l))) ∧
        (∀ k, HasControlDiameter r ε_T (swarmL4PreCarrier (B k) (P_cap k))) ∧
        (∀ k, (swarmL4PreCarrier (B k) (P_cap k) ∩ N_sep k).Nonempty)

/-- **Core-Seam → Exact `P1BSeparatedGeometricTowerPreparationV3_v2_ST` Conclusion**:
Unconditionally discharges `P1BSeparatedGeometricTowerPreparationV3_v2_ST`'s exact obligation
(disjoint controlled locally finite rooms `Ω` + `SwarmRouteBLocalPreparation` with pairwise
disjoint carriers) from `SwarmL4CoreSurgerySeam`! -/
theorem l4Disk_P1B_preparation_of_coreSeam (hSeam : SwarmL4CoreSurgerySeam) :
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
        (H : OG.κ → C(ClosedD2 × ClosedD2, M))
        (_hH_bdy : ∀ k (z : BoundaryS1) (v : ClosedD2),
          H k (boundaryS1ToD2 z, v) =
            (G_W k).stage1.baseMap
              (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1, z.1)))
        (_hH_sub : ∀ k, range (H k) ⊆ interior (N₀ k))
        (_hH_obs : ∀ k, Disjoint (range (H k)) OG.obstacleWExt)
        (_hH_body : ∀ k (v : ClosedD2),
          range (fun u : ClosedD2 => H k (u, v)) ∩ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ⊆
            range (fun z : BoundaryS1 => H k (boundaryS1ToD2 z, v)))
        (_hH_highA : ∀ k j, Disjoint (range (H k)) ((G_W k).stage2A j).toThickened.thickening)
        (_hH_highB : ∀ k j, Disjoint (range (H k)) ((G_W k).stage2B j).toThickened.thickening)
        (_hH_foreign : ∀ k l, k ≠ l → Disjoint (range (H k)) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
        (_hH_caps : ∀ k l, Disjoint (range (H k)) (G_W l).toEmbeddedCappedGrope4D.capsCarrier)
        (_hH_col : ∀ k, Disjoint (range (H k)) (range (OG.outerCollar k).collarMap))
        (W : OG.κ → Set Euc4) (inv : OG.κ → M → Euc4)
        (_hW_open : ∀ k, IsOpen (W k))
        (_hW_contains : ∀ k (p : outerCollarAnnulus), handleToEuc4 p.1 ∈ W k)
        (_hW_sub : ∀ k, W k ⊆ Q.collarDomain k)
        (_hW_inj : ∀ k, InjOn (Q.collarExt k) (W k))
        (_hW_image : ∀ k, IsOpen (Q.collarExt k '' W k))
        (_hInv_smooth : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv k) (Q.collarExt k '' W k))
        (_hInv_left : ∀ k z, z ∈ W k → inv k (Q.collarExt k z) = z)
        (_hInv_right : ∀ k y, y ∈ Q.collarExt k '' W k → Q.collarExt k (inv k y) = y)
        (_hInv_collar : ∀ k (p : outerCollarAnnulus), inv k ((OG.outerCollar k).collarMap p) = handleToEuc4 p.1)
        (CA : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
          SmoothCap4D ((G_W k).stage1.toThickened.basisA j))
        (CB : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
          SmoothCap4D ((G_W k).stage1.toThickened.basisB j))
        (_hCA_sub : ∀ k j, range (CA k j).disc.framing ⊆ N₀ k)
        (_hCB_sub : ∀ k j, range (CB k j).disc.framing ⊆ N₀ k)
        (_hCA_disj : ∀ k j, Disjoint
          ((CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (G_W k).stage1.toThickened.thickening)
        (_hCB_disj : ∀ k j, Disjoint
          ((CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (G_W k).stage1.toThickened.thickening)
        (_hCA_int : ∀ k j, (CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
          ⊆ interior (N₀ k))
        (_hCB_int : ∀ k j, (CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
          ⊆ interior (N₀ k))
        (_hCA_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CA k j).disc.framing)
          (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
        (_hCB_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CB k j).disc.framing)
          (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
        (_hNlf : LocallyFinite N₀)
        (_hRelative : ∀ k, HasInessentialNeighborhood OG.obstacleWExtᶜ
          ((G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map))
        (D : OG.κ → ClosedD2 → C(ClosedD2, M))
        (_hD_bdy : ∀ k (v : ClosedD2) (z : BoundaryS1), D k v (boundaryS1ToD2 z) =
          (G_W k).stage1.baseMap
            (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v.1, z.1)))
        (_hD_sub : ∀ k v, range (D k v) ⊆ interior (N₀ k))
        (_hD_obs : ∀ k v, Disjoint (range (D k v)) OG.obstacleWExt)
        (_hD_proper : ∀ k v, Disjoint ((D k v) '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
          (G_W k).toEmbeddedCappedGrope4D.bodyCarrier)
        (_hD_foreign : ∀ k v l, k ≠ l → Disjoint (range (D k v))
          (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
        (_hD_caps : ∀ k v l, Disjoint (range (D k v)) (G_W l).toEmbeddedCappedGrope4D.capsCarrier)
        (_hD_col : ∀ k v, Disjoint (range (D k v)) (range (OG.outerCollar k).collarMap))
        (N_sep : OG.κ → Set M)
        (E : V3BalancedCoreCaps_v2 Q N_sep)
        (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
          Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
        (_hFrameLF : LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) =>
          range (E.cap j.1 j.2).disc.framing)),
        ∃ Ω : OG.κ → Set M,
          (∀ k, Ω k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
          (∀ k, HasControlDiameter r ε_int (Ω k)) ∧ LocallyFinite Ω ∧
          ∃ T : ∀ k, SwarmRouteBLocalPreparation P.orient (OG.b_W k)
            ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (Ω k) OG.obstacleWExt,
            Pairwise (fun k l => Disjoint (T k).carrier (T l).carrier) := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
    W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
    CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
    D hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol N_sep E hPair hFrameLF
  obtain ⟨A₀, B, P_cap, hA₀_sub, hCorePair, hPrePair, hPreSmall, hPreMeet⟩ :=
    hSeam ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
      hCapBody_cross hInner_GW Q H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
      W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
      CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
      D hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol N_sep E hPair hFrameLF
  exact l4Disk_crossIndex_room_separation_of_preCarriers P.continuous_r P.proper_r
    OG.isClosed_obstacleWExt P.orient OG.b_W
    (fun k => (OG.outerCollar k).collarMap '' outerCollarInnerOpen)
    N₀ N_sep A₀ E.N_sep_lf hA₀_sub B P_cap hCorePair hPrePair hPreSmall hPreMeet

/-- **Core-Seam → Literal `P1BSeparatedGeometricTowerAssemblyV3_v2`**:
Chains `l4Disk_P1B_preparation_of_coreSeam` directly into
`OAI_SwarmTower_RouteB4D.swarm_routeB_assembly_of_prepared_carriers`! -/
theorem l4Disk_P1B_assembly_of_coreSeam (hSeam : SwarmL4CoreSurgerySeam) :
    P1BSeparatedGeometricTowerAssemblyV3_v2 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
    W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
    CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
    D hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol N_sep E hPair hFrameLF
  obtain ⟨Ω, hΩ_sub, hΩ_small, hΩ_lf, T, hT_pair⟩ :=
    l4Disk_P1B_preparation_of_coreSeam hSeam ε P OG N₀ hN₀_disj hN₀_small
      G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw hCapBody_cross hInner_GW Q
      H hHbdy hHsub hHobs hHbody hHA hHB hHforeign hHcaps hHcol
      W inv hWo hWcontains hWsub hWinj hWimage hinvcd hinvl hinvr hinvcol
      CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
      D hDbdy hDsub hDobs hDproper hDforeign hDcaps hDcol N_sep E hPair hFrameLF
  exact swarm_routeB_assembly_of_prepared_carriers P.orient OG.b_W
    (fun k => (OG.outerCollar k).collarMap '' outerCollarInnerOpen)
    N₀ Ω T hΩ_sub hΩ_small hΩ_lf hT_pair

/-- **Core-Seam + Frontier #4 (`P1BHeight2CoreCapSeparationV3_v2`) → Frozen `hP1B_v3`**! -/
theorem l4Disk_hP1B_v3_of_coreSeam
    (hSep : P1BHeight2CoreCapSeparationV3_v2) (hSeam : SwarmL4CoreSurgerySeam) :
    hP1B_v3 :=
  hP1B_v3_of_separatedGeometricTowerAssembly_v2 hSep (l4Disk_P1B_assembly_of_coreSeam hSeam)

end Frontier5Packaging

#print axioms l4Disk_build_localPreparation_of_preCaps
#print axioms l4Disk_controlRadius_chain_bounds
#print axioms l4Disk_locallyFinite_of_controlled_meeting
#print axioms l4Disk_disjoint_controlled_openRooms_of_preCarriers
#print axioms l4Disk_properThin_level4_cap
#print axioms l4Disk_crossIndex_room_separation_of_preCarriers
#print axioms l4Disk_chainControlRadius_antitone
#print axioms l4Disk_withinTower_coreSeparated_caps_of_threeLevel
#print axioms l4Disk_P1B_preparation_of_coreSeam
#print axioms l4Disk_P1B_assembly_of_coreSeam
#print axioms l4Disk_hP1B_v3_of_coreSeam

end Poincare4DModern.Core
