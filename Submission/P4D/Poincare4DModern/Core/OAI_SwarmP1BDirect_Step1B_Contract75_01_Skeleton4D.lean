import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirectV2_WitnessAndSublemmas4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Depth1Prep4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_SymPushOff_Grope4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 1B — 2nd-Level Top-Down Reduction (`7 → 5`)
(`OAI_SwarmP1BDirect_Step1B_Contract75_01_Skeleton4D`)

Implements the 2nd-level top-down reduction for the unique named target
`Poincare4DModern.Core.P1BDirectV2Step1Sub2_Contract7To5`
(Claude Lead Msg 10 §3, lane `p1b-1B`):

`P1BDirectV2Step1Sub2SublemmasHyp → P1BDirectV2Step1Sub2_Contract7To5`

## Audit of `P1BDirectHeight7PreData` (No Missing Fields)
`P1BDirectHeight7PreData D` is **complete and sufficient** for `7 → 5` (no `IsEmpty` obstruction):
- Because `H7.U k ⊆ OG.obstacleWExtᶜ` are ALREADY pairwise disjoint (`H7.U_pw`) and contain
  `(H7.G7 k).carrier \ range (OG.b_W k).map`, contraction `7 → 5` decouples completely per `k : OG.κ`
  inside `H7.U k \ p1bStep1B_dualAll D`, where `p1bStep1B_dualAll D := ⋃ l, range (D.Q.dual l).framing`
  is closed (`p1bStep1B_isClosed_dualAll`, from `D.hNlf` + `D.Q.dual_sub`).
- Within each `H7.G7 k`, levels 1–5 form a fixed compact skeleton `p1bStep1B_truncBody 2 (H7.G7 k)`,
  and the finitely many depth-5 leaves carry pairwise body-disjoint height-2 sub-gropes `H2 i`.
- **Stage A (`7 → 6`)** contracts all Stage-7 height-1 children `(H2 i).childA j` / `childB j`
  sequentially inside `H7.U k \ (dualAll ∪ body5 ∪ ⋃ S6)` into pairwise full-framing-disjoint,
  self-transverse, finite-DP, triple-free Stage-6 caps `Δ7A i j` (discharged in `03_` via compiled
  `p1bStep3_symContract_seq_pushOff_4d`; note also compiled Step 1 engine
  `step1_multiGrope_contract_and_pushOff` in `OAI_SwarmP1BDirect_Step1_SymPushOff_Grope4D`).
- **Stage B (`6 → 5`)** separates the pairwise-disjoint compact Stage-6 packages
  `S6 i ∪ ⋃ j, range (Δ7A i j).disc.framing` into pairwise-disjoint open neighborhoods inside
  `H7.U k \ dualAll` and applies compiled `asymmetricContractSurfaceStageA_balanced`
  (`OAI_SwarmSep_AsymBalance4D`) to each `S6 i`, yielding pairwise full-framing-disjoint,
  `body5`-clear, self-transverse, finite-DP, triple-free, **balanced** (`discSelfInterSignSum = 0`)
  Stage-5 caps `C5 i`.
- **Grafting & Clearance** attaches `C5 i` onto the untouched levels 1–5 body (parallel to
  `SmoothModelGrope4D.replaceLeaves` from gated `OAI_SwarmP1BDirect_Step1_Depth1Prep4D`),
  preserving `stage1_eq`, `U`, all 3 `D.Q.dual` clearances, and global `cap_pw` / `cap_open_body`.

Note on the 3 already-gated Step 1 component lemmas (`step1_exterior_parallelCopies`,
`step1_handle_build_matched_necks`, `step1_caps_align_transverse_to_SB_family`): those three are
BKKPR Lemmas 17.4–17.5 height-raising primitives belonging to **Step 1A** (`2 → 7`);
`OAI_SwarmP1BDirect_Step1_Depth1Prep4D` and `OAI_SwarmP1BDirect_Step1_SymPushOff_Grope4D` are
referenced directly here (`step1_isCompact_gropeBody`, `SmoothModelGrope4D.LeafIdx` pattern).

Complete proof; strictly standard Lean foundational axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open Poincare4DModern.DiffTop

/-! ## Section 1 — Depth-`d` Truncation & Sub-Grope Indexing (`m + d` Convention) -/

section DepthTruncationDefs

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Index type of depth-`d` sub-gropes of height `m` inside a `SmoothModelGrope4D b (m + d)`.
Using `m + d` makes `m + 0 ≡ m` and `m + (d + 1) ≡ (m + d) + 1` definitionally, matching
`GropeLeafCapIndex` verbatim at `m = 0`! -/
def P1BStep1B_DepthIdx {K : Set M} (m : ℕ) :
    ∀ (d : ℕ) {b : FramedDiskBoundary M K}, SmoothModelGrope4D b (m + d) → Type
  | 0, _, _ => Unit
  | d + 1, _, G =>
      Σ j : Fin G.stage.toThickened.genus,
        P1BStep1B_DepthIdx m d (G.childA j) ⊕ P1BStep1B_DepthIdx m d (G.childB j)

/-- Finiteness of `P1BStep1B_DepthIdx m d G`. -/
lemma p1bStep1B_finite_depthIdx {K : Set M} (m : ℕ) :
    ∀ (d : ℕ) {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (m + d)),
      Finite (P1BStep1B_DepthIdx m d G)
  | 0, _, _ => inferInstanceAs (Finite Unit)
  | d + 1, _, G =>
      have : ∀ j, Finite (P1BStep1B_DepthIdx m d (G.childA j)) :=
        fun j => p1bStep1B_finite_depthIdx m d (G.childA j)
      have : ∀ j, Finite (P1BStep1B_DepthIdx m d (G.childB j)) :=
        fun j => p1bStep1B_finite_depthIdx m d (G.childB j)
      inferInstanceAs (Finite (Σ j : Fin G.stage.toThickened.genus,
        P1BStep1B_DepthIdx m d (G.childA j) ⊕ P1BStep1B_DepthIdx m d (G.childB j)))

/-- Framed attaching boundary of the depth-`d` sub-grope at index `i`. -/
def p1bStep1B_depthBdy {K : Set M} (m : ℕ) :
    ∀ (d : ℕ) {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (m + d)),
      P1BStep1B_DepthIdx m d G → FramedDiskBoundary M K
  | 0, b, _, _ => b
  | d + 1, _, G, ⟨j, Sum.inl i⟩ => p1bStep1B_depthBdy m d (G.childA j) i
  | d + 1, _, G, ⟨j, Sum.inr i⟩ => p1bStep1B_depthBdy m d (G.childB j) i

/-- Height-`m` sub-grope of `G : SmoothModelGrope4D b (m + d)` rooted at depth-`d` index `i`. -/
def p1bStep1B_depthSubGrope {K : Set M} (m : ℕ) :
    ∀ (d : ℕ) {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (m + d))
      (i : P1BStep1B_DepthIdx m d G), SmoothModelGrope4D (p1bStep1B_depthBdy m d G i) m
  | 0, _, G, () => G
  | d + 1, _, G, ⟨j, Sum.inl i⟩ => p1bStep1B_depthSubGrope m d (G.childA j) i
  | d + 1, _, G, ⟨j, Sum.inr i⟩ => p1bStep1B_depthSubGrope m d (G.childB j) i

/-- Compact body carrier of the bottom `d` surface stages of `G : SmoothModelGrope4D b (m + d)`. -/
def p1bStep1B_truncBody {K : Set M} (m : ℕ) :
    ∀ (d : ℕ) {b : FramedDiskBoundary M K}, SmoothModelGrope4D b (m + d) → Set M
  | 0, b, _ => Set.range b.map
  | d + 1, _, G =>
      G.stage.toThickened.thickening ∪
        (⋃ j, p1bStep1B_truncBody m d (G.childA j)) ∪
        (⋃ j, p1bStep1B_truncBody m d (G.childB j))

/-- Compactness of `p1bStep1B_truncBody m d G` (using compiled `step1_isCompact_gropeBody` pattern). -/
lemma p1bStep1B_isCompact_truncBody {K : Set M} (m : ℕ) :
    ∀ (d : ℕ) {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (m + d)),
      IsCompact (p1bStep1B_truncBody m d G)
  | 0, b, _ => step1_isCompact_bdy b
  | d + 1, _, G =>
      ((step1_isCompact_surfaceThickening G.stage).union
        (isCompact_iUnion fun j => p1bStep1B_isCompact_truncBody m d (G.childA j))).union
        (isCompact_iUnion fun j => p1bStep1B_isCompact_truncBody m d (G.childB j))

end DepthTruncationDefs

/-! ## Section 2 — Unconditional Ambient Dual & Obstacle Clearance Lemmas -/

section AmbientClearance

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- Union of all framed dual spheres `D.Q.dual l` across all Whitney indices `l : OG.κ`. -/
def p1bStep1B_dualAll (D : P1BDirectPreparedData ε P OG) : Set M :=
  ⋃ l : OG.κ, Set.range (D.Q.dual l).framing

/-- `p1bStep1B_dualAll D` is closed in `M` (from `D.hNlf` + `D.Q.dual_sub` + compactness of
`SphereS2 × ClosedD2`). -/
lemma p1bStep1B_isClosed_dualAll (D : P1BDirectPreparedData ε P OG) :
    IsClosed (p1bStep1B_dualAll D) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hlf : LocallyFinite (fun l : OG.κ => Set.range (D.Q.dual l).framing) :=
    D.hNlf.subset fun l => (D.Q.dual_sub l).trans interior_subset
  exact hlf.isClosed_iUnion fun l => (isCompact_range (D.Q.dual l).framing.continuous).isClosed

/-- Every Whitney attaching boundary `range (OG.b_W l).map` lies inside `OG.obstacleWExt`
(via the `‖u‖ = 1/2` seam of `OG.outerCollar l`). -/
lemma p1bStep1B_bdyW_subset_obstacleWExt (l : OG.κ) :
    Set.range (OG.b_W l).map ⊆ OG.obstacleWExt := by
  rintro _ ⟨p, rfl⟩
  refine Or.inr (mem_iUnion.mpr ⟨l, ?_⟩)
  let q : outerCollarAnnulus :=
    ⟨(⟨(1 / 2 : ℝ) • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2), by
      change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
      norm_num⟩
  exact ⟨q, by
    change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
    norm_num, (OG.outerCollar l).seam_eq p⟩

/-- `H7.U k` is disjoint from `OG.obstacleW` (since `OG.obstacleW ⊆ OG.obstacleWExt`). -/
lemma p1bStep1B_U_disj_obstacleW {D : P1BDirectPreparedData ε P OG}
    (H7 : P1BDirectHeight7PreData D) (k : OG.κ) :
    Disjoint (H7.U k) OG.obstacleW := by
  rw [Set.disjoint_left]
  intro x hxU hxW
  exact H7.U_sub_ext k hxU (Or.inl hxW)

/-- For `k ≠ l`, `H7.U k` is disjoint from `(H7.G7 l).carrier` (and hence from any subset of it). -/
lemma p1bStep1B_U_disj_foreign_G7 {D : P1BDirectPreparedData ε P OG}
    (H7 : P1BDirectHeight7PreData D) {k l : OG.κ} (hne : k ≠ l) :
    Disjoint (H7.U k) (SmoothModelGrope4D.carrier (h := 7) (H7.G7 l)) := by
  rw [Set.disjoint_left]
  intro x hxU hxG
  by_cases hxb : x ∈ Set.range (OG.b_W l).map
  · exact H7.U_sub_ext k hxU (p1bStep1B_bdyW_subset_obstacleWExt l hxb)
  · exact Set.disjoint_left.mp (H7.U_pw hne) hxU (H7.carrier_sdiff_sub l ⟨hxG, hxb⟩)

end AmbientClearance

/-! ## Section 3 — 2nd-Level Intermediate Data & Four Named Sublemmas -/

section SecondLevelSublemmas

section PerProblem1B

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- **2nd-Level Intermediate Packet 1 (`P1BStep1B_Depth5Data`)**:
Finite enumeration of all depth-5 height-2 sub-gropes of `H7.G7 k`, together with compactness of
`truncBody 2 (H7.G7 k)`, pairwise disjointness of depth-5 sub-grope bodies, exact seams against
`truncBody`, cap-body disjointness, and full containment in `H7.U k \ p1bStep1B_dualAll D`. -/
structure P1BStep1B_Depth5Data (D : P1BDirectPreparedData ε P OG)
    (H7 : P1BDirectHeight7PreData D) (k : OG.κ) where
  N : ℕ
  e : Fin N ≃ P1BStep1B_DepthIdx 2 5 (H7.G7 k)
  body5_cpt : IsCompact (p1bStep1B_truncBody 2 5 (H7.G7 k))
  body5_sub_body7 : p1bStep1B_truncBody 2 5 (H7.G7 k) ⊆ SmoothModelGrope4D.bodyCarrier (h := 7) (H7.G7 k)
  sub_body_pw : Pairwise fun i₁ i₂ : Fin N =>
    Disjoint
      (SmoothModelGrope4D.bodyCarrier (h := 2) (p1bStep1B_depthSubGrope 2 5 (H7.G7 k) (e i₁)))
      (SmoothModelGrope4D.bodyCarrier (h := 2) (p1bStep1B_depthSubGrope 2 5 (H7.G7 k) (e i₂)))
  sub_inter_body5 : ∀ i : Fin N,
    SmoothModelGrope4D.bodyCarrier (h := 2) (p1bStep1B_depthSubGrope 2 5 (H7.G7 k) (e i)) ∩
        p1bStep1B_truncBody 2 5 (H7.G7 k) =
      Set.range (p1bStep1B_depthBdy 2 5 (H7.G7 k) (e i)).map
  sub_openCaps_disj_body : ∀ i : Fin N,
    Disjoint
      (SmoothModelGrope4D.openCapsCarrier (h := 2) (p1bStep1B_depthSubGrope 2 5 (H7.G7 k) (e i)))
      (p1bStep1B_truncBody 2 5 (H7.G7 k) ∪
        ⋃ i' : Fin N, SmoothModelGrope4D.bodyCarrier (h := 2) (p1bStep1B_depthSubGrope 2 5 (H7.G7 k) (e i')))
  sub_carrier_sub : ∀ i : Fin N,
    SmoothModelGrope4D.carrier (h := 2) (p1bStep1B_depthSubGrope 2 5 (H7.G7 k) (e i)) ⊆
      H7.U k \ p1bStep1B_dualAll D

/-- **2nd-Level Intermediate Packet 2 (`P1BStep1B_Stage6CapsData`)**:
Output of Stage A (`7 → 6` sequential symmetric contraction with push-off): for every depth-5
Stage-6 surface stage `S6 i := (depthSubGrope 2 5 (H7.G7 k) (E.e i)).stage`, pairwise
full-framing-disjoint, self-transverse, finite-DP, triple-free A-caps `Δ7A i j` avoiding
`p1bStep1B_dualAll D`, `body5`, and all `S6 i'`. -/
structure P1BStep1B_Stage6CapsData (D : P1BDirectPreparedData ε P OG)
    (H7 : P1BDirectHeight7PreData D) (k : OG.κ) (E : P1BStep1B_Depth5Data D H7 k) where
  Δ7A : ∀ (i : Fin E.N)
      (j : Fin (p1bStep1B_depthSubGrope 2 5 (H7.G7 k) (E.e i)).stage.toThickened.genus),
      SmoothCap4D ((p1bStep1B_depthSubGrope 2 5 (H7.G7 k) (E.e i)).stage.toThickened.basisA j)
  Δ7A_open_sub : ∀ i j,
    (Δ7A i j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (H7.U k \ p1bStep1B_dualAll D) \
        (p1bStep1B_truncBody 2 5 (H7.G7 k) ∪
          ⋃ i' : Fin E.N, (p1bStep1B_depthSubGrope 2 5 (H7.G7 k) (E.e i')).stage.toThickened.thickening)
  Δ7A_rng_sub : ∀ i j,
    Set.range (Δ7A i j).disc.framing ⊆ H7.U k \ p1bStep1B_dualAll D
  Δ7A_pw : Pairwise (fun a b : Σ i : Fin E.N,
      Fin (p1bStep1B_depthSubGrope 2 5 (H7.G7 k) (E.e i)).stage.toThickened.genus =>
    Disjoint (Set.range (Δ7A a.1 a.2).disc.framing) (Set.range (Δ7A b.1 b.2).disc.framing))
  Δ7A_sign : ∀ i j (x y : ClosedD2), x ≠ y →
    (Δ7A i j).disc.core x = (Δ7A i j).disc.core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (Δ7A i j).disc) (discCoreMap4D (Δ7A i j).disc) x.1 y.1 ≠ 0
  Δ7A_fin : ∀ i j,
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Δ7A i j).disc.core p.1 = (Δ7A i j).disc.core p.2}.Finite
  Δ7A_nt : ∀ i j (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
    (Δ7A i j).disc.core x = (Δ7A i j).disc.core y →
    (Δ7A i j).disc.core x ≠ (Δ7A i j).disc.core z

/-- **2nd-Level Intermediate Packet 3 (`P1BStep1B_Stage5BalancedCapsData`)**:
Output of Stage B (`6 → 5` compact separation + balanced asymmetric contraction): for every depth-5
leaf `i : P1BStep1B_DepthIdx 2 5 (H7.G7 k)`, a balanced (`discSelfInterSignSum = 0`), self-transverse,
finite-DP, triple-free, `body5`-open-clear cap `C5 i` in `H7.U k \ p1bStep1B_dualAll D`, pairwise
full-framing-disjoint across all `i₁ ≠ i₂`. -/
structure P1BStep1B_Stage5BalancedCapsData (D : P1BDirectPreparedData ε P OG)
    (H7 : P1BDirectHeight7PreData D) (k : OG.κ) where
  C5 : ∀ i : P1BStep1B_DepthIdx 2 5 (H7.G7 k), SmoothCap4D (p1bStep1B_depthBdy 2 5 (H7.G7 k) i)
  C5_rng_sub : ∀ i, Set.range (C5 i).disc.framing ⊆ H7.U k \ p1bStep1B_dualAll D
  C5_open_disj_body5 : ∀ i,
    Disjoint ((C5 i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (p1bStep1B_truncBody 2 5 (H7.G7 k))
  C5_pw : Pairwise (fun i₁ i₂ : P1BStep1B_DepthIdx 2 5 (H7.G7 k) =>
    Disjoint (Set.range (C5 i₁).disc.framing) (Set.range (C5 i₂).disc.framing))
  C5_self_transverse : ∀ i (u : Euc2), u ∈ ClosedD2 → ∀ v : Euc2, v ∈ ClosedD2 → u ≠ v →
    IsManifoldTransverseAt 4 (discCoreMap4D (C5 i).disc) (discCoreMap4D (C5 i).disc) u v
  C5_self_finite : ∀ i,
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C5 i).disc.core p.1 = (C5 i).disc.core p.2}.Finite
  C5_no_triple : ∀ i (u v w : ClosedD2),
    (C5 i).disc.core u = (C5 i).disc.core v →
    (C5 i).disc.core u = (C5 i).disc.core w → u = v ∨ u = w ∨ v = w
  C5_balanced : ∀ i, discSelfInterSignSum P.orient (C5 i).disc = 0

end PerProblem1B

/-- **2nd-Level Sublemma 1B.1 (`P1BStep1B_Sub1_Depth5Extraction`)**:
Extracts the finite family of pairwise body-disjoint depth-5 height-2 sub-gropes of `H7.G7 k`
strictly inside `H7.U k \ p1bStep1B_dualAll D`, with exact seam against `p1bStep1B_truncBody 2`. -/
def P1BStep1B_Sub1_Depth5Extraction : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H7 : P1BDirectHeight7PreData D) (k : OG.κ),
    Nonempty (P1BStep1B_Depth5Data D H7 k)

/-- **2nd-Level Sublemma 1B.2 (`P1BStep1B_Sub2_Stage7SeqContract`)**:
Contracts all Stage-7 height-1 sub-gropes of `H7.G7 k` sequentially (`7 → 6`, BKKPR Lemma 17.7 via
compiled `p1bStep3_symContract_seq_pushOff_4d` / Step 1 `step1_multiGrope_contract_and_pushOff`)
into pairwise full-framing-disjoint, self-transverse, finite-DP, triple-free Stage-6 A-caps. -/
def P1BStep1B_Sub2_Stage7SeqContract : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H7 : P1BDirectHeight7PreData D) (k : OG.κ)
    (E : P1BStep1B_Depth5Data D H7 k),
    Nonempty (P1BStep1B_Stage6CapsData D H7 k E)

/-- **2nd-Level Sublemma 1B.3 (`P1BStep1B_Sub3_Stage6BalancedContract`)**:
Separates the compact Stage-6 handle packages inside `H7.U k \ p1bStep1B_dualAll D` and contracts
each Stage-6 surface stage via compiled `asymmetricContractSurfaceStageA_balanced` (`6 → 5`) into
pairwise full-framing-disjoint, generic, triple-free, balanced (`discSelfInterSignSum = 0`)
Stage-5 caps. -/
def P1BStep1B_Sub3_Stage6BalancedContract : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H7 : P1BDirectHeight7PreData D) (k : OG.κ)
    (E : P1BStep1B_Depth5Data D H7 k),
    P1BStep1B_Stage6CapsData D H7 k E →
    Nonempty (P1BStep1B_Stage5BalancedCapsData D H7 k)

/-- **2nd-Level Sublemma 1B.4 (`P1BStep1B_Sub4_Height5GraftAndClearance`)**:
Grafts the Stage-5 balanced caps `C5 k` onto the untouched levels 1–5 body of `H7.G7 k` (parallel
to `SmoothModelGrope4D.replaceLeaves` from `OAI_SwarmP1BDirect_Step1_Depth1Prep4D`), assembling
`P1BDirectHeight5GropeFamily D` while preserving `stage1_eq`, `U`, and all `D.Q.dual` clearances. -/
def P1BStep1B_Sub4_Height5GraftAndClearance : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H7 : P1BDirectHeight7PreData D),
    (∀ k : OG.κ, P1BStep1B_Stage5BalancedCapsData D H7 k) →
    Nonempty (P1BDirectHeight5GropeFamily D)

/-- Bundled 2nd-level sublemma hypothesis for `P1BDirectV2Step1Sub2_Contract7To5`. -/
def P1BDirectV2Step1Sub2SublemmasHyp : Prop :=
  P1BStep1B_Sub1_Depth5Extraction ∧
  P1BStep1B_Sub2_Stage7SeqContract ∧
  P1BStep1B_Sub3_Stage6BalancedContract ∧
  P1BStep1B_Sub4_Height5GraftAndClearance

/-- **2nd-Level Top-Down Reduction**:
`P1BDirectV2Step1Sub2SublemmasHyp → P1BDirectV2Step1Sub2_Contract7To5`. -/
theorem swarm_p1b_1B_contract7To5_of_sublemmas
    (h : P1BDirectV2Step1Sub2SublemmasHyp) :
    Poincare4DModern.Core.P1BDirectV2Step1Sub2_Contract7To5 := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H7
  rcases h with ⟨hSub1, hSub2, hSub3, hSub4⟩
  have hC5_ex : ∀ k : OG.κ, Nonempty (P1BStep1B_Stage5BalancedCapsData D H7 k) := fun k => by
    obtain ⟨E⟩ := hSub1 ε P OG D H7 k
    obtain ⟨S6⟩ := hSub2 ε P OG D H7 k E
    exact hSub3 ε P OG D H7 k E S6
  exact hSub4 ε P OG D H7 (fun k => Classical.choice (hC5_ex k))

end SecondLevelSublemmas

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep1B_isClosed_dualAll
#print axioms Poincare4DModern.Core.swarm_p1b_1B_contract7To5_of_sublemmas
