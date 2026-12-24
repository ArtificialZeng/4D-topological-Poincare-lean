import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_V2Interface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ProperAssembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_Round04D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_NormalExit4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_FactoryClearance4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18WholeCapThinning4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Cross-Shell Separation Engine (Part 1) — Single-Grope Balanced Caps, Simultaneous Exterior Collars & Full-Clear Round-1 Rooms

Defines the minimal, clean single-grope balanced-cap input structure
`SwarmSepSingleGropeBalancedCaps Q k` for Frontier #4 (`P1BHeight2CoreCapSeparationV3_v2`),
and proves all unconditional single-grope and radial-shell infrastructure:

1. **Minimal Single-Grope Balanced-Cap Input (`SwarmSepSingleGropeBalancedCaps Q k`)**:
   Per-grope balanced (`discSelfInterSignSum = 0`), self-transverse, finite, triple-free,
   within-grope pairwise core-disjoint, body-clear, dual-clear, obstacle-clear top caps
   living inside the `gropeHeightRaisingRadius δ_out`-controlled neighborhood `N₀ k`.
2. **Unconditional Single-Grope Upgrades**:
   - `SwarmSepSingleGropeBalancedCaps.exists_withinSeparatedFrames`: upgrades within-grope
     core disjointness to within-grope pairwise full-frame disjointness preserving core maps,
     signs, and `discSelfInterSignSum = 0`.
   - `SwarmSepSingleGropeBalancedCaps.exists_standardizedExtCollars`: simultaneously standardizes
     the exterior collar of EVERY top cap `i : Height2CapIndex (G_W k)` via
     `OAI_SwarmSep_ExteriorCollar4D.exists_cap_standardized_extCollar_ST` inside pairwise-disjoint
     open collar rooms, preserving within-grope full-frame disjointness, `N₀ k` containment,
     all body/dual/obstacle clearances, double points, signs, and `discSelfInterSignSum = 0`.
3. **Direct Compact Interior Packets & Full-Clear Round-1 Open Rooms**:
   - `swarm_crossShell_compactInteriorPackets`: direct compact interior truncation on ANY
     `∀ k, SwarmSepSingleGropeBalancedCaps Q k` (without requiring `collar_eq` to raw caps).
   - `swarm_crossShell_oddRoundOneOpen_fullClear`: constructs pairwise-disjoint open Round-1
     rooms `V' q := V q \ R_odd q` avoiding `OG.obstacleWExt`, all bodies, all duals, closed `Z₀`,
     AND all full frames (including outer collars) of every OTHER odd shell `q' ≠ q`.
4. **Unconditional Adjacent-Shell-Clear Global Assembly & Formal Native-Push Obstruction**:
   - `swarm_crossShell_v3BalancedCoreCaps_v2_of_adjacentClear`: proves unconditionally that
     cross-index core clearance on adjacent shells (`|shell k - shell l| ≤ 1`) immediately
     yields `Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W))`.
   - `swarm_crossShell_nativePush_obstructed_on_singleGrope`: formal corollary of
     `OAI_SwarmSep_NormalExit4D` documenting why native finger-pushing (`FinitePush4D`)
     cannot exit across `‖u‖ = 1` inside `sepSurgeryOpen Q k`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff BigOperators
open Poincare4DModern.DiffTop

/-! ## Part 1 — Height-2 Stage-2 Exterior Core Body & Indexing Helpers -/

section Stage2CoreHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

/-- Compactness of the model 4D thickened punctured torus `modelPuncturedTorus4D`. -/
lemma crossShell_isCompact_modelPuncturedTorus4D : IsCompact modelPuncturedTorus4D := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
    ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  refine (hcl.isCompact.prod isCompact_univ).image ?_
  unfold torusThickMap
  exact contDiff_euc2ProdToEuc4.continuous.comp
    (((continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
     ((continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))

/-- The compact exterior core body of a `SmoothModelHeight2Grope4D`: Stage-1 punctured
tori plus all Stage-2 branch thickenings. Strictly avoids the root attaching seam `range b.map`
while containing every top-cap attaching boundary `height2CapBoundary G i`. -/
def crossShellExtCoreBody (G : SmoothModelHeight2Grope4D b) : Set M :=
  (⋃ j : Fin G.stage1.toThickened.genus, G.stage1.torusMap j '' modelPuncturedTorus4D) ∪
  (⋃ j : Fin G.stage1.toThickened.genus, (G.stage2A j).toThickened.thickening) ∪
  (⋃ j : Fin G.stage1.toThickened.genus, (G.stage2B j).toThickened.thickening)

lemma isCompact_crossShellExtCoreBody (G : SmoothModelHeight2Grope4D b) :
    IsCompact (crossShellExtCoreBody G) := by
  refine ((isCompact_iUnion fun j => crossShell_isCompact_modelPuncturedTorus4D.image_of_continuousOn
    ((G.stage1.contMDiffOn_torusMap j).continuousOn.mono (G.stage1.torus_subset_dom j))).union
    (isCompact_iUnion fun j => (G.stage2A j).toThickened.isCompact_thickening)).union
    (isCompact_iUnion fun j => (G.stage2B j).toThickened.isCompact_thickening)

lemma crossShellExtCoreBody_subset_bodyCarrier (G : SmoothModelHeight2Grope4D b) :
    crossShellExtCoreBody G ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier := by
  refine union_subset (union_subset ?_ ?_) ?_
  · exact iUnion_subset fun j => sepHeight2_rootTorus_subset_body G j
  · exact iUnion_subset fun j =>
      (subset_iUnion (fun l => (G.stage2A l).toThickened.thickening) j).trans
        (subset_union_right.trans subset_union_left)
  · exact iUnion_subset fun j =>
      (subset_iUnion (fun l => (G.stage2B l).toThickened.thickening) j).trans subset_union_right

lemma crossShellExtCoreBody_disjoint_bdy (G : SmoothModelHeight2Grope4D b) :
    Disjoint (crossShellExtCoreBody G) (range b.map) := by
  refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
  · exact disjoint_iUnion_left.mpr fun j => torusMap_disjoint_bdy G.stage1 j
  · refine disjoint_iUnion_left.mpr fun j => ?_
    rw [Set.disjoint_left]
    intro x hx2 hxb
    have hmem : x ∈ (G.stage2A j).toThickened.thickening ∩ G.stage1.toThickened.thickening :=
      ⟨hx2, G.stage1.toThickened.bdry_subset hxb⟩
    rw [G.stage2A_inter_stage1 j] at hmem
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage1 j)
      ((G.stage1.basisA_subset_bdry j hmem).1) hxb
  · refine disjoint_iUnion_left.mpr fun j => ?_
    rw [Set.disjoint_left]
    intro x hx2 hxb
    have hmem : x ∈ (G.stage2B j).toThickened.thickening ∩ G.stage1.toThickened.thickening :=
      ⟨hx2, G.stage1.toThickened.bdry_subset hxb⟩
    rw [G.stage2B_inter_stage1 j] at hmem
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage1 j)
      ((G.stage1.basisB_subset_bdry j hmem).1) hxb

lemma height2CapBoundary_subset_crossShellExtCoreBody (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) :
    range (height2CapBoundary G i).map ⊆ crossShellExtCoreBody G := by
  apply (height2CapBoundary_subset_branch G i).trans
  rcases i with ⟨j, _⟩
  cases j with
  | inl l =>
    exact (subset_iUnion (fun q => (G.stage2A q).toThickened.thickening) l).trans
      (subset_union_right.trans subset_union_left)
  | inr l =>
    exact (subset_iUnion (fun q => (G.stage2B q).toThickened.thickening) l).trans
      subset_union_right

/-- Handle index `l` of a top cap on its parent Stage-2 branch surface. -/
def crossShellCapHandle (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G) :
    Fin (height2BranchStage G i.1).toThickened.genus :=
  i.2.elim id id

/-- Side flag of a top cap (`false` = `basisA`, `true` = `basisB`). -/
def crossShellCapSide (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G) : Bool :=
  i.2.elim (fun _ => false) (fun _ => true)

lemma crossShell_capBoundary_eq_torusBasis (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) (p : attachingRegion) :
    (height2CapBoundary G i).map p =
      (height2BranchStage G i.1).torusMap (crossShellCapHandle G i)
        (if crossShellCapSide G i then torusBasisBMap p else torusBasisAMap p) := by
  rcases i with ⟨j, a⟩
  cases a with
  | inl l => exact (height2BranchStage G j).basisA_eq l p
  | inr l => exact (height2BranchStage G j).basisB_eq l p

lemma crossShell_stage2_torus_disjoint_rest (G : SmoothModelHeight2Grope4D b)
    (br : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus)
    (l : Fin (height2BranchStage G br).toThickened.genus) :
    Disjoint ((height2BranchStage G br).torusMap l '' modelPuncturedTorus4D)
      (G.stage1.toThickened.thickening ∪
        ⋃ br' : {br' : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus // br' ≠ br},
          (height2BranchStage G br'.1).toThickened.thickening) := by
  have hTorSub : (height2BranchStage G br).torusMap l '' modelPuncturedTorus4D ⊆
      (height2BranchStage G br).toThickened.thickening := by
    rw [(height2BranchStage G br).thickening_eq]
    exact (subset_iUnion (fun t => (height2BranchStage G br).torusMap t '' modelPuncturedTorus4D) l).trans
      subset_union_right
  refine Disjoint.union_right ?_ ?_
  · rw [Set.disjoint_left]
    intro x hxT hx1
    have hmem : x ∈ (height2BranchStage G br).toThickened.thickening ∩ G.stage1.toThickened.thickening :=
      ⟨hTorSub hxT, hx1⟩
    have hInter : (height2BranchStage G br).toThickened.thickening ∩ G.stage1.toThickened.thickening =
        range (height2BranchBoundary G br).map := by
      cases br with
      | inl j => exact G.stage2A_inter_stage1 j
      | inr j => exact G.stage2B_inter_stage1 j
    rw [hInter] at hmem
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy (height2BranchStage G br) l) hxT hmem
  · refine disjoint_iUnion_right.mpr fun ⟨br', hne⟩ => ?_
    have hpw : Disjoint (height2BranchStage G br).toThickened.thickening
        (height2BranchStage G br').toThickened.thickening := by
      have h := G.stage2_pw_disjoint hne.symm
      cases br <;> cases br' <;> exact h
    exact hpw.mono_left hTorSub

lemma crossShell_isClosed_rest_of_body (G : SmoothModelHeight2Grope4D b)
    (br : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus) :
    IsClosed (G.stage1.toThickened.thickening ∪
      ⋃ br' : {br' : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus // br' ≠ br},
        (height2BranchStage G br'.1).toThickened.thickening) :=
  G.stage1.toThickened.isCompact_thickening.isClosed.union
    (isClosed_iUnion_of_finite fun br' =>
      (height2BranchStage G br'.1).toThickened.isCompact_thickening.isClosed)

lemma crossShell_bodyCarrier_subset_branch_union_rest (G : SmoothModelHeight2Grope4D b)
    (br : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus) :
    G.toEmbeddedCappedGrope4D.bodyCarrier ⊆
      (height2BranchStage G br).toThickened.thickening ∪
      (G.stage1.toThickened.thickening ∪
        ⋃ br' : {br' : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus // br' ≠ br},
          (height2BranchStage G br'.1).toThickened.thickening) := by
  rintro x ((hx1 | hxA) | hxB)
  · exact Or.inr (Or.inl hx1)
  · rcases mem_iUnion.mp hxA with ⟨j, hj⟩
    by_cases h : Sum.inl j = br
    · subst h; exact Or.inl hj
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨Sum.inl j, h⟩, hj⟩))
  · rcases mem_iUnion.mp hxB with ⟨j, hj⟩
    by_cases h : Sum.inr j = br
    · subst h; exact Or.inl hj
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨Sum.inr j, h⟩, hj⟩))

end Stage2CoreHelpers

/-! ## Part 2 — Single-Grope Balanced Caps (`SwarmSepSingleGropeBalancedCaps`) & Upgrades -/

section SingleGropeCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

lemma crossShellExtCoreBody_subset_interior_N0
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (k : OG.κ) :
    crossShellExtCoreBody (G_W k) ⊆ interior (N₀ k) := fun _ hx =>
  hGW_int k ⟨(G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
    (crossShellExtCoreBody_subset_bodyCarrier (G_W k) hx),
    fun hb => Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_bdy (G_W k)) hx hb⟩

lemma crossShellExtCoreBody_disjoint_obstacleWExt
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (k : OG.κ) :
    Disjoint (crossShellExtCoreBody (G_W k)) OG.obstacleWExt := by
  rw [Set.disjoint_left]
  intro _ hx
  exact grope_nhd_sdiff_seam_subset_exterior OG N₀ hN₀_disj hN₀_outer hN₀_other k
    ⟨hGW_sub k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
      (crossShellExtCoreBody_subset_bodyCarrier (G_W k) hx)),
     fun hb => Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_bdy (G_W k)) hx hb⟩

lemma crossShellExtCoreBody_disjoint_dual
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k l : OG.κ) :
    Disjoint (crossShellExtCoreBody (G_W k)) (range (Q.dual l).framing) := by
  by_cases hkl : k = l
  · subst l
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · exact disjoint_iUnion_left.mpr fun j => sepV3_rootTorus_disjoint_dual Q k k j
    · exact disjoint_iUnion_left.mpr fun j => (Q.dual_higherA_clear k j).symm
    · exact disjoint_iUnion_left.mpr fun j => (Q.dual_higherB_clear k j).symm
  · exact ((Q.dual_foreign_body_clear l k (Ne.symm hkl)).symm).mono_left
      (crossShellExtCoreBody_subset_bodyCarrier (G_W k))

lemma crossShellExtCoreBody_disjoint_foreign_body
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    {k l : OG.κ} (hkl : k ≠ l) :
    Disjoint (crossShellExtCoreBody (G_W k)) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier :=
  (hBody_pw hkl).mono_left (crossShellExtCoreBody_subset_bodyCarrier (G_W k))

/-- **Minimal Clean Single-Grope Balanced-Cap Input (`SwarmSepSingleGropeBalancedCaps Q k`)**:
Per-grope balanced (`discSelfInterSignSum = 0`), self-transverse, finite, triple-free,
within-grope pairwise core-disjoint, body-clear, dual-clear, obstacle-clear top caps
on `G_W k` living inside its `gropeHeightRaisingRadius δ_out`-controlled neighborhood `N₀ k`.
No cross-index (`k ≠ k'`) separation is assumed; cross-index separation is owned by
the global `r`-shell separation engine. -/
structure SwarmSepSingleGropeBalancedCaps (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) where
  cap : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i)
  cap_sub : ∀ i, range (cap i).disc.framing ⊆ N₀ k
  cap_open_int : ∀ i,
    (cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)
  cap_open_ext : ∀ i,
    (cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ
  cap_open_body : ∀ i l, Disjoint
    ((cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  cap_foreign_body : ∀ i l, k ≠ l →
    Disjoint (range (cap i).disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  cap_dual : ∀ i l, Disjoint (range (cap i).disc.framing) (range (Q.dual l).framing)
  within_core_pair : Pairwise (fun i i' : Height2CapIndex (G_W k) =>
    Disjoint (range (cap i).disc.core) (range (cap i').disc.core))
  cap_sign : ∀ i (u v : ClosedD2), u ≠ v → (cap i).disc.core u = (cap i).disc.core v →
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (cap i).disc) (discCoreMap4D (cap i).disc) u.1 v.1 ≠ 0
  cap_finite : ∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
    (cap i).disc.core p.1 = (cap i).disc.core p.2}.Finite
  cap_no_triple : ∀ i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
    (cap i).disc.core x = (cap i).disc.core y → (cap i).disc.core x ≠ (cap i).disc.core z
  cap_balance : ∀ i, discSelfInterSignSum P.orient (cap i).disc = 0

/-- Convenience constructor deriving `cap_foreign_body` automatically from `cap_open_body`
and `hBody_pw`. -/
def SwarmSepSingleGropeBalancedCaps.mkOfOpenBody
    {Q : P1BGeometricHandoffV3 OG N₀ G_W} {k : OG.κ}
    (hBody_pw : Pairwise (fun k₁ k₂ => Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (cap : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i))
    (cap_sub : ∀ i, range (cap i).disc.framing ⊆ N₀ k)
    (cap_open_int : ∀ i,
      (cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k))
    (cap_open_ext : ∀ i,
      (cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ)
    (cap_open_body : ∀ i l, Disjoint
      ((cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (cap_dual : ∀ i l, Disjoint (range (cap i).disc.framing) (range (Q.dual l).framing))
    (within_core_pair : Pairwise (fun i i' : Height2CapIndex (G_W k) =>
      Disjoint (range (cap i).disc.core) (range (cap i').disc.core)))
    (cap_sign : ∀ i (u v : ClosedD2), u ≠ v → (cap i).disc.core u = (cap i).disc.core v →
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (cap i).disc) (discCoreMap4D (cap i).disc) u.1 v.1 ≠ 0)
    (cap_finite : ∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (cap i).disc.core p.1 = (cap i).disc.core p.2}.Finite)
    (cap_no_triple : ∀ i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
      (cap i).disc.core x = (cap i).disc.core y → (cap i).disc.core x ≠ (cap i).disc.core z)
    (cap_balance : ∀ i, discSelfInterSignSum P.orient (cap i).disc = 0) :
    SwarmSepSingleGropeBalancedCaps Q k where
  cap := cap
  cap_sub := cap_sub
  cap_open_int := cap_open_int
  cap_open_ext := cap_open_ext
  cap_open_body := cap_open_body
  cap_foreign_body := fun i l hkl =>
    ((cap_open_body i l).union_left
      ((hBody_pw hkl).mono_left (height2CapBoundary_subset_body (G_W k) i))).mono_left
      (sepCap_range_subset_open_union_boundary (cap i))
  cap_dual := cap_dual
  within_core_pair := within_core_pair
  cap_sign := cap_sign
  cap_finite := cap_finite
  cap_no_triple := cap_no_triple
  cap_balance := cap_balance

/-- Open base of every single-grope balanced cap lies in `sepSurgeryOpen Q k`. -/
lemma SwarmSepSingleGropeBalancedCaps.openBase_subset_surgeryOpen
    {Q : P1BGeometricHandoffV3 OG N₀ G_W} {k : OG.κ}
    (B : SwarmSepSingleGropeBalancedCaps Q k)
    (hN₀_small : ∀ l, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ l))
    (hGW_sub : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier ⊆ N₀ l)
    (i : Height2CapIndex (G_W k)) :
    (B.cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      sepSurgeryOpen Q k := by
  intro x hx
  have hBand : x ∈ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) :=
    small_set_subset_sepShellBand (hN₀_small k) (hGW_sub k (sepGropeAnchor_mem_carrier G_W k))
      (B.cap_sub i (image_subset_range _ _ hx))
  refine ⟨⟨hBand, B.cap_open_ext i hx⟩, ?_⟩
  rintro (hB | hD)
  · rcases mem_iUnion.mp hB with ⟨l, hl⟩
    exact Set.disjoint_left.mp (B.cap_open_body i l) hx hl
  · rcases mem_iUnion.mp hD with ⟨l, hl⟩
    exact Set.disjoint_left.mp (B.cap_dual i l) (image_subset_range _ _ hx) hl

/-- Full cap framing of any single-grope balanced cap lies in `OG.obstacleWExtᶜ`. -/
lemma SwarmSepSingleGropeBalancedCaps.range_subset_obstacleWExt_compl
    {Q : P1BGeometricHandoffV3 OG N₀ G_W} {k : OG.κ}
    (B : SwarmSepSingleGropeBalancedCaps Q k)
    (hN₀_disj : ∀ l, Disjoint (N₀ l) OG.obstacleW)
    (hN₀_outer : ∀ l₁ l₂, Disjoint (N₀ l₁) ((OG.outerCollar l₂).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (N₀ l₁) (range (OG.outerCollar l₂).collarMap))
    (hGW_sub : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier ⊆ N₀ l)
    (i : Height2CapIndex (G_W k)) :
    range (B.cap i).disc.framing ⊆ OG.obstacleWExtᶜ := by
  refine (sepCap_range_subset_open_union_boundary (B.cap i)).trans
    (union_subset (B.cap_open_ext i) ?_)
  exact (height2CapBoundary_subset_crossShellExtCoreBody (G_W k) i).trans
    (disjoint_left.mp (crossShellExtCoreBody_disjoint_obstacleWExt
      hN₀_disj hN₀_outer hN₀_other hGW_sub k))

/-- Every cap frame in a single-grope balanced family avoids ALL other top-cap attaching
regions, both within the same grope and across distinct gropes. -/
lemma SwarmSepSingleGropeBalancedCaps.cap_disjoint_other_boundary
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k)
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (j j' : Σ k, Height2CapIndex (G_W k)) (h : j ≠ j') :
    Disjoint (range ((B j.1).cap j.2).disc.framing)
      (range (height2CapBoundary (G_W j'.1) j'.2).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hx
  by_cases hp : (p.1 : Euc2) ∈ OpenD2
  · exact Set.disjoint_left.mp ((B j.1).cap_open_body j.2 j'.1)
      ⟨p, hp, rfl⟩ (height2CapBoundary_subset_body (G_W j'.1) j'.2 hx)
  · have he : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
        (le_of_not_gt fun hh => hp (mem_ball_zero_iff.mpr hh))
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr he⟩
    have hbd_pw : Disjoint (range (height2CapBoundary (G_W j.1) j.2).map)
        (range (height2CapBoundary (G_W j'.1) j'.2).map) := by
      by_cases hkl : j.1 = j'.1
      · rcases j with ⟨k, i⟩
        rcases j' with ⟨l, i'⟩
        dsimp only at hkl
        subst l
        exact height2CapBoundaries_pairwise (G_W k) (fun e => h (by cases e; rfl))
      · exact (hBody_pw hkl).mono
          (height2CapBoundary_subset_body (G_W j.1) j.2)
          (height2CapBoundary_subset_body (G_W j'.1) j'.2)
    exact Set.disjoint_left.mp hbd_pw
      ⟨q, (((B j.1).cap j.2).disc.agrees_boundary q).symm⟩ hx

/-- Any global family of single-grope balanced caps has locally finite full frames. -/
lemma SwarmSepSingleGropeBalancedCaps.locallyFinite_frames
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k)
    (hNlf : LocallyFinite N₀) :
    LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) =>
      range ((B j.1).cap j.2).disc.framing) := by
  intro x
  obtain ⟨V, hV, hF⟩ := hNlf x
  refine ⟨V, hV, ?_⟩
  have hP : (Sigma.fst : (Σ k, Height2CapIndex (G_W k)) → OG.κ) ⁻¹'
      {k | (N₀ k ∩ V).Nonempty} |>.Finite := by
    apply hF.preimage'
    intro k _
    apply ((finite_univ : (univ : Set (Height2CapIndex (G_W k))).Finite).image
      (Sigma.mk k)).subset
    rintro ⟨l, i⟩ hl
    change l = k at hl
    subst l
    exact ⟨i, trivial, rfl⟩
  exact hP.subset fun ⟨k, i⟩ ⟨y, hy, hyV⟩ => ⟨y, (B k).cap_sub i hy, hyV⟩

/-- **Within-grope full-frame separation**: upgrades any `SwarmSepSingleGropeBalancedCaps Q k`
to have pairwise disjoint full cap frames within grope `k`, while keeping every core map
`discCoreMap4D`, sign, balance, and clearance identical. -/
theorem SwarmSepSingleGropeBalancedCaps.exists_withinSeparatedFrames
    {Q : P1BGeometricHandoffV3 OG N₀ G_W} {k : OG.κ}
    (B : SwarmSepSingleGropeBalancedCaps Q k) :
    ∃ E : SwarmSepSingleGropeBalancedCaps Q k,
      Pairwise (fun i i' : Height2CapIndex (G_W k) =>
        Disjoint (range (E.cap i).disc.framing) (range (E.cap i').disc.framing)) ∧
      (∀ i, range (E.cap i).disc.framing ⊆ range (B.cap i).disc.framing) ∧
      (∀ i, discCoreMap4D (E.cap i).disc = discCoreMap4D (B.cap i).disc) := by
  classical
  let I := Height2CapIndex (G_W k)
  let b (i : I) := height2CapBoundary (G_W k) i
  have hLF : LocallyFinite (fun i : I => range (B.cap i).disc.framing) := locallyFinite_of_finite _
  have hCB : Pairwise (fun i i' : I =>
      Disjoint (range (B.cap i).disc.core ∪ range (b i).map)
        (range (B.cap i').disc.core ∪ range (b i').map)) := by
    have hcb : ∀ i i' : I, i ≠ i' → Disjoint (range (B.cap i).disc.core) (range (b i').map) := by
      intro i i' hne
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ hx
      let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      by_cases hu : (u : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp (B.cap_open_body i k) ⟨p, hu, rfl⟩
          (height2CapBoundary_subset_body (G_W k) i' hx)
      · have he : ‖(u : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun hh => hu (mem_ball_zero_iff.mpr hh))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr he⟩
        exact Set.disjoint_left.mp (height2CapBoundaries_pairwise (G_W k) hne)
          ⟨q, ((B.cap i).disc.agrees_boundary q).symm⟩ hx
    intro i i' hne
    exact (Disjoint.union_right (B.within_core_pair hne) (hcb i i' hne)).union_left
      (Disjoint.union_right (hcb i' i hne.symm).symm (height2CapBoundaries_pairwise (G_W k) hne))
  obtain ⟨D, hPw, _hLF, hDsub, hDopen, hDmap, hDcore⟩ :=
    exists_separated_caps_of_coreBoundary_disjoint b B.cap hLF hCB
  let E : SwarmSepSingleGropeBalancedCaps Q k :=
    { cap := D
      cap_sub := fun i => (hDsub i).trans (B.cap_sub i)
      cap_open_int := fun i => (hDopen i).trans (B.cap_open_int i)
      cap_open_ext := fun i => (hDopen i).trans (B.cap_open_ext i)
      cap_open_body := fun i l => (B.cap_open_body i l).mono_left (hDopen i)
      cap_foreign_body := fun i l h => (B.cap_foreign_body i l h).mono_left (hDsub i)
      cap_dual := fun i l => (B.cap_dual i l).mono_left (hDsub i)
      within_core_pair := fun i i' hne => by
        change Disjoint (range (D i).disc.core) (range (D i').disc.core)
        rw [show (⇑(D i).disc.core) = (⇑(B.cap i).disc.core) from funext (hDcore i),
          show (⇑(D i').disc.core) = (⇑(B.cap i').disc.core) from funext (hDcore i')]
        exact B.within_core_pair hne
      cap_sign := fun i u v huv heq => by
        rw [hDmap i]
        rw [hDcore i u, hDcore i v] at heq
        exact B.cap_sign i u v huv heq
      cap_finite := fun i => by
        simpa only [hDcore] using B.cap_finite i
      cap_no_triple := fun i u v w huv huw hvw heq => by
        simp only [hDcore] at heq ⊢
        exact B.cap_no_triple i u v w huv huw hvw heq
      cap_balance := fun i => by
        have he : (fun u : Euc2 => (D i).disc.extMap (euc2ProdToEuc4 (u, 0))) =
            fun u : Euc2 => (B.cap i).disc.extMap (euc2ProdToEuc4 (u, 0)) := hDmap i
        unfold discSelfInterSignSum selfInterSignSum4D
        rw [he]
        exact B.cap_balance i }
  exact ⟨E, hPw, hDsub, hDmap⟩

/-- **Simultaneous Single-Grope Exterior Collar Standardization
(`SwarmSepSingleGropeBalancedCaps.exists_standardizedExtCollars`)**:
Upgrades ANY `SwarmSepSingleGropeBalancedCaps Q k` simultaneously across ALL top caps
`i : Height2CapIndex (G_W k)` to have standardized exterior collars (`extBasisModel4D` +
`collarLinMap`), pairwise full-frame disjointness within grope `k`, `N₀ k` containment,
all body/dual/obstacle clearances, exact double points, signs, finiteness, triple-freeness,
and `discSelfInterSignSum = 0`! -/
theorem SwarmSepSingleGropeBalancedCaps.exists_standardizedExtCollars
    {Q : P1BGeometricHandoffV3 OG N₀ G_W} {k : OG.κ}
    (B : SwarmSepSingleGropeBalancedCaps Q k)
    (hN₀_disj : ∀ l, Disjoint (N₀ l) OG.obstacleW)
    (hN₀_outer : ∀ l₁ l₂, Disjoint (N₀ l₁) ((OG.outerCollar l₂).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ l₁ l₂, l₁ ≠ l₂ → Disjoint (N₀ l₁) (range (OG.outerCollar l₂).collarMap))
    (hGW_sub : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier ⊆ N₀ l)
    (hGW_int : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W l).map ⊆ interior (N₀ l))
    (hBody_pw : Pairwise (fun k₁ k₂ => Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (hNlf : LocallyFinite N₀) :
    ∃ (E : SwarmSepSingleGropeBalancedCaps Q k)
      (δ Λ : Height2CapIndex (G_W k) → ℝ),
      Pairwise (fun i i' : Height2CapIndex (G_W k) =>
        Disjoint (range (E.cap i).disc.framing) (range (E.cap i').disc.framing)) ∧
      (∀ i, 0 < δ i ∧ δ i ≤ 1 / 8 ∧ 0 < Λ i ∧ Λ i ≤ 1 / 2) ∧
      (∀ i (p : StandardHandle), 1 - δ i / 4 ≤ ‖(p.1 : Euc2)‖ →
        (E.cap i).disc.framing p =
          (height2BranchStage (G_W k) i.1).torusMap (crossShellCapHandle (G_W k) i)
            (extBasisModel4D (crossShellCapSide (G_W k) i) (collarLinMap (Λ i) (handleToEuc4 p)))) := by
  classical
  obtain ⟨B₁, hB₁_pw, _hB₁_sub, _hB₁_map⟩ := B.exists_withinSeparatedFrames
  let I := Height2CapIndex (G_W k)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let ForeignBodies : Set M :=
    ⋃ l : {l : OG.κ // l ≠ k}, (G_W l.1).toEmbeddedCappedGrope4D.bodyCarrier
  have hForeign_closed : IsClosed ForeignBodies :=
    ((hNlf.subset fun l =>
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW_sub l)).comp_injective
      Subtype.val_injective).isClosed_iUnion fun l => (G_W l.1).isCompact_bodyCarrier_v2.isClosed
  let AllDuals : Set M := ⋃ l : OG.κ, range (Q.dual l).framing
  have hDuals_closed : IsClosed AllDuals :=
    (hNlf.subset fun l => (Q.dual_sub l).trans interior_subset).isClosed_iUnion
      fun l => (isCompact_range (Q.dual l).framing.continuous).isClosed
  let RestBody (i : I) : Set M :=
    (G_W k).stage1.toThickened.thickening ∪
      ⋃ br' : {br' : Fin (G_W k).stage1.toThickened.genus ⊕ Fin (G_W k).stage1.toThickened.genus //
        br' ≠ i.1}, (height2BranchStage (G_W k) br'.1).toThickened.thickening
  let OtherFrames (i : I) : Set M :=
    ⋃ i' : {i' : I // i' ≠ i}, range (B₁.cap i'.1).disc.framing
  let A_bdy (i : I) : Set M := range (height2CapBoundary (G_W k) i).map
  let U_bdy (i : I) : Set M :=
    (interior (N₀ k) ∩ OG.obstacleWExtᶜ) \
      (RestBody i ∪ ForeignBodies ∪ AllDuals ∪ OtherFrames i)
  have hA_cpt : ∀ i : I, IsCompact (A_bdy i) := fun i =>
    isCompact_range (height2CapBoundary (G_W k) i).isEmbedding.continuous
  have hU_open : ∀ i : I, IsOpen (U_bdy i) := fun i =>
    (isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl).sdiff
      ((((crossShell_isClosed_rest_of_body (G_W k) i.1).union hForeign_closed).union
        hDuals_closed).union
        (isClosed_iUnion_of_finite fun i' =>
          (isCompact_range (B₁.cap i'.1).disc.framing.continuous).isClosed))
  have hA_sub_U : ∀ i : I, A_bdy i ⊆ U_bdy i := fun i x hx => by
    have hCore : x ∈ crossShellExtCoreBody (G_W k) :=
      height2CapBoundary_subset_crossShellExtCoreBody (G_W k) i hx
    refine ⟨⟨crossShellExtCoreBody_subset_interior_N0 hGW_int k hCore,
      Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_obstacleWExt
        hN₀_disj hN₀_outer hN₀_other hGW_sub k) hCore⟩, ?_⟩
    rintro (((hR | hF) | hD) | hO)
    · have hBdy_tor : A_bdy i ⊆
          (height2BranchStage (G_W k) i.1).torusMap (crossShellCapHandle (G_W k) i) ''
            modelPuncturedTorus4D := by
        rcases i with ⟨br, a⟩
        cases a with
        | inl l => exact ((height2BranchStage (G_W k) br).basisA_subset_bdry l).trans sdiff_subset
        | inr l => exact ((height2BranchStage (G_W k) br).basisB_subset_bdry l).trans sdiff_subset
      exact Set.disjoint_left.mp
        (crossShell_stage2_torus_disjoint_rest (G_W k) i.1 (crossShellCapHandle (G_W k) i))
        (hBdy_tor hx) hR
    · rcases mem_iUnion.mp hF with ⟨⟨l, hlk⟩, hxl⟩
      exact Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_foreign_body hBody_pw hlk.symm)
        hCore hxl
    · rcases mem_iUnion.mp hD with ⟨l, hxl⟩
      exact Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_dual Q k l) hCore hxl
    · rcases mem_iUnion.mp hO with ⟨⟨i', hi'⟩, hxi'⟩
      have hxi : x ∈ range (B₁.cap i).disc.framing := by
        rcases hx with ⟨q, rfl⟩
        exact ⟨q.1, (B₁.cap i).disc.agrees_boundary q⟩
      exact Set.disjoint_left.mp (hB₁_pw hi'.symm) hxi hxi'
  obtain ⟨V_col, hV_open, hA_V, hV_sub_U, hV_pw⟩ :=
    sepLocallyFinite_disjointOpen A_bdy U_bdy hA_cpt (locallyFinite_of_finite _)
      (height2CapBoundaries_pairwise (G_W k)) hU_open hA_sub_U
  have hStd_ex : ∀ i : I,
      ∃ (D_std : SmoothCap4D (height2CapBoundary (G_W k) i)) (δ Λ : ℝ),
        0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
        (∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
          D_std.disc.framing p =
            (height2BranchStage (G_W k) i.1).torusMap (crossShellCapHandle (G_W k) i)
              (extBasisModel4D (crossShellCapSide (G_W k) i) (collarLinMap Λ (handleToEuc4 p)))) ∧
        range D_std.disc.framing ⊆ range (B₁.cap i).disc.framing ∪ V_col i ∧
        D_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          ((B₁.cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
            (V_col i \ (height2BranchStage (G_W k) i.1).toThickened.thickening) ∧
        (∀ x y : ClosedD2, x ≠ y →
          (D_std.disc.core x = D_std.disc.core y ↔ (B₁.cap i).disc.core x = (B₁.cap i).disc.core y)) ∧
        (∀ x y : ClosedD2, x ≠ y → D_std.disc.core x = D_std.disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D_std.disc) (discCoreMap4D D_std.disc) x.1 y.1 =
            manifoldTransverseSign4D P.orient (discCoreMap4D (B₁.cap i).disc)
              (discCoreMap4D (B₁.cap i).disc) x.1 y.1) ∧
        discSelfInterSignSum P.orient D_std.disc = discSelfInterSignSum P.orient (B₁.cap i).disc := by
    intro i
    have hV_K : Disjoint (V_col i) OG.obstacleW :=
      Set.disjoint_left.mpr fun x hx hobs => (hV_sub_U i hx).1.2 (Or.inl hobs)
    have hDisjS : Disjoint ((B₁.cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (height2BranchStage (G_W k) i.1).toThickened.thickening :=
      (B₁.cap_open_body i k).mono_right (sepHeight2_branch_subset_body (G_W k) i.1)
    obtain ⟨D_std, δ, Λ, hδ0, hδ8, hΛ0, hΛ1, _, hColEq, hRng, hOp, _, _, _, hDPiff, _, hSignEq, hSumEq⟩ :=
      exists_cap_standardized_extCollar_ST
        (height2BranchStage (G_W k) i.1) (crossShellCapHandle (G_W k) i) (crossShellCapSide (G_W k) i)
        (B₁.cap i) (crossShell_capBoundary_eq_torusBasis (G_W k) i) hDisjS
        (V_col i) (hV_open i) (hA_V i) hV_K ∅ isClosed_empty (Set.empty_disjoint _)
    exact ⟨D_std, δ, Λ, hδ0, hδ8, hΛ0, hΛ1, hColEq, hRng, hOp, hDPiff, hSignEq P.orient, hSumEq P.orient⟩
  choose D_std δ Λ hδ0 hδ8 hΛ0 hΛ1 hColEq hRng hOp hDPiff hSignEq hSumEq using hStd_ex
  have hPw_D : Pairwise (fun i i' : I =>
      Disjoint (range (D_std i).disc.framing) (range (D_std i').disc.framing)) := by
    intro i i' hne
    refine (Disjoint.union_left
      (Disjoint.union_right (hB₁_pw hne) ?_)
      (Disjoint.union_right ?_ (hV_pw hne))).mono (hRng i) (hRng i')
    · rw [Set.disjoint_left]
      intro x hx1 hxV'
      exact (hV_sub_U i' hxV').2 (Or.inr (mem_iUnion.mpr ⟨⟨i, hne⟩, hx1⟩))
    · rw [Set.disjoint_left]
      intro x hxV hx2
      exact (hV_sub_U i hxV).2 (Or.inr (mem_iUnion.mpr ⟨⟨i', hne.symm⟩, hx2⟩))
  have hOpenBody_D : ∀ i l, Disjoint
      ((D_std i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun i l => by
    refine (Disjoint.union_left (B₁.cap_open_body i l) ?_).mono_left (hOp i)
    by_cases hlk : l = k
    · subst l
      refine (Disjoint.union_right disjoint_sdiff_left ?_).mono_right
        (crossShell_bodyCarrier_subset_branch_union_rest (G_W k) i.1)
      exact Set.disjoint_left.mpr fun x hx hR => (hV_sub_U i hx.1).2 (Or.inl (Or.inl (Or.inl hR)))
    · exact Set.disjoint_left.mpr fun x hx hB =>
        (hV_sub_U i hx.1).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlk⟩, hB⟩))))
  let E : SwarmSepSingleGropeBalancedCaps Q k :=
    SwarmSepSingleGropeBalancedCaps.mkOfOpenBody hBody_pw D_std
      (fun i => (hRng i).trans (union_subset (B₁.cap_sub i)
        ((hV_sub_U i).trans (sdiff_subset.trans (inter_subset_left.trans interior_subset)))))
      (fun i => (hOp i).trans (union_subset (B₁.cap_open_int i)
        (sdiff_subset.trans ((hV_sub_U i).trans (sdiff_subset.trans inter_subset_left)))))
      (fun i => (hOp i).trans (union_subset (B₁.cap_open_ext i)
        (sdiff_subset.trans ((hV_sub_U i).trans (sdiff_subset.trans inter_subset_right)))))
      hOpenBody_D
      (fun i l => ((B₁.cap_dual i l).union_left
        (Set.disjoint_left.mpr fun x hx hD =>
          (hV_sub_U i hx).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hD⟩))))).mono_left (hRng i))
      (fun i i' hne => (hPw_D hne).mono (D_std i).disc.range_core_subset (D_std i').disc.range_core_subset)
      (fun i u v huv heq => by
        rw [hSignEq i u v huv heq]
        exact B₁.cap_sign i u v huv ((hDPiff i u v huv).mp heq))
      (fun i => (B₁.cap_finite i).subset fun p hp => ⟨hp.1, (hDPiff i p.1 p.2 hp.1).mp hp.2⟩)
      (fun i x y z hxy hxz hyz heq hthird =>
        B₁.cap_no_triple i x y z hxy hxz hyz
          ((hDPiff i x y hxy).mp heq) ((hDPiff i x z hxz).mp hthird))
      (fun i => (hSumEq i).trans (B₁.cap_balance i))
  exact ⟨E, δ, Λ, hPw_D, fun i => ⟨hδ0 i, hδ8 i, hΛ0 i, hΛ1 i⟩, hColEq⟩

/-! ## Part 3 — Direct Compact Interior Packets & Full-Clear Round-1 Open Rooms -/

/-- Direct compact interior truncation for ANY global family of single-grope balanced caps
(requiring NO agreement with original raw unbalanced caps). Every cross-grope full-frame
contact lies strictly inside the truncated compact interior packets `A k ⊆ sepSurgeryOpen Q k`. -/
theorem swarm_crossShell_compactInteriorPackets
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)) :
    ∃ (a : ∀ k, Height2CapIndex (G_W k) → ℝ) (A : OG.κ → Set M),
      (∀ k i, 0 < a k i ∧ a k i < 1) ∧
      (∀ k, A k = ⋃ i, sepTruncatedFrame ((B k).cap i) (a k i)) ∧
      (∀ k, IsCompact (A k)) ∧ LocallyFinite A ∧
      (∀ k, A k ⊆ sepSurgeryOpen Q k) ∧
      (∀ k l, k ≠ l → ∀ i j,
        range ((B k).cap i).disc.framing ∩ range ((B l).cap j).disc.framing ⊆ A k ∩ A l) := by
  classical
  let J := Σ k, Height2CapIndex (G_W k)
  let b (j : J) := height2CapBoundary (G_W j.1) j.2
  let C (j : J) := (B j.1).cap j.2
  obtain ⟨a, ha, hComp, _hALF, hSub, hCross⟩ :=
    sepFamily_compactInteriorPackets b C
      (SwarmSepSingleGropeBalancedCaps.locallyFinite_frames B hNlf)
      (SwarmSepSingleGropeBalancedCaps.cap_disjoint_other_boundary B hBody_pw)
      (fun j => sepSurgeryOpen Q j.1)
      (fun j => (B j.1).openBase_subset_surgeryOpen hN₀_small hGW_sub j.2)
  let A (k : OG.κ) := ⋃ i : Height2CapIndex (G_W k), sepTruncatedFrame (C ⟨k, i⟩) (a ⟨k, i⟩)
  refine ⟨fun k i => a ⟨k, i⟩, A, fun k i => ha ⟨k, i⟩, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro k
    exact isCompact_iUnion fun i => hComp ⟨k, i⟩
  · exact hNlf.subset fun k =>
      iUnion_subset fun i => (image_subset_range _ _).trans ((B k).cap_sub i)
  · intro k
    exact iUnion_subset fun i => hSub ⟨k, i⟩
  · intro k l hkl i j
    exact (hCross ⟨k, i⟩ ⟨l, j⟩ (fun h => hkl (congrArg Sigma.fst h))).trans
      (inter_subset_inter
        (subset_iUnion (fun t : Height2CapIndex (G_W k) => sepTruncatedFrame (C ⟨k, t⟩) (a ⟨k, t⟩)) i)
        (subset_iUnion (fun t : Height2CapIndex (G_W l) => sepTruncatedFrame (C ⟨l, t⟩) (a ⟨l, t⟩)) j))

/-- **Full-Clear Round-1 Open Rooms (`V' q := V q \ R_odd q`)**:
Given single-grope balanced caps `B` and a closed set `Z₀` (e.g., the total even-round full-frame
output) disjoint from every odd full frame, constructs pairwise-disjoint open rooms `V' : ℕ → Set M`
containing each odd shell's compact interior packet `sepOddCarrier OG A q` inside
`r ⁻¹' sepOddBand δ_out q` while strictly avoiding:
- `OG.obstacleWExt`, ALL bodies `(G_W l).bodyCarrier`, ALL duals `Q.dual l`, and `Z₀`, AND
- **ALL full frames (including untouched outer collars!) of every OTHER odd shell `q' ≠ q`**! -/
theorem swarm_crossShell_oddRoundOneOpen_fullClear
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (Z₀ : Set M) (hZc : IsClosed Z₀)
    (hClear : ∀ k, sepGropeShell OG k % 2 = 1 → ∀ i,
      Disjoint (range ((B k).cap i).disc.framing) Z₀) :
    ∃ (a : ∀ k, Height2CapIndex (G_W k) → ℝ) (A : OG.κ → Set M) (V' : ℕ → Set M),
      (∀ k i, 0 < a k i ∧ a k i < 1) ∧
      (∀ k, A k = ⋃ i, sepTruncatedFrame ((B k).cap i) (a k i)) ∧
      (∀ k l, k ≠ l → ∀ i j,
        range ((B k).cap i).disc.framing ∩ range ((B l).cap j).disc.framing ⊆ A k ∩ A l) ∧
      (∀ q, IsOpen (V' q)) ∧ (∀ q, sepOddCarrier OG A q ⊆ V' q) ∧
      (∀ q, V' q ⊆ r ⁻¹' sepOddBand δ_out q) ∧
      (∀ q, Disjoint (V' q) OG.obstacleWExt) ∧
      (∀ q l, Disjoint (V' q) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ q l, Disjoint (V' q) (range (Q.dual l).framing)) ∧
      (∀ q, Disjoint (V' q) Z₀) ∧
      (∀ q q', q ≠ q' → ∀ k, sepGropeShell OG k = 2 * q' + 1 → ∀ i,
        Disjoint (V' q) (range ((B k).cap i).disc.framing)) ∧
      Pairwise (fun q q' => Disjoint (V' q) (V' q')) ∧
      (∀ q, HasControlDiameter r δ_out (V' q)) := by
  classical
  obtain ⟨a, A, ha, hA, hAc, hALF, hAsub, hCross⟩ :=
    swarm_crossShell_compactInteriorPackets Q B hN₀_small hGW_sub hNlf hBody_pw
  have hAN (k : OG.κ) : A k ⊆ N₀ k := by
    rw [hA k]
    exact iUnion_subset fun i => (image_subset_range _ _).trans ((B k).cap_sub i)
  have hAZ (k : OG.κ) (hk : sepGropeShell OG k % 2 = 1) : Disjoint (A k) Z₀ := by
    rw [hA k]
    exact disjoint_iUnion_left.mpr fun i => (hClear k hk i).mono_left (image_subset_range _ _)
  obtain ⟨V, hVo, hAV, hBand, hObs, hB, hD, hZ, hPw, hSmall⟩ :=
    sepOdd_roundOneOpen_of_clearInteriorPackets Q hGW_sub hNlf A hAc hALF hAsub Z₀ hZc hAZ
      (fun k l hk hl hne =>
        (sepV3_originalOddNhd_disjoint hN₀_small hGW_sub hk hl hne).mono (hAN k) (hAN l))
  let F_cap (k : OG.κ) : Set M := ⋃ i : Height2CapIndex (G_W k), range ((B k).cap i).disc.framing
  have hFc : ∀ k, IsCompact (F_cap k) := fun k =>
    isCompact_iUnion fun i => isCompact_range ((B k).cap i).disc.framing.continuous
  have hFLF : LocallyFinite F_cap :=
    hNlf.subset fun k => iUnion_subset fun i => (B k).cap_sub i
  obtain ⟨hK_cpt, hK_lf⟩ := sepOddCarrier_compact_lf hGW_sub hNlf F_cap hFc hFLF
  let R_odd (q : ℕ) : Set M := ⋃ q' : {q' : ℕ // q' ≠ q}, sepOddCarrier OG F_cap q'.1
  have hR_closed (q : ℕ) : IsClosed (R_odd q) :=
    (hK_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun q' => (hK_cpt q'.1).isClosed
  let V' (q : ℕ) : Set M := V q \ R_odd q
  have hSub (q : ℕ) : V' q ⊆ V q := sdiff_subset
  refine ⟨a, A, V', ha, hA, hCross,
    fun q => (hVo q).sdiff (hR_closed q),
    ?_,
    fun q => (hSub q).trans (hBand q),
    fun q => (hObs q).mono_left (hSub q),
    fun q l => (hB q l).mono_left (hSub q),
    fun q l => (hD q l).mono_left (hSub q),
    fun q => (hZ q).mono_left (hSub q),
    ?_,
    fun q q' hqq' => (hPw hqq').mono (hSub q) (hSub q'),
    fun q => (hSmall q).mono (hSub q)⟩
  · intro q x hx
    refine ⟨hAV q hx, ?_⟩
    intro hxR
    rcases mem_iUnion.mp hx with ⟨⟨k, hk⟩, hxk⟩
    rcases mem_iUnion.mp hxR with ⟨⟨q', hq'⟩, hxq'⟩
    rcases mem_iUnion.mp hxq' with ⟨⟨l, hl⟩, hxl⟩
    have hne : sepGropeShell OG k ≠ sepGropeShell OG l := by
      change sepGropeShell OG k = 2 * q + 1 at hk
      change sepGropeShell OG l = 2 * q' + 1 at hl
      omega
    have hk_odd : sepGropeShell OG k % 2 = 1 := by omega
    have hl_odd : sepGropeShell OG l % 2 = 1 := by omega
    have hxN_k : x ∈ N₀ k := hAN k hxk
    have hxN_l : x ∈ N₀ l := by
      rcases mem_iUnion.mp hxl with ⟨i, hxi⟩
      exact (B l).cap_sub i hxi
    exact Set.disjoint_left.mp
      (sepV3_originalOddNhd_disjoint hN₀_small hGW_sub hk_odd hl_odd hne) hxN_k hxN_l
  · intro q q' hqq' k hk i
    rw [Set.disjoint_left]
    intro x hxV' hxk
    exact hxV'.2 (mem_iUnion.mpr ⟨⟨q', hqq'.symm⟩,
      mem_iUnion.mpr ⟨⟨k, hk⟩, mem_iUnion.mpr ⟨i, hxk⟩⟩⟩)

/-! ## Part 4 — Unconditional Adjacent-Shell-Clear Assembly & Formal Native-Push Obstruction -/

/-- **Unconditional Adjacent-Shell-Clear Global Assembly**:
Whenever a single-grope balanced cap family `B` has cross-index core clearance between
gropes in the same or adjacent `r`-shells (`|shell k - shell l| ≤ 1`), it immediately
produces a full `V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W)` (with all 17 fields
and automatic full-frame separation via `.exists_separatedFrames`)! -/
theorem swarm_crossShell_v3BalancedCoreCaps_v2_of_adjacentClear
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (hNlf : LocallyFinite N₀)
    (B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k)
    (hAdj : ∀ k l, k ≠ l →
      sepGropeShell OG k ≤ sepGropeShell OG l + 1 →
      sepGropeShell OG l ≤ sepGropeShell OG k + 1 →
      ∀ i j, Disjoint (range ((B k).cap i).disc.core) (range ((B l).cap j).disc.core)) :
    Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W)) := by
  have hBand : ∀ k i, ((B k).cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) := fun k i =>
    (image_subset_range _ _).trans (((B k).cap_sub i).trans
      (small_set_subset_sepShellBand (hN₀_small k) (hGW_sub k (sepGropeAnchor_mem_carrier G_W k))))
  have hNear : ∀ j j' : Σ k, Height2CapIndex (G_W k), j ≠ j' →
      sepShellFirst (sepGropeShell OG j.1) ≤ sepShellLast (sepGropeShell OG j'.1) →
      sepShellFirst (sepGropeShell OG j'.1) ≤ sepShellLast (sepGropeShell OG j.1) →
      Disjoint (range ((B j.1).cap j.2).disc.core) (range ((B j'.1).cap j'.2).disc.core) := by
    rintro ⟨k, i⟩ ⟨l, i'⟩ hne _ _
    by_cases hkl : k = l
    · subst l
      exact (B k).within_core_pair (fun e => hne (by cases e; rfl))
    · by_cases hAdjIdx : sepGropeShell OG k ≤ sepGropeShell OG l + 1 ∧
          sepGropeShell OG l ≤ sepGropeShell OG k + 1
      · exact hAdj k l hkl hAdjIdx.1 hAdjIdx.2 i i'
      · rw [Set.disjoint_left]
        intro x hxk hxl
        have hdiff := shellIdx_diff_le_one_of_inter (hN₀_small k) (hN₀_small l)
          (hGW_sub k (sepGropeAnchor_mem_carrier G_W k))
          (hGW_sub l (sepGropeAnchor_mem_carrier G_W l))
          ((B k).cap_sub i (((B k).cap i).disc.range_core_subset hxk))
          ((B l).cap_sub i' (((B l).cap i').disc.range_core_subset hxl))
        exact hAdjIdx hdiff
  exact sepBalancedCaps_of_local_surgery Q hN₀_disj hN₀_small hGW_sub hN₀_outer hN₀_other
    hBody_pw hInner_GW hNlf (fun k i => (B k).cap i) hBand
    (fun k i => (B k).cap_open_ext i)
    (fun k i l => (B k).cap_open_body i l)
    (fun k i l => ((B k).cap_dual i l).mono_left (image_subset_range _ _))
    hNear
    (fun k i => (B k).cap_sign i)
    (fun k i => (B k).cap_finite i)
    (fun k i => (B k).cap_no_triple i)
    (fun k i => (B k).cap_balance i)

/-- **Formal Native Finger-Push Obstruction on Single-Grope Balanced Caps**:
Even after per-grope balancing and exterior collar standardization, any preconnected path `L`
in a cap's native normal chart exiting across `‖u‖ = 1` with `‖v‖ ≤ 1` MUST hit `(G_W l).bodyCarrier`,
and therefore CANNOT stay inside `sepSurgeryOpen Q k`. Consequently `OAI_SwarmSep_FinitePush4D`
cannot execute natively inside `sepSurgeryOpen Q k` while preserving `cap_open_body`. -/
theorem swarm_crossShell_nativePush_obstructed_on_singleGrope
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k)
    (k l : OG.κ) (i : Height2CapIndex (G_W l))
    (L : Set Euc4) (hL : IsPreconnected L)
    (hIn : ∃ z ∈ L, ‖(euc4ToEuc2Prod z).1‖ < 1)
    (hOut : ∃ z ∈ L, 1 < ‖(euc4ToEuc2Prod z).1‖)
    (hNormal : ∀ z ∈ L, ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    ¬ ((B l).cap i).disc.extMap '' L ⊆ sepSurgeryOpen Q k :=
  sepHeight2_no_nativeNormalExit_in_exterior (G_W l) i ((B l).cap i) L hL hIn hOut hNormal
    (sepSurgeryOpen Q k)
    (Set.disjoint_left.mpr fun _ hx hb => hx.2 (Or.inl (mem_iUnion.mpr ⟨l, hb⟩)))

end SingleGropeCaps

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SwarmSepSingleGropeBalancedCaps.exists_withinSeparatedFrames
#print axioms Poincare4DModern.Core.SwarmSepSingleGropeBalancedCaps.exists_standardizedExtCollars
#print axioms Poincare4DModern.Core.swarm_crossShell_compactInteriorPackets
#print axioms Poincare4DModern.Core.swarm_crossShell_oddRoundOneOpen_fullClear
#print axioms Poincare4DModern.Core.swarm_crossShell_v3BalancedCoreCaps_v2_of_adjacentClear
#print axioms Poincare4DModern.Core.swarm_crossShell_nativePush_obstructed_on_singleGrope
