import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A1B2_Height2Stage2Balancer4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2B2A_CoreSurfaceCover4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_02B_DualFactoryHelpers4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_GropeHeightRed4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_LiftHelpers4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_OAICapBridge4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_TorusAndStage6Contract4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 04A2B2B:
# 2-Step Disjoint Pair Contraction & Stage-4/5/6 `H₂_old` Lift with `extCollar`
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2B2B_LiftH2OldAndPairContract4D`)

Provides the two foundational engines powering `04A2B2_ResolveSingleR3Outlet4D`:
1. **`p1bStep3_uniEng_contract_pair_disjoint_pushOff`**:
   Given two height-2 gropes `chNeg`, `chPos` whose bodies are mutually disjoint (while their
   immersed leaf caps may intersect) inside `U_open \ Z_avoid`, and a finite family `D` of
   self-transverse external caps avoiding both bodies, executes the 2-step disjoint contraction:
   - Perturb `chPos`'s leaf caps to be self-transverse (`exists_transverse_cap_perturbation (L := 0)`),
   - Contract `chNeg` (`2 → 1`) pushing `D ⊕ chPos_leaf_tr` off `chNeg_h1.carrier`,
   - Reassemble `chPos₁` (now 100% carrier-disjoint from `chNeg_h1.carrier`),
   - Contract `chPos₁` (`2 → 1`) inside `(U_open \ Z_avoid) \ chNeg_h1.carrier` pushing `D₁` off `chPos_h1.carrier`,
   returning mutually carrier-disjoint `(chNeg_h1, chPos_h1)` and pushed caps `D₂` avoiding both!
2. **`p1bStep3_uniEng_lift_H2_old_with_stage5_extCollar`**:
   Lifts a single `r₃`-outlet's Stage-4/5/6 sub-tower `(r₄, r₅, r₆)` into a height-2 grope `H₂`
   with `p1bStep3_oaiStage_to_smoothModelSurface` on `r₄`, `p1bStep3A_oaiStage_to_smoothModelSurface_extCollar`
   on every `r₅ i₄` (with exact `extBasisModel4D` outer collars for `04A1B2`), self-transverse
   Stage-6 caps `C₅⁻`, full `04A2B2A` core-surface coverage, and exact `D_parent` outer-annulus
   agreement for `04A1C`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section PairDisjointContract

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Leaf-cap extractor for any height-2 `SmoothModelGrope4D b 2` indexed by `UniEngStage2OutletIdx`. -/
def uniEngH2LeafCap {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b 2)
    (q : UniEngStage2OutletIdx (fun j => (G.childA j).stage) (fun j => (G.childB j).stage)) :
    SmoothCap4D (uniEngStage2OutletBdy (fun j => (G.childA j).stage) (fun j => (G.childB j).stage) q) :=
  match q with
  | Sum.inl ⟨j, Sum.inl l⟩ => (G.childA j).childA l
  | Sum.inl ⟨j, Sum.inr l⟩ => (G.childA j).childB l
  | Sum.inr ⟨j, Sum.inl l⟩ => (G.childB j).childA l
  | Sum.inr ⟨j, Sum.inr l⟩ => (G.childB j).childB l

lemma uniEngH2LeafCap_open_sub_openCaps {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2)
    (q : UniEngStage2OutletIdx (fun j => (G.childA j).stage) (fun j => (G.childB j).stage)) :
    (uniEngH2LeafCap G q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      SmoothModelGrope4D.openCapsCarrier G := by
  rcases q with ⟨j, l | l⟩ | ⟨j, l | l⟩
  · exact ((subset_iUnion (fun l' => ((G.childA j).childA l').disc.framing ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) l).trans subset_union_left).trans
      ((subset_iUnion (fun j' => SmoothModelGrope4D.openCapsCarrier (G.childA j')) j).trans subset_union_left)
  · exact ((subset_iUnion (fun l' => ((G.childA j).childB l').disc.framing ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) l).trans subset_union_right).trans
      ((subset_iUnion (fun j' => SmoothModelGrope4D.openCapsCarrier (G.childA j')) j).trans subset_union_left)
  · exact ((subset_iUnion (fun l' => ((G.childB j).childA l').disc.framing ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) l).trans subset_union_left).trans
      ((subset_iUnion (fun j' => SmoothModelGrope4D.openCapsCarrier (G.childB j')) j).trans subset_union_right)
  · exact ((subset_iUnion (fun l' => ((G.childB j).childB l').disc.framing ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) l).trans subset_union_right).trans
      ((subset_iUnion (fun j' => SmoothModelGrope4D.openCapsCarrier (G.childB j')) j).trans subset_union_right)

lemma uniEngH2LeafBdy_sub_bodyCarrier {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2)
    (q : UniEngStage2OutletIdx (fun j => (G.childA j).stage) (fun j => (G.childB j).stage)) :
    Set.range (uniEngStage2OutletBdy (fun j => (G.childA j).stage) (fun j => (G.childB j).stage) q).map ⊆
      SmoothModelGrope4D.bodyCarrier G := by
  rcases q with ⟨j, l | l⟩ | ⟨j, l | l⟩
  · exact (((G.childA j).stage.toThickened.basisA_subset l).trans (subset_union_left.trans subset_union_left)).trans
      ((subset_iUnion (fun j' => SmoothModelGrope4D.bodyCarrier (G.childA j')) j).trans
        (subset_union_right.trans subset_union_left))
  · exact (((G.childA j).stage.toThickened.basisB_subset l).trans (subset_union_left.trans subset_union_left)).trans
      ((subset_iUnion (fun j' => SmoothModelGrope4D.bodyCarrier (G.childA j')) j).trans
        (subset_union_right.trans subset_union_left))
  · exact (((G.childB j).stage.toThickened.basisA_subset l).trans (subset_union_left.trans subset_union_left)).trans
      ((subset_iUnion (fun j' => SmoothModelGrope4D.bodyCarrier (G.childB j')) j).trans subset_union_right)
  · exact (((G.childB j).stage.toThickened.basisB_subset l).trans (subset_union_left.trans subset_union_left)).trans
      ((subset_iUnion (fun j' => SmoothModelGrope4D.bodyCarrier (G.childB j')) j).trans subset_union_right)

/-- Reassemble a height-2 grope `G` keeping its Stage-1 and Stage-2 surfaces identically,
replacing its leaf caps by `C_new` whose open interiors avoid `G.bodyCarrier`. -/
def uniEngH2ReplaceLeafCaps {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2)
    (C_new : ∀ q : UniEngStage2OutletIdx (fun j => (G.childA j).stage) (fun j => (G.childB j).stage),
      SmoothCap4D (uniEngStage2OutletBdy (fun j => (G.childA j).stage) (fun j => (G.childB j).stage) q))
    (hC_disj_body : ∀ q, Disjoint ((C_new q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (SmoothModelGrope4D.bodyCarrier G)) :
    SmoothModelGrope4D b 2 :=
  let childA_new : ∀ j : Fin G.stage.toThickened.genus, SmoothModelGrope4D (G.stage.toThickened.basisA j) 1 :=
    fun j =>
      { stage := (G.childA j).stage
        childA := fun l => C_new (Sum.inl ⟨j, Sum.inl l⟩)
        childB := fun l => C_new (Sum.inl ⟨j, Sum.inr l⟩)
        childA_inter_stage := (G.childA j).childA_inter_stage
        childB_inter_stage := (G.childA j).childB_inter_stage
        child_body_pw := (G.childA j).child_body_pw
        child_openCaps_disj_body := by
          have hsub : SmoothModelGrope4D.bodyCarrier (G.childA j) ⊆ SmoothModelGrope4D.bodyCarrier G :=
            (subset_iUnion (fun j' => SmoothModelGrope4D.bodyCarrier (G.childA j')) j).trans
              (subset_union_right.trans subset_union_left)
          rintro (l | l)
          · exact (hC_disj_body (Sum.inl ⟨j, Sum.inl l⟩)).mono_right hsub
          · exact (hC_disj_body (Sum.inl ⟨j, Sum.inr l⟩)).mono_right hsub }
  let childB_new : ∀ j : Fin G.stage.toThickened.genus, SmoothModelGrope4D (G.stage.toThickened.basisB j) 1 :=
    fun j =>
      { stage := (G.childB j).stage
        childA := fun l => C_new (Sum.inr ⟨j, Sum.inl l⟩)
        childB := fun l => C_new (Sum.inr ⟨j, Sum.inr l⟩)
        childA_inter_stage := (G.childB j).childA_inter_stage
        childB_inter_stage := (G.childB j).childB_inter_stage
        child_body_pw := (G.childB j).child_body_pw
        child_openCaps_disj_body := by
          have hsub : SmoothModelGrope4D.bodyCarrier (G.childB j) ⊆ SmoothModelGrope4D.bodyCarrier G :=
            (subset_iUnion (fun j' => SmoothModelGrope4D.bodyCarrier (G.childB j')) j).trans subset_union_right
          rintro (l | l)
          · exact (hC_disj_body (Sum.inr ⟨j, Sum.inl l⟩)).mono_right hsub
          · exact (hC_disj_body (Sum.inr ⟨j, Sum.inr l⟩)).mono_right hsub }
  { stage := G.stage
    childA := childA_new
    childB := childB_new
    childA_inter_stage := G.childA_inter_stage
    childB_inter_stage := G.childB_inter_stage
    child_body_pw := G.child_body_pw
    child_openCaps_disj_body := by
      rintro (j | j)
      · exact Disjoint.union_left
          (disjoint_iUnion_left.mpr fun l => hC_disj_body (Sum.inl ⟨j, Sum.inl l⟩))
          (disjoint_iUnion_left.mpr fun l => hC_disj_body (Sum.inl ⟨j, Sum.inr l⟩))
      · exact Disjoint.union_left
          (disjoint_iUnion_left.mpr fun l => hC_disj_body (Sum.inr ⟨j, Sum.inl l⟩))
          (disjoint_iUnion_left.mpr fun l => hC_disj_body (Sum.inr ⟨j, Sum.inr l⟩)) }

lemma uniEngH2ReplaceLeafCaps_bodyCarrier {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2)
    (C_new : ∀ q : UniEngStage2OutletIdx (fun j => (G.childA j).stage) (fun j => (G.childB j).stage),
      SmoothCap4D (uniEngStage2OutletBdy (fun j => (G.childA j).stage) (fun j => (G.childB j).stage) q))
    (hC_disj_body : ∀ q, Disjoint ((C_new q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (SmoothModelGrope4D.bodyCarrier G)) :
    SmoothModelGrope4D.bodyCarrier (uniEngH2ReplaceLeafCaps G C_new hC_disj_body) =
      SmoothModelGrope4D.bodyCarrier G := rfl

lemma uniEngH2ReplaceLeafCaps_openCapsCarrier {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2)
    (C_new : ∀ q : UniEngStage2OutletIdx (fun j => (G.childA j).stage) (fun j => (G.childB j).stage),
      SmoothCap4D (uniEngStage2OutletBdy (fun j => (G.childA j).stage) (fun j => (G.childB j).stage) q))
    (hC_disj_body : ∀ q, Disjoint ((C_new q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (SmoothModelGrope4D.bodyCarrier G)) :
    SmoothModelGrope4D.openCapsCarrier (uniEngH2ReplaceLeafCaps G C_new hC_disj_body) =
      ⋃ q, (C_new q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  ext y; constructor
  · rintro (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hL | hR⟩
      · rcases mem_iUnion.mp hL with ⟨l, hl⟩; exact mem_iUnion.mpr ⟨Sum.inl ⟨j, Sum.inl l⟩, hl⟩
      · rcases mem_iUnion.mp hR with ⟨l, hl⟩; exact mem_iUnion.mpr ⟨Sum.inl ⟨j, Sum.inr l⟩, hl⟩
    · rcases mem_iUnion.mp hB with ⟨j, hL | hR⟩
      · rcases mem_iUnion.mp hL with ⟨l, hl⟩; exact mem_iUnion.mpr ⟨Sum.inr ⟨j, Sum.inl l⟩, hl⟩
      · rcases mem_iUnion.mp hR with ⟨l, hl⟩; exact mem_iUnion.mpr ⟨Sum.inr ⟨j, Sum.inr l⟩, hl⟩
  · intro hy
    rcases mem_iUnion.mp hy with ⟨(⟨j, l | l⟩ | ⟨j, l | l⟩), hq⟩
    · exact Or.inl (mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨l, hq⟩)⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, hq⟩)⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨l, hq⟩)⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, hq⟩)⟩)

lemma uniEngH2ReplaceLeafCaps_capsCarrier {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2)
    (C_new : ∀ q : UniEngStage2OutletIdx (fun j => (G.childA j).stage) (fun j => (G.childB j).stage),
      SmoothCap4D (uniEngStage2OutletBdy (fun j => (G.childA j).stage) (fun j => (G.childB j).stage) q))
    (hC_disj_body : ∀ q, Disjoint ((C_new q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (SmoothModelGrope4D.bodyCarrier G)) :
    SmoothModelGrope4D.capsCarrier (uniEngH2ReplaceLeafCaps G C_new hC_disj_body) =
      ⋃ q, Set.range (C_new q).disc.framing := by
  ext y; constructor
  · rintro (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hL | hR⟩
      · rcases mem_iUnion.mp hL with ⟨l, hl⟩; exact mem_iUnion.mpr ⟨Sum.inl ⟨j, Sum.inl l⟩, hl⟩
      · rcases mem_iUnion.mp hR with ⟨l, hl⟩; exact mem_iUnion.mpr ⟨Sum.inl ⟨j, Sum.inr l⟩, hl⟩
    · rcases mem_iUnion.mp hB with ⟨j, hL | hR⟩
      · rcases mem_iUnion.mp hL with ⟨l, hl⟩; exact mem_iUnion.mpr ⟨Sum.inr ⟨j, Sum.inl l⟩, hl⟩
      · rcases mem_iUnion.mp hR with ⟨l, hl⟩; exact mem_iUnion.mpr ⟨Sum.inr ⟨j, Sum.inr l⟩, hl⟩
  · intro hy
    rcases mem_iUnion.mp hy with ⟨(⟨j, l | l⟩ | ⟨j, l | l⟩), hq⟩
    · exact Or.inl (mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨l, hq⟩)⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, hq⟩)⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨l, hq⟩)⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, hq⟩)⟩)

private lemma u04A2B2B_isCompact_capRange {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) : IsCompact (Set.range C.disc.framing) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact isCompact_range C.disc.framing.continuous

private lemma u04A2B2B_isCompact_h1_carrier {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 1) : IsCompact G.carrier := by
  have hB : IsCompact G.bodyCarrier := SmoothModelGrope4D.isCompact_bodyCarrier G
  have hC : IsCompact G.capsCarrier :=
    (isCompact_iUnion fun j => u04A2B2B_isCompact_capRange (G.childA j)).union
      (isCompact_iUnion fun j => u04A2B2B_isCompact_capRange (G.childB j))
  exact hB.union hC

private lemma u04A2B2B_grope_caps_sub_open_union_body {K : Set M} {b : FramedDiskBoundary M K}
    {d : ℕ} (G : SmoothModelGrope4D b d) :
    SmoothModelGrope4D.capsCarrier G ⊆
      SmoothModelGrope4D.openCapsCarrier G ∪ SmoothModelGrope4D.bodyCarrier G := by
  induction d generalizing b with
  | zero =>
    rintro _ ⟨p, rfl⟩
    by_cases hp : ‖(p.1 : Euc2)‖ < 1
    · exact Or.inl ⟨p, mem_ball_zero_iff.mpr hp, rfl⟩
    · right
      have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
      exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr h1⟩, (G.disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩).symm⟩
  | succ n ih =>
    rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      rcases ih (G.childA j) hj with hO | hBo
      · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨j, hO⟩))
      · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hBo⟩)))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      rcases ih (G.childB j) hj with hO | hBo
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hO⟩))
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j, hBo⟩))

set_option maxHeartbeats 1600000 in
/-- **2-Step Disjoint Contraction of `(chNeg, chPos)` with External Multi-Cap Push-Off**:
Perturbs `chPos`'s leaf caps to be self-transverse, contracts `chNeg` (`2 → 1`) pushing
`D ⊕ chPos_leaf_tr` off `chNeg_h1.carrier`, reassembles `chPos₁` (carrier-disjoint from
`chNeg_h1.carrier`), and contracts `chPos₁` (`2 → 1`) off `chNeg_h1.carrier` pushing `D₁`
off `chPos_h1.carrier`! -/
theorem p1bStep3_uniEng_contract_pair_disjoint_pushOff
    (orient : SmoothOrientation4D M) {K : Set M}
    {bNeg bPos : FramedDiskBoundary M K}
    (chNeg : SmoothModelGrope4D bNeg 2) (chPos : SmoothModelGrope4D bPos 2)
    (U_open : Set M) (hUo : IsOpen U_open) (hUK : Disjoint U_open K)
    (Z_avoid : Set M) (hZcl : IsClosed Z_avoid)
    (hNeg_U : chNeg.carrier \ Set.range bNeg.map ⊆ U_open \ Z_avoid)
    (hPos_U : chPos.carrier \ Set.range bPos.map ⊆ U_open \ Z_avoid)
    (hBody_disj : Disjoint chNeg.bodyCarrier chPos.bodyCarrier)
    (hNegCaps_PosBody : Disjoint chNeg.openCapsCarrier chPos.bodyCarrier)
    (hPosCaps_NegBody : Disjoint chPos.openCapsCarrier chNeg.bodyCarrier)
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    (D : ∀ t : Fin m, SmoothCap4D (b_D t))
    (hU_KD : ∀ t, Disjoint U_open (K_D t))
    (hbD_Z : ∀ t, Set.range (b_D t).map ⊆ Z_avoid)
    (hD_self : ∀ t (x y : ClosedD2), x ≠ y →
      IsManifoldTransverseAt 4 (discCoreMap4D (D t).disc) (discCoreMap4D (D t).disc) x.1 y.1)
    (hD_disj_NegBody : ∀ t, Disjoint (Set.range (D t).disc.framing) chNeg.bodyCarrier)
    (hD_disj_PosBody : ∀ t, Disjoint (Set.range (D t).disc.framing) chPos.bodyCarrier) :
    ∃ (chNeg_h1 : SmoothModelGrope4D bNeg 1)
      (chPos_h1 : SmoothModelGrope4D bPos 1)
      (D₂ : ∀ t : Fin m, SmoothCap4D (b_D t)),
      chNeg_h1.stage = chNeg.stage ∧
      chNeg_h1.bodyCarrier = chNeg.stage.toThickened.thickening ∧
      chPos_h1.stage = chPos.stage ∧
      chPos_h1.bodyCarrier = chPos.stage.toThickened.thickening ∧
      chNeg_h1.openCapsCarrier ⊆ (U_open \ Z_avoid) \ (chNeg.stage.toThickened.thickening ∪ chPos.bodyCarrier) ∧
      chPos_h1.openCapsCarrier ⊆ (U_open \ Z_avoid) \ (chPos.stage.toThickened.thickening ∪ chNeg_h1.carrier) ∧
      chNeg_h1.carrier \ Set.range bNeg.map ⊆ (U_open \ Z_avoid) \ chPos.bodyCarrier ∧
      chPos_h1.carrier \ Set.range bPos.map ⊆ (U_open \ Z_avoid) \ chNeg_h1.carrier ∧
      Disjoint chNeg_h1.carrier chPos_h1.carrier ∧
      IsCompact chNeg_h1.carrier ∧
      IsCompact chPos_h1.carrier ∧
      (∀ t, Set.range (D₂ t).disc.framing ⊆
        Set.range (D t).disc.framing ∪ ((U_open \ Z_avoid) \ (chNeg_h1.carrier ∪ chPos_h1.carrier))) ∧
      (∀ t, (D₂ t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        ((D t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          ((U_open \ Z_avoid) \ (chNeg_h1.carrier ∪ chPos_h1.carrier))) ∧
      (∀ t, Disjoint (Set.range (D₂ t).disc.framing) (chNeg_h1.carrier ∪ chPos_h1.carrier)) := by
  classical
  let SA_p := fun j : Fin chPos.stage.toThickened.genus => (chPos.childA j).stage
  let SB_p := fun j : Fin chPos.stage.toThickened.genus => (chPos.childB j).stage
  let PosLeaf := UniEngStage2OutletIdx SA_p SB_p
  let eP : Fin (Fintype.card PosLeaf) ≃ PosLeaf := (Fintype.equivFin PosLeaf).symm
  have hNegB_cl : IsClosed chNeg.bodyCarrier := (SmoothModelGrope4D.isCompact_bodyCarrier chNeg).isClosed
  have hPosB_cl : IsClosed chPos.bodyCarrier := (SmoothModelGrope4D.isCompact_bodyCarrier chPos).isClosed
  -- Step 1: Perturb every leaf cap of `chPos` to be self-transverse inside `V_pos_leaf`.
  let V_pos_leaf : Set M := (U_open \ Z_avoid) \ (chPos.bodyCarrier ∪ chNeg.bodyCarrier)
  have hVpl_o : IsOpen V_pos_leaf := (hUo.sdiff hZcl).sdiff (hPosB_cl.union hNegB_cl)
  have hVpl_K : Disjoint V_pos_leaf K := hUK.mono_left (sdiff_subset.trans sdiff_subset)
  have hPos_open_Vpl : chPos.openCapsCarrier ⊆ V_pos_leaf := fun y hy => by
    have hnot_bPos : y ∉ Set.range bPos.map := fun hb =>
      Set.disjoint_left.mp (step1_grope_openCaps_disj_body chPos) hy (SmoothModelGrope4D.bdry_subset_bodyCarrier chPos hb)
    have hUZ : y ∈ U_open \ Z_avoid :=
      hPos_U ⟨Or.inr (step1_grope_openCaps_sub_caps chPos hy), hnot_bPos⟩
    exact ⟨hUZ, fun h => h.elim (Set.disjoint_left.mp (step1_grope_openCaps_disj_body chPos) hy)
      (Set.disjoint_left.mp hPosCaps_NegBody hy)⟩
  have hPertPos : ∀ q : PosLeaf, ∃ C' : SmoothCap4D (uniEngStage2OutletBdy SA_p SB_p q),
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_pos_leaf ∧
      ∀ x y : ClosedD2, x ≠ y →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) x.1 y.1 := fun q => by
    obtain ⟨C', _, _, _, hOpen, hTr, -, -, -⟩ :=
      exists_transverse_cap_perturbation (uniEngH2LeafCap chPos q)
        (L := 0) (E := Fin.elim0) (KE := Fin.elim0) (UE := Fin.elim0)
        (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) (fun l => Fin.elim0 l)
        (fun l => Fin.elim0 l) (fun l => Fin.elim0 l)
        V_pos_leaf hVpl_o ((uniEngH2LeafCap_open_sub_openCaps chPos q).trans hPos_open_Vpl) hVpl_K
        (Set.disjoint_left.mpr fun _ hyV hb => hyV.2 (Or.inl (uniEngH2LeafBdy_sub_bodyCarrier chPos q hb)))
    exact ⟨C', hOpen, fun x y hxy => hTr x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h))⟩
  choose capPos_tr hCapPosTr_open hCapPosTr_tr using hPertPos
  -- Step 2: Contract `chNeg` (`2 → 1`) inside `U_open_neg` pushing `D ⊕ capPos_tr`!
  let U_open_neg : Set M := (U_open \ Z_avoid) \ chPos.bodyCarrier
  have hUneg_o : IsOpen U_open_neg := (hUo.sdiff hZcl).sdiff hPosB_cl
  have hUneg_K : Disjoint U_open_neg K := hUK.mono_left (sdiff_subset.trans sdiff_subset)
  have hNeg_in_Uneg : chNeg.carrier \ Set.range bNeg.map ⊆ U_open_neg := fun y ⟨hyC, hynb⟩ => by
    refine ⟨hNeg_U ⟨hyC, hynb⟩, ?_⟩
    rcases hyC with hyB | hyCap
    · exact Set.disjoint_left.mp hBody_disj hyB
    · rcases u04A2B2B_grope_caps_sub_open_union_body chNeg hyCap with hO | hB
      · exact Set.disjoint_left.mp hNegCaps_PosBody hO
      · exact Set.disjoint_left.mp hBody_disj hB
  let Ntot : ℕ := m + Fintype.card PosLeaf
  let idxMap := finSumFinEquiv (m := m) (n := Fintype.card PosLeaf)
  let K_sum : Fin m ⊕ Fin (Fintype.card PosLeaf) → Set M := Sum.elim K_D (fun _ => K)
  let b_sum : ∀ s : Fin m ⊕ Fin (Fintype.card PosLeaf), FramedDiskBoundary M (K_sum s)
    | Sum.inl t => b_D t
    | Sum.inr k => uniEngStage2OutletBdy SA_p SB_p (eP k)
  let D_sum : ∀ s : Fin m ⊕ Fin (Fintype.card PosLeaf), SmoothCap4D (b_sum s)
    | Sum.inl t => D t
    | Sum.inr k => capPos_tr (eP k)
  let K_all' : Fin Ntot → Set M := fun i => K_sum (idxMap.symm i)
  let b_all' : ∀ i : Fin Ntot, FramedDiskBoundary M (K_all' i) := fun i => b_sum (idxMap.symm i)
  let D_all : ∀ i : Fin Ntot, SmoothCap4D (b_all' i) := fun i => D_sum (idxMap.symm i)
  have hDsum_self : ∀ s (x y : ClosedD2), x ≠ y →
      IsManifoldTransverseAt 4 (discCoreMap4D (D_sum s).disc) (discCoreMap4D (D_sum s).disc) x.1 y.1 := by
    intro s; cases s with
    | inl t => exact hD_self t
    | inr k => exact hCapPosTr_tr (eP k)
  have hDall_self : ∀ i (x y : ClosedD2), x ≠ y →
      IsManifoldTransverseAt 4 (discCoreMap4D (D_all i).disc) (discCoreMap4D (D_all i).disc) x.1 y.1 :=
    fun i => hDsum_self (idxMap.symm i)
  have hDsum_disj_body : ∀ s, Disjoint (Set.range (D_sum s).disc.core ∪ Set.range (b_sum s).map) chNeg.bodyCarrier := by
    intro s; cases s with
    | inl t =>
      exact (hD_disj_NegBody t).mono_left (union_subset
        (by rintro _ ⟨u, rfl⟩; exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
        (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, (D t).disc.agrees_boundary p⟩))
    | inr k =>
      refine Disjoint.union_left ?_
        (hBody_disj.symm.mono_left (uniEngH2LeafBdy_sub_bodyCarrier chPos (eP k)))
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hyNB
      by_cases hu : ‖(u : Euc2)‖ < 1
      · exact (hCapPosTr_open (eP k) ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩).2 (Or.inr hyNB)
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hb := (capPos_tr (eP k)).disc.agrees_boundary ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        exact Set.disjoint_left.mp hBody_disj hyNB (uniEngH2LeafBdy_sub_bodyCarrier chPos (eP k) ⟨_, hb.symm⟩)
  have hDall_disj_body : ∀ i, Disjoint (Set.range (D_all i).disc.core ∪ Set.range (b_all' i).map) chNeg.bodyCarrier :=
    fun i => hDsum_disj_body (idxMap.symm i)
  have hUneg_Kall : ∀ i, Disjoint U_open_neg (K_all' i) := fun i => by
    dsimp only [K_all', K_sum]
    cases idxMap.symm i with
    | inl t => exact (hU_KD t).mono_left (sdiff_subset.trans sdiff_subset)
    | inr _ => exact hUneg_K
  have hNegCaps_disj_bsum : ∀ s, Disjoint chNeg.openCapsCarrier (Set.range (b_sum s).map) := by
    intro s; cases s with
    | inl t =>
      rw [Set.disjoint_left]; intro y hyO hyb
      have hnb : y ∉ Set.range bNeg.map := fun hb =>
        Set.disjoint_left.mp (step1_grope_openCaps_disj_body chNeg) hyO (SmoothModelGrope4D.bdry_subset_bodyCarrier chNeg hb)
      exact (hNeg_U ⟨Or.inr (step1_grope_openCaps_sub_caps chNeg hyO), hnb⟩).2 (hbD_Z t hyb)
    | inr k =>
      exact hNegCaps_PosBody.mono_right (uniEngH2LeafBdy_sub_bodyCarrier chPos (eP k))
  have hNegCaps_disj_ball : ∀ i, Disjoint chNeg.openCapsCarrier (Set.range (b_all' i).map) :=
    fun i => hNegCaps_disj_bsum (idxMap.symm i)
  obtain ⟨chNeg_h1, D_all₁, hNeg1_st, hNeg1_body, hNeg1_open, hNeg1_carU, -, -, -, -, -, -, -, -,
      hDall1_rng, hDall1_open, hDall1_disj, hDall1_tr⟩ :=
    p1bStep3_symContract_height2_to_height1_pushOff orient chNeg U_open_neg hUneg_o hUneg_K hNeg_in_Uneg
      D_all hDall_self hDall_disj_body hUneg_Kall hNegCaps_disj_ball
  -- Unpack `D₁` and `capPos₁` cleanly via polymorphic transport lemmas on `b_sum` and `PosLeaf`:
  let castCapS : ∀ {s₁ s₂ : Fin m ⊕ Fin (Fintype.card PosLeaf)}, s₁ = s₂ →
      SmoothCap4D (b_sum s₁) → SmoothCap4D (b_sum s₂) := fun hs C => hs ▸ C
  let castCapP : ∀ {q₁ q₂ : PosLeaf}, q₁ = q₂ →
      SmoothCap4D (uniEngStage2OutletBdy SA_p SB_p q₁) →
        SmoothCap4D (uniEngStage2OutletBdy SA_p SB_p q₂) := fun hq C => hq ▸ C
  have hCastS : ∀ {s₁ s₂ : Fin m ⊕ Fin (Fintype.card PosLeaf)} (hs : s₁ = s₂) (C : SmoothCap4D (b_sum s₁)),
      Set.range (castCapS hs C).disc.framing = Set.range C.disc.framing ∧
      (castCapS hs C).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      ((∀ x y : ClosedD2, x ≠ y →
          IsManifoldTransverseAt 4 (discCoreMap4D (castCapS hs C).disc)
            (discCoreMap4D (castCapS hs C).disc) x.1 y.1) ↔
        (∀ x y : ClosedD2, x ≠ y →
          IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1)) := by
    intro s₁ s₂ hs C; subst hs; exact ⟨rfl, rfl, Iff.rfl⟩
  have hCastDsum : ∀ {s₁ s₂ : Fin m ⊕ Fin (Fintype.card PosLeaf)} (hs : s₁ = s₂),
      Set.range (D_sum s₁).disc.framing = Set.range (D_sum s₂).disc.framing ∧
      (D_sum s₁).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        (D_sum s₂).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    intro s₁ s₂ hs; subst hs; exact ⟨rfl, rfl⟩
  have hCastP : ∀ {q₁ q₂ : PosLeaf} (hq : q₁ = q₂) (C : SmoothCap4D (uniEngStage2OutletBdy SA_p SB_p q₁)),
      Set.range (castCapP hq C).disc.framing = Set.range C.disc.framing ∧
      (castCapP hq C).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    intro q₁ q₂ hq C; subst hq; exact ⟨rfl, rfl⟩
  have hIdxL : ∀ t : Fin m, idxMap.symm (idxMap (Sum.inl t)) = Sum.inl t := fun t => idxMap.symm_apply_apply _
  have hIdxR : ∀ k : Fin (Fintype.card PosLeaf), idxMap.symm (idxMap (Sum.inr k)) = Sum.inr k := fun k => idxMap.symm_apply_apply _
  let D₁ : ∀ t : Fin m, SmoothCap4D (b_D t) := fun t => castCapS (hIdxL t) (D_all₁ (idxMap (Sum.inl t)))
  have hD₁_eq : ∀ t : Fin m,
      Set.range (D₁ t).disc.framing = Set.range (D_all₁ (idxMap (Sum.inl t))).disc.framing ∧
      (D₁ t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        (D_all₁ (idxMap (Sum.inl t))).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ x y : ClosedD2, x ≠ y →
        IsManifoldTransverseAt 4 (discCoreMap4D (D₁ t).disc) (discCoreMap4D (D₁ t).disc) x.1 y.1) := fun t => by
    have hc := hCastS (hIdxL t) (D_all₁ (idxMap (Sum.inl t)))
    exact ⟨hc.1, hc.2.1, hc.2.2.mpr (hDall1_tr (idxMap (Sum.inl t)))⟩
  have hD₁_rng : ∀ t, Set.range (D₁ t).disc.framing ⊆ Set.range (D t).disc.framing ∪ (U_open_neg \ chNeg_h1.carrier) := fun t => by
    rw [(hD₁_eq t).1]
    have h1 := hDall1_rng (idxMap (Sum.inl t))
    have hEq := (hCastDsum (hIdxL t)).1
    exact h1.trans (union_subset_union_left _ hEq.subset)
  have hD₁_open : ∀ t, (D₁ t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      ((D t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ (U_open_neg \ chNeg_h1.carrier) := fun t => by
    rw [(hD₁_eq t).2.1]
    have h1 := hDall1_open (idxMap (Sum.inl t))
    have hEq := (hCastDsum (hIdxL t)).2
    exact h1.trans (union_subset_union_left _ hEq.subset)
  have hD₁_disj_Neg1 : ∀ t, Disjoint (Set.range (D₁ t).disc.framing) chNeg_h1.carrier := fun t => by
    rw [(hD₁_eq t).1]; exact hDall1_disj (idxMap (Sum.inl t))
  let capPos₁ : ∀ q : PosLeaf, SmoothCap4D (uniEngStage2OutletBdy SA_p SB_p q) := fun q =>
    castCapP (eP.apply_symm_apply q) (castCapS (hIdxR (eP.symm q)) (D_all₁ (idxMap (Sum.inr (eP.symm q)))))
  have hCapPos₁_props : ∀ q : PosLeaf,
      (capPos₁ q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        V_pos_leaf ∪ (U_open_neg \ chNeg_h1.carrier) ∧
      Disjoint (Set.range (capPos₁ q).disc.framing) chNeg_h1.carrier := fun q => by
    have hOpen0 := hDall1_open (idxMap (Sum.inr (eP.symm q)))
    have hDisj0 := hDall1_disj (idxMap (Sum.inr (eP.symm q)))
    have hc1 := hCastS (hIdxR (eP.symm q)) (D_all₁ (idxMap (Sum.inr (eP.symm q))))
    have hc2 := hCastP (eP.apply_symm_apply q) (castCapS (hIdxR (eP.symm q)) (D_all₁ (idxMap (Sum.inr (eP.symm q)))))
    have hEqD := (hCastDsum (hIdxR (eP.symm q))).2
    have hRng : Set.range (capPos₁ q).disc.framing = Set.range (D_all₁ (idxMap (Sum.inr (eP.symm q)))).disc.framing :=
      hc2.1.trans hc1.1
    have hOp : (capPos₁ q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        (D_all₁ (idxMap (Sum.inr (eP.symm q)))).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
      hc2.2.trans hc1.2.1
    rw [hRng, hOp]
    refine ⟨hOpen0.trans (union_subset_union_left _ (hEqD.subset.trans ?_)), hDisj0⟩
    show (capPos_tr (eP (eP.symm q))).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_pos_leaf
    exact hCapPosTr_open (eP (eP.symm q))
  -- Step 3: Reassemble `chPos₁` (now 100% carrier-disjoint from `chNeg_h1.carrier`!)
  have hCapPos₁_disj_PosBody : ∀ q : PosLeaf,
      Disjoint ((capPos₁ q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) chPos.bodyCarrier := fun q =>
    Set.disjoint_left.mpr fun y hyO hyB =>
      ((hCapPos₁_props q).1 hyO).elim (fun h => h.2 (Or.inl hyB)) (fun h => h.1.2 hyB)
  let chPos₁ : SmoothModelGrope4D bPos 2 := uniEngH2ReplaceLeafCaps chPos capPos₁ hCapPos₁_disj_PosBody
  have hNeg1_cpt : IsCompact chNeg_h1.carrier := u04A2B2B_isCompact_h1_carrier chNeg_h1
  let U_open_pos : Set M := (U_open \ Z_avoid) \ chNeg_h1.carrier
  have hUpos_o : IsOpen U_open_pos := (hUo.sdiff hZcl).sdiff hNeg1_cpt.isClosed
  have hUpos_K : Disjoint U_open_pos K := hUK.mono_left (sdiff_subset.trans sdiff_subset)
  have hNeg1_disj_PosBody : Disjoint chNeg_h1.carrier chPos.bodyCarrier := by
    rw [Set.disjoint_left]; intro y hyN hyP
    by_cases hnb : y ∈ Set.range bNeg.map
    · exact Set.disjoint_left.mp hBody_disj (SmoothModelGrope4D.bdry_subset_bodyCarrier chNeg hnb) hyP
    · exact (hNeg1_carU ⟨hyN, hnb⟩).2 hyP
  have hPos₁_in_Upos : chPos₁.carrier \ Set.range bPos.map ⊆ U_open_pos := fun y ⟨hyC, hynb⟩ => by
    rcases hyC with hyB | hyCap
    · rw [uniEngH2ReplaceLeafCaps_bodyCarrier] at hyB
      exact ⟨hPos_U ⟨Or.inl hyB, hynb⟩, fun hN => Set.disjoint_left.mp hNeg1_disj_PosBody hN hyB⟩
    · rw [uniEngH2ReplaceLeafCaps_capsCarrier] at hyCap
      rcases mem_iUnion.mp hyCap with ⟨q, hq⟩
      have hyNotN : y ∉ chNeg_h1.carrier := Set.disjoint_left.mp (hCapPos₁_props q).2 hq
      rcases hq with ⟨p, rfl⟩
      by_cases hp : ‖(p.1 : Euc2)‖ < 1
      · have hUZ : (capPos₁ q).disc.framing p ∈ U_open \ Z_avoid :=
          ((hCapPos₁_props q).1 ⟨p, mem_ball_zero_iff.mpr hp, rfl⟩).elim (fun h => h.1) (fun h => h.1.1)
        exact ⟨hUZ, hyNotN⟩
      · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
        have hyB : (capPos₁ q).disc.framing p ∈ chPos.bodyCarrier :=
          uniEngH2LeafBdy_sub_bodyCarrier chPos q ⟨⟨p, mem_sphere_zero_iff_norm.mpr h1⟩,
            ((capPos₁ q).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩).symm⟩
        exact ⟨hPos_U ⟨Or.inl hyB, hynb⟩, hyNotN⟩
  -- Step 4: Contract `chPos₁` (`2 → 1`) inside `U_open_pos` pushing `D₁` off `chPos_h1.carrier`!
  have hD₁_disj_PosBody : ∀ t, Disjoint (Set.range (D₁ t).disc.core ∪ Set.range (b_D t).map) chPos₁.bodyCarrier := fun t => by
    rw [uniEngH2ReplaceLeafCaps_bodyCarrier]
    have hFr : Disjoint (Set.range (D₁ t).disc.framing) chPos.bodyCarrier :=
      (Disjoint.union_left (hD_disj_PosBody t)
        (Set.disjoint_left.mpr (by exact fun _ hyU hyP => hyU.1.2 hyP))).mono_left (hD₁_rng t)
    exact hFr.mono_left (union_subset
      (by rintro _ ⟨u, rfl⟩; exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
      (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, (D₁ t).disc.agrees_boundary p⟩))
  have hPos₁Caps_disj_bD : ∀ t, Disjoint chPos₁.openCapsCarrier (Set.range (b_D t).map) := fun t => by
    rw [uniEngH2ReplaceLeafCaps_openCapsCarrier, disjoint_iUnion_left]
    intro q; rw [Set.disjoint_left]; intro y hyO hyb
    have hUZ : y ∈ U_open \ Z_avoid := ((hCapPos₁_props q).1 hyO).elim (fun h => h.1) (fun h => h.1.1)
    exact hUZ.2 (hbD_Z t hyb)
  obtain ⟨chPos_h1, D₂, hPos1_st, hPos1_body, hPos1_open, hPos1_carU, -, -, -, -, -, -, -, -,
      hD₂_rng, hD₂_open, hD₂_disj_Pos1, -⟩ :=
    p1bStep3_symContract_height2_to_height1_pushOff orient chPos₁ U_open_pos hUpos_o hUpos_K hPos₁_in_Upos
      D₁ (fun t => (hD₁_eq t).2.2) hD₁_disj_PosBody
      (fun t => (hU_KD t).mono_left (sdiff_subset.trans sdiff_subset)) hPos₁Caps_disj_bD
  have hPos1_cpt : IsCompact chPos_h1.carrier := u04A2B2B_isCompact_h1_carrier chPos_h1
  have hNeg1_disj_Pos1 : Disjoint chNeg_h1.carrier chPos_h1.carrier := by
    rw [Set.disjoint_left]; intro y hyN hyP
    by_cases hpb : y ∈ Set.range bPos.map
    · exact Set.disjoint_left.mp hNeg1_disj_PosBody hyN (SmoothModelGrope4D.bdry_subset_bodyCarrier chPos hpb)
    · exact (hPos1_carU ⟨hyP, hpb⟩).2 hyN
  have hD₂_disj_both : ∀ t, Disjoint (Set.range (D₂ t).disc.framing) (chNeg_h1.carrier ∪ chPos_h1.carrier) := fun t =>
    Disjoint.union_right
      ((Disjoint.union_left (hD₁_disj_Neg1 t)
        (Set.disjoint_left.mpr (by exact fun _ hyU hyN => hyU.1.2 hyN))).mono_left (hD₂_rng t))
      (hD₂_disj_Pos1 t)
  refine ⟨chNeg_h1, chPos_h1, D₂, hNeg1_st, hNeg1_body, hPos1_st, hPos1_body, ?_, ?_, hNeg1_carU, hPos1_carU,
    hNeg1_disj_Pos1, hNeg1_cpt, hPos1_cpt, ?_, ?_, hD₂_disj_both⟩
  · rintro y hy
    have h1 := hNeg1_open hy
    exact ⟨h1.1.1, fun h => h.elim h1.2 h1.1.2⟩
  · rintro y hy
    have h1 := hPos1_open hy
    exact ⟨h1.1.1, fun h => h.elim h1.2 h1.1.2⟩
  · intro t y hy
    have hnotB : y ∉ chNeg_h1.carrier ∪ chPos_h1.carrier := Set.disjoint_left.mp (hD₂_disj_both t) hy
    rcases hD₂_rng t hy with hy1 | hyU2
    · rcases hD₁_rng t hy1 with hy0 | hyU1
      · exact Or.inl hy0
      · exact Or.inr ⟨hyU1.1.1, hnotB⟩
    · exact Or.inr ⟨hyU2.1.1, hnotB⟩
  · intro t y hy
    have hnotB : y ∉ chNeg_h1.carrier ∪ chPos_h1.carrier :=
      Set.disjoint_left.mp (hD₂_disj_both t) (image_subset_range _ _ hy)
    rcases hD₂_open t hy with hy1 | hyU2
    · rcases hD₁_open t hy1 with hy0 | hyU1
      · exact Or.inl hy0
      · exact Or.inr ⟨hyU1.1.1, hnotB⟩
    · exact Or.inr ⟨hyU2.1.1, hnotB⟩

end PairDisjointContract

/-! ## Section 2 — Stage-4/5/6 `H₂_old` Lift with `extCollar` on Stage 5 & `04A2B2A` Coverage -/

section LiftH2Old

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper converting the explicit pinched-torus map equality into `hTor_desc` for `04A2B2A`. -/
private lemma u04A2B2B_torusMap_to_hTor_desc
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (r : FramedSurface) {Φ : complexTwoSpace → M}
    {g : ℕ} (e : Fin g ≃ r.sites.sites) (hG : S.toThickened.genus = g)
    {ρ_base sgn : ℝ} (hρ0 : 0 < ρ_base) (hρ_pi : ρ_base < 1 / (2 * Real.pi)) (hsgn : |sgn| = 1)
    (hTor : ∀ (j : Fin g) (z : Euc4), S.torusMap (j.cast hG.symm) z =
      Φ (r.chart (Prod.map (r.sites.torusInclusion (e j).1) id
        (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ_base / 8)) (ρ_base / 8) sgn z)))) :
    ∀ (j : Fin S.toThickened.genus) (z : Euc4), z ∈ modelPuncturedTorus4D →
      ∃ (s_t : r.sites.sites) (t : twoTorus),
        t ∈ puncturedTorus ∧
        let v := torusThickInvV z
        let w : ℂ := ⟨(ρ_base / 8) * v 0, sgn * ((ρ_base / 8) * v 1)⟩
        ‖w‖ ≤ ρ_base / 4 ∧
        S.torusMap j z = Φ (r.chart (r.sites.torusInclusion s_t.1 t, w)) := by
  let ρ_tor : ℝ := ρ_base / 8
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hlam0 : 0 < lam_tor := by dsimp [lam_tor, ρ_tor]; positivity
  have hlam1 : lam_tor ≤ 1 := by
    dsimp only [lam_tor, ρ_tor]
    have h1 : 2 * Real.pi * (ρ_base / 8) < 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h2 : 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) = 1 / 8 := by field_simp [Real.pi_ne_zero]
    linarith
  intro j z hz
  let pinched := p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor sgn
  refine ⟨e (j.cast hG), (pinched z).1, ?_, ?_, ?_⟩
  · rcases hz with ⟨⟨q, v⟩, ⟨hq, -⟩, rfl⟩
    exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq v
  · have hv1 : ‖torusThickInvV z‖ ≤ 1 := by
      rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
      have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
      rw [hinv.2.2]; exact mem_closedBall_zero_iff.mp v.2
    have hsq : ‖(⟨(ρ_base / 8) * torusThickInvV z 0, sgn * ((ρ_base / 8) * torusThickInvV z 1)⟩ : ℂ)‖ ^ 2 ≤
        (ρ_base / 4) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hsq_sgn : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
      have hv_sq : (torusThickInvV z 0) ^ 2 + (torusThickInvV z 1) ^ 2 ≤ 1 := by
        rw [← euc2_norm_sq_expand]; nlinarith [hv1, norm_nonneg (torusThickInvV z)]
      dsimp only
      calc (ρ_base / 8 * torusThickInvV z 0) * (ρ_base / 8 * torusThickInvV z 0) +
            (sgn * (ρ_base / 8 * torusThickInvV z 1)) * (sgn * (ρ_base / 8 * torusThickInvV z 1))
          = (ρ_base / 8) ^ 2 * ((torusThickInvV z 0) ^ 2 + sgn ^ 2 * (torusThickInvV z 1) ^ 2) := by ring
        _ = (ρ_base / 8) ^ 2 * ((torusThickInvV z 0) ^ 2 + (torusThickInvV z 1) ^ 2) := by rw [hsq_sgn, one_mul]
        _ ≤ (ρ_base / 8) ^ 2 * 1 := mul_le_mul_of_nonneg_left hv_sq (sq_nonneg _)
        _ ≤ (ρ_base / 4) ^ 2 := by nlinarith [sq_nonneg ρ_base]
    exact le_of_sq_le_sq hsq (by positivity)
  · have hpin_snd : (pinched z).2 = ⟨(ρ_base / 8) * torusThickInvV z 0, sgn * ((ρ_base / 8) * torusThickInvV z 1)⟩ := by
      rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
      have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
      dsimp only [pinched, p1bStep3_oaiTorusPinchedMapSigned]
      rw [hinv.2.2, p1bStep3_oaiTorusPinchedMap_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)]
      apply Complex.ext <;> simp [p1bStep3_normalSign, euc2ToComplex_A9, ρ_tor]
    have h1 := hTor (j.cast hG) z
    rw [show (j.cast hG).cast hG.symm = j from Fin.ext rfl] at h1
    rw [h1]; congr 2; exact Prod.ext rfl hpin_snd

/-- Bundled data returned by `p1bStep3_uniEng_lift_H2_old_with_stage5_extCollar` for a single `r₃`-outlet. -/
structure UniEngH2OldLiftData
    {K_obs : Set M}
    (r₄ : TowerStage .uncapped)
    (r₅ : ∀ _ : r₄.Outlet, TowerStage .uncapped)
    (W : Set complexTwoSpace) (Φ : complexTwoSpace → M)
    (V_room Z_car_avoid Z_body_avoid : Set M)
    (U_priv : ∀ i₄, (r₅ i₄).Outlet → Set complexTwoSpace) where
  ρ_base4 : ℝ
  hρ4_pos : 0 < ρ_base4
  hρ4_pi : ρ_base4 / 64 ≤ 1 / (16 * Real.pi)
  b_H2 : FramedDiskBoundary M K_obs
  H₂ : SmoothModelGrope4D b_H2 2
  e₄ : Fin H₂.stage.toThickened.genus ≃ r₄.surface.sites.sites
  out4 : Fin H₂.stage.toThickened.genus ⊕ Fin H₂.stage.toThickened.genus ≃ r₄.Outlet
  hout4_inl : ∀ j, out4 (Sum.inl j) = ⟨(e₄ j, .first), Or.inl rfl⟩
  hout4_inr : ∀ j, out4 (Sum.inr j) = ⟨(e₄ j, .second), Or.inl rfl⟩
  e₅A : ∀ j : Fin H₂.stage.toThickened.genus,
    Fin (H₂.childA j).stage.toThickened.genus ≃ (r₅ (out4 (Sum.inl j))).surface.sites.sites
  e₅B : ∀ j : Fin H₂.stage.toThickened.genus,
    Fin (H₂.childB j).stage.toThickened.genus ≃ (r₅ (out4 (Sum.inr j))).surface.sites.sites
  δ_A : Fin H₂.stage.toThickened.genus → ℝ
  Λ_A : Fin H₂.stage.toThickened.genus → ℝ
  δ_B : Fin H₂.stage.toThickened.genus → ℝ
  Λ_B : Fin H₂.stage.toThickened.genus → ℝ
  hA_bds : ∀ j, 0 < δ_A j ∧ δ_A j ≤ 1 / 8 ∧ 0 < Λ_A j ∧ Λ_A j ≤ 1 / 2
  hB_bds : ∀ j, 0 < δ_B j ∧ δ_B j ≤ 1 / 8 ∧ 0 < Λ_B j ∧ Λ_B j ≤ 1 / 2
  hGA_col : ∀ j (p : StandardHandle), 1 - δ_A j / 4 ≤ ‖(p.1 : Euc2)‖ →
    (H₂.childA j).stage.baseMap (handleToEuc4 p) =
      H₂.stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_A j) (handleToEuc4 p)))
  hSB_col : ∀ j (p : StandardHandle), 1 - δ_B j / 4 ≤ ‖(p.1 : Euc2)‖ →
    (H₂.childB j).stage.baseMap (handleToEuc4 p) =
      H₂.stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_B j) (handleToEuc4 p)))
  hS5A_torEq : ∀ j l (z : Euc4), (H₂.childA j).stage.torusMap l z =
    Φ ((r₅ (out4 (Sum.inl j))).surface.chart (Prod.map
      ((r₅ (out4 (Sum.inl j))).surface.sites.torusInclusion (e₅A j l).1) id
      (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ_base4 / 64)) (ρ_base4 / 64) 1 z)))
  hS5B_torEq : ∀ j l (z : Euc4), (H₂.childB j).stage.torusMap l z =
    Φ ((r₅ (out4 (Sum.inr j))).surface.chart (Prod.map
      ((r₅ (out4 (Sum.inr j))).surface.sites.torusInclusion (e₅B j l).1) id
      (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ_base4 / 64)) (ρ_base4 / 64) (-1) z)))
  hBody_Vroom : H₂.bodyCarrier ⊆ V_room
  hBody_disj_Zcar : Disjoint H₂.bodyCarrier Z_car_avoid
  hCaps_Vroom : H₂.openCapsCarrier ⊆ V_room
  hCaps_disj_r4 : Disjoint H₂.openCapsCarrier (Φ '' r₄.support)
  hCaps_disj_Zbody : ∀ q : UniEngStage2OutletIdx (fun j => (H₂.childA j).stage) (fun j => (H₂.childB j).stage),
    Disjoint (Set.range (uniEngH2LeafCap H₂ q).disc.framing) Z_body_avoid
  hCaps_self_tr : ∀ q : UniEngStage2OutletIdx (fun j => (H₂.childA j).stage) (fun j => (H₂.childB j).stage),
    ∀ x y : ClosedD2, x ≠ y →
      IsManifoldTransverseAt 4 (discCoreMap4D (uniEngH2LeafCap H₂ q).disc)
        (discCoreMap4D (uniEngH2LeafCap H₂ q).disc) x.1 y.1
  hR4_cov : Φ '' r₄.support ⊆ H₂.stage.toThickened.coreSurface ∪
    Φ '' (r₄.surface.attachingBoundary.chart '' ({z : ℂ | 1 - ρ_base4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)))
  hR5A_cov : ∀ j, Φ '' (r₅ (out4 (Sum.inl j))).support ⊆
    (H₂.childA j).stage.toThickened.coreSurface ∪ H₂.stage.toThickened.thickening
  hR5B_cov : ∀ j, Φ '' (r₅ (out4 (Sum.inr j))).support ⊆
    (H₂.childB j).stage.toThickened.coreSurface ∪ H₂.stage.toThickened.thickening
  hBody_disj_Kr4 : Disjoint (H₂.bodyCarrier \ Set.range b_H2.map)
    (Φ '' (r₄.surface.attachingBoundary.chart '' ({z : ℂ | 1 - ρ_base4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))))
  hKr4_cpt : IsCompact (Φ '' (r₄.surface.attachingBoundary.chart ''
    ({z : ℂ | 1 - ρ_base4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))))
  hKr4_sub : r₄.surface.attachingBoundary.chart ''
    ({z : ℂ | 1 - ρ_base4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ r₄.support
  hAnn_dif : ∀ i₄ i₅,
    DiffeoOn ((r₅ i₄).outletCircle i₅).chart (closedUnitAnnulus (1 - 2 * (ρ_base4 / 64)) ×ˢ ({(0 : ℂ)} : Set ℂ))
  hAnn_W : ∀ i₄ i₅,
    ((r₅ i₄).outletCircle i₅).chart '' (closedUnitAnnulus (1 - 2 * (ρ_base4 / 64)) ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W
  hAnn_Upriv : ∀ i₄ i₅,
    ((r₅ i₄).outletCircle i₅).chart '' ({z : ℂ | 1 - 2 * (ρ_base4 / 64) ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆
      U_priv i₄ i₅

private lemma u04A2B2B_uncapped_support_eq (r : TowerStage .uncapped) :
    r.support = r.surface.image := by
  ext x; constructor
  · rintro (h | ⟨hEq, _⟩); exact h; cases hEq
  · exact Or.inl

set_option maxHeartbeats 3600000 in
/-- **Single-`r₃`-Outlet Height-2 Lift (`H₂_old`) with `extCollar` on Stage 5 & Full `04A2B2A` Coverage**. -/
theorem p1bStep3_uniEng_lift_H2_old_with_stage5_extCollar
    {K_obs : Set M}
    (r₄ : TowerStage .uncapped) (h₄ : r₄.Outlet → Tower)
    (hne₄ : r₄.surface.sites.sites.Nonempty)
    (ha₄ : (Tower.attach r₄ h₄).Admissible)
    (r₅ : ∀ _ : r₄.Outlet, TowerStage .uncapped)
    (h₅ : ∀ i₄, (r₅ i₄).Outlet → Tower)
    (hne₅ : ∀ i₄, (r₅ i₄).surface.sites.sites.Nonempty)
    (heq₅ : ∀ i₄, h₄ i₄ = Tower.attach (r₅ i₄) (h₅ i₄))
    (r₆ : ∀ i₄, (r₅ i₄).Outlet → TowerStage .partiallyCapped)
    (h₆ : ∀ i₄ i₅, (r₆ i₄ i₅).Outlet → Tower)
    (heq₆ : ∀ i₄ i₅, h₅ i₄ i₅ = Tower.attach (r₆ i₄ i₅) (h₆ i₄ i₅))
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hW_obs : Disjoint (Φ '' W) K_obs)
    (hh₃_W : (Tower.attach r₄ h₄).support ⊆ W)
    (V_room : Set M) (hVroom_o : IsOpen V_room)
    (hVroom_obs : Disjoint V_room K_obs)
    (hVroom_h₃ : Φ '' (Tower.attach r₄ h₄).interiorSupport ⊆ V_room)
    (hVroom_cone : ∃ ε_c : ℝ, 0 < ε_c ∧ ∀ q : complexTwoSpace,
      1 - ε_c ≤ ‖q.1‖ → ‖q.1‖ < 1 → ‖q.2‖ ≤ 4 * (1 - ‖q.1‖) →
      Φ (r₄.surface.attachingBoundary.chart q) ∈ V_room)
    (Z_car_avoid : Set M) (hZcar_cl : IsClosed Z_car_avoid)
    (hZcar_disj_r45 : Disjoint Z_car_avoid (Φ '' (r₄.support ∪ ⋃ i₄, (r₅ i₄).support)))
    (Z_body_avoid : Set M) (hZbody_cl : IsClosed Z_body_avoid)
    (hZbody_sub_Zcar : Z_body_avoid ⊆ Z_car_avoid)
    (hZbody_disj_h₃ : Disjoint Z_body_avoid (Φ '' (Tower.attach r₄ h₄).support))
    (U_priv : ∀ i₄ (i₅ : (r₅ i₄).Outlet), Set complexTwoSpace)
    (D_parent : ∀ i₄ (i₅ : (r₅ i₄).Outlet), ambientSelfMap)
    (hDpar_dif : ∀ i₄ i₅, DiffeoOn (D_parent i₄ i₅) (zeroSlice closedUnitDisk))
    (hDpar_germ : ∀ i₄ i₅, SameBoundaryGerm (D_parent i₄ i₅) ((r₅ i₄).outletCircle i₅).chart)
    (hDpar_in_Upriv : ∀ i₄ i₅, D_parent i₄ i₅ '' zeroSlice (Metric.ball (0 : ℂ) 1) ⊆ U_priv i₄ i₅) :
    Nonempty (UniEngH2OldLiftData (K_obs := K_obs) r₄ r₅ W Φ V_room Z_car_avoid Z_body_avoid U_priv) := by
  classical
  let _instO4 : Fintype r₄.Outlet := Fintype.ofFinite r₄.Outlet
  let _instNE4 : Nonempty r₄.Outlet := by
    obtain ⟨p, hp⟩ := hne₄
    exact ⟨⟨(⟨p, hp⟩, .first), Or.inl rfl⟩⟩
  let _instS4 : Fintype r₄.surface.sites.sites := r₄.surface.sites.finite.fintype
  let _instO5 : ∀ i₄, Fintype (r₅ i₄).Outlet := fun i₄ => Fintype.ofFinite (r₅ i₄).Outlet
  let _instS5 : ∀ i₄, Fintype (r₅ i₄).surface.sites.sites := fun i₄ => (r₅ i₄).surface.sites.finite.fintype
  have hr₄_supp : r₄.support = r₄.surface.image := u04A2B2B_uncapped_support_eq r₄
  have hr₅_supp : ∀ i₄, (r₅ i₄).support = (r₅ i₄).surface.image := fun i₄ => u04A2B2B_uncapped_support_eq (r₅ i₄)
  have hr₄_W : r₄.surface.image ⊆ W := (hr₄_supp ▸ Tower.stage h₄).trans hh₃_W
  have hh₄_W : ∀ i₄, (h₄ i₄).support ⊆ W := fun i₄ => (Tower.child_subset h₄ i₄).trans hh₃_W
  have hr₅_W : ∀ i₄, (r₅ i₄).surface.image ⊆ W := fun i₄ =>
    (hr₅_supp i₄ ▸ (heq₅ i₄ ▸ Tower.stage (h₅ i₄))).trans (hh₄_W i₄)
  have ha₅ : ∀ i₄, (Tower.attach (r₅ i₄) (h₅ i₄)).Admissible := fun i₄ => heq₅ i₄ ▸ ha₄.sub i₄
  have hh₅_W : ∀ i₄ i₅, (h₅ i₄ i₅).support ⊆ W := fun i₄ i₅ =>
    (heq₅ i₄ ▸ Tower.child_subset (h₅ i₄) i₅).trans (hh₄_W i₄)
  -- Ambient open box `U_box4 ⊆ W` inside `Φ ⁻¹' (V_room \ Z_body_avoid)` containing `(Tower.attach r₄ h₄).interiorSupport`.
  let U_box4 : Set complexTwoSpace := W ∩ Φ ⁻¹' (V_room \ Z_body_avoid)
  have hUbox4_o : IsOpen U_box4 := hΦ_cd.continuousOn.isOpen_inter_preimage hWo (hVroom_o.sdiff hZbody_cl)
  have hUbox4_W : U_box4 ⊆ W := inter_subset_left
  have hUbox4_sub : (Tower.attach r₄ h₄).interiorSupport ⊆ U_box4 := fun x hx =>
    ⟨hh₃_W hx.1,
      hVroom_h₃ ⟨x, hx, rfl⟩,
      fun hZ => Set.disjoint_left.mp hZbody_disj_h₃ hZ ⟨x, hx.1, rfl⟩⟩
  -- Step 1: Side-separated open child boxes `U_c4 i₄` around `h₄ i₄` and `U_c5 i₄ i₅` around `h₅ i₄ i₅`!
  obtain ⟨U_c4, ρ_side4, hρside4_pos, hUc4_o, hUc4_sub, hUc4_int, hUc4_disj_r4, hUc4_pw, hUc4_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes ha₄ hWo hh₃_W hUbox4_o hUbox4_sub
  have hUc5_ex : ∀ i₄ : r₄.Outlet, ∃ (U_c5 : (r₅ i₄).Outlet → Set complexTwoSpace) (ρ_side5 : ℝ),
      0 < ρ_side5 ∧ (∀ i₅, IsOpen (U_c5 i₅)) ∧ (∀ i₅, U_c5 i₅ ⊆ U_c4 i₄) ∧
      (∀ i₅, (h₅ i₄ i₅).interiorSupport ⊆ U_c5 i₅) ∧ (∀ i₅, Disjoint (U_c5 i₅) (r₅ i₄).support) ∧
      Pairwise (fun a b => Disjoint (U_c5 a) (U_c5 b)) ∧
      (∀ o₁ o₂ : (r₅ i₄).Outlet, o₁ ≠ o₂ → ∀ (t : twoTorus) (w : ℂ),
        t ∈ puncturedTorus → ‖w‖ ≤ ρ_side5 →
        (o₂.1.2 = .first → 0 < w.re) → (o₂.1.2 = .second → w.re < 0) →
        (r₅ i₄).surface.chart ((r₅ i₄).surface.sites.torusInclusion o₂.1.1.1 t, w) ∉ U_c5 o₁) := fun i₄ =>
    p1bStep3_oai_child_sideSeparatedBoxes (ha₅ i₄) hWo (heq₅ i₄ ▸ hh₄_W i₄) (hUc4_o i₄) (heq₅ i₄ ▸ hUc4_int i₄)
  choose U_c5 ρ_side5 hρside5_pos hUc5_o hUc5_sub hUc5_int hUc5_disj_r5 hUc5_pw hUc5_side using hUc5_ex
  -- Step 2: Uniform open tubes around `r₄` and every `r₅ i₄`, plus `Z_car_avoid` avoidance tubes!
  obtain ⟨e_r4, U_surf4, _, _, ρ_tube4, hzero4, _, he4_eq, _, hsurf4_sub, hρt4_pos, htube4_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₄.surface hWo hr₄_W
  have hR4_Zcar_tube : ∃ ρ_z4 : ℝ, 0 < ρ_z4 ∧
      Φ '' (r₄.surface.chart '' (r₄.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_z4))) ⊆ Z_car_avoidᶜ := by
    have hO : IsOpen (W ∩ Φ ⁻¹' Z_car_avoidᶜ) := hΦ_cd.continuousOn.isOpen_inter_preimage hWo hZcar_cl.isOpen_compl
    obtain ⟨ρ_z4, hρz4_0, hρz4_s⟩ := p1bStep3_oai_open_contains_surfaceSliceTube r₄.surface hWo hr₄_W
      r₄.surface.sites.isCompact_surface Subset.rfl hO (by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
        exact ⟨hr₄_W ⟨s, hs, rfl⟩, fun hZ =>
          Set.disjoint_left.mp hZcar_disj_r45 hZ ⟨r₄.surface.chart (s, 0), Or.inl (hr₄_supp ▸ ⟨s, hs, rfl⟩), rfl⟩⟩)
    exact ⟨ρ_z4, hρz4_0, fun _ ⟨z, hz, hEq⟩ => hEq ▸ (hρz4_s hz).2⟩
  obtain ⟨ρ_z4, hρz4_pos, hρz4_sub⟩ := hR4_Zcar_tube
  -- Step 3: `V_room` cone parameter `ε_c`, `η₄`, and `K_4in` compact interior tube!
  obtain ⟨ε_c, hεc_pos, hεc_cone⟩ := hVroom_cone
  obtain ⟨η₄_raw, hη₄r_pos, hη₄r_lt, hη₄r_sites⟩ := p1bStep3_sites_exists_eta r₄.surface.sites
  let η₄ : ℝ := min η₄_raw (min (1 / 4) (4 * ε_c))
  have hη₄0 : 0 < η₄ := lt_min hη₄r_pos (lt_min (by norm_num) (by positivity))
  have hη₄1 : η₄ < 1 / 2 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hη₄_ec : η₄ / 8 ≤ ε_c / 2 := by
    have : η₄ ≤ 4 * ε_c := (min_le_right _ _).trans (min_le_right _ _); linarith
  have hη₄_sites : ∀ p ∈ r₄.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₄ := fun p hp => by
    have : η₄ ≤ η₄_raw := min_le_left _ _; linarith [hη₄r_sites p hp]
  obtain ⟨C_η4, hCη4_pos, hCη4_bd⟩ := p1bStep3_collarChi_deriv_bound hη₄0
  -- Compact interior `K_4in ⊆ r₄.interiorSupport` stays in `U_box4` for small normal tube `ρ_4in`.
  obtain ⟨hK4in_cpt, hK4in_sub_surf, hK4in_disj_bdy⟩ :=
    p1bStep3_oai_surface_innerCore_compact r₄.surface hη₄0 hη₄1 hη₄_sites
  let K_4in_surf : Set r₄.surface.sites.ambientSurface :=
    r₄.surface.sites.planeInclusion '' (r₄.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η₄ / 8)) ∪
      ⋃ p ∈ r₄.surface.sites.sites, r₄.surface.sites.torusInclusion p '' puncturedTorus
  obtain ⟨ρ_4in, hρ4in_pos, hρ4in_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₄.surface hWo hr₄_W hK4in_cpt hK4in_sub_surf hUbox4_o (by
      rintro x ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
      exact hUbox4_sub ⟨(hr₄_supp ▸ Tower.stage h₄) ⟨s, hK4in_sub_surf hs, rfl⟩,
        Set.disjoint_left.mp hK4in_disj_bdy ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)
  -- Boundary chart tube `e_b4` for building `b_H2`.
  obtain ⟨e_b4, hb4_src, _, hb4_eq⟩ := r₄.surface.attachingBoundary.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  have hOb4_o : IsOpen (e_b4.source ∩ r₄.surface.attachingBoundary.chart ⁻¹' W) :=
    (hb4_eq ▸ e_b4.continuousOn).isOpen_inter_preimage e_b4.open_source hWo
  have hOb4_sub : attachingCircle ⊆ e_b4.source ∩ r₄.surface.attachingBoundary.chart ⁻¹' W :=
    fun w hw => ⟨hb4_src hw, hr₄_W (r₄.surface.attachingBoundary_subset_image ⟨w, hw, rfl⟩)⟩
  obtain ⟨ε_b4, hεb4_pos, hεb4_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hOb4_o hOb4_sub
  -- Stage 4 surface factory:
  obtain ⟨ρ_surf4, ρ_tube4', hρs4_pos, hρt4'_pos, hSurf4⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface r₄.surface hne₄ hWo hΦ_cd hΦ_bij hΦ_inj hr₄_W hW_obs hη₄0 hη₄1 hη₄_sites
  -- Step 4: Stage-4 → Stage-5 germ agreement & puncturedTorus margin!
  obtain ⟨δ_pt4, hδpt4_pos, hδpt4⟩ := p1bStep3_exists_puncturedTorus_axis_width
  have hGerm4_ex : ∀ i₄ : r₄.Outlet, ∃ ε_g4 : ℝ, 0 < ε_g4 ∧
      ∀ w ∈ Metric.thickening ε_g4 attachingCircle,
        (r₅ i₄).surface.attachingBoundary.chart w = (r₄.outletCircle i₄).chart w := fun i₄ => by
    have hg : SameBoundaryGerm (r₅ i₄).surface.attachingBoundary.chart (r₄.outletCircle i₄).chart := by
      have h := ha₄.entry i₄; rw [heq₅ i₄] at h; exact h
    obtain ⟨V, hV_n, hV_eq⟩ := Filter.eventually_iff_exists_mem.mp hg
    obtain ⟨V', hV'_o, hV'_sub, hV'_m⟩ := _root_.mem_nhdsSet_iff_exists.mp hV_n
    obtain ⟨ε, hε0, hε⟩ := isCompact_attachingCircle.exists_thickening_subset_open hV'_o hV'_sub
    exact ⟨ε, hε0, fun w hw => hV_eq w (hV'_m (hε hw))⟩
  choose ε_g4 hεg4_pos hεg4_eq using hGerm4_ex
  -- Step 5: Stage-5 `extCollar` parameters (`η₅, δ₅, Λ₅`) and Stage-5 surface factories + Stage-6 cap factories!
  have hEta5_ex : ∀ i₄ : r₄.Outlet, ∃ η₅ : ℝ, 0 < η₅ ∧ η₅ < 1 / 2 ∧
      η₅ / 8 < ρ_side4 / 2 ∧ η₅ / 8 < ρ_tube4 / 2 ∧ η₅ / 8 < ρ_tube4' / 2 ∧
      η₅ / 8 < ε_g4 i₄ / 2 ∧ η₅ / 8 < ρ_4in / 2 ∧
      (∀ p ∈ (r₅ i₄).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₅) := fun i₄ => by
    obtain ⟨η_raw, h0, h1, hs⟩ := p1bStep3_sites_exists_eta (r₅ i₄).surface.sites
    have hεg4_i := hεg4_pos i₄
    let η' := min η_raw (min (1 / 4) (min (2 * ρ_side4) (min (2 * ρ_tube4) (min (2 * ρ_tube4') (min (2 * ε_g4 i₄) (2 * ρ_4in))))))
    refine ⟨η', lt_min h0 (lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))),
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num), ?_, ?_, ?_, ?_, ?_, fun p hp => ?_⟩
    · have : η' ≤ 2 * ρ_side4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
    · have : η' ≤ 2 * ρ_tube4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); linarith
    · have : η' ≤ 2 * ρ_tube4' := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))); linarith
    · have : η' ≤ 2 * ε_g4 i₄ := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))); linarith
    · have : η' ≤ 2 * ρ_4in := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))); linarith
    · have : η' ≤ η_raw := min_le_left _ _; linarith [hs p hp]
  choose η₅ hη₅0 hη₅1 hη₅_side4 hη₅_t4 hη₅_t4' hη₅_g4 hη₅_4in hη₅_sites using hEta5_ex
  let η₅_min : ℝ := Finset.univ.inf' Finset.univ_nonempty η₅
  -- Make `η₅` uniform across all `i₄` (`η₅_u := η₅_min`) so ONE single `TW₅` works for all Stage-5 surfaces!
  have hη₅u_pos : 0 < η₅_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hη₅0 i
  have hη₅u_le : ∀ i₄, η₅_min ≤ η₅ i₄ := fun i₄ => Finset.inf'_le _ (Finset.mem_univ i₄)
  have hη₅u_1 : η₅_min < 1 / 2 := by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty r₄.Outlet)
    exact lt_of_le_of_lt (hη₅u_le i₀) (hη₅1 i₀)
  let δ₅ : ℝ := η₅_min / 8
  have hδ₅0 : 0 < δ₅ := by dsimp [δ₅]; positivity
  have hδ₅_η : δ₅ ≤ η₅_min / 8 := le_rfl
  have hδ₅8 : δ₅ ≤ 1 / 8 := by dsimp [δ₅]; linarith
  let Λ₅ : ℝ := 1 / 4
  have hΛ₅0 : 0 < Λ₅ := by norm_num
  have hΛ₅2 : Λ₅ ≤ 1 / 2 := by norm_num
  -- Stage-5 `extCollar` surface factory + compact tube avoidance of `Z_car_avoid` & staying in `U_c4 i₄` (interior) + `U_c5` cap factories!
  have hSurf5_ex : ∀ i₄ : r₄.Outlet,
      ∃ (e_r5 : OpenPartialHomeomorph ((r₅ i₄).surface.sites.ambientSurface × ℂ) complexTwoSpace)
        (U_surf5 : Set (r₅ i₄).surface.sites.ambientSurface) (ρ_max5 ρ_tube5 ρ_z5 ρ_in5 ρ_sep4 : ℝ),
        ⇑e_r5 = (r₅ i₄).surface.chart ∧ (r₅ i₄).surface.sites.surface ⊆ U_surf5 ∧
        U_surf5 ×ˢ ball (0 : ℂ) ρ_tube5 ⊆ e_r5.source ∩ (r₅ i₄).surface.chart ⁻¹' W ∧
        0 < ρ_max5 ∧ 0 < ρ_tube5 ∧ 2 * ρ_max5 ≤ ρ_tube5 ∧ 0 < ρ_z5 ∧ 0 < ρ_in5 ∧ 0 < ρ_sep4 ∧
        Φ '' ((r₅ i₄).surface.chart '' ((r₅ i₄).surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_z5))) ⊆ Z_car_avoidᶜ ∧
        (r₅ i₄).surface.chart '' (((r₅ i₄).surface.sites.planeInclusion '' ((r₅ i₄).surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η₅_min / 8)) ∪
          ⋃ p ∈ (r₅ i₄).surface.sites.sites, (r₅ i₄).surface.sites.torusInclusion p '' puncturedTorus) ×ˢ closedBall (0 : ℂ) (2 * ρ_in5)) ⊆ U_c4 i₄ ∧
        Disjoint (r₄.surface.chart '' (r₄.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep4)))
          ((r₅ i₄).surface.chart '' (((r₅ i₄).surface.sites.planeInclusion '' ((r₅ i₄).surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η₅_min / 8)) ∪
            ⋃ p ∈ (r₅ i₄).surface.sites.sites, (r₅ i₄).surface.sites.torusInclusion p '' puncturedTorus) ×ˢ closedBall (0 : ℂ) (2 * ρ_in5))) ∧
        (∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max5 →
          ∀ {b : FramedDiskBoundary M K_obs} {TW : Euc4 → Euc4}
            (_hTW_cd : ContDiff ℝ ∞ TW) (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
            (_hTW_inj : Function.Injective TW)
            (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
            (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
            (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η₅_min / 2 → TW z = z)
            {sgn : ℝ} (_hsgn : |sgn| = 1),
            (∀ p : attachingRegion, b.map p = Φ ((r₅ i₄).surface.attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η₅_min δ₅ ρ_base Λ₅ sgn (TW (handleToEuc4 p.1))))) →
            ∃ (g : ℕ) (e : Fin g ≃ (r₅ i₄).surface.sites.sites)
              (S : SmoothModelSurfaceStage4D b) (hG : S.toThickened.genus = g),
              let ρ_tor := ρ_base / 8
              let lam_tor := 2 * Real.pi * ρ_tor
              S.toThickened.thickening ⊆ Φ '' W ∧
              S.toThickened.thickening ⊆ Φ '' ((r₅ i₄).surface.chart '' ((r₅ i₄).surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ∧
              (∀ y ∈ S.toThickened.thickening,
                y ∈ Φ '' ((r₅ i₄).surface.chart '' (((r₅ i₄).surface.sites.planeInclusion '' ((r₅ i₄).surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η₅_min / 8)) ∪
                  ⋃ p ∈ (r₅ i₄).surface.sites.sites, (r₅ i₄).surface.sites.torusInclusion p '' puncturedTorus) ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ∨
                ∃ p : StandardHandle, 1 - η₅_min / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ ((r₅ i₄).surface.attachingBoundary.chart (p1bStep3A_extPolarCollarMap η₅_min δ₅ ρ_base Λ₅ sgn (TW (handleToEuc4 p))))) ∧
              (∀ (j : Fin g) (t : twoTorus) (w : ℂ),
                t ∈ puncturedTorus →
                Φ ((r₅ i₄).surface.chart ((r₅ i₄).surface.sites.torusInclusion (e j).1 t, w)) ∈ S.toThickened.thickening →
                ‖w‖ < ρ_tube5 → ‖w‖ ≤ ρ_tor) ∧
              (∀ (j : Fin g) (η_next : ℝ), 0 < η_next →
                ∀ p : attachingRegion,
                  let u' : Euc 2 := (unitCircleEquivBoundaryS1_A9 (p1bStep3_pinchBridgeCircle lam_tor
                    (unitCircleEquivBoundaryS1_A9.symm ⟨p.1.1.1, p.2⟩))).1
                  (S.toThickened.basisA (j.cast hG.symm)).map p =
                    Φ ((r₅ i₄).surface.chart ((r₅ i₄).surface.sites.outletChart (e j).1 .first 1
                      (p1bStep3_polarCollarMap η_next ρ_tor sgn (euc2ProdToEuc4 (u', p.1.2.1))))) ∧
                  (S.toThickened.basisB (j.cast hG.symm)).map p =
                    Φ ((r₅ i₄).surface.chart ((r₅ i₄).surface.sites.outletChart (e j).1 .second 1
                      (p1bStep3_polarCollarMap η_next ρ_tor (-sgn) (euc2ProdToEuc4 (u', p.1.2.1)))))) ∧
              (∀ (j : Fin g) (z : Euc4),
                S.torusMap (j.cast hG.symm) z =
                  Φ ((r₅ i₄).surface.chart (Prod.map ((r₅ i₄).surface.sites.torusInclusion (e j).1) id
                    (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor sgn z)))) ∧
              (∃ η_col : ℝ, 0 < η_col ∧ η_col ≤ δ₅ / 4 ∧
                ∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
                  S.baseMap (handleToEuc4 p) =
                    Φ ((r₅ i₄).surface.attachingBoundary.chart (p1bStep3A_extPolarCollarMap η₅_min δ₅ ρ_base Λ₅ sgn (TW (handleToEuc4 p))))) ∧
              (∀ p : StandardHandle, p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos →
                ∃ u' : ClosedD2, euc2ToComplex_A9 u'.1 ∈ (r₅ i₄).surface.sites.planeChartSource ∧
                  let q := p1bStep3A_extPolarCollarMap η₅_min δ₅ ρ_base Λ₅ sgn (TW (handleToEuc4 (u', p.2)))
                  q.1 ∈ (r₅ i₄).surface.sites.puncturedDisk ∧ ‖q.2‖ ≤ 2 * ρ_base ∧
                  S.baseMap (handleToEuc4 p) = Φ ((r₅ i₄).surface.chart ((r₅ i₄).surface.sites.thickenedBase q))) ∧
              (∀ (j : Fin S.toThickened.genus) (z : Euc4), z ∈ modelPuncturedTorus4D →
                ∃ (s_t : (r₅ i₄).surface.sites.sites) (t : twoTorus),
                  t ∈ puncturedTorus ∧
                  let v := torusThickInvV z
                  let w : ℂ := ⟨(ρ_base / 8) * v 0, sgn * ((ρ_base / 8) * v 1)⟩
                  ‖w‖ ≤ ρ_base / 4 ∧
                  S.torusMap j z = Φ ((r₅ i₄).surface.chart ((r₅ i₄).surface.sites.torusInclusion s_t.1 t, w)))) := fun i₄ => by
    have hη₅_s : ∀ p ∈ (r₅ i₄).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₅_min := fun p hp => by
      linarith [hη₅_sites i₄ p hp, hη₅u_le i₄]
    obtain ⟨e_r5, U_surf5, ρ_max5, ρ_tube5, he5, hU5, ht5, hρm5, hρt5, h2ρ5, hF5⟩ :=
      p1bStep3A_oaiStage_to_smoothModelSurface_extCollar (r₅ i₄).surface (hne₅ i₄)
        hWo hΦ_cd hΦ_bij hΦ_inj (hr₅_W i₄) hW_obs hη₅u_pos hη₅u_1 hη₅_s hδ₅0 hδ₅_η hΛ₅0 hΛ₅2
    have hO_z5 : IsOpen (W ∩ Φ ⁻¹' Z_car_avoidᶜ) := hΦ_cd.continuousOn.isOpen_inter_preimage hWo hZcar_cl.isOpen_compl
    obtain ⟨ρ_z5_v, hρz5_0, hρz5_s⟩ := p1bStep3_oai_open_contains_surfaceSliceTube (r₅ i₄).surface hWo (hr₅_W i₄)
      (r₅ i₄).surface.sites.isCompact_surface Subset.rfl hO_z5 (by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
        exact ⟨hr₅_W i₄ ⟨s, hs, rfl⟩, fun hZ =>
          Set.disjoint_left.mp hZcar_disj_r45 hZ
            ⟨(r₅ i₄).surface.chart (s, 0), Or.inr (mem_iUnion.mpr ⟨i₄, hr₅_supp i₄ ▸ ⟨s, hs, rfl⟩⟩), rfl⟩⟩)
    obtain ⟨hK5in_cpt, hK5in_sub_surf, hK5in_disj_bdy⟩ :=
      p1bStep3_oai_surface_innerCore_compact (r₅ i₄).surface hη₅u_pos hη₅u_1 hη₅_s
    let K_5in : Set (r₅ i₄).surface.sites.ambientSurface :=
      (r₅ i₄).surface.sites.planeInclusion '' ((r₅ i₄).surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η₅_min / 8)) ∪
        ⋃ p ∈ (r₅ i₄).surface.sites.sites, (r₅ i₄).surface.sites.torusInclusion p '' puncturedTorus
    obtain ⟨ρ_in5_raw, hρin5_r0, hρin5_rsub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube (r₅ i₄).surface hWo (hr₅_W i₄) hK5in_cpt hK5in_sub_surf (hUc4_o i₄) (by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
        exact (heq₅ i₄ ▸ hUc4_int i₄) ⟨(hr₅_supp i₄ ▸ Tower.stage (h₅ i₄)) ⟨s, hK5in_sub_surf hs, rfl⟩,
          Set.disjoint_left.mp hK5in_disj_bdy ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)
    let ρ_in5_v : ℝ := min ρ_in5_raw (ρ_tube5 / 4)
    have hρin5_v0 : 0 < ρ_in5_v := lt_min hρin5_r0 (by positivity)
    let K_5box : Set complexTwoSpace := (r₅ i₄).surface.chart '' (K_5in ×ˢ closedBall (0 : ℂ) (2 * ρ_in5_v))
    have hK5box_sub_Uc4 : K_5box ⊆ U_c4 i₄ :=
      (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [min_le_left ρ_in5_raw (ρ_tube5 / 4)])))).trans hρin5_rsub
    have hK5box_cpt : IsCompact K_5box := by
      refine (hK5in_cpt.prod (isCompact_closedBall (0 : ℂ) (2 * ρ_in5_v))).image_of_continuousOn
        ((he5 ▸ e_r5.continuousOn).mono ?_)
      rintro ⟨s, w⟩ ⟨hs, hw⟩
      have hw_lt : ‖w‖ < ρ_tube5 := by
        have : ρ_in5_v ≤ ρ_tube5 / 4 := min_le_right _ _
        linarith [mem_closedBall_zero_iff.mp hw]
      exact (ht5 ⟨hU5 (hK5in_sub_surf hs), mem_ball_zero_iff.mpr hw_lt⟩).1
    obtain ⟨ρ_s4, hρs4_0, hρs4_disj⟩ :=
      p1bStep3_oai_compact_disj_surfaceTube r₄.surface hWo hr₄_W hK5box_cpt
        ((hUc4_disj_r4 i₄).mono hK5box_sub_Uc4 (hr₄_supp ▸ Subset.rfl))
    refine ⟨e_r5, U_surf5, ρ_max5, ρ_tube5, ρ_z5_v, ρ_in5_v, ρ_s4, he5, hU5, ht5, hρm5, hρt5, h2ρ5,
      hρz5_0, hρin5_v0, hρs4_0, fun _ ⟨z, hz, hEq⟩ => hEq ▸ (hρz5_s hz).2, hK5box_sub_Uc4, hρs4_disj.symm, hF5⟩
  choose e_r5 U_surf5 ρ_max5 ρ_tube5 ρ_z5 ρ_in5 ρ_sep4 he5_eq hU5_sub ht5_sub hρm5_pos hρt5_pos h2ρ5_le
    hρz5_pos hρin5_pos hρsep4_pos hρz5_sub hρin5_sub hρsep4_disj hSurf5 using hSurf5_ex
  -- Step 6: Stage-5 → Stage-6 `D_parent` outer annulus bounds AND Stage-6 cap factories inside `U_c5 i₄ i₅`!
  have hAnn5_ex : ∀ i₄ (i₅ : (r₅ i₄).Outlet), ∃ r_ann : ℝ, 0 < r_ann ∧ r_ann < 1 ∧
      DiffeoOn ((r₅ i₄).outletCircle i₅).chart (closedUnitAnnulus r_ann ×ˢ ({(0 : ℂ)} : Set ℂ)) ∧
      ((r₅ i₄).outletCircle i₅).chart '' (closedUnitAnnulus r_ann ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W ∧
      ((r₅ i₄).outletCircle i₅).chart '' ({z : ℂ | r_ann ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ U_priv i₄ i₅ := by
    intro i₄ i₅
    let g := (r₅ i₄).outletCircle i₅
    have hg_W : g.support ⊆ W := (p1bStep3_outletCircle_support_sub_surface (r₅ i₄) i₅).trans (hr₅_W i₄)
    obtain ⟨V_g, hVg_n, hVg_eq⟩ := Filter.eventually_iff_exists_mem.mp (hDpar_germ i₄ i₅)
    obtain ⟨V_g', hVg'_o, hVg'_sub, hVg'_m⟩ := _root_.mem_nhdsSet_iff_exists.mp hVg_n
    obtain ⟨O_dp, hOdp_o, hOdp_sub, hOdp_dif⟩ := (hDpar_dif i₄ i₅).extends_to_open
      (isCompact_closedUnitDisk.prod isCompact_singleton)
    obtain ⟨O_g, hOg_o, hOg_sub, hOg_dif⟩ := g.diffeoOn.extends_to_open isCompact_attachingCircle
    let O_tot : Set complexTwoSpace := V_g' ∩ O_g ∩ (O_dp ∩ D_parent i₄ i₅ ⁻¹' W)
    have hOtot_o : IsOpen O_tot :=
      (hVg'_o.inter hOg_o).inter (hOdp_dif.cont.isOpen_inter_preimage hOdp_o hWo)
    have hOtot_sub : attachingCircle ⊆ O_tot := fun w hw => by
      have hw_zd : w ∈ zeroSlice closedUnitDisk := by
        obtain ⟨h1, h2⟩ := attachingCircle_iff.mp hw; exact ⟨mem_closedUnitDisk_iff.mpr h1.le, h2⟩
      have heq_w : D_parent i₄ i₅ w = g.chart w := hVg_eq w (hVg'_m (hVg'_sub hw))
      refine ⟨⟨hVg'_sub hw, hOg_sub hw⟩, hOdp_sub hw_zd, ?_⟩
      show D_parent i₄ i₅ w ∈ W; rw [heq_w]; exact hg_W ⟨w, hw, rfl⟩
    obtain ⟨ε, hε0, hε⟩ := isCompact_attachingCircle.exists_thickening_subset_open hOtot_o hOtot_sub
    let r_ann : ℝ := max (1 / 2) (1 - ε / 2)
    have hr_pos : 0 < r_ann := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr_lt1 : r_ann < 1 := max_lt (by norm_num) (by linarith)
    have hann_Otot : closedUnitAnnulus r_ann ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ O_tot := by
      rintro ⟨z, w⟩ ⟨⟨hlo, hhi⟩, hw⟩; have hw0 : w = 0 := hw; subst hw0
      have h1m : 1 - ‖z‖ ≤ ε / 2 := by have : 1 - ε / 2 ≤ r_ann := le_max_right _ _; linarith
      have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
      have hdist1 : dist z (radialDirection z).val = 1 - ‖z‖ := by
        rw [dist_eq_norm]
        have hsc := scale_radialDirection z
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by rw [sub_smul, one_smul, hsc]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]; ring
      exact hε (Metric.mem_thickening_iff.mpr ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
        rw [Prod.dist_eq, hdist1, dist_self, max_eq_left (by linarith)]; linarith⟩)
    have hAgree_O : ∀ w ∈ V_g', g.chart w = D_parent i₄ i₅ w := fun w hw => (hVg_eq w (hVg'_m hw)).symm
    have hDif_g : DiffeoOn g.chart (closedUnitAnnulus r_ann ×ˢ ({(0 : ℂ)} : Set ℂ)) :=
      hOg_dif.mono (hann_Otot.trans (inter_subset_left.trans inter_subset_right))
    refine ⟨r_ann, hr_pos, hr_lt1, hDif_g, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      have hO := hann_Otot hw
      rw [hAgree_O w hO.1.1]; exact hO.2.2
    · rintro _ ⟨⟨z, w⟩, ⟨⟨hlo, hlt⟩, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hO := hann_Otot ⟨⟨hlo, hlt.le⟩, rfl⟩
      rw [hAgree_O (z, 0) hO.1.1]
      exact hDpar_in_Upriv i₄ i₅ ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt, rfl⟩, rfl⟩
  choose r_ann5 hrann_pos hrann_lt1 hAnn5_dif hAnn5_W hAnn5_Upriv using hAnn5_ex
  -- Stage-6 cap factories inside `U_c5 i₄ i₅`, with uniform separation `ρ_sep5`, `ρ_sep4_6` from Stage-5 and Stage-4 tubes!
  have hCap6_ex : ∀ i₄ (i₅ : (r₅ i₄).Outlet),
      ∃ (η₆ ρ_cap6 ρ_sep5 ρ_sep4_6 : ℝ) (K_in6 : Set complexTwoSpace),
        0 < η₆ ∧ η₆ < 1 / 2 ∧ η₆ / 8 < ρ_side5 i₄ / 2 ∧ η₆ / 8 < ρ_tube5 i₄ / 2 ∧ η₆ / 8 < ρ_in5 i₄ / 2 ∧
        0 < ρ_cap6 ∧ 0 < ρ_sep5 ∧ 0 < ρ_sep4_6 ∧ IsCompact K_in6 ∧ K_in6 ⊆ U_c5 i₄ i₅ ∧
        Disjoint ((r₅ i₄).surface.chart '' ((r₅ i₄).surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep5))) K_in6 ∧
        Disjoint (r₄.surface.chart '' (r₄.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep4_6))) K_in6 ∧
        (∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_cap6 →
          ∀ {b : FramedDiskBoundary M K_obs} {TW : Euc4 → Euc4}
            (_hTW_cd : ContDiff ℝ ∞ TW) (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
            (_hTW_inj : Function.Injective TW)
            (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
            (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
            (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η₆ / 2 → TW z = z)
            {sgn : ℝ} (_hsgn : |sgn| = 1),
            (∀ p : attachingRegion, b.map p = Φ (((r₅ i₄).outletCircle i₅).chart
              (p1bStep3_polarCollarMap η₆ ρ_base sgn (TW (handleToEuc4 p.1))))) →
            ∃ C : SmoothCap4D b,
              Set.range C.disc.framing ⊆ Φ '' W ∧
              ∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < 1 →
                C.disc.framing p ∈ Φ '' K_in6 ∨
                (1 - η₆ / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  C.disc.framing p = Φ (((r₅ i₄).outletCircle i₅).chart
                    (p1bStep3_polarCollarMap η₆ ρ_base sgn (TW (handleToEuc4 p)))))) := by
    intro i₄ i₅
    have hr₆_int : (r₆ i₄ i₅).interiorSupport ⊆ U_c5 i₄ i₅ :=
      (Tower.stageInterior_subset (h₆ i₄ i₅)).trans (heq₆ i₄ i₅ ▸ hUc5_int i₄ i₅)
    obtain ⟨d_cap, hgerm6, hd6⟩ := p1bStep3_stage6_innerContract (r₆ i₄ i₅) (hUc5_o i₄ i₅) hr₆_int
    have hgerm_tot : SameBoundaryGerm d_cap ((r₅ i₄).outletCircle i₅).chart := by
      have hg5 := (ha₅ i₄).entry i₅; rw [heq₆ i₄ i₅] at hg5
      exact hgerm6.trans hg5
    have hps5 := hρside5_pos i₄
    have hpt5 := hρt5_pos i₄
    have hpin5 := hρin5_pos i₄
    let η₆ : ℝ := min (1 / 4) (min (2 * ρ_side5 i₄) (min (2 * ρ_tube5 i₄) (2 * ρ_in5 i₄)))
    have hη₆0 : 0 < η₆ := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    have hη₆1 : η₆ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hg_W : ((r₅ i₄).outletCircle i₅).support ⊆ W :=
      (p1bStep3_outletCircle_support_sub_surface (r₅ i₄) i₅).trans (hr₅_W i₄)
    have hUc5_disj_g : Disjoint (U_c5 i₄ i₅) ((r₅ i₄).outletCircle i₅).support :=
      (hUc5_disj_r5 i₄ i₅).mono_right ((p1bStep3_outletCircle_support_sub_surface (r₅ i₄) i₅).trans (hr₅_supp i₄ ▸ Subset.rfl))
    obtain ⟨K_in6, ρ_cap6, hKin6_cpt, hKin6_sub, hρcap6_pos, hF6⟩ :=
      p1bStep3_framedDisk_to_smoothCap ((r₅ i₄).outletCircle i₅) d_cap hWo hΦ_cd hΦ_bij hΦ_inj hW_obs
        (hUc5_o i₄ i₅) ((hUc5_sub i₄ i₅).trans ((hUc4_sub i₄).trans hUbox4_W)) hg_W hUc5_disj_g
        hd6 hgerm_tot hη₆0 hη₆1
    obtain ⟨ρ_s5, hρs5_0, hρs5_disj⟩ :=
      p1bStep3_oai_compact_disj_surfaceTube (r₅ i₄).surface hWo (hr₅_W i₄) hKin6_cpt
        ((hUc5_disj_r5 i₄ i₅).mono hKin6_sub (hr₅_supp i₄ ▸ Subset.rfl))
    obtain ⟨ρ_s46, hρs46_0, hρs46_disj⟩ :=
      p1bStep3_oai_compact_disj_surfaceTube r₄.surface hWo hr₄_W hKin6_cpt
        ((hUc4_disj_r4 i₄).mono (hKin6_sub.trans (hUc5_sub i₄ i₅)) (hr₄_supp ▸ Subset.rfl))
    refine ⟨η₆, ρ_cap6, ρ_s5, ρ_s46, K_in6, hη₆0, hη₆1, ?_, ?_, ?_, hρcap6_pos, hρs5_0, hρs46_0,
      hKin6_cpt, hKin6_sub, hρs5_disj.symm, hρs46_disj.symm, hF6⟩
    · have : η₆ ≤ 2 * ρ_side5 i₄ := (min_le_right _ _).trans (min_le_left _ _); linarith
    · have : η₆ ≤ 2 * ρ_tube5 i₄ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
    · have : η₆ ≤ 2 * ρ_in5 i₄ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  choose η₆ ρ_cap6 ρ_sep5 ρ_sep4_6 K_in6 hη₆0 hη₆1 hη₆_side5 hη₆_t5 hη₆_in5 hρcap6_pos hρsep5_pos hρsep46_pos
    hKin6_cpt hKin6_sub hρsep5_disj hρsep46_disj hCap6 using hCap6_ex
  -- Step 7: Choose ONE single sufficiently small `ρ_base4 > 0` cleanly via `min` of `Finset.inf'`s!
  let r_base_0 : ℝ := min (min ρ_surf4 (min (ρ_tube4 / 4) (ρ_tube4' / 4)))
    (min (min ρ_z4 ρ_4in) (min (min (ε_b4 / 4) (ε_c / 4)) (min (η₄ / 32) (1 / (4 * C_η4)))))
  let r_base_1 : ℝ := min (min ((1 - η₄ / 2) / 2) (1 / (2 * Real.pi)))
    (min (min (η₅_min / 4) (ρ_side4 / 4)) (min (8 * δ_pt4) (4 * (1 / (16 * Real.pi)))))
  let r_o4 : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i₄ : r₄.Outlet =>
    min (min (8 * ρ_max5 i₄) (8 * ρ_z5 i₄))
      (min (min (8 * ρ_in5 i₄) (ρ_sep4 i₄)) (min (2 * ε_g4 i₄) (min (16 * ρ_side5 i₄) (16 * ρ_tube5 i₄))))
  let _ : Nonempty (Σ i₄ : r₄.Outlet, (r₅ i₄).Outlet) := by
    obtain ⟨i₄⟩ := _instNE4
    obtain ⟨p, hp⟩ := hne₅ i₄
    exact ⟨⟨i₄, ⟨(⟨p, hp⟩, .first), Or.inl rfl⟩⟩⟩
  let r_o5 : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : (Σ i₄ : r₄.Outlet, (r₅ i₄).Outlet) =>
    min (min (64 * ρ_cap6 p.1 p.2) (8 * ρ_sep5 p.1 p.2))
      (min (ρ_sep4_6 p.1 p.2) (min (32 * (1 - r_ann5 p.1 p.2)) (32 * (1 - η₆ p.1 p.2 / 8))))
  have hr0_pos : 0 < r_base_0 :=
    lt_min (lt_min hρs4_pos (lt_min (by positivity) (by positivity)))
      (lt_min (lt_min hρz4_pos hρ4in_pos) (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))))
  have hr1_pos : 0 < r_base_1 :=
    lt_min (lt_min (by linarith) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hro4_pos : 0 < r_o4 := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i₄ _ =>
    lt_min (lt_min (by linarith [hρm5_pos i₄]) (by linarith [hρz5_pos i₄]))
      (lt_min (lt_min (by linarith [hρin5_pos i₄]) (hρsep4_pos i₄))
        (lt_min (by linarith [hεg4_pos i₄]) (lt_min (by linarith [hρside5_pos i₄]) (by linarith [hρt5_pos i₄]))))
  have hro5_pos : 0 < r_o5 := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ =>
    lt_min (lt_min (by linarith [hρcap6_pos p.1 p.2]) (by linarith [hρsep5_pos p.1 p.2]))
      (lt_min (hρsep46_pos p.1 p.2) (lt_min (by linarith [hrann_lt1 p.1 p.2]) (by linarith [hη₆1 p.1 p.2])))
  let ρ_base4 : ℝ := min (min r_base_0 r_base_1) (min r_o4 r_o5) / 2
  have hρ4_pos : 0 < ρ_base4 := half_pos (lt_min (lt_min hr0_pos hr1_pos) (lt_min hro4_pos hro5_pos))
  have hρ4_lt_r0 : ρ_base4 < r_base_0 := by
    have hle : min (min r_base_0 r_base_1) (min r_o4 r_o5) ≤ r_base_0 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [ρ_base4]; linarith
  have hρ4_lt_r1 : ρ_base4 < r_base_1 := by
    have hle : min (min r_base_0 r_base_1) (min r_o4 r_o5) ≤ r_base_1 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [ρ_base4]; linarith
  have hρ4_lt_o4 : ∀ i₄, ρ_base4 < min (min (8 * ρ_max5 i₄) (8 * ρ_z5 i₄))
      (min (min (8 * ρ_in5 i₄) (ρ_sep4 i₄)) (min (2 * ε_g4 i₄) (min (16 * ρ_side5 i₄) (16 * ρ_tube5 i₄)))) := fun i₄ => by
    have hle : min (min r_base_0 r_base_1) (min r_o4 r_o5) ≤ r_o4 := (min_le_right _ _).trans (min_le_left _ _)
    have hle2 := Finset.inf'_le (s := Finset.univ)
      (f := fun i₄ : r₄.Outlet => min (min (8 * ρ_max5 i₄) (8 * ρ_z5 i₄))
        (min (min (8 * ρ_in5 i₄) (ρ_sep4 i₄)) (min (2 * ε_g4 i₄) (min (16 * ρ_side5 i₄) (16 * ρ_tube5 i₄)))))
      (Finset.mem_univ i₄)
    dsimp only [ρ_base4]; linarith
  have hρ4_lt_o5 : ∀ i₄ i₅, ρ_base4 < min (min (64 * ρ_cap6 i₄ i₅) (8 * ρ_sep5 i₄ i₅))
      (min (ρ_sep4_6 i₄ i₅) (min (32 * (1 - r_ann5 i₄ i₅)) (32 * (1 - η₆ i₄ i₅ / 8)))) := fun i₄ i₅ => by
    have hle : min (min r_base_0 r_base_1) (min r_o4 r_o5) ≤ r_o5 := (min_le_right _ _).trans (min_le_right _ _)
    have hle2 := Finset.inf'_le (s := Finset.univ)
      (f := fun p : (Σ i₄ : r₄.Outlet, (r₅ i₄).Outlet) =>
        min (min (64 * ρ_cap6 p.1 p.2) (8 * ρ_sep5 p.1 p.2))
          (min (ρ_sep4_6 p.1 p.2) (min (32 * (1 - r_ann5 p.1 p.2)) (32 * (1 - η₆ p.1 p.2 / 8)))))
      (Finset.mem_univ ⟨i₄, i₅⟩)
    dsimp only [ρ_base4]; linarith
  have hρ4_surf4 : ρ_base4 < ρ_surf4 := lt_of_lt_of_le hρ4_lt_r0 ((min_le_left _ _).trans (min_le_left _ _))
  have hρ4_t4 : ρ_base4 < ρ_tube4 / 4 := lt_of_lt_of_le hρ4_lt_r0 ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ4_t4' : ρ_base4 < ρ_tube4' / 4 := lt_of_lt_of_le hρ4_lt_r0 ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ4_z4 : ρ_base4 < ρ_z4 := lt_of_lt_of_le hρ4_lt_r0 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hρ4_4in : ρ_base4 < ρ_4in := lt_of_lt_of_le hρ4_lt_r0 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hρ4_eb4 : ρ_base4 < ε_b4 / 4 := lt_of_lt_of_le hρ4_lt_r0 ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hρ4_ec : ρ_base4 < ε_c / 4 := lt_of_lt_of_le hρ4_lt_r0 ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hρ4_eta4 : ρ_base4 < η₄ / 32 := lt_of_lt_of_le hρ4_lt_r0 ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ4_Cη4 : ρ_base4 * C_η4 ≤ 1 / 4 := by
    have h1 : ρ_base4 < 1 / (4 * C_η4) := lt_of_lt_of_le hρ4_lt_r0 ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have h2 : ρ_base4 * C_η4 < (1 / (4 * C_η4)) * C_η4 := mul_lt_mul_of_pos_right h1 hCη4_pos
    have h3 : (1 / (4 * C_η4)) * C_η4 = 1 / 4 := by field_simp [hCη4_pos.ne']
    linarith
  have hρ4_rad4 : ρ_base4 < (1 - η₄ / 2) / 2 := lt_of_lt_of_le hρ4_lt_r1 ((min_le_left _ _).trans (min_le_left _ _))
  have hρ4_pi : ρ_base4 < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ4_lt_r1 ((min_le_left _ _).trans (min_le_right _ _))
  have hρ4_eta5 : ρ_base4 < η₅_min / 4 := lt_of_lt_of_le hρ4_lt_r1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hρ4_side4 : ρ_base4 < ρ_side4 / 4 := lt_of_lt_of_le hρ4_lt_r1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hρ4_pt4 : ρ_base4 < 8 * δ_pt4 := lt_of_lt_of_le hρ4_lt_r1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ4_pi16 : ρ_base4 < 4 * (1 / (16 * Real.pi)) := lt_of_lt_of_le hρ4_lt_r1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ4_m5 : ∀ i₄, ρ_base4 / 8 < ρ_max5 i₄ := fun i₄ => by
    have h := lt_of_lt_of_le (hρ4_lt_o4 i₄) ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have hρ4_z5 : ∀ i₄, ρ_base4 / 8 < ρ_z5 i₄ := fun i₄ => by
    have h := lt_of_lt_of_le (hρ4_lt_o4 i₄) ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hρ4_in5 : ∀ i₄, ρ_base4 / 8 < ρ_in5 i₄ := fun i₄ => by
    have h := lt_of_lt_of_le (hρ4_lt_o4 i₄) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))); linarith
  have hρ4_sep4 : ∀ i₄, ρ_base4 < ρ_sep4 i₄ := fun i₄ =>
    lt_of_lt_of_le (hρ4_lt_o4 i₄) ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hρ4_g4 : ∀ i₄, ρ_base4 < 2 * ε_g4 i₄ := fun i₄ =>
    lt_of_lt_of_le (hρ4_lt_o4 i₄) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ4_side5 : ∀ i₄, ρ_base4 < 16 * ρ_side5 i₄ := fun i₄ =>
    lt_of_lt_of_le (hρ4_lt_o4 i₄) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ4_t5 : ∀ i₄, ρ_base4 < 16 * ρ_tube5 i₄ := fun i₄ =>
    lt_of_lt_of_le (hρ4_lt_o4 i₄) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hρ4_cap6 : ∀ i₄ i₅, ρ_base4 / 64 < ρ_cap6 i₄ i₅ := fun i₄ i₅ => by
    have h := lt_of_lt_of_le (hρ4_lt_o5 i₄ i₅) ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have hρ4_sep5 : ∀ i₄ i₅, ρ_base4 / 8 < ρ_sep5 i₄ i₅ := fun i₄ i₅ => by
    have h := lt_of_lt_of_le (hρ4_lt_o5 i₄ i₅) ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hρ4_sep46 : ∀ i₄ i₅, ρ_base4 < ρ_sep4_6 i₄ i₅ := fun i₄ i₅ =>
    lt_of_lt_of_le (hρ4_lt_o5 i₄ i₅) ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4_ann : ∀ i₄ i₅, r_ann5 i₄ i₅ < 1 - 2 * (ρ_base4 / 64) := fun i₄ i₅ => by
    have h := lt_of_lt_of_le (hρ4_lt_o5 i₄ i₅) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); linarith
  have hρ4_rad6 : ∀ i₄ i₅, ρ_base4 / 64 < (1 - η₆ i₄ i₅ / 8) / 2 := fun i₄ i₅ => by
    have h := lt_of_lt_of_le (hρ4_lt_o5 i₄ i₅) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))); linarith
  have hρ4_pt5 : ρ_base4 / 64 < δ_pt4 := by linarith [hρ4_pt4]
  let ρ_tor4 : ℝ := ρ_base4 / 8
  let lam_tor4 : ℝ := 2 * Real.pi * ρ_tor4
  let ρ_tor5 : ℝ := ρ_tor4 / 8
  let lam_tor5 : ℝ := 2 * Real.pi * ρ_tor5
  have hρtor4_pos : 0 < ρ_tor4 := by positivity
  have hρtor4_le : ρ_tor4 ≤ 1 / (16 * Real.pi) := by dsimp [ρ_tor4]; linarith
  have hρtor5_pos : 0 < ρ_tor5 := by positivity
  have hρtor5_le : ρ_tor5 ≤ 1 / (16 * Real.pi) := by dsimp [ρ_tor5, ρ_tor4]; linarith
  have hlam4_pos : 0 < lam_tor4 := by positivity
  have hlam4_le1 : lam_tor4 ≤ 1 := by
    dsimp only [lam_tor4, ρ_tor4]
    have h1 : 2 * Real.pi * (ρ_base4 / 8) < 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h2 : 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) = 1 / 8 := by field_simp [Real.pi_ne_zero]
    linarith
  have hlam5_pos : 0 < lam_tor5 := by positivity
  have hlam5_le1 : lam_tor5 ≤ 1 := by dsimp only [lam_tor5, ρ_tor5]; linarith
  -- Step 8: Build root boundary `b_H2` and Stage-4 surface `S₄`!
  obtain ⟨_, hpol4_cd, _, hpol4_inj⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hη₄0 (by linarith) hρ4_pos (by norm_num : |(1 : ℝ)| = 1)
      hCη4_pos hCη4_bd hρ4_Cη4 hρ4_rad4
  let bH2_fun : attachingRegion → M := fun p =>
    Φ (r₄.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η₄ ρ_base4 1 (handleToEuc4 p.1)))
  have hbH2_mem : ∀ p : attachingRegion,
      p1bStep3_polarCollarMap η₄ ρ_base4 1 (handleToEuc4 p.1) ∈ e_b4.source ∧
      r₄.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η₄ ρ_base4 1 (handleToEuc4 p.1)) ∈ W := fun p => by
    have hu1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hv_le : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη₄0 (by linarith) hρ4_pos (by norm_num : |(1 : ℝ)| = 1) hρ4_rad4 hu1.le hv_le
    dsimp only at hbd
    set w := p1bStep3_polarCollarMap η₄ ρ_base4 1 (handleToEuc4 p.1)
    have hrad1 : ‖(radialDirection w.1).val‖ = 1 := unitSphere.unit _
    have hdist1 : dist w.1 (radialDirection w.1).val = |‖w.1‖ - 1| := by
      rw [dist_eq_norm]
      have hsub : w.1 - (radialDirection w.1).val = (‖w.1‖ - 1) • (radialDirection w.1).val := by
        rw [sub_smul, one_smul, scale_radialDirection]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
    exact hεb4_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection w.1).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
      rw [Prod.dist_eq, hdist1, dist_zero_right]
      have hw1 : |‖w.1‖ - 1| ≤ ρ_base4 := hbd.2.2 hu1
      have hw2 : ‖w.2‖ ≤ 2 * ρ_base4 := hbd.2.1
      exact max_lt (by linarith) (by linarith)⟩)
  have hbH2_cont : Continuous bH2_fun := by
    have hp_cont : Continuous (fun p : attachingRegion => p1bStep3_polarCollarMap η₄ ρ_base4 1 (handleToEuc4 p.1)) :=
      hpol4_cd.continuousOn.comp_continuous (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) fun p => by
        show |(euc4ToEuc2Prod (handleToEuc4 p.1)).2 1| < 3 / 2
        have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
        simpa [handleToEuc4] using lt_of_le_of_lt hle (by norm_num)
    exact hΦ_cd.continuousOn.comp_continuous
      ((hb4_eq ▸ e_b4.continuousOn).comp_continuous hp_cont fun p => (hbH2_mem p).1) fun p => (hbH2_mem p).2
  have hbH2_inj : Function.Injective bH2_fun := fun p₁ p₂ hEq => by
    have h1 := hΦ_inj (hbH2_mem p₁).2 (hbH2_mem p₂).2 hEq
    have h2 := e_b4.injOn (hbH2_mem p₁).1 (hbH2_mem p₂).1 (by rw [congrFun hb4_eq, congrFun hb4_eq]; exact h1)
    have hbd_v (p : attachingRegion) : |(euc4ToEuc2Prod (handleToEuc4 p.1)).2 1| ≤ 3 / 2 := by
      have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      simpa [handleToEuc4] using hle.trans (by norm_num)
    exact Subtype.ext (isEmbedding_handleToEuc4.injective (hpol4_inj (hbd_v p₁) (hbd_v p₂) h2))
  let b_H2 : FramedDiskBoundary M K_obs :=
    { map := bH2_fun
      isEmbedding := by
        let _ : CompactSpace attachingRegion :=
          isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
            (continuous_subtype_val.comp continuous_fst)).isCompact
        exact (hbH2_cont.isClosedEmbedding hbH2_inj).isEmbedding
      disjoint_obstacle := Set.disjoint_left.mpr fun _ ⟨p, hp⟩ hObs =>
        Set.disjoint_left.mp hW_obs ⟨_, (hbH2_mem p).2, hp⟩ hObs }
  obtain ⟨e₄_raw, S₄, hG₄, hS4_W, hS4_tube, hS4_twoZone, _, hS4_torNorm, hS4_basis, hS4_torEq, _, hS4_base⟩ :=
    hSurf4 ρ_base4 hρ4_pos hρ4_surf4 (b := b_H2) (TW := id) contDiff_id
      (fun _ => by rw [fderiv_id]; exact Function.bijective_id) Function.injective_id
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (sgn := 1) (by norm_num) (fun _ => rfl)
  let e₄ : Fin S₄.toThickened.genus ≃ r₄.surface.sites.sites := (finCongr hG₄).trans e₄_raw
  let out4_fn : Fin S₄.toThickened.genus ⊕ Fin S₄.toThickened.genus → r₄.Outlet :=
    Sum.elim (fun j => ⟨(e₄ j, .first), Or.inl rfl⟩) (fun j => ⟨(e₄ j, .second), Or.inl rfl⟩)
  let out4 : Fin S₄.toThickened.genus ⊕ Fin S₄.toThickened.genus ≃ r₄.Outlet :=
    { toFun := out4_fn
      invFun := fun o =>
        match o.1.2 with
        | .first => Sum.inl (e₄.symm o.1.1)
        | .second => Sum.inr (e₄.symm o.1.1)
      left_inv := by rintro (j | j) <;> simp [out4_fn]
      right_inv := by
        rintro ⟨⟨s, f⟩, hf⟩
        cases f <;> exact Subtype.ext (Prod.ext (by simp [out4_fn]) rfl) }
  have hS4_in_Vroom : S₄.toThickened.thickening ⊆ V_room := fun y hy => by
    rcases hS4_twoZone y hy with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩ | ⟨p, hp_ge, rfl⟩
    · exact (hρ4in_sub ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩, rfl⟩).2.1
    · set q := p1bStep3_polarCollarMap η₄ ρ_base4 1 (handleToEuc4 p)
      have hv1_le : |(p.2 : Euc2) 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
      have hcos_ge : 1 / 2 ≤ Real.cos ((p.2 : Euc2) 1 / 8) := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := (p.2 : Euc2) 1 / 8)
        have hv2 : ((p.2 : Euc2) 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ((p.2 : Euc2) 1)]
        nlinarith
      have hcos_le : Real.cos ((p.2 : Euc2) 1 / 8) ≤ 1 := Real.cos_le_one _
      have hq1_norm : ‖q.1‖ = ‖(p.1 : Euc2)‖ - ρ_base4 * Real.cos ((p.2 : Euc2) 1 / 8) := by
        dsimp only [q]
        rw [p1bStep3_polarCollarMap_eq_outer (by simpa [handleToEuc4] using (by linarith : 1 - η₄ / 2 < ‖(p.1 : Euc2)‖))]
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_radNorm2D,
          p1bStep3_collarChi_one hη₄0 hp_ge, mul_one]
        have hu_pos : 0 < ‖(p.1 : Euc2)‖ := by linarith
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by nlinarith) hu_pos.le),
          LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hu_pos.ne']
      have hq2_le : ‖q.2‖ ≤ 2 * ρ_base4 :=
        fplus_polarCollarMap_snd_norm_le hρ4_pos (by norm_num) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      have hp1_le : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
      exact hεc_cone q (by rw [hq1_norm]; nlinarith) (by rw [hq1_norm]; nlinarith) (by rw [hq1_norm]; nlinarith)
  have hS4_disj_Zcar : Disjoint S₄.toThickened.thickening Z_car_avoid :=
    Set.disjoint_left.mpr fun y hy hZ => by
      rcases hS4_tube hy with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
      exact hρz4_sub ⟨_, ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩, rfl⟩, rfl⟩ hZ
  -- Step 9: Lift Stage-5 `extCollar` surfaces `S₅ x` and self-transverse Stage-6 caps `C₅ x l`!
  obtain ⟨hH4_cd, hH4_pos, hH4_per⟩ := p1bStep3_pinchBridgeLift_props hlam4_pos hlam4_le1
  let TW₅ : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η₅_min (p1bStep3_pinchBridgeLift lam_tor4)
  obtain ⟨hTW5_cd, hTW5_bij, hTW5_inj, hTW5_norm, hTW5_snd, hTW5_id⟩ :=
    p1bStep3_collarTwistEuc4_props hη₅u_pos (by linarith) hH4_cd hH4_pos hH4_per
  have hOut4Chart_eq : ∀ o : r₄.Outlet,
      (r₄.outletCircle o).chart = r₄.surface.chart ∘ r₄.surface.sites.outletChart o.1.1.1 o.1.2 1 := fun o => by
    rw [TowerStage.outletCircle, r₄.surface.outgoingBoundary_eq, r₄.freeFactorUntwisted o.1 o.2]
  let bdy4 : Fin S₄.toThickened.genus ⊕ Fin S₄.toThickened.genus → FramedDiskBoundary M K_obs :=
    Sum.elim S₄.toThickened.basisA S₄.toThickened.basisB
  let sgn4 : Fin S₄.toThickened.genus ⊕ Fin S₄.toThickened.genus → ℝ :=
    Sum.elim (fun _ => 1) (fun _ => -1)
  have hsgn4 : ∀ x, |sgn4 x| = 1 := by rintro (j | j) <;> norm_num [sgn4]
  have hCol5_germ : ∀ (x : Fin S₄.toThickened.genus ⊕ Fin S₄.toThickened.genus) (p : StandardHandle),
      1 - η₅_min / 8 ≤ ‖(p.1 : Euc2)‖ →
      let w_pol := p1bStep3A_extPolarCollarMap η₅_min δ₅ ρ_tor4 Λ₅ (sgn4 x) (TW₅ (handleToEuc4 p))
      (r₅ (out4 x)).surface.attachingBoundary.chart w_pol = (r₄.outletCircle (out4 x)).chart w_pol := by
    intro x p hge w_pol
    have hpr := uniDual_extPolarCollarMap_outlet_props hη₅u_pos hη₅u_1 hδ₅0 hδ₅_η hρtor4_pos hρtor4_le
      hΛ₅0 hΛ₅2 (hsgn4 x) (out4 x).1.2 (z := TW₅ (handleToEuc4 p))
      (by rw [hTW5_norm]; simpa [handleToEuc4] using hge)
      (by rw [hTW5_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by rw [hTW5_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
    have hrad1 : ‖(radialDirection w_pol.1).val‖ = 1 := unitSphere.unit _
    have hdist1 : dist w_pol.1 (radialDirection w_pol.1).val = 1 - ‖w_pol.1‖ := by
      rw [dist_eq_norm]
      have hsub : w_pol.1 - (radialDirection w_pol.1).val = (‖w_pol.1‖ - 1) • (radialDirection w_pol.1).val := by
        rw [sub_smul, one_smul, scale_radialDirection]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith [hpr.2.2.2.2.1])]; ring
    have h1 : 1 - ‖w_pol.1‖ < ε_g4 (out4 x) := by
      have hle1 := hpr.2.2.2.2.2.1
      have hle2 := hη₅_g4 (out4 x)
      have hle3 := hη₅u_le (out4 x)
      have hle4 := hρ4_g4 (out4 x)
      dsimp only [ρ_tor4] at hle1; linarith
    have h2 : ‖w_pol.2‖ < ε_g4 (out4 x) := by
      have hle1 := hpr.2.2.2.2.2.2.1
      have hle4 := hρ4_g4 (out4 x)
      dsimp only [ρ_tor4] at hle1; linarith
    exact hεg4_eq (out4 x) w_pol (Metric.mem_thickening_iff.mpr ⟨((radialDirection w_pol.1).val, 0),
      attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by rw [Prod.dist_eq, hdist1, dist_zero_right]; exact max_lt h1 h2⟩)
  have hb5_match : ∀ x (p : attachingRegion), (bdy4 x).map p =
      Φ ((r₅ (out4 x)).surface.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap η₅_min δ₅ ρ_tor4 Λ₅ (sgn4 x) (TW₅ (handleToEuc4 p.1)))) := by
    intro x p
    rw [hCol5_germ x p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith),
      uniDual_extPolarCollarMap_eq_polar_on_sphere hη₅u_pos hδ₅0 hδ₅_η hδ₅8
        (by rw [hTW5_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2),
      hOut4Chart_eq (out4 x), Function.comp_apply]
    rcases x with j | j
    · have h1 := (hS4_basis (j.cast hG₄) η₅_min hη₅u_pos p).1
      rw [show (j.cast hG₄).cast hG₄.symm = j from Fin.ext rfl] at h1
      simp only [bdy4, sgn4, Sum.elim_inl]
      rw [h1]; dsimp only [out4, out4_fn, e₄, TW₅, lam_tor4, ρ_tor4]
      rw [p1bStep3_collarTwistEuc4_on_attaching hη₅u_pos (by linarith) p]; rfl
    · have h1 := (hS4_basis (j.cast hG₄) η₅_min hη₅u_pos p).2
      rw [show (j.cast hG₄).cast hG₄.symm = j from Fin.ext rfl] at h1
      simp only [bdy4, sgn4, Sum.elim_inr]
      rw [h1]; dsimp only [out4, out4_fn, e₄, TW₅, lam_tor4, ρ_tor4]
      rw [p1bStep3_collarTwistEuc4_on_attaching hη₅u_pos (by linarith) p]; rfl
  choose g₅ e₅_raw S₅ hG₅ hS5_W hS5_tube hS5_twoZone hS5_torNorm hS5_basis hS5_torEq hS5_col hS5_base hS5_torDesc using
    fun x => hSurf5 (out4 x) ρ_tor4 hρtor4_pos (hρ4_m5 (out4 x))
      hTW5_cd hTW5_bij hTW5_inj hTW5_norm hTW5_snd hTW5_id (hsgn4 x) (hb5_match x)
  -- `S₅` outer collar properties (disjointness from `S₄` away from `bdy4 x` AND pairwise disjointness across `x₁ ≠ x₂`!)
  have hCol5_props : ∀ x (p : StandardHandle), 1 - η₅_min / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o := out4 x
      let w_pol := p1bStep3A_extPolarCollarMap η₅_min δ₅ ρ_tor4 Λ₅ (sgn4 x) (TW₅ (handleToEuc4 p))
      let t := (o.1.2.outletCoordinates w_pol).1
      let w := (o.1.2.outletCoordinates w_pol).2
      (r₅ o).surface.attachingBoundary.chart w_pol = r₄.surface.chart (r₄.surface.sites.torusInclusion o.1.1.1 t, w) ∧
      t ∈ puncturedTorus ∧ ‖w‖ ≤ ρ_side4 ∧ ‖w‖ < ρ_tube4 ∧ ‖w‖ < ρ_tube4' ∧
      (o.1.2 = .first → 0 < w.re) ∧ (o.1.2 = .second → w.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor4 < ‖w‖) := by
    intro x p hge o w_pol t w
    have hpr := uniDual_extPolarCollarMap_outlet_props hη₅u_pos hη₅u_1 hδ₅0 hδ₅_η hρtor4_pos hρtor4_le
      hΛ₅0 hΛ₅2 (hsgn4 x) o.1.2 (z := TW₅ (handleToEuc4 p))
      (by rw [hTW5_norm]; simpa [handleToEuc4] using hge)
      (by rw [hTW5_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by rw [hTW5_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
    have hgerm : (r₅ o).surface.attachingBoundary.chart w_pol = r₄.surface.chart (r₄.surface.sites.torusInclusion o.1.1.1 t, w) := by
      rw [hCol5_germ x p hge, hOut4Chart_eq o]; simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one]; rfl
    have ht_pt : t ∈ puncturedTorus := by
      have hre : |w_pol.2.re| < δ_pt4 := by have := hpr.2.2.2.1; dsimp [ρ_tor4] at this; linarith
      exact hδpt4 o.1.2 (radialDirection w_pol.1) w_pol.2.re hre
    have hw_bd : ‖w‖ ≤ η₅_min / 8 + 4 * ρ_tor4 := hpr.2.2.1
    refine ⟨hgerm, ht_pt, ?_, ?_, ?_, hpr.1, hpr.2.1, fun hlt => hpr.2.2.2.2.2.2.2 (by rw [hTW5_norm]; simpa [handleToEuc4] using hlt)⟩
    · dsimp [ρ_tor4] at hw_bd; linarith [hη₅_side4 o, hη₅u_le o, hρ4_side4]
    · dsimp [ρ_tor4] at hw_bd; linarith [hη₅_t4 o, hη₅u_le o, hρ4_t4]
    · dsimp [ρ_tor4] at hw_bd; linarith [hη₅_t4' o, hη₅u_le o, hρ4_t4']
  have hS5_inter_S4 : ∀ x, (S₅ x).toThickened.thickening ∩ S₄.toThickened.thickening = Set.range (bdy4 x).map := fun x => by
    apply Subset.antisymm
    · rintro y ⟨hy5, hy4⟩
      rcases hS5_twoZone x y hy5 with ⟨z, hz, rfl⟩ | ⟨p, hp_ge, rfl⟩
      · exfalso
        have hz_box : z ∈ (r₅ (out4 x)).surface.chart '' (((r₅ (out4 x)).surface.sites.planeInclusion ''
              ((r₅ (out4 x)).surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η₅_min / 8)) ∪
              ⋃ p ∈ (r₅ (out4 x)).surface.sites.sites, (r₅ (out4 x)).surface.sites.torusInclusion p '' puncturedTorus) ×ˢ
              closedBall (0 : ℂ) (2 * ρ_in5 (out4 x))) := by
          rcases hz with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          exact ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by
            have hwn := mem_closedBall_zero_iff.mp hw; dsimp [ρ_tor4] at hwn; linarith [hρ4_in5 (out4 x)])⟩, rfl⟩
        rcases hS4_tube hy4 with ⟨z4, hz4, hEq⟩
        have hz4_W : z4 ∈ W := by
          rcases hz4 with ⟨⟨s4, w4⟩, ⟨hs4, hw4⟩, rfl⟩
          exact (htube4_sub ⟨hsurf4_sub hs4, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw4])⟩).2
        have hEqW := hΦ_inj hz4_W (hUbox4_W (hUc4_sub (out4 x) (hρin5_sub (out4 x) hz_box))) hEq
        have hz4_sep : z4 ∈ r₄.surface.chart '' (r₄.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep4 (out4 x))) := by
          rcases hz4 with ⟨⟨s4, w4⟩, ⟨hs4, hw4⟩, rfl⟩
          exact ⟨(s4, w4), ⟨hs4, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw4, hρ4_sep4 (out4 x)])⟩, rfl⟩
        exact Set.disjoint_left.mp (hρsep4_disj (out4 x)) hz4_sep (hEqW ▸ hz_box)
      · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
        · exfalso
          obtain ⟨hgerm, ht, _, _, ht4', _, _, hgt⟩ := hCol5_props x p hp_ge
          rw [hgerm] at hy4
          have hle := hS4_torNorm (e₄_raw.symm (out4 x).1.1) _ _ ht (by simpa [e₄, out4, out4_fn] using hy4) ht4'
          have hgt' := hgt hlt
          dsimp [ρ_tor4] at hgt'
          linarith
        · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
          exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr h1⟩, hb5_match x ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩⟩
    · exact subset_inter (S₅ x).toThickened.bdry_subset (by rcases x with j | j; exact S₄.toThickened.basisA_subset j; exact S₄.toThickened.basisB_subset j)
  have hS5_pw : Pairwise (fun x₁ x₂ => Disjoint (S₅ x₁).toThickened.thickening (S₅ x₂).toThickened.thickening) := by
    intro x₁ x₂ hne; rw [Set.disjoint_left]; intro y hy1 hy2
    have hne_o : out4 x₁ ≠ out4 x₂ := fun h => hne (out4.injective h)
    rcases hS5_twoZone x₁ y hy1 with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hp1, rfl⟩
    · have hz1_uc : z₁ ∈ U_c4 (out4 x₁) := hρin5_sub (out4 x₁) (by
        rcases hz₁ with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by
          have hwn := mem_closedBall_zero_iff.mp hw; dsimp [ρ_tor4] at hwn; linarith [hρ4_in5 (out4 x₁)])⟩, rfl⟩)
      rcases hS5_twoZone x₂ (Φ z₁) hy2 with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hp2, hEq⟩
      · have hz2_uc : z₂ ∈ U_c4 (out4 x₂) := hρin5_sub (out4 x₂) (by
          rcases hz₂ with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          exact ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by
            have hwn := mem_closedBall_zero_iff.mp hw; dsimp [ρ_tor4] at hwn; linarith [hρ4_in5 (out4 x₂)])⟩, rfl⟩)
        have hEqW := hΦ_inj (hUbox4_W (hUc4_sub (out4 x₂) hz2_uc)) (hUbox4_W (hUc4_sub (out4 x₁) hz1_uc)) hEq
        exact Set.disjoint_left.mp (hUc4_pw hne_o) hz1_uc (hEqW ▸ hz2_uc)
      · obtain ⟨hg2, ht2, hside2, ht4_2, _, hpos2, hneg2, _⟩ := hCol5_props x₂ p₂ hp2
        have hz2_W : (r₅ (out4 x₂)).surface.attachingBoundary.chart
            (p1bStep3A_extPolarCollarMap η₅_min δ₅ ρ_tor4 Λ₅ (sgn4 x₂) (TW₅ (handleToEuc4 p₂))) ∈ W := by
          rw [hg2]
          exact (htube4_sub ⟨hsurf4_sub (r₄.surface.sites.torus_mem_surface (out4 x₂).1.1.2 _ ht2),
            mem_ball_zero_iff.mpr ht4_2⟩).2
        have hEqW := hΦ_inj hz2_W (hUbox4_W (hUc4_sub (out4 x₁) hz1_uc)) hEq.symm
        rw [hg2] at hEqW
        exact hUc4_side (out4 x₁) (out4 x₂) hne_o _ _ ht2 hside2 hpos2 hneg2 (hEqW.symm ▸ hz1_uc)
    · obtain ⟨hg1, ht1, hside1, ht4_1, _, hpos1, hneg1, _⟩ := hCol5_props x₁ p₁ hp1
      have hz1_W : (r₅ (out4 x₁)).surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η₅_min δ₅ ρ_tor4 Λ₅ (sgn4 x₁) (TW₅ (handleToEuc4 p₁))) ∈ W := by
        rw [hg1]
        exact (htube4_sub ⟨hsurf4_sub (r₄.surface.sites.torus_mem_surface (out4 x₁).1.1.2 _ ht1),
          mem_ball_zero_iff.mpr ht4_1⟩).2
      rcases hS5_twoZone x₂ _ hy2 with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hp2, hEq⟩
      · have hz2_uc : z₂ ∈ U_c4 (out4 x₂) := hρin5_sub (out4 x₂) (by
          rcases hz₂ with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          exact ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by
            have hwn := mem_closedBall_zero_iff.mp hw; dsimp [ρ_tor4] at hwn; linarith [hρ4_in5 (out4 x₂)])⟩, rfl⟩)
        have hEqW := hΦ_inj (hUbox4_W (hUc4_sub (out4 x₂) hz2_uc)) hz1_W hEq
        rw [hg1] at hEqW
        exact hUc4_side (out4 x₂) (out4 x₁) hne_o.symm _ _ ht1 hside1 hpos1 hneg1 (hEqW ▸ hz2_uc)
      · obtain ⟨hg2, ht2, _, ht4_2, _, hpos2, hneg2, _⟩ := hCol5_props x₂ p₂ hp2
        have hz2_W : (r₅ (out4 x₂)).surface.attachingBoundary.chart
            (p1bStep3A_extPolarCollarMap η₅_min δ₅ ρ_tor4 Λ₅ (sgn4 x₂) (TW₅ (handleToEuc4 p₂))) ∈ W := by
          rw [hg2]
          exact (htube4_sub ⟨hsurf4_sub (r₄.surface.sites.torus_mem_surface (out4 x₂).1.1.2 _ ht2),
            mem_ball_zero_iff.mpr ht4_2⟩).2
        have hEqW := hΦ_inj hz2_W hz1_W hEq.symm
        rw [hg1, hg2] at hEqW
        have h1_src := (htube4_sub (show (r₄.surface.sites.torusInclusion (out4 x₁).1.1.1 _, _) ∈ U_surf4 ×ˢ ball (0 : ℂ) ρ_tube4 from
          ⟨hsurf4_sub (r₄.surface.sites.torus_mem_surface (out4 x₁).1.1.2 _ ht1), mem_ball_zero_iff.mpr ht4_1⟩)).1
        have h2_src := (htube4_sub (show (r₄.surface.sites.torusInclusion (out4 x₂).1.1.1 _, _) ∈ U_surf4 ×ˢ ball (0 : ℂ) ρ_tube4 from
          ⟨hsurf4_sub (r₄.surface.sites.torus_mem_surface (out4 x₂).1.1.2 _ ht2), mem_ball_zero_iff.mpr ht4_2⟩)).1
        have hpair := e_r4.injOn h2_src h1_src (by rw [congrFun he4_eq, congrFun he4_eq]; exact hEqW)
        have hsite := r₄.surface.sites.torusInclusion_eq (out4 x₂).1.1.2 (out4 x₁).1.1.2
          (puncturedTorus_subset_chart ht2) (puncturedTorus_subset_chart ht1) (congrArg Prod.fst hpair)
        have hf_ne : (out4 x₂).1.2 ≠ (out4 x₁).1.2 := fun hf =>
          hne_o.symm (Subtype.ext (Prod.ext (Subtype.ext hsite.1) hf))
        cases hf2 : (out4 x₂).1.2 <;> cases hf1 : (out4 x₁).1.2
        · exact hf_ne (hf2.trans hf1.symm)
        · linarith [hpos2 hf2, hneg1 hf1, congrArg (fun q : r₄.surface.sites.ambientSurface × ℂ => q.2.re) hpair]
        · linarith [hneg2 hf2, hpos1 hf1, congrArg (fun q : r₄.surface.sites.ambientSurface × ℂ => q.2.re) hpair]
        · exact hf_ne (hf2.trans hf1.symm)
  have hS5_in_Vroom : ∀ x, (S₅ x).toThickened.thickening ⊆ V_room := fun x y hy => by
    rcases hS5_twoZone x y hy with ⟨z, hz, rfl⟩ | ⟨p, hp_ge, rfl⟩
    · have hz_uc : z ∈ U_c4 (out4 x) := hρin5_sub (out4 x) (by
        rcases hz with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by
          have hwn := mem_closedBall_zero_iff.mp hw; dsimp [ρ_tor4] at hwn; linarith [hρ4_in5 (out4 x)])⟩, rfl⟩)
      exact (hUc4_sub (out4 x) hz_uc).2.1
    · obtain ⟨hgerm, ht, _, _, _, _, _, _⟩ := hCol5_props x p hp_ge
      have hpr := uniDual_extPolarCollarMap_outlet_props hη₅u_pos hη₅u_1 hδ₅0 hδ₅_η hρtor4_pos hρtor4_le
        hΛ₅0 hΛ₅2 (hsgn4 x) (out4 x).1.2 (z := TW₅ (handleToEuc4 p))
        (by rw [hTW5_norm]; simpa [handleToEuc4] using hp_ge)
        (by rw [hTW5_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
        (by rw [hTW5_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      have hw_le : ‖((out4 x).1.2.outletCoordinates
          (p1bStep3A_extPolarCollarMap η₅_min δ₅ ρ_tor4 Λ₅ (sgn4 x) (TW₅ (handleToEuc4 p)))).2‖ ≤ 2 * ρ_4in := by
        have h1 := hpr.2.2.1; dsimp [ρ_tor4] at h1
        linarith [hη₅_4in (out4 x), hη₅u_le (out4 x), hρ4_4in]
      rw [hgerm]
      exact (hρ4in_sub ⟨(_, _), ⟨Or.inr (mem_iUnion₂.mpr ⟨(out4 x).1.1.1, (out4 x).1.1.2, _, ht, rfl⟩),
        mem_closedBall_zero_iff.mpr hw_le⟩, rfl⟩).2.1
  have hS5_disj_Zcar : ∀ x, Disjoint (S₅ x).toThickened.thickening Z_car_avoid := fun x =>
    Set.disjoint_left.mpr fun y hy hZ => by
      rcases hS5_tube x hy with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
      have hwn := mem_closedBall_zero_iff.mp hw; dsimp [ρ_tor4] at hwn
      exact hρz5_sub (out4 x) ⟨_, ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by linarith [hρ4_z5 (out4 x)])⟩, rfl⟩, rfl⟩ hZ
  -- Step 10: Lift and perturb Stage-6 caps `C₆` on every Stage-5 outlet to be self-transverse inside `Φ '' U_c4 (out4 x)`!
  obtain ⟨hH5_cd, hH5_pos, hH5_per⟩ := p1bStep3_pinchBridgeLift_props hlam5_pos hlam5_le1
  let e₅ : ∀ x, Fin (S₅ x).toThickened.genus ≃ (r₅ (out4 x)).surface.sites.sites := fun x =>
    (finCongr (hG₅ x)).trans (e₅_raw x)
  let out5 : ∀ x, Fin (S₅ x).toThickened.genus ⊕ Fin (S₅ x).toThickened.genus → (r₅ (out4 x)).Outlet := fun x =>
    Sum.elim (fun l => ⟨(e₅ x l, .first), Or.inl rfl⟩) (fun l => ⟨(e₅ x l, .second), Or.inl rfl⟩)
  let bdy5 : ∀ x, Fin (S₅ x).toThickened.genus ⊕ Fin (S₅ x).toThickened.genus → FramedDiskBoundary M K_obs := fun x =>
    Sum.elim (S₅ x).toThickened.basisA (S₅ x).toThickened.basisB
  let sgn5 : ∀ x, Fin (S₅ x).toThickened.genus ⊕ Fin (S₅ x).toThickened.genus → ℝ := fun x =>
    Sum.elim (fun _ => sgn4 x) (fun _ => -sgn4 x)
  have hBody_all_cl : IsClosed (S₄.toThickened.thickening ∪ ⋃ x, (S₅ x).toThickened.thickening) :=
    S₄.toThickened.isCompact_thickening.isClosed.union
      (isClosed_iUnion_of_finite fun x => (S₅ x).toThickened.isCompact_thickening.isClosed)
  have hC6_ex : ∀ (x : Fin S₄.toThickened.genus ⊕ Fin S₄.toThickened.genus)
      (q : Fin (S₅ x).toThickened.genus ⊕ Fin (S₅ x).toThickened.genus),
      ∃ C : SmoothCap4D (bdy5 x q),
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          (Φ '' U_c4 (out4 x)) \ (S₄.toThickened.thickening ∪ ⋃ x', (S₅ x').toThickened.thickening) ∧
        ∀ u v : ClosedD2, u ≠ v →
          IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u.1 v.1 := by
    intro x q
    let i₄ := out4 x
    let i₅ := out5 x q
    let ηc := η₆ i₄ i₅
    let TW₆ : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 ηc (p1bStep3_pinchBridgeLift lam_tor5)
    obtain ⟨hTW6_cd, hTW6_bij, hTW6_inj, hTW6_norm, hTW6_snd, hTW6_id⟩ :=
      p1bStep3_collarTwistEuc4_props (hη₆0 i₄ i₅) (by linarith [hη₆1 i₄ i₅]) hH5_cd hH5_pos hH5_per
    have hsgn5_q : |sgn5 x q| = 1 := by rcases q with l | l <;> simp [sgn5, hsgn4 x]
    have hOut5_eq : ((r₅ i₄).outletCircle i₅).chart =
        (r₅ i₄).surface.chart ∘ (r₅ i₄).surface.sites.outletChart i₅.1.1.1 i₅.1.2 1 := by
      rw [TowerStage.outletCircle, (r₅ i₄).surface.outgoingBoundary_eq, (r₅ i₄).freeFactorUntwisted i₅.1 i₅.2]
    have hb6_match : ∀ p : attachingRegion, (bdy5 x q).map p =
        Φ (((r₅ i₄).outletCircle i₅).chart (p1bStep3_polarCollarMap ηc ρ_tor5 (sgn5 x q) (TW₆ (handleToEuc4 p.1)))) := by
      intro p; rw [hOut5_eq, Function.comp_apply]
      rcases q with l | l
      · have h1 := (hS5_basis x (l.cast (hG₅ x)) ηc (hη₆0 i₄ i₅) p).1
        rw [show (l.cast (hG₅ x)).cast (hG₅ x).symm = l from Fin.ext rfl] at h1
        simp only [bdy5, sgn5, Sum.elim_inl]; rw [h1]
        dsimp only [i₄, i₅, out5, e₅, TW₆, lam_tor5, ρ_tor5]
        rw [p1bStep3_collarTwistEuc4_on_attaching (hη₆0 i₄ i₅) (by linarith [hη₆1 i₄ i₅]) p]; rfl
      · have h1 := (hS5_basis x (l.cast (hG₅ x)) ηc (hη₆0 i₄ i₅) p).2
        rw [show (l.cast (hG₅ x)).cast (hG₅ x).symm = l from Fin.ext rfl] at h1
        simp only [bdy5, sgn5, Sum.elim_inr]; rw [h1]
        dsimp only [i₄, i₅, out5, e₅, TW₆, lam_tor5, ρ_tor5]
        rw [p1bStep3_collarTwistEuc4_on_attaching (hη₆0 i₄ i₅) (by linarith [hη₆1 i₄ i₅]) p]; rfl
    obtain ⟨C_raw, _, hCraw_zone⟩ :=
      hCap6 i₄ i₅ ρ_tor5 hρtor5_pos (by dsimp [ρ_tor5, ρ_tor4]; linarith [hρ4_cap6 i₄ i₅])
        hTW6_cd hTW6_bij hTW6_inj hTW6_norm hTW6_snd hTW6_id hsgn5_q hb6_match
    let V_pert : Set M := (Φ '' U_c4 i₄) \ (S₄.toThickened.thickening ∪ ⋃ x', (S₅ x').toThickened.thickening)
    have hUc4_img_o : IsOpen (Φ '' U_c4 i₄) :=
      p1bStep3_open_image_of_contMDiff_bij hWo hΦ_cd hΦ_bij (hUc4_o i₄) ((hUc4_sub i₄).trans hUbox4_W)
    have hVpert_o : IsOpen V_pert := hUc4_img_o.sdiff hBody_all_cl
    have hVpert_obs : Disjoint V_pert K_obs :=
      hW_obs.mono_left (sdiff_subset.trans (image_mono ((hUc4_sub i₄).trans hUbox4_W)))
    have hVpert_bdy : Disjoint V_pert (Set.range (bdy5 x q).map) :=
      Set.disjoint_left.mpr fun y hyV hyb => hyV.2 (Or.inr (mem_iUnion.mpr ⟨x,
        (by rcases q with l | l; exact (S₅ x).toThickened.basisA_subset l; exact (S₅ x).toThickened.basisB_subset l
          : Set.range (bdy5 x q).map ⊆ (S₅ x).toThickened.thickening) hyb⟩))
    have hCraw_open_Vpert : C_raw.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_pert := by
      rintro _ ⟨p, hp, rfl⟩
      have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
      rcases hCraw_zone p hlt with ⟨z, hzK, hEq⟩ | ⟨hge, hEq⟩
      · rw [← hEq]
        refine ⟨⟨z, hUc5_sub i₄ i₅ (hKin6_sub i₄ i₅ hzK), rfl⟩, fun hB => ?_⟩
        rcases hB with hB4 | hB5
        · rcases hS4_tube hB4 with ⟨z4, hz4, hEq4⟩
          have hz4_W : z4 ∈ W := by
            rcases hz4 with ⟨⟨s4, w4⟩, ⟨hs4, hw4⟩, rfl⟩
            exact (htube4_sub ⟨hsurf4_sub hs4, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw4])⟩).2
          have hEqW := hΦ_inj hz4_W (hUbox4_W (hUc4_sub i₄ (hUc5_sub i₄ i₅ (hKin6_sub i₄ i₅ hzK)))) hEq4
          have hz4_s : z4 ∈ r₄.surface.chart '' (r₄.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep4_6 i₄ i₅)) := by
            rcases hz4 with ⟨⟨s4, w4⟩, ⟨hs4, hw4⟩, rfl⟩
            exact ⟨(s4, w4), ⟨hs4, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw4, hρ4_sep46 i₄ i₅])⟩, rfl⟩
          exact Set.disjoint_left.mp (hρsep46_disj i₄ i₅) hz4_s (hEqW ▸ hzK)
        · rcases mem_iUnion.mp hB5 with ⟨x', hx'⟩
          by_cases hxx : x' = x
          · subst x'
            rcases hS5_tube x hx' with ⟨z5, hz5, hEq5⟩
            have hz5_W : z5 ∈ W := by
              rcases hz5 with ⟨⟨s5, w5⟩, ⟨hs5, hw5⟩, rfl⟩
              exact (ht5_sub i₄ ⟨hU5_sub i₄ hs5, mem_ball_zero_iff.mpr (by
                have hwn := mem_closedBall_zero_iff.mp hw5; dsimp [ρ_tor4] at hwn
                have := h2ρ5_le i₄; linarith [hρ4_m5 i₄])⟩).2
            have hEqW := hΦ_inj hz5_W (hUbox4_W (hUc4_sub i₄ (hUc5_sub i₄ i₅ (hKin6_sub i₄ i₅ hzK)))) hEq5
            have hz5_s : z5 ∈ (r₅ i₄).surface.chart '' ((r₅ i₄).surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep5 i₄ i₅)) := by
              rcases hz5 with ⟨⟨s5, w5⟩, ⟨hs5, hw5⟩, rfl⟩
              exact ⟨(s5, w5), ⟨hs5, mem_closedBall_zero_iff.mpr (by
                have hwn := mem_closedBall_zero_iff.mp hw5; dsimp [ρ_tor4] at hwn; linarith [hρ4_sep5 i₄ i₅])⟩, rfl⟩
            exact Set.disjoint_left.mp (hρsep5_disj i₄ i₅) hz5_s (hEqW ▸ hzK)
          · have hne_o : i₄ ≠ out4 x' := fun h => hxx (out4.injective h.symm)
            rcases hS5_twoZone x' (Φ z) hx' with ⟨z', hz', hEq'⟩ | ⟨p', hp', hEq'⟩
            · have hz'_uc : z' ∈ U_c4 (out4 x') := hρin5_sub (out4 x') (by
                rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
                exact ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by
                  have hwn := mem_closedBall_zero_iff.mp hw; dsimp [ρ_tor4] at hwn; linarith [hρ4_in5 (out4 x')])⟩, rfl⟩)
              have hEqW := hΦ_inj (hUbox4_W (hUc4_sub (out4 x') hz'_uc))
                (hUbox4_W (hUc4_sub i₄ (hUc5_sub i₄ i₅ (hKin6_sub i₄ i₅ hzK)))) hEq'
              exact Set.disjoint_left.mp (hUc4_pw hne_o) (hUc5_sub i₄ i₅ (hKin6_sub i₄ i₅ hzK)) (hEqW ▸ hz'_uc)
            · obtain ⟨hg', ht', hside', ht4', _, hpos', hneg', _⟩ := hCol5_props x' p' hp'
              have hz'_W : (r₅ (out4 x')).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η₅_min δ₅ ρ_tor4 Λ₅ (sgn4 x') (TW₅ (handleToEuc4 p'))) ∈ W := by
                rw [hg']
                exact (htube4_sub ⟨hsurf4_sub (r₄.surface.sites.torus_mem_surface (out4 x').1.1.2 _ ht'),
                  mem_ball_zero_iff.mpr ht4'⟩).2
              have hEqW := hΦ_inj hz'_W (hUbox4_W (hUc4_sub i₄ (hUc5_sub i₄ i₅ (hKin6_sub i₄ i₅ hzK)))) hEq'.symm
              rw [hg'] at hEqW
              exact hUc4_side i₄ (out4 x') hne_o _ _ ht' hside' hpos' hneg'
                (hEqW.symm ▸ hUc5_sub i₄ i₅ (hKin6_sub i₄ i₅ hzK))
      · rw [hEq, hOut5_eq, Function.comp_apply]
        set u_t := (euc4ToEuc2Prod (TW₆ (handleToEuc4 p))).1
        set v_t := (euc4ToEuc2Prod (TW₆ (handleToEuc4 p))).2
        have hu_lo : 1 - ηc / 8 ≤ ‖u_t‖ := by rw [hTW6_norm]; simpa [handleToEuc4] using hge
        have hu_le : ‖u_t‖ ≤ 1 := by rw [hTW6_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
        have hp2_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
        have hv0 : |v_t 0| ≤ 3 / 2 := by
          dsimp only [v_t]; rw [hTW6_snd]
          linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 0).trans hp2_le]
        have hv1 : |v_t 1| ≤ 3 / 2 := by
          dsimp only [v_t]; rw [hTW6_snd]
          linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 1).trans hp2_le]
        have hw_eq : p1bStep3_polarCollarMap ηc ρ_tor5 (sgn5 x q) (TW₆ (handleToEuc4 p)) =
            p1bStep3_polarCollarMap ηc ρ_tor5 (sgn5 x q) (euc2ProdToEuc4 (u_t, v_t)) := by
          simp [u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
        have hout := p1bStep3_polarCollarMap_outlet_props (hη₆0 i₄ i₅) (by linarith [hη₆1 i₄ i₅])
          hρtor5_pos hsgn5_q (by dsimp [ρ_tor5, ρ_tor4]; linarith [hρ4_rad6 i₄ i₅]) hu_lo hu_le hv0 hv1 i₅.1.2
        have hexit := p1bStep3_polarCollarMap_exit_norm_gt (hη₆0 i₄ i₅) (by linarith [hη₆1 i₄ i₅])
          hρtor5_pos hsgn5_q (by dsimp [ρ_tor5, ρ_tor4]; linarith [hρ4_rad6 i₄ i₅]) hu_lo
          (by rw [hTW6_norm]; simpa [handleToEuc4] using hlt) hv1 i₅.1.2
        set z_out := (r₅ i₄).surface.chart ((r₅ i₄).surface.sites.outletChart i₅.1.1.1 i₅.1.2 1
          (p1bStep3_polarCollarMap ηc ρ_tor5 (sgn5 x q) (TW₆ (handleToEuc4 p))))
        set t_o := (i₅.1.2.outletCoordinates (p1bStep3_polarCollarMap ηc ρ_tor5 (sgn5 x q) (TW₆ (handleToEuc4 p)))).1
        set w_o := (i₅.1.2.outletCoordinates (p1bStep3_polarCollarMap ηc ρ_tor5 (sgn5 x q) (TW₆ (handleToEuc4 p)))).2
        have hzout_eq : z_out = (r₅ i₄).surface.chart ((r₅ i₄).surface.sites.torusInclusion i₅.1.1.1 t_o, w_o) := by
          dsimp only [z_out, t_o, w_o, HandleSites.outletChart]; simp [rotateNormal_one, Prod.map]
        have hto_pt : t_o ∈ puncturedTorus := by
          dsimp only [t_o]; rw [hw_eq]
          exact hδpt4 i₅.1.2 _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor5, ρ_tor4]; linarith [hρ4_pt5]))
        have hwo_le_in5 : ‖w_o‖ ≤ 2 * ρ_in5 i₄ := by
          dsimp only [w_o]; rw [hw_eq]
          have h1 := hout.2.2.1; dsimp [ρ_tor5, ρ_tor4] at h1
          linarith [hη₆_in5 i₄ i₅, hρ4_in5 i₄]
        have hwo_lt_t5 : ‖w_o‖ < ρ_tube5 i₄ := by
          dsimp only [w_o]; rw [hw_eq]
          have h1 := hout.2.2.1; dsimp [ρ_tor5, ρ_tor4] at h1
          linarith [hη₆_t5 i₄ i₅, hρ4_t5 i₄]
        have hwo_gt : ρ_tor5 < ‖w_o‖ := by dsimp only [w_o]; rw [hw_eq]; exact hexit
        have hzout_box : z_out ∈ (r₅ i₄).surface.chart '' (((r₅ i₄).surface.sites.planeInclusion ''
              ((r₅ i₄).surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η₅_min / 8)) ∪
              ⋃ p ∈ (r₅ i₄).surface.sites.sites, (r₅ i₄).surface.sites.torusInclusion p '' puncturedTorus) ×ˢ
              closedBall (0 : ℂ) (2 * ρ_in5 i₄)) := by
          rw [hzout_eq]
          exact ⟨(_, _), ⟨Or.inr (mem_iUnion₂.mpr ⟨i₅.1.1.1, i₅.1.1.2, _, hto_pt, rfl⟩),
            mem_closedBall_zero_iff.mpr hwo_le_in5⟩, rfl⟩
        have hzout_uc4 : z_out ∈ U_c4 i₄ := hρin5_sub i₄ hzout_box
        refine ⟨⟨z_out, hzout_uc4, rfl⟩, fun hB => ?_⟩
        rcases hB with hB4 | hB5
        · rcases hS4_tube hB4 with ⟨z4, hz4, hEq4⟩
          have hz4_W : z4 ∈ W := by
            rcases hz4 with ⟨⟨s4, w4⟩, ⟨hs4, hw4⟩, rfl⟩
            exact (htube4_sub ⟨hsurf4_sub hs4, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw4])⟩).2
          have hEqW := hΦ_inj hz4_W (hUbox4_W (hUc4_sub i₄ hzout_uc4)) hEq4
          have hz4_s : z4 ∈ r₄.surface.chart '' (r₄.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep4 i₄)) := by
            rcases hz4 with ⟨⟨s4, w4⟩, ⟨hs4, hw4⟩, rfl⟩
            exact ⟨(s4, w4), ⟨hs4, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw4, hρ4_sep4 i₄])⟩, rfl⟩
          exact Set.disjoint_left.mp (hρsep4_disj i₄) hz4_s (hEqW ▸ hzout_box)
        · rcases mem_iUnion.mp hB5 with ⟨x', hx'⟩
          by_cases hxx : x' = x
          · subst x'
            rw [hzout_eq] at hx'
            have hle := hS5_torNorm x ((e₅ x).symm i₅.1.1 |>.cast (hG₅ x)) _ _ hto_pt
              (by simpa [i₅, out5, e₅] using hx') hwo_lt_t5
            dsimp [ρ_tor5] at hwo_gt
            linarith
          · have hne_o : i₄ ≠ out4 x' := fun h => hxx (out4.injective h.symm)
            rcases hS5_twoZone x' (Φ z_out) hx' with ⟨z', hz', hEq'⟩ | ⟨p', hp', hEq'⟩
            · have hz'_uc : z' ∈ U_c4 (out4 x') := hρin5_sub (out4 x') (by
                rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
                exact ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by
                  have hwn := mem_closedBall_zero_iff.mp hw; dsimp [ρ_tor4] at hwn; linarith [hρ4_in5 (out4 x')])⟩, rfl⟩)
              have hEqW := hΦ_inj (hUbox4_W (hUc4_sub (out4 x') hz'_uc)) (hUbox4_W (hUc4_sub i₄ hzout_uc4)) hEq'
              exact Set.disjoint_left.mp (hUc4_pw hne_o) hzout_uc4 (hEqW ▸ hz'_uc)
            · obtain ⟨hg', ht', hside', ht4', _, hpos', hneg', _⟩ := hCol5_props x' p' hp'
              have hz'_W : (r₅ (out4 x')).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η₅_min δ₅ ρ_tor4 Λ₅ (sgn4 x') (TW₅ (handleToEuc4 p'))) ∈ W := by
                rw [hg']
                exact (htube4_sub ⟨hsurf4_sub (r₄.surface.sites.torus_mem_surface (out4 x').1.1.2 _ ht'),
                  mem_ball_zero_iff.mpr ht4'⟩).2
              have hEqW := hΦ_inj hz'_W (hUbox4_W (hUc4_sub i₄ hzout_uc4)) hEq'.symm
              rw [hg'] at hEqW
              exact hUc4_side i₄ (out4 x') hne_o _ _ ht' hside' hpos' hneg' (hEqW.symm ▸ hzout_uc4)
    obtain ⟨C_tr, _, _, _, hOpen, hTr, -, -, -⟩ :=
      exists_transverse_cap_perturbation C_raw
        (L := 0) (E := Fin.elim0) (KE := Fin.elim0) (UE := Fin.elim0)
        (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) (fun l => Fin.elim0 l)
        (fun l => Fin.elim0 l) (fun l => Fin.elim0 l)
        V_pert hVpert_o hCraw_open_Vpert hVpert_obs hVpert_bdy
    exact ⟨C_tr, hOpen, fun u v huv => hTr u.1 u.2 v.1 v.2 (fun h => huv (Subtype.ext h))⟩
  choose C₆ hC6_open hC6_tr using hC6_ex
  -- Step 11: Assemble height-2 grope `H₂ : SmoothModelGrope4D b_H2 2`!
  let G5 : ∀ x, SmoothModelGrope4D (bdy4 x) 1 := fun x =>
    { stage := S₅ x
      childA := fun l => C₆ x (Sum.inl l)
      childB := fun l => C₆ x (Sum.inr l)
      childA_inter_stage := fun l =>
        Subset.antisymm inter_subset_left (subset_inter Subset.rfl ((S₅ x).toThickened.basisA_subset l))
      childB_inter_stage := fun l =>
        Subset.antisymm inter_subset_left (subset_inter Subset.rfl ((S₅ x).toThickened.basisB_subset l))
      child_body_pw := (S₅ x).toThickened.basis_pairwiseDisjoint
      child_openCaps_disj_body := by
        rintro (l | l)
        · exact Set.disjoint_left.mpr fun y hyO hyB =>
            (hC6_open x (Sum.inl l) hyO).2 (Or.inr (mem_iUnion.mpr ⟨x, by
              rcases hyB with (h1 | h2) | h3
              · exact h1
              · rcases mem_iUnion.mp h2 with ⟨l', hl'⟩; exact (S₅ x).toThickened.basisA_subset l' hl'
              · rcases mem_iUnion.mp h3 with ⟨l', hl'⟩; exact (S₅ x).toThickened.basisB_subset l' hl'⟩))
        · exact Set.disjoint_left.mpr fun y hyO hyB =>
            (hC6_open x (Sum.inr l) hyO).2 (Or.inr (mem_iUnion.mpr ⟨x, by
              rcases hyB with (h1 | h2) | h3
              · exact h1
              · rcases mem_iUnion.mp h2 with ⟨l', hl'⟩; exact (S₅ x).toThickened.basisA_subset l' hl'
              · rcases mem_iUnion.mp h3 with ⟨l', hl'⟩; exact (S₅ x).toThickened.basisB_subset l' hl'⟩)) }
  have hG5_body : ∀ x, SmoothModelGrope4D.bodyCarrier (G5 x) = (S₅ x).toThickened.thickening := fun x =>
    Subset.antisymm
      (union_subset (union_subset Subset.rfl (iUnion_subset (S₅ x).toThickened.basisA_subset))
        (iUnion_subset (S₅ x).toThickened.basisB_subset))
      (subset_union_left.trans subset_union_left)
  let H₂ : SmoothModelGrope4D b_H2 2 :=
    { stage := S₄
      childA := fun j => G5 (Sum.inl j)
      childB := fun j => G5 (Sum.inr j)
      childA_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (G5 (Sum.inl j)) ∩ _ = _
        rw [hG5_body]; exact hS5_inter_S4 (Sum.inl j)
      childB_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (G5 (Sum.inr j)) ∩ _ = _
        rw [hG5_body]; exact hS5_inter_S4 (Sum.inr j)
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G5 (Sum.inl j₁))) (SmoothModelGrope4D.bodyCarrier (G5 (Sum.inl j₂)))
          rw [hG5_body, hG5_body]; exact hS5_pw hne
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G5 (Sum.inl j₁))) (SmoothModelGrope4D.bodyCarrier (G5 (Sum.inr j₂)))
          rw [hG5_body, hG5_body]; exact hS5_pw hne
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G5 (Sum.inr j₁))) (SmoothModelGrope4D.bodyCarrier (G5 (Sum.inl j₂)))
          rw [hG5_body, hG5_body]; exact hS5_pw hne
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G5 (Sum.inr j₁))) (SmoothModelGrope4D.bodyCarrier (G5 (Sum.inr j₂)))
          rw [hG5_body, hG5_body]; exact hS5_pw hne
      child_openCaps_disj_body := by
        have hB_sub : S₄.toThickened.thickening ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (G5 (Sum.inl j))) ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (G5 (Sum.inr j))) ⊆
            S₄.toThickened.thickening ∪ ⋃ x', (S₅ x').toThickened.thickening := by
          rintro y ((hy4 | hyA) | hyB)
          · exact Or.inl hy4
          · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
            exact Or.inr (mem_iUnion.mpr ⟨Sum.inl j, (hG5_body (Sum.inl j)) ▸ hj⟩)
          · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
            exact Or.inr (mem_iUnion.mpr ⟨Sum.inr j, (hG5_body (Sum.inr j)) ▸ hj⟩)
        rintro (j | j)
        · exact Disjoint.union_left
            (disjoint_iUnion_left.mpr fun l => (Set.disjoint_left.mpr fun _ h => (hC6_open (Sum.inl j) (Sum.inl l) h).2).mono_right hB_sub)
            (disjoint_iUnion_left.mpr fun l => (Set.disjoint_left.mpr fun _ h => (hC6_open (Sum.inl j) (Sum.inr l) h).2).mono_right hB_sub)
        · exact Disjoint.union_left
            (disjoint_iUnion_left.mpr fun l => (Set.disjoint_left.mpr fun _ h => (hC6_open (Sum.inr j) (Sum.inl l) h).2).mono_right hB_sub)
            (disjoint_iUnion_left.mpr fun l => (Set.disjoint_left.mpr fun _ h => (hC6_open (Sum.inr j) (Sum.inr l) h).2).mono_right hB_sub) }
  have hH2_body_eq : H₂.bodyCarrier = S₄.toThickened.thickening ∪ ⋃ x, (S₅ x).toThickened.thickening := by
    apply Subset.antisymm
    · rintro y ((hy4 | hyA) | hyB)
      · exact Or.inl hy4
      · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
        exact Or.inr (mem_iUnion.mpr ⟨Sum.inl j, (hG5_body (Sum.inl j)) ▸ hj⟩)
      · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
        exact Or.inr (mem_iUnion.mpr ⟨Sum.inr j, (hG5_body (Sum.inr j)) ▸ hj⟩)
    · rintro y (hy4 | hy5)
      · exact Or.inl (Or.inl hy4)
      · rcases mem_iUnion.mp hy5 with ⟨j | j, hj⟩
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, by show y ∈ (G5 (Sum.inl j)).bodyCarrier; rw [hG5_body]; exact hj⟩))
        · exact Or.inr (mem_iUnion.mpr ⟨j, by show y ∈ (G5 (Sum.inr j)).bodyCarrier; rw [hG5_body]; exact hj⟩)
  -- Step 12: Certify `extBasisModel4D` Stage-2 collars, `04A2B2A` coverage, and `hBody_disj_Kr4`!
  choose η_col5 hηcol5_pos hηcol5_le hηcol5_eq using hS5_col
  let δ_A : Fin H₂.stage.toThickened.genus → ℝ := fun j => 4 * η_col5 (Sum.inl j)
  let δ_B : Fin H₂.stage.toThickened.genus → ℝ := fun j => 4 * η_col5 (Sum.inr j)
  have hGA_col : ∀ j (p : StandardHandle), 1 - δ_A j / 4 ≤ ‖(p.1 : Euc2)‖ →
      (H₂.childA j).stage.baseMap (handleToEuc4 p) =
        H₂.stage.torusMap j (extBasisModel4D false (collarLinMap Λ₅ (handleToEuc4 p))) := by
    intro j p hp
    have hp' : 1 - η_col5 (Sum.inl j) ≤ ‖(p.1 : Euc2)‖ := by dsimp [δ_A] at hp; linarith
    have hp_d : 1 - δ₅ / 4 ≤ ‖(p.1 : Euc2)‖ := by linarith [hηcol5_le (Sum.inl j)]
    have hp_e : 1 - η₅_min / 8 ≤ ‖(p.1 : Euc2)‖ := by dsimp [δ₅] at hp_d; linarith
    change (S₅ (Sum.inl j)).baseMap (handleToEuc4 p) = S₄.torusMap j _
    rw [hηcol5_eq (Sum.inl j) p hp', hCol5_germ (Sum.inl j) p hp_e, hOut4Chart_eq (out4 (Sum.inl j)), Function.comp_apply]
    have htor := hS4_torEq (j.cast hG₄) (extBasisModel4D false (collarLinMap Λ₅ (handleToEuc4 p)))
    rw [show (j.cast hG₄).cast hG₄.symm = j from Fin.ext rfl] at htor
    rw [htor]
    have hp_v0 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 0| ≤ 1 := by
      simpa [handleToEuc4, Real.norm_eq_abs] using (PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hp_v1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ 1 := by
      simpa [handleToEuc4, Real.norm_eq_abs] using (PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hEq_ext := p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hη₅u_pos (by linarith) hδ₅0 hδ₅_η hδ₅8
      hρtor4_pos hρtor4_le hΛ₅0 hΛ₅2 (by norm_num : |(1 : ℝ)| = 1) false
      (by simpa [handleToEuc4] using hp_d) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2) hp_v0 hp_v1
    dsimp only at hEq_ext
    rw [hEq_ext]; simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one]; rfl
  have hSB_col : ∀ j (p : StandardHandle), 1 - δ_B j / 4 ≤ ‖(p.1 : Euc2)‖ →
      (H₂.childB j).stage.baseMap (handleToEuc4 p) =
        H₂.stage.torusMap j (extBasisModel4D true (collarLinMap Λ₅ (handleToEuc4 p))) := by
    intro j p hp
    have hp' : 1 - η_col5 (Sum.inr j) ≤ ‖(p.1 : Euc2)‖ := by dsimp [δ_B] at hp; linarith
    have hp_d : 1 - δ₅ / 4 ≤ ‖(p.1 : Euc2)‖ := by linarith [hηcol5_le (Sum.inr j)]
    have hp_e : 1 - η₅_min / 8 ≤ ‖(p.1 : Euc2)‖ := by dsimp [δ₅] at hp_d; linarith
    change (S₅ (Sum.inr j)).baseMap (handleToEuc4 p) = S₄.torusMap j _
    rw [hηcol5_eq (Sum.inr j) p hp', hCol5_germ (Sum.inr j) p hp_e, hOut4Chart_eq (out4 (Sum.inr j)), Function.comp_apply]
    have htor := hS4_torEq (j.cast hG₄) (extBasisModel4D true (collarLinMap Λ₅ (handleToEuc4 p)))
    rw [show (j.cast hG₄).cast hG₄.symm = j from Fin.ext rfl] at htor
    rw [htor]
    have hp_v0 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 0| ≤ 1 := by
      simpa [handleToEuc4, Real.norm_eq_abs] using (PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hp_v1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ 1 := by
      simpa [handleToEuc4, Real.norm_eq_abs] using (PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hEq_ext := p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hη₅u_pos (by linarith) hδ₅0 hδ₅_η hδ₅8
      hρtor4_pos hρtor4_le hΛ₅0 hΛ₅2 (by norm_num : |(1 : ℝ)| = 1) true
      (by simpa [handleToEuc4] using hp_d) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2) hp_v0 hp_v1
    dsimp only at hEq_ext
    rw [hEq_ext]; simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one]; rfl
  -- Stage-4 & Stage-5 `04A2B2A` core-surface coverage!
  have hR4_cov : Φ '' r₄.support ⊆ S₄.toThickened.coreSurface ∪
      Φ '' (r₄.surface.attachingBoundary.chart '' ({z : ℂ | 1 - ρ_base4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) := by
    rw [hr₄_supp]
    exact p1bStep3_uniEng_oaiStage_covers_oaiImage r₄.surface hΦ_cd.continuousOn hΦ_inj hr₄_W
      he4_eq hsurf4_sub htube4_sub hη₄0 hη₄1 hη₄_sites hρ4_pos hρ4_eta4 (by linarith) (by norm_num)
      S₄ (TW := id) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun p hp => let ⟨u', hu', hEq⟩ := hS4_base p hp
        ⟨u', fun q hq => by simpa using hu' (e₄_raw.symm ⟨q, hq⟩), hEq⟩)
      (u04A2B2B_torusMap_to_hTor_desc S₄ r₄.surface e₄_raw hG₄ hρ4_pos hρ4_pi (by norm_num) hS4_torEq)
  have hR5_cov : ∀ x, Φ '' (r₅ (out4 x)).support ⊆ (S₅ x).toThickened.coreSurface ∪ S₄.toThickened.thickening := fun x => by
    rw [hr₅_supp (out4 x)]
    have hcov5 := p1bStep3_uniEng_extCollarStage_covers_oaiImage (r₅ (out4 x)).surface
      hΦ_cd.continuousOn hΦ_inj (hr₅_W (out4 x))
      (he5_eq (out4 x)) (hU5_sub (out4 x)) (ht5_sub (out4 x))
      hη₅u_pos hη₅u_1 (fun p hp => by linarith [hη₅_sites (out4 x) p hp, hη₅u_le (out4 x)])
      hδ₅0 hδ₅_η hρtor4_pos (by dsimp [ρ_tor4]; linarith [hρ4_eta5])
      (by dsimp [ρ_tor4]; have := h2ρ5_le (out4 x); linarith [hρ4_m5 (out4 x)]) hΛ₅0 hΛ₅2 (hsgn4 x) (S₅ x)
      hTW5_norm hTW5_snd (hb5_match x) (hS5_base x) (hS5_torDesc x)
    refine hcov5.trans (union_subset_union_right _ ?_)
    rintro _ ⟨_, ⟨⟨z, w⟩, ⟨⟨hlo, hhi⟩, hw⟩, rfl⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
    have hdist1 : dist z (radialDirection z).val = 1 - ‖z‖ := by
      rw [dist_eq_norm]
      have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
        rw [sub_smul, one_smul, scale_radialDirection]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]; ring
    have hg_eq : (r₅ (out4 x)).surface.attachingBoundary.chart (z, 0) = (r₄.outletCircle (out4 x)).chart (z, 0) :=
      hεg4_eq (out4 x) (z, 0) (Metric.mem_thickening_iff.mpr ⟨((radialDirection z).val, 0),
        attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
          rw [Prod.dist_eq, hdist1, dist_self, max_eq_left (by linarith)]
          dsimp [ρ_tor4] at hlo; linarith [hρ4_g4 (out4 x)]⟩)
    rw [hg_eq, hOut4Chart_eq (out4 x), Function.comp_apply]
    let j_x : Fin S₄.toThickened.genus := match x with | Sum.inl j => j | Sum.inr j => j
    have heq_site : (out4 x).1.1 = e₄ j_x := by rcases x with j | j <;> rfl
    rw [heq_site]
    have hmem := p1bStep3_uniEng_outlet_innerBand_mem_thinTorus (Close3AStageThinOf.refl S₄) j_x r₄.surface (e₄ j_x).1
      hρtor4_pos hρtor4_le (fun z' => by
        have h1 := hS4_torEq (j_x.cast hG₄) z'; rw [show (j_x.cast hG₄).cast hG₄.symm = j_x from Fin.ext rfl] at h1; exact h1)
      (out4 x).1.2 (by simpa [one_mul] using hlo) hhi
    rw [S₄.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j_x, hmem⟩)
  -- Check `hR5_cov` `ρ_tor4 < η₅_min / 32`! Wait: let's guarantee `ρ_base4 < η₅_min / 4` cleanly!
  -- Wait: above we used `linarith [hρ4_m5, ...]` — let's make sure `ρ_tor4 < η₅_min / 32` holds from `r_base_1`!
  -- `hBody_disj_Kr4`: `H₂.bodyCarrier \ range b_H2.map` avoids `Φ '' K_r4_outer`!
  have hBody_disj_Kr4 : Disjoint (H₂.bodyCarrier \ Set.range b_H2.map)
      (Φ '' (r₄.surface.attachingBoundary.chart '' ({z : ℂ | 1 - ρ_base4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)))) := by
    rw [Set.disjoint_left, hH2_body_eq]
    rintro y ⟨hyB, hynb⟩ ⟨_, ⟨⟨z, w⟩, ⟨⟨hlo, hhi⟩, hw⟩, rfl⟩, hEq⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz_pd : z ∈ r₄.surface.sites.puncturedDisk := by
      refine ⟨mem_closedUnitDisk_iff.mpr hhi, ?_⟩
      rw [HandleSites.puncturedPlane, r₄.surface.sites.remainingPlane_iff]
      intro sp hsp hmem
      have hinv : sp.inverse.parametrize z = (sp.radius⁻¹ : ℝ) • (z - sp.center) := by
        change (-(sp.radius⁻¹)) • sp.center + sp.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr sp.radius_pos.le),
        ← div_eq_inv_mul, div_lt_one sp.radius_pos] at hmem
      have h3 := norm_sub_norm_le z sp.center
      linarith [hη₄_sites sp hsp, sp.radius_pos, hρ4_eta4]
    have hsrc_z := htube4_sub (show (r₄.surface.sites.planeInclusion z, (0 : ℂ)) ∈ U_surf4 ×ˢ ball (0 : ℂ) ρ_tube4 from
      ⟨hsurf4_sub (r₄.surface.sites.plane_mem_surface hz_pd), mem_ball_self hρt4_pos⟩)
    rw [r₄.surface.attachingBoundary_eq] at hEq
    rcases hyB with hy4 | hy5
    · rw [S₄.thickening_eq] at hy4
      rcases hy4 with ⟨_, ⟨p, hp_pb, rfl⟩, hby⟩ | htor
      · obtain ⟨u', hu'_rad, hbase_eq⟩ := hS4_base p hp_pb
        let q := p1bStep3_polarCollarMap η₄ ρ_base4 1 (handleToEuc4 (u', p.2))
        have hq_w : ‖q.2‖ ≤ 2 * ρ_base4 :=
          fplus_polarCollarMap_snd_norm_le hρ4_pos (by norm_num) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
        have hq_pd : q.1 ∈ r₄.surface.sites.puncturedDisk := by
          have hu_le1 : ‖(u' : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u'.2
          by_cases hle : ‖(u' : Euc2)‖ ≤ 1 - η₄ / 2
          · have hq1 : q.1 = euc2ToComplex_A9 u'.1 := by
              dsimp [q]; rw [p1bStep3_polarCollarMap_eq_inner (by simpa [handleToEuc4] using hle)]; simp [handleToEuc4]
            rw [hq1]; refine ⟨mem_closedUnitDisk_iff.mpr (by rw [LinearIsometryEquiv.norm_map]; exact hu_le1), ?_⟩
            rw [HandleSites.puncturedPlane, r₄.surface.sites.remainingPlane_iff]
            intro sp hsp hmem
            have hinv : sp.inverse.parametrize (euc2ToComplex_A9 u'.1) = (sp.radius⁻¹ : ℝ) • (euc2ToComplex_A9 u'.1 - sp.center) := by
              change (-(sp.radius⁻¹)) • sp.center + sp.radius⁻¹ • euc2ToComplex_A9 u'.1 = _; rw [neg_smul, smul_sub]; abel
            rw [hinv, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr sp.radius_pos.le),
              ← div_eq_inv_mul, div_lt_one sp.radius_pos] at hmem
            have := hu'_rad (e₄_raw.symm ⟨sp, hsp⟩); simp at this; linarith
          · push Not at hle
            have hgt : 1 - η₄ / 2 < ‖(euc4ToEuc2Prod (handleToEuc4 (u', p.2))).1‖ := by simpa [handleToEuc4] using hle
            have hv1 : |(p.2 : Euc2) 1| ≤ 1 :=
              (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
            have hcos_ge : 1 / 2 ≤ Real.cos ((p.2 : Euc2) 1 / 8) := by
              have h1 := Real.one_sub_sq_div_two_le_cos (x := (p.2 : Euc2) 1 / 8)
              have hv2 : ((p.2 : Euc2) 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ((p.2 : Euc2) 1)]
              nlinarith
            have hcos_le : Real.cos ((p.2 : Euc2) 1 / 8) ≤ 1 := Real.cos_le_one _
            have hchi := p1bStep3_collarChi_mem_Icc η₄ ‖(u' : Euc2)‖
            have hprod_nn : 0 ≤ ρ_base4 * p1bStep3_collarChi η₄ ‖(u' : Euc2)‖ * Real.cos ((p.2 : Euc2) 1 / 8) :=
              mul_nonneg (mul_nonneg hρ4_pos.le hchi.1) (by linarith)
            have hprod_le : ρ_base4 * p1bStep3_collarChi η₄ ‖(u' : Euc2)‖ * Real.cos ((p.2 : Euc2) 1 / 8) ≤ ρ_base4 :=
              (mul_le_mul_of_nonneg_left hcos_le (mul_nonneg hρ4_pos.le hchi.1)).trans
                ((by rw [mul_one] : _ ≤ ρ_base4 * p1bStep3_collarChi η₄ ‖(u' : Euc2)‖).trans
                  (by nlinarith [hchi.2, hρ4_pos]))
            have hq1_n : ‖q.1‖ = ‖(u' : Euc2)‖ - ρ_base4 * p1bStep3_collarChi η₄ ‖(u' : Euc2)‖ * Real.cos ((p.2 : Euc2) 1 / 8) := by
              dsimp [q]; rw [p1bStep3_polarCollarMap_eq_outer hgt]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_radNorm2D]
              rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
                div_mul_cancel₀ _ (by linarith)]
            refine ⟨mem_closedUnitDisk_iff.mpr (by rw [hq1_n]; linarith), ?_⟩
            rw [HandleSites.puncturedPlane, r₄.surface.sites.remainingPlane_iff]
            intro sp hsp hmem
            have hinv : sp.inverse.parametrize q.1 = (sp.radius⁻¹ : ℝ) • (q.1 - sp.center) := by
              change (-(sp.radius⁻¹)) • sp.center + sp.radius⁻¹ • q.1 = _; rw [neg_smul, smul_sub]; abel
            rw [hinv, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr sp.radius_pos.le),
              ← div_eq_inv_mul, div_lt_one sp.radius_pos] at hmem
            have h3 := norm_sub_norm_le q.1 sp.center; rw [hq1_n] at h3
            linarith [hη₄_sites sp hsp, sp.radius_pos, hρ4_eta4]
        have hsrc_q := htube4_sub (show (r₄.surface.sites.planeInclusion q.1, q.2) ∈ U_surf4 ×ˢ ball (0 : ℂ) ρ_tube4 from
          ⟨hsurf4_sub (r₄.surface.sites.plane_mem_surface hq_pd), mem_ball_zero_iff.mpr (by linarith)⟩)
        have hch := hΦ_inj hsrc_q.2 hsrc_z.2 (hbase_eq.symm.trans (hby.trans hEq.symm))
        have hpair := e_r4.injOn hsrc_q.1 hsrc_z.1 (by rw [congrFun he4_eq, congrFun he4_eq]; exact hch)
        have hq2_0 : q.2 = 0 := congrArg Prod.snd hpair
        have hp2_0 : (p.2 : Euc2) = 0 := by
          by_contra hne
          exact fplus_polarCollarMap_snd_ne_zero hρ4_pos (by norm_num)
            (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2) (by simpa [handleToEuc4] using hne) hq2_0
        have hq1_eq_z : q.1 = z := (r₄.surface.sites.diffeoOn_planeInclusion.injOn
          (r₄.surface.sites.puncturedDisk_subset_chart hq_pd) (r₄.surface.sites.puncturedDisk_subset_chart hz_pd))
          (congrArg Prod.fst hpair)
        have hu'1 : ‖(u' : Euc2)‖ = 1 := by
          by_contra hne1
          have hlt1 : ‖(u' : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u'.2) hne1
          have hq1_lt : ‖q.1‖ < 1 - ρ_base4 := by
            by_cases hle : ‖(u' : Euc2)‖ ≤ 1 - η₄ / 8
            · by_cases hle2 : ‖(u' : Euc2)‖ ≤ 1 - η₄ / 2
              · have h1 : q.1 = euc2ToComplex_A9 u'.1 := by
                  dsimp [q]; rw [p1bStep3_polarCollarMap_eq_inner (by simpa [handleToEuc4] using hle2)]; simp [handleToEuc4]
                rw [h1, LinearIsometryEquiv.norm_map]; linarith [hρ4_eta4]
              · push Not at hle2
                have hgt2 : 1 - η₄ / 2 < ‖(euc4ToEuc2Prod (handleToEuc4 (u', p.2))).1‖ := by simpa [handleToEuc4] using hle2
                have hchi := p1bStep3_collarChi_mem_Icc η₄ ‖(u' : Euc2)‖
                dsimp [q]; rw [p1bStep3_polarCollarMap_eq_outer hgt2]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_radNorm2D, hp2_0, PiLp.zero_apply, zero_div, Real.cos_zero, mul_one]
                rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (div_nonneg (by nlinarith [hchi.1, hchi.2, hρ4_eta4]) (by linarith)), div_mul_cancel₀ _ (by linarith)]
                nlinarith [hchi.1, hρ4_eta4]
            · push Not at hle
              have hgt2 : 1 - η₄ / 2 < ‖(euc4ToEuc2Prod (handleToEuc4 (u', p.2))).1‖ := by simpa [handleToEuc4] using (by linarith : 1 - η₄ / 2 < ‖(u' : Euc2)‖)
              dsimp [q]; rw [p1bStep3_polarCollarMap_eq_outer hgt2]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_radNorm2D, p1bStep3_collarChi_one hη₄0 hle.le, hp2_0, PiLp.zero_apply, zero_div, Real.cos_zero, mul_one]
              rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (div_nonneg (by linarith [hρ4_eta4]) (by linarith)), div_mul_cancel₀ _ (by linarith)]
              linarith
          rw [hq1_eq_z] at hq1_lt; linarith
        exact hynb ⟨⟨(u', p.2), mem_sphere_zero_iff_norm.mpr hu'1⟩, by
          change Φ (r₄.surface.attachingBoundary.chart q) = y
          rw [r₄.surface.attachingBoundary_eq]; exact hbase_eq.symm.trans hby⟩
      · rcases mem_iUnion.mp htor with ⟨j, zt, hzt, hzy⟩
        obtain ⟨s_t, t, ht_pt, hw_le, htor_eq⟩ :=
          u04A2B2B_torusMap_to_hTor_desc S₄ r₄.surface e₄_raw hG₄ hρ4_pos hρ4_pi (by norm_num) hS4_torEq j zt hzt
        let wt : ℂ := ⟨(ρ_base4 / 8) * (torusThickInvV zt) 0, 1 * ((ρ_base4 / 8) * (torusThickInvV zt) 1)⟩
        have hsrc_t := htube4_sub (show (r₄.surface.sites.torusInclusion s_t.1 t, wt) ∈ U_surf4 ×ˢ ball (0 : ℂ) ρ_tube4 from
          ⟨hsurf4_sub (r₄.surface.sites.torus_mem_surface s_t.2 t ht_pt), mem_ball_zero_iff.mpr (by dsimp only [wt]; linarith)⟩)
        have hch := hΦ_inj hsrc_t.2 hsrc_z.2 (htor_eq.symm.trans (hzy.trans hEq.symm))
        have hpair := e_r4.injOn hsrc_t.1 hsrc_z.1 (by rw [congrFun he4_eq, congrFun he4_eq]; exact hch)
        obtain ⟨x, hx_u, hx_b, _⟩ := r₄.surface.sites.exists_circle_coordinates s_t.2 hz_pd.2 ht_pt (congrArg Prod.fst hpair).symm
        have h1 : ‖z‖ ≤ ‖s_t.1.center‖ + s_t.1.radius := by
          rw [hx_b, ScaledDisk.parametrize]
          calc ‖s_t.1.center + s_t.1.radius • x‖ ≤ ‖s_t.1.center‖ + ‖s_t.1.radius • x‖ := norm_add_le _ _
            _ = ‖s_t.1.center‖ + s_t.1.radius := by rw [norm_smul, Real.norm_of_nonneg s_t.1.radius_pos.le, mem_unitCircleSet.mp hx_u, mul_one]
        linarith [hη₄_sites s_t.1 s_t.2, s_t.1.radius_pos, hρ4_eta4]
    · rcases mem_iUnion.mp hy5 with ⟨x, hx⟩
      rcases hS5_twoZone x y hx with ⟨z5, hz5, hEq5⟩ | ⟨p5, hp5, hEq5⟩
      · have hz5_box : z5 ∈ (r₅ (out4 x)).surface.chart '' (((r₅ (out4 x)).surface.sites.planeInclusion ''
              ((r₅ (out4 x)).surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η₅_min / 8)) ∪
              ⋃ p ∈ (r₅ (out4 x)).surface.sites.sites, (r₅ (out4 x)).surface.sites.torusInclusion p '' puncturedTorus) ×ˢ
              closedBall (0 : ℂ) (2 * ρ_in5 (out4 x))) := by
          rcases hz5 with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          exact ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by
            have hwn := mem_closedBall_zero_iff.mp hw; dsimp [ρ_tor4] at hwn; linarith [hρ4_in5 (out4 x)])⟩, rfl⟩
        have hEqW := hΦ_inj hsrc_z.2 (hUbox4_W (hUc4_sub (out4 x) (hρin5_sub (out4 x) hz5_box))) (hEq.trans hEq5.symm)
        exact Set.disjoint_left.mp (hUc4_disj_r4 (out4 x)) (hρin5_sub (out4 x) hz5_box)
          (hEqW ▸ hr₄_supp ▸ ⟨r₄.surface.sites.planeInclusion z, r₄.surface.sites.plane_mem_surface hz_pd, rfl⟩)
      · obtain ⟨hg5, ht5, _, ht4_5, _, hpos5, hneg5, _⟩ := hCol5_props x p5 hp5
        have hsrc_5 := htube4_sub (show (r₄.surface.sites.torusInclusion (out4 x).1.1.1 _, _) ∈ U_surf4 ×ˢ ball (0 : ℂ) ρ_tube4 from
          ⟨hsurf4_sub (r₄.surface.sites.torus_mem_surface (out4 x).1.1.2 _ ht5),
            mem_ball_zero_iff.mpr ht4_5⟩)
        rw [hg5] at hEq5
        have hch := hΦ_inj hsrc_5.2 hsrc_z.2 (hEq5.symm.trans hEq.symm)
        have hpair := e_r4.injOn hsrc_5.1 hsrc_z.1 (by rw [congrFun he4_eq, congrFun he4_eq]; exact hch)
        have hw0' : ((out4 x).1.2.outletCoordinates
            (p1bStep3A_extPolarCollarMap η₅_min δ₅ ρ_tor4 Λ₅ (sgn4 x) (TW₅ (handleToEuc4 p5)))).2 = 0 := congrArg Prod.snd hpair
        cases hf : (out4 x).1.2
        · have := hpos5 hf; rw [hw0'] at this; simp at this
        · have := hneg5 hf; rw [hw0'] at this; simp at this
  -- Package `UniEngH2OldLiftData`!
  refine ⟨{
    ρ_base4 := ρ_base4
    hρ4_pos := hρ4_pos
    hρ4_pi := by dsimp [ρ_tor5, ρ_tor4] at hρtor5_le; linarith
    b_H2 := b_H2
    H₂ := H₂
    e₄ := e₄
    out4 := out4
    hout4_inl := fun _ => rfl
    hout4_inr := fun _ => rfl
    e₅A := fun j => e₅ (Sum.inl j)
    e₅B := fun j => e₅ (Sum.inr j)
    δ_A := δ_A
    Λ_A := fun _ => Λ₅
    δ_B := δ_B
    Λ_B := fun _ => Λ₅
    hA_bds := fun j => ⟨by dsimp [δ_A]; have := hηcol5_pos (Sum.inl j); positivity,
      by dsimp [δ_A]; linarith [hηcol5_le (Sum.inl j)], hΛ₅0, hΛ₅2⟩
    hB_bds := fun j => ⟨by dsimp [δ_B]; have := hηcol5_pos (Sum.inr j); positivity,
      by dsimp [δ_B]; linarith [hηcol5_le (Sum.inr j)], hΛ₅0, hΛ₅2⟩
    hGA_col := hGA_col
    hSB_col := hSB_col
    hS5A_torEq := fun j l z => by
      have h1 := hS5_torEq (Sum.inl j) (l.cast (hG₅ (Sum.inl j))) z
      rw [show (l.cast (hG₅ (Sum.inl j))).cast (hG₅ (Sum.inl j)).symm = l from Fin.ext rfl] at h1
      have hdiv : ρ_base4 / 8 / 8 = ρ_base4 / 64 := by ring
      simpa [e₅, ρ_tor4, sgn4, hdiv] using h1
    hS5B_torEq := fun j l z => by
      have h1 := hS5_torEq (Sum.inr j) (l.cast (hG₅ (Sum.inr j))) z
      rw [show (l.cast (hG₅ (Sum.inr j))).cast (hG₅ (Sum.inr j)).symm = l from Fin.ext rfl] at h1
      have hdiv : ρ_base4 / 8 / 8 = ρ_base4 / 64 := by ring
      simpa [e₅, ρ_tor4, sgn4, hdiv] using h1
    hBody_Vroom := hH2_body_eq ▸ union_subset hS4_in_Vroom (iUnion_subset hS5_in_Vroom)
    hBody_disj_Zcar := hH2_body_eq ▸ Disjoint.union_left hS4_disj_Zcar (disjoint_iUnion_left.mpr hS5_disj_Zcar)
    hCaps_Vroom := by
      rintro y (hA | hB)
      · rcases mem_iUnion.mp hA with ⟨j, hL | hR⟩
        · rcases mem_iUnion.mp hL with ⟨l, hl⟩
          rcases (hC6_open (Sum.inl j) (Sum.inl l) hl).1 with ⟨z, hz, rfl⟩
          exact (hUc4_sub _ hz).2.1
        · rcases mem_iUnion.mp hR with ⟨l, hl⟩
          rcases (hC6_open (Sum.inl j) (Sum.inr l) hl).1 with ⟨z, hz, rfl⟩
          exact (hUc4_sub _ hz).2.1
      · rcases mem_iUnion.mp hB with ⟨j, hL | hR⟩
        · rcases mem_iUnion.mp hL with ⟨l, hl⟩
          rcases (hC6_open (Sum.inr j) (Sum.inl l) hl).1 with ⟨z, hz, rfl⟩
          exact (hUc4_sub _ hz).2.1
        · rcases mem_iUnion.mp hR with ⟨l, hl⟩
          rcases (hC6_open (Sum.inr j) (Sum.inr l) hl).1 with ⟨z, hz, rfl⟩
          exact (hUc4_sub _ hz).2.1
    hCaps_disj_r4 := by
      have hUc4_disj_img : ∀ x, Disjoint (Φ '' U_c4 (out4 x)) (Φ '' r₄.support) := fun x =>
        Set.disjoint_left.mpr fun _ ⟨z1, hz1, hEq1⟩ ⟨z2, hz2, hEq2⟩ =>
          Set.disjoint_left.mp (hUc4_disj_r4 (out4 x)) hz1
            (hΦ_inj (hr₄_W (hr₄_supp ▸ hz2)) (hUbox4_W (hUc4_sub (out4 x) hz1)) (hEq2.trans hEq1.symm) ▸ hz2)
      refine Disjoint.union_left
        (disjoint_iUnion_left.mpr fun j => Disjoint.union_left
          (disjoint_iUnion_left.mpr fun l => (hUc4_disj_img (Sum.inl j)).mono_left ((hC6_open (Sum.inl j) (Sum.inl l)).trans sdiff_subset))
          (disjoint_iUnion_left.mpr fun l => (hUc4_disj_img (Sum.inl j)).mono_left ((hC6_open (Sum.inl j) (Sum.inr l)).trans sdiff_subset)))
        (disjoint_iUnion_left.mpr fun j => Disjoint.union_left
          (disjoint_iUnion_left.mpr fun l => (hUc4_disj_img (Sum.inr j)).mono_left ((hC6_open (Sum.inr j) (Sum.inl l)).trans sdiff_subset))
          (disjoint_iUnion_left.mpr fun l => (hUc4_disj_img (Sum.inr j)).mono_left ((hC6_open (Sum.inr j) (Sum.inr l)).trans sdiff_subset)))
    hCaps_disj_Zbody := fun q => by
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hZ
      by_cases hp : ‖(p.1 : Euc2)‖ < 1
      · have hmem : (uniEngH2LeafCap H₂ q).disc.framing p ∈ ⋃ x, Φ '' U_c4 (out4 x) := by
          rcases q with ⟨j, l | l⟩ | ⟨j, l | l⟩
          · exact mem_iUnion.mpr ⟨Sum.inl j, (hC6_open (Sum.inl j) (Sum.inl l) ⟨p, mem_ball_zero_iff.mpr hp, rfl⟩).1⟩
          · exact mem_iUnion.mpr ⟨Sum.inl j, (hC6_open (Sum.inl j) (Sum.inr l) ⟨p, mem_ball_zero_iff.mpr hp, rfl⟩).1⟩
          · exact mem_iUnion.mpr ⟨Sum.inr j, (hC6_open (Sum.inr j) (Sum.inl l) ⟨p, mem_ball_zero_iff.mpr hp, rfl⟩).1⟩
          · exact mem_iUnion.mpr ⟨Sum.inr j, (hC6_open (Sum.inr j) (Sum.inr l) ⟨p, mem_ball_zero_iff.mpr hp, rfl⟩).1⟩
        rcases mem_iUnion.mp hmem with ⟨x, z, hz, hEq⟩
        exact (hUc4_sub (out4 x) hz).2.2 (hEq ▸ hZ)
      · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
        have hb := (uniEngH2LeafCap H₂ q).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
        have hyB : (uniEngH2LeafCap H₂ q).disc.framing p ∈ H₂.bodyCarrier :=
          uniEngH2LeafBdy_sub_bodyCarrier H₂ q ⟨_, hb.symm⟩
        exact Set.disjoint_left.mp (hH2_body_eq ▸ Disjoint.union_left hS4_disj_Zcar (disjoint_iUnion_left.mpr hS5_disj_Zcar))
          hyB (hZbody_sub_Zcar hZ)
    hCaps_self_tr := fun q => by
      rcases q with ⟨j, l | l⟩ | ⟨j, l | l⟩
      · exact hC6_tr (Sum.inl j) (Sum.inl l)
      · exact hC6_tr (Sum.inl j) (Sum.inr l)
      · exact hC6_tr (Sum.inr j) (Sum.inl l)
      · exact hC6_tr (Sum.inr j) (Sum.inr l)
    hR4_cov := hR4_cov
    hR5A_cov := fun j => hR5_cov (Sum.inl j)
    hR5B_cov := fun j => hR5_cov (Sum.inr j)
    hBody_disj_Kr4 := hBody_disj_Kr4
    hKr4_cpt := by
      have hAnn_cpt : IsCompact ({z : ℂ | 1 - ρ_base4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)) :=
        (isCompact_closedUnitDisk.of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
          fun _ h => mem_closedUnitDisk_iff.mpr h.2).prod isCompact_singleton
      have hAnn_pd : ∀ z : ℂ, 1 - ρ_base4 ≤ ‖z‖ → ‖z‖ ≤ 1 → z ∈ r₄.surface.sites.puncturedDisk := fun z hlo hhi => by
        refine ⟨mem_closedUnitDisk_iff.mpr hhi, ?_⟩
        rw [HandleSites.puncturedPlane, r₄.surface.sites.remainingPlane_iff]
        intro sp hsp hmem
        have hinv : sp.inverse.parametrize z = (sp.radius⁻¹ : ℝ) • (z - sp.center) := by
          change (-(sp.radius⁻¹)) • sp.center + sp.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
        rw [hinv, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr sp.radius_pos.le),
          ← div_eq_inv_mul, div_lt_one sp.radius_pos] at hmem
        have h3 := norm_sub_norm_le z sp.center
        linarith [hη₄_sites sp hsp, sp.radius_pos, hρ4_eta4]
      have hAnn_chart_cpt : IsCompact (r₄.surface.attachingBoundary.chart '' ({z : ℂ | 1 - ρ_base4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) := by
        have hcont : ContinuousOn r₄.surface.attachingBoundary.chart ({z : ℂ | 1 - ρ_base4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
          have heq_on : Set.EqOn r₄.surface.attachingBoundary.chart
              (fun p : complexTwoSpace => r₄.surface.chart (r₄.surface.sites.planeInclusion p.1, p.2))
              ({z : ℂ | 1 - ρ_base4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)) := fun p _ => by
            rw [r₄.surface.attachingBoundary_eq]; rfl
          refine ContinuousOn.congr ?_ heq_on
          refine (he4_eq ▸ e_r4.continuousOn).comp
            ((r₄.surface.sites.diffeoOn_planeInclusion.cont.comp continuousOn_fst
              fun (p : complexTwoSpace) (hp : p ∈ ({z : ℂ | 1 - ρ_base4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) =>
                r₄.surface.sites.puncturedDisk_subset_chart (hAnn_pd p.1 hp.1.1 hp.1.2)).prodMk continuousOn_snd)
            fun p hp => (htube4_sub ⟨hsurf4_sub (r₄.surface.sites.plane_mem_surface (hAnn_pd p.1 hp.1.1 hp.1.2)),
              by rw [show p.2 = 0 from hp.2]; exact mem_ball_self hρt4_pos⟩).1
        exact hAnn_cpt.image_of_continuousOn hcont
      refine hAnn_chart_cpt.image_of_continuousOn (hΦ_cd.continuousOn.mono ?_)
      rintro _ ⟨⟨z, w⟩, ⟨⟨hlo, hhi⟩, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      rw [r₄.surface.attachingBoundary_eq]
      exact hr₄_W ⟨r₄.surface.sites.planeInclusion z, r₄.surface.sites.plane_mem_surface (hAnn_pd z hlo hhi), rfl⟩
    hKr4_sub := by
      rintro _ ⟨⟨z, w⟩, ⟨⟨hlo, hhi⟩, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hz_pd : z ∈ r₄.surface.sites.puncturedDisk := by
        refine ⟨mem_closedUnitDisk_iff.mpr hhi, ?_⟩
        rw [HandleSites.puncturedPlane, r₄.surface.sites.remainingPlane_iff]
        intro sp hsp hmem
        have hinv : sp.inverse.parametrize z = (sp.radius⁻¹ : ℝ) • (z - sp.center) := by
          change (-(sp.radius⁻¹)) • sp.center + sp.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
        rw [hinv, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr sp.radius_pos.le),
          ← div_eq_inv_mul, div_lt_one sp.radius_pos] at hmem
        have h3 := norm_sub_norm_le z sp.center
        linarith [hη₄_sites sp hsp, sp.radius_pos, hρ4_eta4]
      rw [r₄.surface.attachingBoundary_eq, hr₄_supp]
      exact ⟨r₄.surface.sites.planeInclusion z, r₄.surface.sites.plane_mem_surface hz_pd, rfl⟩
    hAnn_dif := fun i₄ i₅ => (hAnn5_dif i₄ i₅).mono fun ⟨z, w⟩ ⟨⟨hlo, hhi⟩, hw⟩ => ⟨⟨by linarith [hρ4_ann i₄ i₅], hhi⟩, hw⟩
    hAnn_W := fun i₄ i₅ => (image_mono fun ⟨z, w⟩ ⟨⟨hlo, hhi⟩, hw⟩ => ⟨⟨by linarith [hρ4_ann i₄ i₅], hhi⟩, hw⟩).trans (hAnn5_W i₄ i₅)
    hAnn_Upriv := fun i₄ i₅ => (image_mono fun ⟨z, w⟩ ⟨⟨hlo, hlt⟩, hw⟩ => ⟨⟨by linarith [hρ4_ann i₄ i₅], hlt⟩, hw⟩).trans (hAnn5_Upriv i₄ i₅) }⟩

end LiftH2Old

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniEng_contract_pair_disjoint_pushOff
#print axioms Poincare4DModern.Core.p1bStep3_uniEng_lift_H2_old_with_stage5_extCollar
