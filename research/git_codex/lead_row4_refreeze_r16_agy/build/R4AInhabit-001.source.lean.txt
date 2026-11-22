import R4AAssembly
import B7Theorem42ActualPlacement
import B7APinnedUnary
import B7BExactGraftBoundary
import B7ABlockInclusionSmooth

/-!
# LEAD-R16-AGY-ROW4-REFREEZE, module 3: inhabitation, non-vacuity, and resolution of refutations

1. Unconditional proof of repaired `R2.subTowerTarget` from `B7A.topologicalSubTower`, retaining
   block-interior smoothness as a separate proved fact (D1), and showing Refutation #1
   (`B7A.not_nonempty_subTower_unaryCanonicalTower`) no longer applies.
2. Inhabitation of repaired `R2.Graft` (with `AgreesUpTo 2`) by
   `B7Theorem42Actual.placementOfCollars` / `actualPlacement` for the actual `P`, `J`, `C`,
   naming EVERY remaining open hypothesis (`theorem41Strong` and
   `actualPlacementSmoothHypothesis`), together with a concrete pinned stage-3 host `unaryTower3`
   bearing an actual depth-zero seam collar where Refutation #2 (`not_nonempty_graft_of_root_seam`)
   kills frozen `Row4Design.Graft` while `R2.Graft` is inhabited.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.Row4Design.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open PlacementContractR3
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open Poincare4D.Row4Design (Reembedding rootPortOf branchSet)

/-! ## T3.1: Repaired B7a (`subTowerTarget`) holds unconditionally -/

/-- Convert a `Row4Design.TopologicalSubTower` to a repaired `R2.SubTower`. -/
def ofTopologicalSubTower {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m+1)}
    {a : PortIndex Q 0} (P : Row4Design.TopologicalSubTower G a) : SubTower G a where
  tree := P.tree
  tower := P.tower
  pin := P.pin
  into := P.into
  embedding := P.embedding
  range_eq := P.range_eq
  spine_eq := P.spine_eq
  root_eq := P.root_eq

/-- The actual topological sub-tower above root port `a`. -/
def actualSubTower (Q : LevelTree) (m : ℕ) (G : GeometricTower Q (m+1))
    (pin : BlockPin G) (a : PortIndex Q 0) : SubTower G a :=
  ofTopologicalSubTower (B7A.topologicalSubTower Q m G pin a)

/-- **B7a (R2) holds unconditionally**: ZERO hypotheses remain. -/
theorem subTowerTarget_holds : subTowerTarget :=
  fun Q m G pin a => ⟨actualSubTower Q m G pin a⟩

/-- Block-interior smoothness of `actualSubTower` stays as a separate proved fact (D1). -/
theorem actualSubTower_block_interior_smooth (Q : LevelTree) (m : ℕ)
    (G : GeometricTower Q (m+1)) (pin : BlockPin G) (a : PortIndex Q 0)
    (d : ℕ) (hd : d ≤ m) (v : Vertex (actualSubTower Q m G pin a).tree d)
    (i : Option (FiniteKinkPorts.Label ((actualSubTower Q m G pin a).tree.kinkCount d v)))
    (p : GlobalSelfPlumbing.Ambient) (hp : p ∈ ThreeStageSmoothAtlas.blockSrc i) :
    letI := (actualSubTower Q m G pin a).tower.smoothStage.charts
    letI := G.smoothStage.charts
    let x := blockIn (actualSubTower Q m G pin a).tree m d hd v
      (ThreeStageSmoothAtlas.blockMap ((actualSubTower Q m G pin a).tree.sign d v) i ⟨p, hp⟩).val
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (actualSubTower Q m G pin a).into x ∧
      Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (actualSubTower Q m G pin a).into x) :=
  B7A.into_block_interior_smooth Q a m G (actualSubTower Q m G pin a).tower.smoothStage d hd v i p hp

/-- Non-vacuity and resolution of Refutation #1: on the exact pinned unary tower where frozen
`Row4Design.SubTower` is empty, repaired `R2.SubTower` is unconditionally inhabited. -/
theorem refutation1_resolved :
    ¬ Nonempty (Row4Design.SubTower (m := 0) B7A.unaryCanonicalTower
        (B7A.seamRootPort SmoothStageLead.unarySeam)) ∧
    Nonempty (SubTower (m := 0) B7A.unaryCanonicalTower
        (B7A.seamRootPort SmoothStageLead.unarySeam)) :=
  ⟨B7A.not_nonempty_subTower_unaryCanonicalTower,
    subTowerTarget_holds SmoothStageLead.unaryTree 0 B7A.unaryCanonicalTower
      B7A.unaryCanonicalTower_blockPin (B7A.seamRootPort SmoothStageLead.unarySeam)⟩

/-- Row 4 reduced to the 13 remaining leaves (with repaired B7a already discharged). -/
theorem row4_of_remaining_leaves
    (hA9 : a9Target) (hB4a : lemma31MovesTarget) (hB4b : geometricDualNegligibleTarget)
    (hB5 : towerNeighbourhoodTarget) (hB7b : graftTarget)
    (hB7c : graftPi1Target) (hB8a : restrictTowerTarget) (hB8s : embeddedShadowStrong)
    (hB8c : collarCorrectionTarget) (hB8 : collarChainStepTarget) (hB9 : triangularStageTarget)
    (hB10 : addendumFiveTarget) (hB10' : addendumSevenTarget) :
    Thm51Rows34.R2.theorem41Target ∧ Thm51Rows34.R2.theorem42Target ∧
      Thm51Rows34.R2.theorem43Target ∧ Thm51Rows34.R2.theorem44Target ∧
      Thm51Rows34.R2.embeddedShadowTarget ∧ Thm51Rows34.R2.cleanCollarTarget :=
  row4_of_leaves hA9 hB4a hB4b hB5 subTowerTarget_holds hB7b hB7c hB8a hB8s hB8c hB8 hB9 hB10 hB10'

/-! ## T3.2: Repaired `Graft` inhabited by `B7Theorem42Actual.actualPlacement` -/

/-- The actual three-stage branches `P` for a four-stage host tower `G`. -/
def actualP {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
    (a : PortIndex Q 0) : SubTower (m := 2) G a :=
  ofTopologicalSubTower (Row4Design.theorem42Branches G pin a)

/-- The actual branchwise Theorem 4.1 child reembeddings `J` (open hypothesis `h41`). -/
def actualJ (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
    (a : PortIndex Q 0) : Reembedding (actualP G pin a).tower 2 :=
  (Row4Design.theorem42ChildReembeddings h41 G pin).J a

/-- **Named remaining open hypothesis for smooth grafting**: relative smooth rounding of the
pasted topological internal tower produced by `B7Theorem42Actual.placementOfCollars`. -/
def actualPlacementSmoothHypothesis (h41 : theorem41Strong) {Q : LevelTree}
    (G : GeometricTower Q 3) (pin : BlockPin G) (K : B7Theorem42Actual.Collars Q) : Prop :=
  (B7Theorem42Actual.placementOfCollars h41 G pin K).I.IsSmooth
    G.smoothStage (B7GraftSource.theorem42Tower h41 G pin).smoothStage

private structure BranchCollarData {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
    {B : SmoothStageLead.StageBase Q 3} {s : SmoothStageLead.SeamIndex Q 3}
    {a : PortIndex Q 0} (C : SmoothStageLead.SeamCollar B s)
    (hs : s.d = 0) (ha : B7BBranch.seamPort s = a)
    (J : Reembedding (actualP G pin a).tower 2)
    (agree : J.AgreesUpTo 1 (by decide) (by decide))
    (lam : ℝ) (hpos : 0 < lam) (hlt : lam < 1) where
  collar : C(Stage (actualP G pin a).tree 2,Stage Q 3)
  embedding : IsEmbedding collar
  range_sub : range collar ⊆ range (actualP G pin a).into
  spine : ∀ (j : Fin 3) (x : Stage (actualP G pin a).tree 2),
    x ∈ lowerSpine (actualP G pin a).tower.spines j → collar x = (actualP G pin a).into x
  avoids_boundary : Disjoint (collar '' range J.into.into) (physicalBoundary Q 3)
  image_eq : collar '' range J.into.into =
    range (B7BBranch.adjustChild G pin C hs ha J agree lam hpos hlt).map

private def branchCollarData {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
    {B : SmoothStageLead.StageBase Q 3} {s : SmoothStageLead.SeamIndex Q 3}
    {a : PortIndex Q 0} (C : SmoothStageLead.SeamCollar B s)
    (hs : s.d = 0) (ha : B7BBranch.seamPort s = a)
    (J : Reembedding (actualP G pin a).tower 2)
    (agree : J.AgreesUpTo 1 (by decide) (by decide))
    (lam : ℝ) (hpos : 0 < lam) (hlt : lam < 1) :
    BranchCollarData G pin C hs ha J agree lam hpos hlt := by
  subst a
  let a := B7BBranch.seamPort s
  let H := B7A.exists_strip_protects_branch_spines G pin C hs
  let h := H.choose
  let hh := H.choose_spec.choose
  let hhε := H.choose_spec.choose_spec.choose
  have hprotect := H.choose_spec.choose_spec.choose_spec
  let col := B7BBranch.canonical C hh hhε hpos hlt hs
  refine {
    collar := col
    embedding := B7BBranch.isEmbedding_canonical C hh hhε hpos hlt hs
    range_sub := ?_
    spine := ?_
    avoids_boundary := ?_
    image_eq := (range_comp col J.into.into).symm
  }
  · rintro _ ⟨x,rfl⟩
    rw [(actualP G pin a).range_eq]
    let z : branchSet Q 2 a := ⟨B7A.into Q a 2 x, by rw [← B7A.into_range]; exact mem_range_self x⟩
    exact (B7BBranch.pasted C hh hhε hpos hlt hs z).property
  · intro j x hx
    have hhost : B7A.into Q a 2 x ∈ range (B7A.into Q a 2) ∩ lowerSpine G.spines ⟨j.val+1,by omega⟩ := by
      have heq := (actualP G pin a).spine_eq j
      change B7A.into Q a 2 '' lowerSpine (actualP G pin a).tower.spines j =
        range (B7A.into Q a 2) ∩ lowerSpine G.spines ⟨j.val+1,by omega⟩ at heq
      rw [← heq]
      exact mem_image_of_mem (B7A.into Q a 2) hx
    by_cases hstrip : B7A.into Q a 2 x ∈ B7BBranch.closedStripImage C h
    · obtain ⟨q,hq,he⟩ := hstrip
      have hk : B7A.into Q a 2 x ∈ B7BBranch.closedStripImage C h := ⟨q,hq,he⟩
      have hz := (hprotect j q hq (he.symm ▸ hhost)).2 lam hpos hlt
      let z : branchSet Q 2 a := ⟨B7A.into Q a 2 x, (B7A.into_range Q a 2) ▸ mem_range_self x⟩
      have heq : (⟨z.val,hk⟩ : ↑(B7BBranch.closedStripImage C h)) = ⟨C.Γ q,q,hq,rfl⟩ :=
        Subtype.ext he.symm
      change (B7BBranch.pasted C hh hhε hpos hlt hs z).val = z.val
      calc
        _ = SmoothStageLead.SeamCompression.compressionMap C hh hhε hpos hlt ⟨z.val,hk⟩ :=
          B7BBranch.pasted_on_strip C hh hhε hpos hlt hs z hk
        _ = C.Γ q := (congrArg _ heq).trans hz
        _ = z.val := he
    · exact B7BBranch.canonical_off_strip C hh hhε hpos hlt hs x hstrip
  · change Disjoint (col '' range J.into.into) (physicalBoundary Q 3)
    rw [← range_comp col J.into.into]
    exact B7BBranch.compressedReembedding_disjoint_boundary C hh hhε hpos hlt hs J

/-- The repaired `R2.Graft` inhabited by `B7Theorem42Actual.placementOfCollars` for any host collar
family `K : Collars Q` (supplying the actual depth-zero seam collars `C := K.seam s`).
Remaining open hypotheses: `h41 : theorem41Strong` and `hsmooth : actualPlacementSmoothHypothesis`. -/
def actualGraftOfCollars (h41 : theorem41Strong) {Q : LevelTree}
    (G : GeometricTower Q 3) (pin : BlockPin G) (K : B7Theorem42Actual.Collars Q)
    (hsmooth : actualPlacementSmoothHypothesis h41 G pin K) :
    Graft G (actualP G pin) (actualJ h41 G pin) :=
  let D := Row4Design.theorem42ChildReembeddings h41 G pin
  let B a := branchCollarData G pin (K.seam (B7BBranch.theorem42RootSeam Q a)) rfl
    (B7BBranch.seamPort_theorem42RootSeam Q a) (D.J a) (D.agrees a)
    (B7Theorem42Actual.half Q a) (B7Theorem42Actual.half_pos Q a) (B7Theorem42Actual.half_lt_one Q a)
  { whole := {
      tree := B7GraftSource.theorem42Tree h41 G pin
      tower := B7GraftSource.theorem42Tower h41 G pin
      pin := (B7Theorem42Actual.placementOfCollars h41 G pin K).sourcePin
      into := (B7Theorem42Actual.placementOfCollars h41 G pin K).I
      smooth := hsmooth }
    collar := fun a => (B a).collar
    collar_embedding := fun a => (B a).embedding
    collar_range_sub := fun a => (B a).range_sub
    collar_spine := fun a => (B a).spine
    collar_avoids_boundary := fun a => (B a).avoids_boundary
    upper_eq := by
      refine (B7Theorem42Actual.placementOfCollars h41 G pin K).upper_image.trans ?_
      exact iUnion_congr fun a => (B a).image_eq.symm }

theorem actualGraftOfCollars_agrees (h41 : theorem41Strong) {Q : LevelTree}
    (G : GeometricTower Q 3) (pin : BlockPin G) (K : B7Theorem42Actual.Collars Q)
    (hsmooth : actualPlacementSmoothHypothesis h41 G pin K) :
    (actualGraftOfCollars h41 G pin K hsmooth).whole.AgreesUpTo 2 (by norm_num) (by norm_num) :=
  fun i hi => (B7Theorem42Actual.placementOfCollars h41 G pin K).agreement i hi

/-- Specialization to the certified host collars `K = B7Theorem42Actual.certifiedCollars Q`
(`B7Theorem42Actual.actualPlacement`). -/
def actualGraft (h41 : theorem41Strong) {Q : LevelTree}
    (G : GeometricTower Q 3) (pin : BlockPin G)
    (hsmooth : actualPlacementSmoothHypothesis h41 G pin (B7Theorem42Actual.certifiedCollars Q)) :
    Graft G (actualP G pin) (actualJ h41 G pin) :=
  actualGraftOfCollars h41 G pin (B7Theorem42Actual.certifiedCollars Q) hsmooth

theorem actualGraft_agrees (h41 : theorem41Strong) {Q : LevelTree}
    (G : GeometricTower Q 3) (pin : BlockPin G)
    (hsmooth : actualPlacementSmoothHypothesis h41 G pin (B7Theorem42Actual.certifiedCollars Q)) :
    (actualGraft h41 G pin hsmooth).whole.AgreesUpTo 2 (by norm_num) (by norm_num) :=
  actualGraftOfCollars_agrees h41 G pin (B7Theorem42Actual.certifiedCollars Q) hsmooth

/-! ## T3.3: Concrete stage-3 non-vacuity and resolution of Refutation #2 -/

/-- A concrete, calibrated, pinned four-stage unary tower (proving non-vacuity of the host). -/
def unaryTower3 : GeometricTower SmoothStageLead.unaryTree 3 where
  nonterminal _ _ := Nat.zero_lt_one
  calibration := PlacementContractR3.correctedCalibration
  spines := SpinesR3Assembly.finiteSpines SmoothStageLead.unaryTree 3
  smoothStage := Classical.choice (ParentCollarLead.smoothStageTarget_holds_nov18 SmoothStageLead.unaryTree 3)

theorem unaryTower3_blockPin : BlockPin unaryTower3 :=
  fun d v => SpinesR3Assembly.finiteSpines_block SmoothStageLead.unaryTree 3 d v

/-- A genuine depth-zero root port and certified seam collar on `unaryTower3`. -/
def unaryRootPort : PortIndex SmoothStageLead.unaryTree 0 :=
  ⟨rootVertex SmoothStageLead.unaryTree, ⟨0, Nat.zero_lt_one⟩⟩

def unaryRootSeam : SmoothStageLead.SeamIndex SmoothStageLead.unaryTree 3 :=
  B7BBranch.theorem42RootSeam SmoothStageLead.unaryTree unaryRootPort

def unaryRootCollar :
    SmoothStageLead.SeamCollar (B7Theorem42Actual.certifiedCollars SmoothStageLead.unaryTree).base
      unaryRootSeam :=
  (B7Theorem42Actual.certifiedCollars SmoothStageLead.unaryTree).seam unaryRootSeam

/-- Resolution of Refutation #2 on `unaryTower3`: the certified depth-zero seam collar
`unaryRootCollar` refutes every frozen `Row4Design.Graft`, whereas repaired `R2.Graft` is
inhabited by `actualGraft` (under the two named open hypotheses `h41` and `hsmooth`). -/
theorem refutation2_resolved (h41 : theorem41Strong)
    (hsmooth : actualPlacementSmoothHypothesis h41 unaryTower3 unaryTower3_blockPin
      (B7Theorem42Actual.certifiedCollars SmoothStageLead.unaryTree)) :
    (∀ (P₀ : ∀ a : PortIndex SmoothStageLead.unaryTree 0, Row4Design.SubTower (m := 2) unaryTower3 a)
        (J₀ : ∀ a, Reembedding (P₀ a).tower 2), ¬ Nonempty (Row4Design.Graft unaryTower3 P₀ J₀)) ∧
    Nonempty (Graft unaryTower3 (actualP unaryTower3 unaryTower3_blockPin)
      (actualJ h41 unaryTower3 unaryTower3_blockPin)) :=
  ⟨fun P₀ J₀ => Row4Design.not_nonempty_graft_of_root_seam P₀ J₀ unaryRootCollar rfl,
    ⟨actualGraft h41 unaryTower3 unaryTower3_blockPin hsmooth⟩⟩

end Poincare4D.Row4Design.R2
