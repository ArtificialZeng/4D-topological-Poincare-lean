import R10FJointR45

/-!
# Independent Attack of R4.5: Canonical `J` Emptiness & Chain Refutation (`Poincare4D.R10X`)

Proves that on the EXACT canonical witness
`(canonicalRepairedFramedTower Q, closedFrameOnCorrectedStage Q (R/2) _ _)`
of `R10FNonVacuityR45` and `R10FJointR45` (for EVERY nonterminal `Q`, including
`unary`, `unaryPos`, `binaryMixed`):
1. `CF.map` hits `physicalBoundary Q 5 \ range (rootMark Q 5)`,
2. `RepairedBallIterationLeafR45` (`J`) is EMPTY for every `P` and `U`,
3. `MarkedStageChoice F.base` is EMPTY,
4. `R41.row10Target F.base hQ` is FALSE — so `R10FJointR45.canonical_joint_chain_R45`
   is vacuous below `J`.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false

namespace Poincare4D.R10X

open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex childCount)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenCollar)
open PlacementContractR3
open JointAssociation (unary)
open R4NonVacuity (unary_nonterminal)
open R10F.Corrected (MarkedStageChoice)
open R10F.Corrected.Model
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

def depthOneAncestor (T : LevelTree) : ∀ d : ℕ, Vertex T (d + 1) → Vertex T 1 :=
  Nat.rec (motive := fun d => Vertex T (d + 1) → Vertex T 1)
    id (fun d ih v => ih (T.children (d + 1) v).1)

theorem region_subset_depthOne (T : LevelTree) :
    ∀ (d : ℕ) (v : Vertex T (d + 1)),
      CassonDesignRealization.ArbitraryTree.region T (d + 1) v ⊆
        CassonDesignRealization.ArbitraryTree.region T 1 (depthOneAncestor T d v) := by
  intro d; induction d with
  | zero => intro _; exact subset_rfl
  | succ d ih => intro v; exact (CassonDesignRealization.ArbitraryTree.region_nested T (d + 1) v).trans (ih _)

private theorem node_overlap_at_zero (Q : LevelTree) (v1 : Vertex Q 1)
    (r : Vertex Q 0) (k : Fin (Q.kinkCount 0 r)) (hch : Q.children 0 v1 = ⟨r, k⟩)
    (q : FiniteKinkPlumbing.Space (Q.sign 0 r))
    (hmem : CassonDesignRealization.ArbitraryTree.nodeBlock Q 0 r q ∈
      CassonDesignRealization.ArbitraryTree.region Q 1 v1) :
    q ∈ range (ExplicitFiniteGeneratorTubes.tube (Q.sign 0 r) k) := by
  have hov := CassonDesignRealization.ArbitraryTree.node_overlap Q 0 v1
  generalize hp : Q.children 0 v1 = p at hch hov
  subst hch; obtain ⟨a, ha⟩ := (hov q).mp hmem; exact ⟨_, ha⟩

theorem outerCollar_not_mem_region_depthOne (Q : LevelTree)
    (p : FiniteKinkPorts.OuterTorus (rootKinks Q) × unitInterval) (v1 : Vertex Q 1) :
    CassonDesignRealization.ArbitraryTree.nodeBlock Q 0 (rootVertex Q)
      (FiniteChildOuterCollar.collar (Q.sign 0 (rootVertex Q)) p) ∉
        CassonDesignRealization.ArbitraryTree.region Q 1 v1 := by
  intro hmem
  rcases hch : Q.children 0 v1 with ⟨r, k⟩
  have hr : r = rootVertex Q := Fin.ext (by have h : r.val < 1 := Q.width_zero ▸ r.isLt; change r.val = 0; omega)
  subst hr
  exact disjoint_left.mp
    (ExplicitFiniteGeneratorTubes.disjoint_tube_outerCollar (Q.sign 0 (rootVertex Q)) k)
    (node_overlap_at_zero Q v1 (rootVertex Q) k hch _ hmem) (mem_range_self p)

private theorem torusCoords_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (r : ℝ) (hr : 0 < r)
    (a : FiniteKinkPorts.OuterTorus m₁) :
    FiniteOuterCoordinates.torusCoordinates m₁ r hr a =
      FiniteOuterCoordinates.torusCoordinates m₂ r hr (cast (by rw [h]) a) := by
  subst h; rfl

theorem outerCollar_not_mem_openSeams (Q : LevelTree)
    (p : FiniteKinkPorts.OuterTorus (rootKinks Q) × unitInterval) :
    blockIn Q 5 0 (by decide) (rootVertex Q)
      (FiniteChildOuterCollar.collar (Q.sign 0 (rootVertex Q)) p) ∉ openSeams Q 5 := by
  intro hseam
  obtain ⟨d, hd⟩ := mem_iUnion.mp hseam
  obtain ⟨a, u, hu⟩ := mem_iUnion.mp hd
  obtain ⟨v, rfl⟩ := (Q.children d.val).surjective a
  have hcnt : childCount Q d.val (Q.children d.val v) = Q.kinkCount (d.val + 1) v := by
    unfold childCount; rw [(Q.children d.val).symm_apply_apply]
  let a' : FiniteKinkPorts.OuterTorus (Q.kinkCount (d.val + 1) v) :=
    cast (by rw [hcnt]) (fullParameter (childCount Q d.val (Q.children d.val v)) u)
  have hatt : CoreFramedTubeBridge.explicitAttachMap (Q.sign d.val (Q.children d.val v).1)
        (fun k => childCount Q d.val ⟨(Q.children d.val v).1, k⟩) (Q.children d.val v).2
        (fullParameter (childCount Q d.val (Q.children d.val v)) u) =
      CoreFramedTubeBridge.explicitAttachMap (Q.sign d.val (Q.children d.val v).1)
        (fun _ => Q.kinkCount (d.val + 1) v) (Q.children d.val v).2 a' :=
    congrArg (ExplicitFiniteGeneratorTubes.tube (Q.sign d.val (Q.children d.val v).1) (Q.children d.val v).2)
      (torusCoords_cast hcnt _ _ _)
  have h1 : (blockIn Q 5 0 (by decide) (rootVertex Q)
      (FiniteChildOuterCollar.collar (Q.sign 0 (rootVertex Q)) p)).val =
      CassonDesignRealization.ArbitraryTree.nodeBlock Q d.val (Q.children d.val v).1
        (CoreFramedTubeBridge.explicitAttachMap (Q.sign d.val (Q.children d.val v).1)
          (fun k => childCount Q d.val ⟨(Q.children d.val v).1, k⟩) (Q.children d.val v).2
          (fullParameter (childCount Q d.val (Q.children d.val v)) u)) :=
    (congrArg Subtype.val hu).symm
  rw [hatt, ← CassonDesignRealization.ArbitraryTree.node_trace Q d.val v a'] at h1
  exact outerCollar_not_mem_region_depthOne Q p (depthOneAncestor Q d.val v)
    (region_subset_depthOne Q d.val v ⟨_, h1.symm⟩)

/-- Any `(F, CF)` whose closed collar hits `physicalBoundary Q 5 \ range (rootMark Q 5)`
makes `RepairedBallIterationLeafR45` EMPTY for every `(P, U)`. -/
theorem j_empty_of_boundary_hit {N : Type} [TopologicalSpace N] {Q : LevelTree}
    (hQ : NoTerminalVertices Q) (F : RepairedFramedTower N Q) (CF : ClosedFrameLeafR45 F)
    (hhit : ∃ z : ClosedCollar Q CF.closedCut,
      CF.map z ∈ physicalBoundary Q 5 ∧ CF.map z ∉ range (rootMark Q 5))
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P) :
    IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF) := by
  obtain ⟨z, hphys, hnot⟩ := hhit
  refine ⟨fun J => ?_⟩
  let S₅₁ := sourceOfRepairedIterationR45 U J
  exact hnot (S₅₁.source.boundary_meet ▸ ⟨J.covers_collar (mem_range_self z), hphys⟩)

/-- MAIN REFUTATION OF `J`, THE CANONICAL CHAIN (`R10FJointR45`), AND `R41.row10Target` ON THE
CANONICAL WITNESS: for EVERY nonterminal tree `Q`, on `F := canonicalRepairedFramedTower Q` and
`CF := closedFrameOnCorrectedStage Q (R/2) _ _` (the exact witnesses of `R10FNonVacuityR45`
and `R10FJointR45`):
1. `CF.map` hits `physicalBoundary Q 5 \ range (rootMark Q 5)`,
2. `RepairedBallIterationLeafR45` is EMPTY for every `P` and `U`,
3. `MarkedStageChoice F.base` is EMPTY,
4. `R41.row10Target F.base hQ` is FALSE. -/
theorem canonical_closedFrame_breaks_J_and_target (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    let R := outerRadius (rootKinks Q)
    have hR : 0 < R := outerRadius_pos _
    let F := canonicalRepairedFramedTower Q
    let CF := closedFrameOnCorrectedStage Q (R / 2) (half_pos hR) (half_lt_self hR)
    (∃ z : ClosedCollar Q CF.closedCut,
        CF.map z ∈ physicalBoundary Q 5 ∧ CF.map z ∉ range (rootMark Q 5)) ∧
    (∀ (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P),
        IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF)) ∧
    IsEmpty (MarkedStageChoice F.base) ∧
    ¬ R10F.R41.row10Target F.base hQ := by
  intro R hR F CF
  have hnr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  let r : ℝ := (3 / 4) * R
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < R := by dsimp [r]; linarith
  have hr_gt : (R / 2) / 2 ≤ r := by dsimp [r]; linarith
  let z : ClosedCollar Q CF.closedCut :=
    ⟨(⟨(r : ℂ), mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt.le)⟩,
      ⟨(normalRadius : ℂ), mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_of_nonneg hnr.le])⟩),
     by change (R / 2) / 2 ≤ ‖(r : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_gt⟩
  have hbdry_block : CF.map z ∈ blockBoundary Q 5 := by
    refine mem_iUnion.mpr ⟨⟨0, by decide⟩, mem_iUnion.mpr ⟨rootVertex Q, ⟨_, Or.inr ⟨_, ?_, rfl⟩, rfl⟩⟩⟩
    intro hgood
    have hlt := (R10F.R42.solidTorus_open_disk_iff (outerRadius_pos _) (outerRadius_pos _)
      hnr (FiniteCorrectedOuterMark.markingTwist (Q.sign 0 (rootVertex Q))) _).mp hgood.2
    change ‖(normalRadius : ℂ)‖ < normalRadius at hlt
    rw [Complex.norm_real, Real.norm_of_nonneg hnr.le] at hlt
    exact lt_irrefl _ hlt
  have hphys : CF.map z ∈ physicalBoundary Q 5 := ⟨hbdry_block, outerCollar_not_mem_openSeams Q _⟩
  have hnot_root : CF.map z ∉ range (rootMark Q 5) := by
    rintro ⟨a, ha⟩
    let za : ClosedCollar Q CF.closedCut :=
      ⟨standardMark (rootKinks Q) a, by change (R / 2) / 2 ≤ ‖a.1.val‖; rw [mem_sphere_zero_iff_norm.mp a.1.property]; linarith⟩
    have h1 := congrArg (fun u : ClosedCollar Q CF.closedCut => ‖u.val.1.val‖) (CF.embedding.injective ((CF.root_eq a za rfl).trans ha))
    change ‖a.1.val‖ = ‖(r : ℂ)‖ at h1
    rw [mem_sphere_zero_iff_norm.mp a.1.property, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at h1
    linarith
  have hM_empty : IsEmpty (MarkedStageChoice F.base) := by
    refine ⟨fun A => ?_⟩
    have hcut : A.collar.closedCut < R / 2 := A.collar.closedCut_lt
    let zA : ClosedCollar Q A.collar.closedCut :=
      ⟨z.val, by change A.collar.closedCut ≤ ‖(r : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; dsimp [r]; linarith⟩
    let nseq (n : ℕ) : ℝ := normalRadius * (1 - 1 / ((n : ℝ) + 2))
    have hn_pos (n : ℕ) : 0 < nseq n := by
      dsimp [nseq]
      have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      exact mul_pos hnr (sub_pos.mpr this)
    have hn_lt (n : ℕ) : nseq n < normalRadius := by
      dsimp [nseq]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith
    let xseq (n : ℕ) : OpenCollar Q (R / 2) :=
      ⟨(⟨(r : ℂ), mem_closedBall_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt.le)⟩,
        ⟨(nseq n : ℂ), mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_of_nonneg (hn_pos n).le]; exact hn_lt n)⟩),
       by change R / 2 < ‖(r : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; dsimp [r]; linarith⟩
    have hn_tend : Filter.Tendsto nseq Filter.atTop (𝓝 normalRadius) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h0
      simpa [nseq] using (tendsto_const_nhds (x := normalRadius)).mul h1
    have hcn_tend : Filter.Tendsto (fun n : ℕ => (nseq n : ℂ)) Filter.atTop (𝓝 (normalRadius : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hn_tend
    have hA_tend : Filter.Tendsto
        (fun n => A.collar.closedFrame (collarRestriction Q A.collar.closedCut (R / 2) hcut (xseq n)))
        Filter.atTop (𝓝 (A.collar.closedFrame zA)) :=
      A.collar.closedFrame.continuous.continuousAt.tendsto.comp
        (tendsto_subtype_rng.mpr (by rw [Prod.tendsto_iff]; exact ⟨tendsto_const_nhds, tendsto_subtype_rng.mpr hcn_tend⟩))
    have hCF_tend : Filter.Tendsto (fun n => CF.map (CF.restrict (xseq n))) Filter.atTop (𝓝 (CF.map z)) :=
      CF.map.continuous.continuousAt.tendsto.comp
        (tendsto_subtype_rng.mpr (by rw [Prod.tendsto_iff]; exact ⟨tendsto_const_nhds, tendsto_subtype_rng.mpr hcn_tend⟩))
    have hseq_eq : (fun n => A.collar.closedFrame (collarRestriction Q A.collar.closedCut (R / 2) hcut (xseq n))) =
        (fun n => CF.map (CF.restrict (xseq n))) := funext fun n => (A.frame_agreement (xseq n)).trans (CF.frame_eq (xseq n)).symm
    rw [hseq_eq] at hA_tend
    have heq_map : A.collar.closedFrame zA = CF.map z := tendsto_nhds_unique hA_tend hCF_tend
    exact hnot_root (heq_map ▸ A.collar.boundary_contact zA (heq_map.symm ▸ hphys))
  exact ⟨⟨z, hphys, hnot_root⟩,
    j_empty_of_boundary_hit hQ F CF ⟨z, hphys, hnot_root⟩,
    hM_empty, fun ⟨_, A, _, _⟩ => hM_empty.false A⟩

theorem canonical_j_empty_unary (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P) :
    IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U)
      (canonicalRepairedFramedTower unary) unary_nonterminal
      (closedFrameOnCorrectedStage unary _ (half_pos (outerRadius_pos _)) (half_lt_self (outerRadius_pos _)))) :=
  (canonical_closedFrame_breaks_J_and_target unary unary_nonterminal).2.1 P U

theorem canonical_j_empty_unaryPos (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P) :
    IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U)
      (canonicalRepairedFramedTower unaryPos) unaryPos_nonterminal
      (closedFrameOnCorrectedStage unaryPos _ (half_pos (outerRadius_pos _)) (half_lt_self (outerRadius_pos _)))) :=
  (canonical_closedFrame_breaks_J_and_target unaryPos unaryPos_nonterminal).2.1 P U

theorem canonical_j_empty_binaryMixed (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P) :
    IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U)
      (canonicalRepairedFramedTower binaryMixed) binaryMixed_nonterminal
      (closedFrameOnCorrectedStage binaryMixed _ (half_pos (outerRadius_pos _)) (half_lt_self (outerRadius_pos _)))) :=
  (canonical_closedFrame_breaks_J_and_target binaryMixed binaryMixed_nonterminal).2.1 P U

theorem canonical_not_row10Target_unary :
    ¬ R10F.R41.row10Target (canonicalRepairedFramedTower unary).base unary_nonterminal :=
  (canonical_closedFrame_breaks_J_and_target unary unary_nonterminal).2.2.2

theorem canonical_not_row10Target_unaryPos :
    ¬ R10F.R41.row10Target (canonicalRepairedFramedTower unaryPos).base unaryPos_nonterminal :=
  (canonical_closedFrame_breaks_J_and_target unaryPos unaryPos_nonterminal).2.2.2

theorem canonical_not_row10Target_binaryMixed :
    ¬ R10F.R41.row10Target (canonicalRepairedFramedTower binaryMixed).base binaryMixed_nonterminal :=
  (canonical_closedFrame_breaks_J_and_target binaryMixed binaryMixed_nonterminal).2.2.2

end Poincare4D.R10X
