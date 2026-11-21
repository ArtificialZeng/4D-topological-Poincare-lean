import R10FStrictEngulfingR44
import R10FFrameR43
import R10FNonVacuityR43

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Metric Topology TopologicalSpace Function
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.R44

open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open PlacementContractR3 ActualMitosis JointAssociationR4
open CoreCassonTarget (NoTerminalVertices rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open R41 R42 R43

/-- Every nonterminal tree has a vertex at every depth (by `Nat.rec`, no WF recursion). -/
def nonterminalVertex (T : LevelTree) (hT : NoTerminalVertices T) (d : ℕ) : Vertex T d :=
  Nat.rec (motive := fun j => Vertex T j) (rootVertex T)
    (fun j prev => (T.children j).symm ⟨prev, ⟨0, hT j prev⟩⟩) d

/-- On any nonterminal actual stage 5, each depth-6 cell meets `Stage T 5` at a frontier point
whose every neighborhood in `Stage T 5` escapes that cell. (NON-VACUOUS: applies to `unary`.) -/
theorem stage5_cell_frontier_escapes (T : LevelTree) (hT : NoTerminalVertices T)
    (v : Vertex T 6) :
    let D := ActualStableStage.definingData T hT
    ∃ x : Stage T 5, finiteInKR4 D 5 x ∈ D.q '' D.region 5 v ∧
      ∀ W : Set (Stage T 5), IsOpen W → x ∈ W →
        ∃ x' ∈ W, finiteInKR4 D 5 x' ∉ D.q '' D.region 5 v := by
  intro D
  let R : Set (FullHandle T) := D.region 5 v
  have hRc : IsClosed R := (D.compact 5 v).isClosed
  have hRne : R.Nonempty := D.nonempty 5 v
  have hRout : Rᶜ.Nonempty := by
    refine ⟨standardMark (rootKinks T) (actualRootCenter T), fun hr => ?_⟩
    have h4 := interior_subset (D.nested 4 v hr)
    have h3 := interior_subset (D.nested 3 _ h4)
    have h2 := interior_subset (D.nested 2 _ h3)
    have h1 := interior_subset (D.nested 1 _ h2)
    exact ActualBetaDesignR4.attaching_not_region_r4 D (actualRootCenter T) _ h1
  haveI : PreconnectedSpace (closedBall (0 : ℂ) (outerRadius (rootKinks T))) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0 : ℂ) _).isPreconnected
  haveI : PreconnectedSpace (closedBall (0 : ℂ) normalRadius) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0 : ℂ) _).isPreconnected
  have hFne : (frontier R).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hclopen : IsClopen R := ⟨hRc, by
      rw [frontier, hRc.closure_eq] at h
      exact interior_eq_iff_isOpen.mp (interior_subset.antisymm fun a ha =>
        by_contra fun hn => (eq_empty_iff_forall_notMem.mp h) a ⟨ha, hn⟩)⟩
    rcases isClopen_iff.mp hclopen with h0 | h1
    · exact hRne.ne_empty h0
    · obtain ⟨a, ha⟩ := hRout; exact ha (h1.symm ▸ mem_univ a)
  obtain ⟨p, hp⟩ := hFne
  have hpR : p ∈ R := hRc.closure_eq ▸ hp.1
  have hpExt : p ∉ ⋃ w : Vertex T 6, interior (D.region 5 w) := by
    rintro h
    obtain ⟨w, hw⟩ := mem_iUnion.mp h
    by_cases hwv : w = v
    · subst hwv; exact hp.2 hw
    · exact disjoint_left.mp (D.disjoint 5 hwv) (interior_subset hw) hpR
  let x : Stage T 5 := (D.finiteModel 5).symm ⟨p, hpExt⟩
  have hfx : finiteInKR4 D 5 x = D.q p :=
    congrArg (fun u => D.q u.val) ((D.finiteModel 5).apply_symm_apply ⟨p, hpExt⟩)
  refine ⟨x, hfx.symm ▸ ⟨p, hpR, rfl⟩, fun W hW hxW => ?_⟩
  let e := D.finiteModel 5
  have hWo : IsOpen (e '' W) := e.isOpenMap _ hW
  obtain ⟨U, hU, hUW⟩ := isOpen_induced_iff.mp hWo
  have hpU : p ∈ U := by
    have h1 : (⟨p, hpExt⟩ : {z : FullHandle T | z ∉ ⋃ w, interior (D.region 5 w)}) ∈ e '' W :=
      ⟨x, hxW, e.apply_symm_apply ⟨p, hpExt⟩⟩
    exact (Set.ext_iff.mp hUW ⟨p, hpExt⟩).mpr h1
  let O : Set (FullHandle T) := (⋃ w : {w : Vertex T 6 // w ≠ v}, D.region 5 w.val)ᶜ
  have hO : IsOpen O :=
    (isClosed_iUnion_of_finite fun w : {w : Vertex T 6 // w ≠ v} =>
      (D.compact 5 w.val).isClosed).isOpen_compl
  have hpO : p ∈ O := by
    intro h
    obtain ⟨w, hzw⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (D.disjoint 5 w.property) hzw hpR
  have hnotSub : ¬ (U ∩ O ⊆ R) := fun hsub => hp.2 (interior_maximal hsub (hU.inter hO) ⟨hpU, hpO⟩)
  obtain ⟨z, ⟨hzU, hzO⟩, hzR⟩ := not_subset.mp hnotSub
  have hzExt : z ∉ ⋃ w : Vertex T 6, interior (D.region 5 w) := by
    intro h
    obtain ⟨w, hw⟩ := mem_iUnion.mp h
    by_cases hwv : w = v
    · subst hwv; exact hzR (interior_subset hw)
    · exact hzO (mem_iUnion.mpr ⟨⟨w, hwv⟩, interior_subset hw⟩)
  let x' : Stage T 5 := e.symm ⟨z, hzExt⟩
  have hx'W : x' ∈ W := by
    have h1 : (⟨z, hzExt⟩ : _) ∈ e '' W := (Set.ext_iff.mp hUW ⟨z, hzExt⟩).mp hzU
    obtain ⟨y, hyW, hy⟩ := h1
    have : y = x' := e.injective (hy.trans (e.apply_symm_apply ⟨z, hzExt⟩).symm)
    exact this ▸ hyW
  refine ⟨x', hx'W, ?_⟩
  rintro ⟨a, ha, hqa⟩
  have hfx' : finiteInKR4 D 5 x' = D.q z :=
    congrArg (fun u => D.q u.val) (e.apply_symm_apply ⟨z, hzExt⟩)
  have heq : D.q a = D.q z := hqa.trans hfx'
  have hrel : D.relation a z := by
    let eqv := CorrectedPresentation.definingDataQuotientComparison D rfl
    have := congrArg eqv heq
    change CorrectedPresentation.quotientMap T a = CorrectedPresentation.quotientMap T z at this
    rw [CorrectedPresentation.definingData_relation_eq D rfl]
    exact (CorrectedPresentation.relation_iff T a z).mp
      ((CorrectedPresentation.quotientMap_eq_iff T a z).mp this)
  rcases hrel with rfl | hrel
  · exact hzR ha
  · obtain ⟨w, haw, hzw⟩ := hrel 5
    by_cases hwv : w = v
    · subst hwv; exact hzR hzw
    · exact disjoint_left.mp (D.disjoint 5 hwv) haw ha

/-- REFUTATION OF LEAF #2 (`FiniteBallIterationLeaf` with `FiniteBallControl.contact`):
for ANY engulfing family whose balls contain `move '' placedUpperSix` strictly in their
open ball interior, `FiniteBallIterationLeaf P E Q hQ` is EMPTY for EVERY `Q`, `hQ`. -/
theorem finiteBallIteration_empty_of_strictUpperInterior {P : PlacementFamilyLeaf}
    {E : RelativeEngulfingLeaf P} (hS : StrictUpperInterior E)
    (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    IsEmpty (FiniteBallIterationLeaf P E Q hQ) := by
  refine ⟨fun J => ?_⟩
  let I := J.selected
  let B := J.control
  let v : Vertex I.tree 6 := nonterminalVertex I.tree I.infinite 6
  obtain ⟨x, hx, hesc⟩ := stage5_cell_frontier_escapes I.tree I.infinite v
  let y : Stage I.tree 11 := stageMap I.tree (by decide : 5 ≤ 11) x
  have hy : finiteInKR4 I.defining 11 y ∈ I.cell 0 v := by
    have hmap : finiteInKR4 I.defining 11 y = finiteInKR4 I.defining 5 x :=
      ActualStableStage.finitePoint_stageMap I.infinite (by decide : 5 ≤ 11) x
    rw [hmap]
    exact hx
  have hfx_upper : I.finite 0 x ∈ (I.occurrence 0 v).upperImage := by
    rw [← B.upper_read 0 v]
    exact ⟨y, hy, I.coherent 0 1 (Nat.zero_le 1) x⟩
  let occ := I.occurrence 0 v
  let H := engulf P E occ.localHost occ.pin occ.ε occ.positive
  obtain ⟨u, hu, hux⟩ := hfx_upper
  obtain ⟨z, hz, hzu⟩ := hS occ.localTree occ.localHost occ.pin occ.ε occ.positive occ.vertex hu
  letI := (sourceHost Q hQ).smoothStage.charts
  let f : FourBall → Stage Q 5 := occ.into ∘ (H.ball occ.vertex).chart
  have hf_int : f z ∈ interior (range f) :=
    open_ball_image_in_interior (occ.into.continuous.comp (H.ball occ.vertex).chart.continuous)
      (occ.embedding.injective.comp (H.ball occ.vertex).embedding.injective) hz
  have hfx_int : I.finite 0 x ∈ interior occ.ballImage := by
    have hfz : f z = I.finite 0 x := (congrArg occ.into hzu).trans hux
    have hrf : range f = occ.ballImage := range_comp _ _
    rw [← hrf, ← hfz]
    exact hf_int
  let W : Set (Stage I.tree 5) := (I.finite 0) ⁻¹' interior occ.ballImage
  obtain ⟨x', hx'W, hx'out⟩ := hesc W (isOpen_interior.preimage (I.finite 0).continuous) hfx_int
  exact hx'out ((B.contact 0 v x').mp (interior_subset hx'W))

/-- Combined with `strictEngulfing_of_protected_charts`: any `ProtectedUpperChartLeaf P`
yields an interior-ball `RelativeEngulfingLeaf P` whose `FiniteBallIterationLeaf` is empty. -/
theorem protected_strictEngulfing_empty_iteration (P : PlacementFamilyLeaf)
    (U : ProtectedUpperChartLeaf P) :
    ∃ E : RelativeEngulfingLeaf P, EngulfingBallsInInterior E ∧
      ∀ Q hQ, IsEmpty (FiniteBallIterationLeaf P E Q hQ) := by
  obtain ⟨E, hI, hS⟩ := strictEngulfing_of_protected_charts P U
  exact ⟨E, hI, finiteBallIteration_empty_of_strictUpperInterior hS⟩

/-- REFUTATION OF LEAF #4 (`MarkedLiftLeaf F S₅₁` for arbitrary `FramedTower N Q`):
`FramedTower N Q` does not constrain `range F.frame ⊆ range F.intoLevel`. For every nonterminal `Q`,
there is an explicit `FramedTower (Stage Q 5 × ℝ) Q` with no `ClosedFrame` and no `MarkedLiftLeaf`
for ANY `R41.SourceChoice Q hQ`. (NON-VACUOUS: instantiated below on `unary`.) -/
theorem offTower_framedTower_no_markedLift (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    ∃ F : R10F.Corrected.FramedTower (Stage Q 5 × ℝ) Q,
      IsEmpty (R10F.Corrected.ClosedFrame F) ∧
      ∀ S : R41.SourceChoice Q hQ, IsEmpty (MarkedLiftLeaf F S) := by
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  let F₀ := R10F.Corrected.Model.frameOnCorrectedStage Q (R / 2) (half_pos hR) (half_lt_self hR)
  let F : R10F.Corrected.FramedTower (Stage Q 5 × ℝ) Q := {
    intoLevel := ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩
    tower_embedding := (continuous_id.prodMk continuous_const).isClosedEmbedding
      (fun _ _ h => congrArg Prod.fst h)
    cut := R / 2
    cut_pos := half_pos hR
    cut_lt := half_lt_self hR
    frame := ⟨fun u => (F₀.frame u, R - ‖u.val.1.val‖),
      F₀.frame.continuous.prodMk
        (continuous_const.sub
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm))⟩
    frame_embedding := by
      apply IsEmbedding.of_comp (g := Prod.fst)
        (F₀.frame.continuous.prodMk
          (continuous_const.sub
            ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm)))
        continuous_fst
      exact F₀.frame_embedding
    frame_root := fun a x hx => by
      apply Prod.ext
      · exact F₀.frame_root a x hx
      · change R - ‖x.val.1.val‖ = 0
        have hb : x.val.1.val = a.1.val :=
          congrArg (fun z : ThreadingContract.OpenHandle Q => z.1.val) hx
        rw [hb, mem_sphere_zero_iff_norm.mp a.1.property, sub_self] }
  have hEmpty : IsEmpty (R10F.Corrected.ClosedFrame F) := by
    refine ⟨fun A => ?_⟩
    let r : ℝ := (3 / 4) * R
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_lt : r < R := by dsimp [r]; linarith
    have hr_gt : R / 2 < r := by dsimp [r]; linarith
    have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    let u : ThreadingContract.OpenCollar Q F.cut :=
      ⟨(⟨(r : ℂ), mem_closedBall_zero_iff.mpr (by rw [hr_norm]; exact hr_lt.le)⟩,
        ⟨0, mem_ball_self (by norm_num [normalRadius])⟩),
       by change R / 2 < ‖(r : ℂ)‖; rwa [hr_norm]⟩
    have h2 := congrArg Prod.snd (A.frame_eq u)
    change (0 : ℝ) = R - ‖(r : ℂ)‖ at h2
    rw [hr_norm] at h2
    linarith
  exact ⟨F, hEmpty, fun S => ⟨fun L => hEmpty.false L.frame⟩⟩

/-- Non-vacuous unary instance of the cell-frontier escape lemma. -/
theorem unary_stage5_cell_frontier_escapes :
    let D := ActualStableStage.definingData JointAssociation.unary R4NonVacuity.unary_nonterminal
    let v := nonterminalVertex JointAssociation.unary R4NonVacuity.unary_nonterminal 6
    ∃ x : Stage JointAssociation.unary 5, finiteInKR4 D 5 x ∈ D.q '' D.region 5 v ∧
      ∀ W : Set (Stage JointAssociation.unary 5), IsOpen W → x ∈ W →
        ∃ x' ∈ W, finiteInKR4 D 5 x' ∉ D.q '' D.region 5 v :=
  stage5_cell_frontier_escapes JointAssociation.unary R4NonVacuity.unary_nonterminal _

/-- Non-vacuous unary instance of the off-tower framed-tower refutation. -/
theorem unary_offTower_no_markedLift :
    ∃ F : R10F.Corrected.FramedTower (Stage JointAssociation.unary 5 × ℝ) JointAssociation.unary,
      IsEmpty (R10F.Corrected.ClosedFrame F) ∧
      ∀ S : R41.SourceChoice JointAssociation.unary R4NonVacuity.unary_nonterminal,
        IsEmpty (MarkedLiftLeaf F S) :=
  offTower_framedTower_no_markedLift JointAssociation.unary R4NonVacuity.unary_nonterminal

end Poincare4D.R10F.R44
