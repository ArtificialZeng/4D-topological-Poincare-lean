import PlacementSanityR2
import Theorem51DecompositionR2
import BlockSpineInstances
import Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace PlacementR2Review
open Poincare4D FiniteBranchingPlumbingTower Consumers GlobalSelfPlumbing ThreadingContract
open PlacementContractR2

-- Exact accepted external supplier, no new block-spine proof.
example (n : ℕ) (s : Fin n → Bool) : PlacementContract.BlockSpine s :=
  Poincare4D.BlockSpineInstances.blockSpine s
example : blockSpineTarget := fun n s => ⟨Poincare4D.BlockSpineInstances.blockSpine s⟩

variable {Q : LevelTree} {G : GeometricTower Q 5}

-- R1's relative-stage root-frontier conclusion is now explicitly false.
example (S : SourcePlacement G) (a : CoreCassonTarget.OpenAttachingRegion S.tree) :
    S.intoTower (S.defining.openAttaching a) ∉ frontier (range S.intoTower) :=
  S.root_not_stage_frontier a

-- Direct old proof no longer typechecks: the union's open negative face was removed.
example (S : SourcePlacement G) (a : CoreCassonTarget.OpenAttachingRegion S.tree) : True := by
  fail_if_success
    have hf : S.intoTower (S.defining.openAttaching a) ∈ frontier (range S.intoTower) := by
      rw [S.stage_frontier]
      exact Or.inr ⟨a,rfl⟩
  trivial

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
  {F : FramedTower N Q} {C : SixStageGeometry F}

-- R1's ambient equation cannot be recovered from the R2 stage equation.
example (P : ControlledSBPlacement C) (_ho : IsOpen (range F.frame)) : True := by
  fail_if_success
    have _he : frontier (range (F.tower.e ∘ P.source.intoTower)) =
        (F.tower.e ∘ P.source.intoTower) '' P.source.defining.positiveFrontier ∪
        range (F.tower.e ∘ P.source.intoTower ∘ P.source.defining.openAttaching) :=
      P.source.stage_frontier
  trivial

example (P : ControlledSBPlacement C) (a : CoreCassonTarget.OpenAttachingRegion Q) :
    rootOpenIn Q a ∉ frontier (range P.source.intoTower) := root_frontier_attempt_rejected P a

-- Actual logical rejection of compact/empty/singleton source substitutions.
theorem no_compact_retained (S : SourcePlacement G) [CompactSpace S.defining.Retained] : False :=
  S.retained_not_compact inferInstance

def openRootPoint (T : LevelTree) : CoreCassonTarget.OpenAttachingRegion T := by
  let r := FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks T)
  have hr : 0 < r := FiniteKinkPorts.outerRadius_pos _
  refine (⟨(r : ℂ),?_⟩,⟨0,?_⟩)
  · rw [mem_sphere_zero_iff_norm]
    change ‖(r : ℂ)‖ = r
    simp [abs_of_pos hr]
  · rw [mem_ball_zero_iff]
    norm_num [normalRadius]

theorem no_empty_retained (S : SourcePlacement G) [IsEmpty S.defining.Retained] : False :=
  isEmptyElim (⟨S.defining.openAttaching (openRootPoint S.tree),
    S.retainedGeometry.openAttaching_mem _⟩ : S.defining.Retained)

theorem no_singleton_K (S : SourcePlacement G) [Subsingleton S.defining.K] : False := by
  let a := openRootPoint S.tree
  have he : S.defining.q S.retainedGeometry.endPoint.val = S.defining.openAttaching a :=
    Subsingleton.elim _ _
  have hp : S.defining.q S.retainedGeometry.endPoint.val ∈ S.defining.positiveFrontier :=
    ⟨S.retainedGeometry.endPoint.val,Or.inr S.retainedGeometry.endPoint.property,rfl⟩
  exact S.retainedGeometry.openAttaching_mem a (he ▸ hp)


theorem no_surjective_K_map (S : SourcePlacement G) : ¬ Function.Surjective S.intoTower := by
  intro hs
  have hp : S.defining.q S.retainedGeometry.endPoint.val ∈ S.defining.positiveFrontier :=
    ⟨S.retainedGeometry.endPoint.val,Or.inr S.retainedGeometry.endPoint.property,rfl⟩
  have hf : S.intoTower (S.defining.q S.retainedGeometry.endPoint.val) ∈
      frontier (range S.intoTower) := by
    rw [S.stage_frontier]
    exact ⟨_,hp,rfl⟩
  rw [hs.range_eq,frontier_univ] at hf
  exact hf

example (_h : ModelTowerStandard Q 5) : True := by
  fail_if_success
    have _s : Nonempty (SourcePlacement G) := _h
  trivial

-- A genuine failed identity-map substitution: finite Stage cannot be retained X.
example (P : ControlledSBPlacement C) (e : Stage Q 5 ≃ₜ P.source.defining.Retained) : False :=
  P.no_finiteStage_retained e

-- The input forbids a terminal first node, independently of all other geometry.
theorem terminal_root_rejected (h : Q.kinkCount 0 (rootVertex Q) = 0) :
    ¬ Nonempty (GeometricTower Q 5) := by
  rintro ⟨G⟩
  have hn := G.visible_nonterminal (⟨0,by decide⟩ : Fin 6) (rootVertex Q)
  change 0 < Q.kinkCount 0 (rootVertex Q) at hn
  rw [h] at hn
  exact (lt_irrefl 0) hn

-- A literal one-root terminal tree (all later levels empty), rather than merely
-- an abstract hypothesis that some count vanishes.
def terminalTree : LevelTree where
  width := fun d => match d with | 0 => 1 | _+1 => 0
  width_zero := rfl
  kinkCount := fun _ _ => 0
  sign := fun _ _ => Fin.elim0
  children := fun _ =>
    { toFun := Fin.elim0
      invFun := fun z => Fin.elim0 z.2
      left_inv := fun x => Fin.elim0 x
      right_inv := fun z => Fin.elim0 z.2 }

example : ¬ Nonempty (GeometricTower terminalTree 5) := terminal_root_rejected rfl

-- The naive identity source record is rejected; this is a type-level attempt,
-- not a theorem that all identity-based geometric constructions are impossible.
example : True := by
  fail_if_success
    have _S : SourcePlacement G :=
      { tree := Q, intoTower := ContinuousMap.id (Stage Q 5) }
  trivial

-- The actual R2 input and output still demand the original raw edge calibration.
example (D : FiniteFraming Q 5) (d : Fin 5) (v : Vertex Q d.val) :
    PlacementContract.EdgeFilled Q d.val v ≃ₜ
      CoreCassonTarget.StandardCompactHandle (Q.kinkCount d.val v) := D.edgeFill d v
example {T : LevelTree} (D : SBDefiningData T) : PlacementContract.ZeroFramingCalibration T :=
  D.zeroFraming

-- The proved explicit corrected filling cannot be used by a direct type cast.
example (s : Fin 1 → Bool) : True := by
  fail_if_success
    have _h : CoreCassonTarget.FilledParent s ≃ₜ CoreCassonTarget.StandardCompactHandle 1 :=
      CassonDesignRealization.ArbitraryFinite.finitePair s
  trivial

-- A necessary admissibility condition omitted from SixStageGeometry.closedFrame.
theorem lift_boundary_condition (S : SourcePlacement C.geometric) (L : CollarLift C S)
    (z : PlacementContract.ClosedCollar Q C.collarCut)
    (hz : C.closedFrame z ∈ physicalBoundary Q 5) :
    C.closedFrame z ∈ range (rootAttaching Q 5) := by
  have hm : C.closedFrame z ∈ range S.intoTower ∩ physicalBoundary Q 5 :=
    ⟨⟨L.closedCollar z,L.closedCollar_eq z⟩,hz⟩
  rwa [S.boundary_meet] at hm

theorem extra_boundary_contact_no_lift (S : SourcePlacement C.geometric)
    (bad : ∃ z : PlacementContract.ClosedCollar Q C.collarCut,
      C.closedFrame z ∈ physicalBoundary Q 5 ∧
      C.closedFrame z ∉ range (rootAttaching Q 5)) : ¬ Nonempty (CollarLift C S) := by
  rintro ⟨L⟩
  obtain ⟨z,hz,hn⟩ := bad
  exact hn (lift_boundary_condition S L z hz)

#print axioms no_singleton_K
#print axioms extra_boundary_contact_no_lift
#print axioms Poincare4D.BlockSpineInstances.blockSpine
end PlacementR2Review
