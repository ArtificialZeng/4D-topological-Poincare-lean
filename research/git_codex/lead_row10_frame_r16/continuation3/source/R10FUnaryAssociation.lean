import R10FUnaryTail

/-! The first ordered pair of packages and the actual defining sequence
of the top branch, with the finite-stage comparison. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.Unary

open FiniteBranchingPlumbingTower (Vertex)
open JointAssociation IdealAdapter IdealDesign
open ActualAlphaDesign (PrefixMatches blockDepth pathDesignOf)
open PlacementContractR3
open PlacementContractR4 (SourcePlacementR4)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open CoreCassonTarget (rootKinks)
open FiniteCorrectedOuterMark (correctedMark)

def identityRoot : PlacementContract.RootCoordinates unary unary where
  openMap := Homeomorph.refl _
  full := Homeomorph.refl _
  open_base a := by
    change a.1.val = ↑(outerRadius (rootKinks unary) / outerRadius (rootKinks unary)) * a.1.val
    rw [div_self (ne_of_gt (outerRadius_pos _)), Complex.ofReal_one, one_mul]
  open_normal _ := rfl
  full_base a := by
    change a.1.val = ↑(outerRadius (rootKinks unary) / outerRadius (rootKinks unary)) * a.1.val
    rw [div_self (ne_of_gt (outerRadius_pos _)), Complex.ofReal_one, one_mul]
  full_normal _ := rfl
  full_open _ := rfl

theorem unary_range_vertexPath (n : ℕ) :
    range (vertexPath unary n) = {List.replicate n unaryStep} := by
  ext p
  constructor
  · rintro ⟨v, rfl⟩
    exact unary_path n v
  · intro hp
    exact ⟨vertex n, (unary_path n _).trans hp.symm⟩

/-- Literal ordered-tail equation of `GeometricAssociationR4.sibling_tail`,
for the candidate unary tree at every ordered position. -/
theorem ordered_tail (e : Word) (i : Fin (unaryOrdered.count (e ++ [true]))) (k : ℕ) :
    range (vertexPath unary (6 * (k+1))) =
      {p | vertexPath (unaryOrdered.trees (e ++ [false]))
        (startDepth (e ++ [false]))
        (unaryOrdered.rootOrder (e ++ [false]) (unaryOrdered.lowerIndex e i)) ++ p ∈
          pathDesignOf unaryOrdered.readout (e ++ [false] ++ List.replicate k true)} := by
  rw [unaryOrdered.readout_paths]
  change range (vertexPath unary (6*(k+1))) =
    {p | vertexPath unary (startDepth (e ++ [false])) (show Vertex unary _ from unaryOrdered.rootOrder (e ++ [false])
        (unaryOrdered.lowerIndex e i)) ++ p ∈
      range (vertexPath unary (blockDepth (e ++ [false] ++ List.replicate k true)))}
  have hd : blockDepth (e ++ [false] ++ List.replicate k true) =
      startDepth (e ++ [false]) + 6*(k+1) := by
    simp [blockDepth, startDepth]
    omega
  rw [hd, unary_range_vertexPath, unary_range_vertexPath, unary_path, List.replicate_add]
  ext p
  simp only [mem_singleton_iff, mem_ofPred_eq, List.append_cancel_left_eq]

/-- Package at word `e` in the constant unary defining sequence. -/
def packageMap (e : Word) (i : Fin (unaryOrdered.count e)) :
    C(Stage (unaryOrdered.packageTree e i) 5, data.K) :=
  (finitePrefix (startDepth e + 5)).comp (shiftStage (startDepth e) 5)

theorem packageMap_embedding (e : Word) (i : Fin (unaryOrdered.count e)) :
    IsEmbedding (packageMap e i) :=
  (prefix_embedding _).comp (shiftStage_embedding _ _)

abbrev firstRightPackage := packageMap [true] (0 : Fin 1)

theorem first_right_root (a : RootTorus unary) :
    firstRightPackage (rootMark unary 5 a) =
      finitePrefix 11 (blockIn unary 11 6 (by decide) (vertex 6)
        (correctedMark (fun _ : Fin 1 => false) a)) :=
  congrArg (finitePrefix 11) (shiftStage_root 6 5 a)

theorem first_right_seam (a : RootTorus unary) :
    firstRightPackage (rootMark unary 5 a) =
      finitePrefix 11 (blockIn unary 11 5 (by decide) (vertex 5)
        (CoreFramedTubeBridge.explicitAttachMap (fun _ : Fin 1 => false) (fun _ => 1) 0 a)) :=
  congrArg (finitePrefix 11) (shiftStage_root_seam 5 5 a)

abbrev topBranch : ℕ → Bool := fun _ => true

def topInto : C(data.K, data.K) := ContinuousMap.id _

theorem top_branch_prefix (n : ℕ) :
    PrefixMatches unary (unaryOrdered.trees (JointAssociation.branchWord topBranch n))
      (blockDepth (JointAssociation.branchWord topBranch n)) := fun _ _ => rfl

theorem top_branch_negative (a : RootTorus unary) :
    topInto (data.closedAttaching (identityRoot.full a)) = data.closedAttaching a := rfl

theorem top_branch_embedding_onto : IsEmbedding topInto ∧ range topInto = univ :=
  ⟨IsEmbedding.id, range_id⟩

theorem top_package_agreement (n : ℕ) (i : Fin (unaryOrdered.count (JointAssociation.branchWord topBranch n)))
    (x : Stage unary 5) :
    packageMap (JointAssociation.branchWord topBranch n) i x =
      topInto (finitePrefix (startDepth (JointAssociation.branchWord topBranch n) + 5)
        (shiftStage (startDepth (JointAssociation.branchWord topBranch n)) 5 x)) := rfl

/-- A supplied sibling placement in the first package induces its actual
compact image in the ambient unary quotient. -/
def firstSiblingImage (S : SourcePlacementR4 host) : C(S.defining.K, data.K) :=
  firstRightPackage.comp S.intoTower

theorem firstSiblingImage_embedding (S : SourcePlacementR4 host) :
    IsEmbedding (firstSiblingImage S) :=
  (packageMap_embedding [true] (0 : Fin 1)).comp S.embedding

theorem firstSibling_marking (S : SourcePlacementR4 host)
    (r : PlacementContract.RootCoordinates unary S.tree)
    (h : ∀ a, S.intoTower (S.defining.closedAttaching (r.full a)) = rootMark unary 5 a)
    (a : RootTorus unary) :
    firstSiblingImage S (S.defining.closedAttaching (r.full a)) =
      finitePrefix 11 (blockIn unary 11 6 (by decide) (vertex 6)
        (correctedMark (fun _ : Fin 1 => false) a)) := by
  change firstRightPackage (S.intoTower (S.defining.closedAttaching (r.full a))) = _
  rw [h, first_right_root]

/-- Repeating the top chart on the other branch fails the actual
first-difference frontier-overlap clause at depth zero. -/
theorem no_identity_fork_overlap :
    ¬ ((topInto '' data.positiveFrontier) ∩ (topInto '' data.positiveFrontier) ⊆
      range (topInto.comp (finitePrefix 5))) := by
  intro h
  have he : endPoint ∈ topInto '' data.positiveFrontier :=
    ⟨endPoint, endPoint_mem_frontier, rfl⟩
  exact endPoint_not_mem_prefix 5 (h ⟨he, he⟩)

end Poincare4D.R10F.Unary
