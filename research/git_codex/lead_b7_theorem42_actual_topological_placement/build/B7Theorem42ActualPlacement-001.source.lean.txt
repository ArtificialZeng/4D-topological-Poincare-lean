import B7Theorem42ActualPieces

/-! A marked placement of the original Theorem 4.2 source and its original Agreements. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7Theorem42Actual
open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open PlacementContractR3 (Stage GeometricTower RootTorus blockIn rootMark physicalBoundary)
open Thm51Rows34 (InternalTower castTorus upperPart)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead SeamCompression B7Thinning B7BBranch
open B7GraftSource (theorem42Tree theorem42Tower theorem42Tower_pin rootBlock into rootKinks_eq)

variable {Q : LevelTree}
variable (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G) (K : Collars Q)

omit h41 pin in
private theorem rootEmbedding : IsEmbedding (rootMap G K) :=
  (thinnedRoot G K).into_embedding (half Q) (half_pos Q) (half_lt_one Q)

omit h41 pin in
private theorem rootNegative (x : RootTorus Q) :
    rootMap G K (FiniteCorrectedOuterMark.correctedMark (Q.sign 0 (rootVertex Q)) x) = rootMark Q 3 x :=
  (thinnedRoot G K).negative_mark (half Q) (half_pos Q) (half_lt_one Q) x

omit h41 pin in
private theorem rootBoundary : range (rootMap G K) ∩ physicalBoundary Q 3 = range (rootMark Q 3) :=
  (thinnedRoot G K).boundary_overlap (half Q) (half_pos Q) (half_lt_one Q)

/-- The actual finite paste in the original host with the original source tree. -/
def pastedTower : InternalTower Q 3 (theorem42Tree h41 G pin) 3 :=
  B7GraftPaste.internalTower Q (ChildTree h41 G pin) 2 (rootMap G K) (childMap h41 G pin K)
    (rootEmbedding G K) (fun a => ((adjustedFamily h41 G pin K).child a).embedding)
    (adjustedFamily h41 G pin K).pairwise_disjoint
    (overlap h41 G pin K) (attach h41 G pin K) (rootNegative G K) (rootBoundary G K)
    (fun a => ((adjustedFamily h41 G pin K).child a).avoids_boundary)

/-- The one placed tower and its pointwise and setwise reads on the same original data. -/
structure Placement where
  I : InternalTower Q 3 (theorem42Tree h41 G pin) 3
  sourcePin : BlockPin (theorem42Tower h41 G pin)
  root_count : I.rootKinks_eq = rootKinks_eq Q (ChildTree h41 G pin)
  readRoot : ∀ p, I.into (rootBlock Q (ChildTree h41 G pin) 2 (rootVertex Q) p) = rootMap G K p
  readChild : ∀ a x, I.into (into Q (ChildTree h41 G pin) a 2 x) = childMap h41 G pin K a x
  negative_mark : ∀ x : RootTorus Q, I.into (rootBlock Q (ChildTree h41 G pin) 2 (rootVertex Q)
    (FiniteCorrectedOuterMark.correctedMark (Q.sign 0 (rootVertex Q)) x)) = rootMark Q 3 x
  child_mark : ∀ (a : PortIndex Q 0) (x : RootTorus (ChildTree h41 G pin a)),
    I.into (into Q (ChildTree h41 G pin) a 2 (rootMark (ChildTree h41 G pin a) 2 x)) =
      hostAttach Q a (compressMark (half Q a) (half_pos Q a) (half_lt_one Q a)
        (castTorus (markCount h41 G pin a) x))
  whole_image : range I.into = range (rootMap G K) ∪ ⋃ a, range (childMap h41 G pin K a)
  upper_image : I.into '' upperPart (theorem42Tree h41 G pin) 3 = ⋃ a, range (childMap h41 G pin K a)
  agreement : ∀ (k : ℕ) (hk : k ≤ 2),
    I.Agreement G.spines (theorem42Tower h41 G pin).spines k (by omega) (by omega)

/-- Read the original finite paste on both types of pieces, and apply the actual
spine agreement theorem with the identical maps and attachment data. -/
def placementOfCollars : Placement h41 G pin K := by
  let F := adjustedFamily h41 G pin K
  let T := ChildTree h41 G pin
  let J := childMap h41 G pin K
  let R := rootMap G K
  let hR := rootEmbedding G K
  let hJ := fun a => (F.child a).embedding
  let hD := F.pairwise_disjoint
  let hO := overlap h41 G pin K
  let hA := attach h41 G pin K
  let hRoot := rootNegative G K
  let hB := rootBoundary G K
  let hreadRoot := B7GraftPaste.pastedMap_root Q T 2 R J hR hJ hD hO hA
  let hreadChild := B7GraftPaste.pastedMap_child Q T 2 R J hR hJ hD hO hA
  refine ⟨pastedTower h41 G pin K, theorem42Tower_pin h41 G pin, rfl,
    hreadRoot, hreadChild, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hreadRoot _).trans (hRoot x)
  · intro a x
    exact (hreadChild a _).trans (childMap_mark h41 G pin K a x)
  · exact B7GraftPaste.pastedMap_range Q T 2 R J hR hJ hD hO hA
  · exact B7GraftPaste.pastedMap_upper Q T 2 R J hR hJ hD hO hA
  · intro k hk
    exact B7GraftSource.theorem42_pastedAgreement h41 G pin F R hR hO hA hRoot hB
      (rootSpineFixed G K) k hk

/-- The original Theorem 4.2 topological placement from the accepted A2 and R4 suppliers. -/
def actualPlacement : Placement h41 G pin (certifiedCollars Q) :=
  placementOfCollars h41 G pin (certifiedCollars Q)

end Poincare4D.B7Theorem42Actual
