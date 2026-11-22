import B7SourceSpineTheorem42
import B7GraftPaste
import B7AdjustedChildFamily

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7GraftSource
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex rootVertex rootVertex_unique)
open PlacementContractR3 Row4Design SmoothStageLead B7BBranch
open Thm51Rows34 (InternalTower)
open Thm51Rows34.R2 (BlockPin)
open B7GraftPaste (RootBlock attachInRoot)

def rootCoordinates {Q : LevelTree} (v : Vertex Q 0) (p : Block (Q.sign 0 v)) :
    RootBlock Q :=
  cast (congrArg (fun w => Block (Q.sign 0 w)) (rootVertex_unique Q v)) p

/-- The two remaining pointwise spine conditions on the original root piece. -/
structure RootSpineFixed {Q : LevelTree} (G : GeometricTower Q 3)
    (R : C(RootBlock Q, Stage Q 3)) : Prop where
  core : ∀ x, R (FiniteKinkCore.coreDisk (Q.sign 0 (rootVertex Q)) x) =
    blockIn Q 3 0 (Nat.zero_le _) (rootVertex Q) (FiniteKinkCore.coreDisk (Q.sign 0 (rootVertex Q)) x)
  cylinder : ∀ (a : PortIndex Q 0) z, R (rootCoordinates a.1 (connecting G.spines ⟨0,by decide⟩ a z)) =
    blockIn Q 3 0 (Nat.zero_le _) a.1 (connecting G.spines ⟨0,by decide⟩ a z)

private theorem rootBlock_coordinates (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (n : ℕ)
    (v : Vertex Q 0) (p : Block (Q.sign 0 v)) :
    rootBlock Q T n v p = rootBlock Q T n (rootVertex Q) (rootCoordinates v p) := by
  have hv := rootVertex_unique Q v
  subst v
  rfl

private theorem lowerSpine_zero {Q : LevelTree} {m : ℕ} (D : Spines Q m) :
    lowerSpine D 0 = B7A.coreRange Q m 0 (Nat.zero_le _) (rootVertex Q) := by
  unfold lowerSpine
  simp only [Fin.val_zero, iUnion_of_empty, union_empty]
  apply Subset.antisymm
  · apply iUnion_subset
    intro d
    have hd : d = 0 := Fin.eq_zero d
    subst d
    apply iUnion_subset
    intro v
    have hv := rootVertex_unique Q v
    subst v
    exact subset_rfl
  · exact subset_iUnion_of_subset 0 (subset_iUnion _ (rootVertex Q))

section Agreement
variable (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
variable {B : StageBase Q 3} {C : ∀ s : SeamIndex Q 3, SeamCollar B s}
variable {lam : PortIndex Q 0 → ℝ} {hpos : ∀ a, 0 < lam a} {hlt : ∀ a, lam a < 1}
variable (F : Theorem42AdjustedChildFamily C (theorem42ChildReembeddings h41 G pin) lam hpos hlt)
variable (R : C(RootBlock Q, Stage Q 3))

/-- Agreement on the actual four-stage source follows from its pointwise
restrictions and the accepted adjusted-child spine equations. -/
theorem theorem42_agreement_of_restrictions
    (I : InternalTower Q 3 (theorem42Tree h41 G pin) 3)
    (readRoot : ∀ p, I.into (rootBlock Q (fun a => ((theorem42ChildReembeddings h41 G pin).J a).tree)
      2 (rootVertex Q) p) = R p)
    (readChild : ∀ a x, I.into (into Q (fun b => ((theorem42ChildReembeddings h41 G pin).J b).tree)
      a 2 x) = (F.child a).map x)
    (fixed : RootSpineFixed G R) (k : ℕ) (hk : k ≤ 2) :
    I.Agreement G.spines (theorem42Tower h41 G pin).spines k (by omega) (by omega) := by
  let J := (theorem42ChildReembeddings h41 G pin).J
  let T := fun a : PortIndex Q 0 => (J a).tree
  have hcore : I.into '' range ((rootBlock Q T 2 (rootVertex Q)).comp
      (FiniteKinkCore.coreDisk (Q.sign 0 (rootVertex Q)))) =
      B7A.coreRange Q 3 0 (Nat.zero_le _) (rootVertex Q) := by
    rw [← range_comp']
    exact congrArg range (funext (fun x => (readRoot _).trans (fixed.core x)))
  cases k with
  | zero =>
    change I.into '' lowerSpine (theorem42Tower h41 G pin).spines 0 = lowerSpine G.spines 0
    rw [lowerSpine_zero, lowerSpine_zero]
    exact hcore
  | succ j =>
    change I.into '' lowerSpine (theorem42Tower h41 G pin).spines ⟨j+1,by omega⟩ =
      lowerSpine G.spines ⟨j+1,by omega⟩
    rw [theorem42_sourceLowerSpine h41 G pin j (by omega),
      host_lowerSpine_decomposition G pin j (by omega)]
    have hcyl (a : PortIndex Q 0) :
        I.into '' range ((rootBlock Q T 2 a.1).comp (connecting G.spines ⟨0,by decide⟩ a)) =
          range ((blockIn Q 3 0 (Nat.zero_le _) a.1).comp (connecting G.spines ⟨0,by decide⟩ a)) := by
      rw [← range_comp']
      apply congrArg range
      funext z
      calc
        _ = I.into (rootBlock Q T 2 (rootVertex Q) (rootCoordinates a.1
            (connecting G.spines ⟨0,by decide⟩ a z))) :=
          congrArg I.into (rootBlock_coordinates Q T 2 _ _)
        _ = R (rootCoordinates a.1 (connecting G.spines ⟨0,by decide⟩ a z)) := readRoot _
        _ = _ := fixed.cylinder a z
    have hchild (a : PortIndex Q 0) :
        I.into '' (into Q T a 2 '' lowerSpine (J a).tower.spines ⟨j,by omega⟩) =
          branchSet Q 2 a ∩ lowerSpine G.spines ⟨j+1,by omega⟩ := by
      rw [image_image]
      exact (congrArg (fun f : Stage (T a) 2 → Stage Q 3 =>
        f '' lowerSpine (J a).tower.spines ⟨j,by omega⟩) (funext (readChild a))).trans
          ((F.child a).spine_eq j (by omega))
    simp only [image_union, image_iUnion]
    have hroot := congr (congrArg (fun s : Set (Stage Q 3) => (s ∪ ·)) hcore) (iUnion_congr hcyl)
    exact congr (congrArg (fun s : Set (Stage Q 3) => (s ∪ ·)) hroot) (iUnion_congr hchild)

/-- The existing marked paste satisfies Agreement at levels 0, 1 and 2
once its parent piece fixes the stated core and cylinders pointwise. -/
theorem theorem42_pastedAgreement
    (hR : IsEmbedding R)
    (hOverlap : ∀ a, range R ∩ range (F.child a).map =
      range (fun x : RootTorus ((theorem42ChildReembeddings h41 G pin).J a).tree =>
        (F.child a).map (rootMark ((theorem42ChildReembeddings h41 G pin).J a).tree 2 x)))
    (hAttach : ∀ a x, R (attachInRoot Q (fun b => ((theorem42ChildReembeddings h41 G pin).J b).tree) a x) =
      (F.child a).map (rootMark ((theorem42ChildReembeddings h41 G pin).J a).tree 2 x))
    (hRoot : ∀ x : RootTorus Q, R (FiniteCorrectedOuterMark.correctedMark (Q.sign 0 (rootVertex Q)) x) =
      rootMark Q 3 x)
    (hRootBoundary : range R ∩ physicalBoundary Q 3 = range (rootMark Q 3))
    (fixed : RootSpineFixed G R) (k : ℕ) (hk : k ≤ 2) :
    let T := fun a => ((theorem42ChildReembeddings h41 G pin).J a).tree
    let I := B7GraftPaste.internalTower Q T 2 R (fun a => (F.child a).map)
      hR (fun a => (F.child a).embedding) F.pairwise_disjoint hOverlap hAttach hRoot hRootBoundary
      (fun a => (F.child a).avoids_boundary)
    I.Agreement G.spines (theorem42Tower h41 G pin).spines k (by omega) (by omega) := by
  dsimp only
  let T := fun a => ((theorem42ChildReembeddings h41 G pin).J a).tree
  let J := fun a => (F.child a).map
  have rootRead := B7GraftPaste.pastedMap_root Q T 2 R J
    hR (fun a => (F.child a).embedding) F.pairwise_disjoint hOverlap hAttach
  have childRead := B7GraftPaste.pastedMap_child Q T 2 R J
    hR (fun a => (F.child a).embedding) F.pairwise_disjoint hOverlap hAttach
  exact theorem42_agreement_of_restrictions h41 G pin F R _ rootRead childRead fixed k hk

end Agreement
end Poincare4D.B7GraftSource
