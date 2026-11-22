import B7GraftPastePieces

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.B7GraftPaste
open B7GraftSource
open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open PlacementContractR3
open Thm51Rows34 (InternalTower castTorus upperPart)

variable (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (n : ℕ)

private theorem exists_piece (z : Stage (tree Q T) (n+1)) :
    ∃ i, ∃ p, sourcePiece Q T n i p = z := by
  have hz : z ∈ ⋃ i, range (sourcePiece Q T n i) := by
    rw [sourcePiece_cover]
    exact mem_univ z
  exact mem_iUnion.mp hz

private def representative (z : Stage (tree Q T) (n+1)) :
    Σ i, Piece Q T n i :=
  ⟨(exists_piece Q T n z).choose, (exists_piece Q T n z).choose_spec.choose⟩

private theorem representative_eq (z : Stage (tree Q T) (n+1)) :
    sourcePiece Q T n (representative Q T n z).1 (representative Q T n z).2 = z :=
  (exists_piece Q T n z).choose_spec.choose_spec

variable {m : ℕ} (R : C(RootBlock Q, Stage Q (m+1)))
  (J : ∀ a : PortIndex Q 0, C(Stage (T a) n, Stage Q (m+1)))

private def pasteFun (z : Stage (tree Q T) (n+1)) : Stage Q (m+1) :=
  let p := representative Q T n z
  hostPiece Q T n R J p.1 p.2

variable (hR : IsEmbedding R) (hJ : ∀ a, IsEmbedding (J a))
  (hDisjoint : Pairwise (fun a b => Disjoint (range (J a)) (range (J b))))
  (hOverlap : ∀ a, range R ∩ range (J a) =
    range (fun x : RootTorus (T a) => J a (rootMark (T a) n x)))
  (hAttach : ∀ a x, R (attachInRoot Q T a x) = J a (rootMark (T a) n x))

include hR hJ hDisjoint hOverlap hAttach in
private theorem pasteFun_on_piece (i : Option (PortIndex Q 0)) (p : Piece Q T n i) :
    pasteFun Q T n R J (sourcePiece Q T n i p) = hostPiece Q T n R J i p :=
  (piece_eq_iff Q T n R J hR hJ hDisjoint hOverlap hAttach _ i _ p).mp
    (representative_eq Q T n (sourcePiece Q T n i p))

/-- Paste the prescribed maps on the actual finite closed cover. -/
def pastedMap : C(Stage (tree Q T) (n+1), Stage Q (m+1)) :=
  ⟨pasteFun Q T n R J, by
    apply (locallyFinite_of_finite (fun i => range (sourcePiece Q T n i))).continuous
      (sourcePiece_cover Q T n) (sourcePiece_closed Q T n)
    intro i
    apply continuousOn_iff_continuous_domRestrict.mpr
    let e := (sourcePiece_embedding Q T n i).toHomeomorph
    refine ((hostPiece Q T n R J i).continuous.comp e.symm.continuous).congr (fun z => ?_)
    have hz : sourcePiece Q T n i (e.symm z) = z.val :=
      congrArg Subtype.val (e.apply_symm_apply z)
    exact (pasteFun_on_piece Q T n R J hR hJ hDisjoint hOverlap hAttach i (e.symm z)).symm.trans
      (congrArg (pasteFun Q T n R J) hz)⟩

theorem pastedMap_root (p : RootBlock Q) :
    pastedMap Q T n R J hR hJ hDisjoint hOverlap hAttach (rootBlock Q T n (rootVertex Q) p) = R p :=
  pasteFun_on_piece Q T n R J hR hJ hDisjoint hOverlap hAttach none p

theorem pastedMap_child (a : PortIndex Q 0) (x : Stage (T a) n) :
    pastedMap Q T n R J hR hJ hDisjoint hOverlap hAttach (into Q T a n x) = J a x :=
  pasteFun_on_piece Q T n R J hR hJ hDisjoint hOverlap hAttach (some a) x

theorem pastedMap_embedding :
    IsEmbedding (pastedMap Q T n R J hR hJ hDisjoint hOverlap hAttach) := by
  apply ((pastedMap Q T n R J hR hJ hDisjoint hOverlap hAttach).continuous.isClosedEmbedding ?_).isEmbedding
  intro x y h
  let p := representative Q T n x
  let q := representative Q T n y
  change hostPiece Q T n R J p.1 p.2 = hostPiece Q T n R J q.1 q.2 at h
  have he := (piece_eq_iff Q T n R J hR hJ hDisjoint hOverlap hAttach p.1 q.1 p.2 q.2).mpr h
  exact (representative_eq Q T n x).symm.trans (he.trans (representative_eq Q T n y))

theorem pastedMap_upper :
    pastedMap Q T n R J hR hJ hDisjoint hOverlap hAttach '' upperPart (tree Q T) (n+1) =
      ⋃ a, range (J a) := by
  rw [upperPart_eq Q T n, image_iUnion]
  apply iUnion_congr
  intro a
  rw [← range_comp']
  exact congrArg range (funext (pastedMap_child Q T n R J hR hJ hDisjoint hOverlap hAttach a))

theorem pastedMap_range :
    range (pastedMap Q T n R J hR hJ hDisjoint hOverlap hAttach) = range R ∪ (⋃ a, range (J a)) := by
  let f := pastedMap Q T n R J hR hJ hDisjoint hOverlap hAttach
  have hRoot : f '' range (rootBlock Q T n (rootVertex Q)) = range R := by
    rw [← range_comp']
    exact congrArg range (funext (pastedMap_root Q T n R J hR hJ hDisjoint hOverlap hAttach))
  calc
    range f = f '' (range (rootBlock Q T n (rootVertex Q)) ∪ upperPart (tree Q T) (n+1)) := by
      rw [upperPart_eq Q T n, rootBlock_union_children Q T n, image_univ]
    _ = _ := by rw [image_union, hRoot, pastedMap_upper Q T n R J hR hJ hDisjoint hOverlap hAttach]

/-- The original internal tower, with its root and physical boundary in the original host. -/
def internalTower
    (hRoot : ∀ x : RootTorus Q, R (FiniteCorrectedOuterMark.correctedMark (Q.sign 0 (rootVertex Q)) x) =
      rootMark Q (m+1) x)
    (hRootBoundary : range R ∩ physicalBoundary Q (m+1) = range (rootMark Q (m+1)))
    (hChildBoundary : ∀ a, Disjoint (range (J a)) (physicalBoundary Q (m+1))) :
    InternalTower Q (m+1) (tree Q T) (n+1) where
  into := pastedMap Q T n R J hR hJ hDisjoint hOverlap hAttach
  embedding := pastedMap_embedding Q T n R J hR hJ hDisjoint hOverlap hAttach
  rootKinks_eq := rootKinks_eq Q T
  root_eq x := by
    let y := castTorus (rootKinks_eq Q T) x
    have hx : castTorus (rootKinks_eq Q T).symm y = x := rfl
    rw [← hx, rootMark_eq Q T n y, pastedMap_root, hRoot]
    rfl
  boundary_meet := by
    rw [pastedMap_range Q T n R J hR hJ hDisjoint hOverlap hAttach]
    ext z
    constructor
    · rintro ⟨hz,hb⟩
      rcases hz with hz | hz
      · exact hRootBoundary ▸ ⟨hz,hb⟩
      · obtain ⟨a,ha⟩ := mem_iUnion.mp hz
        exact (disjoint_left.mp (hChildBoundary a) ha hb).elim
    · intro hz
      have hz' := hRootBoundary.symm ▸ hz
      exact ⟨Or.inl hz'.1,hz'.2⟩

theorem topologicalGraftTarget_holds : topologicalGraftTarget := by
  intro Q T m n R J hR hJ hRoot hRootBoundary hChildBoundary hDisjoint hOverlap hAttach
  refine ⟨internalTower Q T n R J hR hJ hDisjoint hOverlap hAttach hRoot hRootBoundary hChildBoundary,
    rfl, pastedMap_root Q T n R J hR hJ hDisjoint hOverlap hAttach, ?_, ?_, ?_⟩
  · exact pastedMap_child Q T n R J hR hJ hDisjoint hOverlap hAttach
  · exact pastedMap_range Q T n R J hR hJ hDisjoint hOverlap hAttach
  · exact pastedMap_upper Q T n R J hR hJ hDisjoint hOverlap hAttach

end Poincare4D.B7GraftPaste
