import ActualWholeChildCaps

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CassonDesignRealization.ArbitraryTree
open Set Topology FiniteBranchingPlumbingTower
open ActualSignedRamifiedDesignBridge (unglued isOpen_unglued)

/-- An open subset contained in an already open part of the image is
open in the ambient space. Restrict the embedding's homeomorphism to
that open part of the range. -/
private theorem isOpen_image_in_open_range {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) {S A : Set X}
    (hS : IsOpen S) (hSA : S ⊆ A) (hA : IsOpen (f '' A)) : IsOpen (f '' S) := by
  let e := hf.homeomorphOfSubsetRange (show f '' A ⊆ range f from image_subset_range _ _)
  let S' : Set (f ⁻¹' (f '' A)) := Subtype.val ⁻¹' S
  have hs : IsOpen S' := hS.preimage continuous_subtype_val
  have ho := hA.isOpenMap_subtype_val _ (e.isOpenMap _ hs)
  have he : (Subtype.val : (f '' A) → Y) '' (e '' S') = f '' S := by
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x.val,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      let x' : f ⁻¹' (f '' A) := ⟨x, mem_image_of_mem f (hSA hx)⟩
      exact ⟨e x',⟨x',hx,rfl⟩,rfl⟩
  rwa [he] at ho

/-- The actual image of the base-open part of a node in the root handle.
This includes the node's entire closed normal fibre at each base point. -/
def openBase (T : LevelTree) (d : ℕ) (v : Vertex T d) : Set (RootHandle T) :=
  nodeEmbedding T d v '' unglued (T.kinkCount d v)

theorem openBase_subset_region (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    openBase T d v ⊆ region T d v := image_subset_range _ _

theorem isOpen_openBase (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    IsOpen (openBase T d v) := by
  induction d with
  | zero =>
    have hv := rootVertex_unique T v
    subst v
    change IsOpen (id '' unglued (T.kinkCount 0 (rootVertex T)))
    simpa only [image_id] using isOpen_unglued (T.kinkCount 0 (rootVertex T))
  | succ d ih =>
    let a := (T.children d v).1
    let k := (T.children d v).2
    let q := T.kinkCount (d+1) v
    let V := cap (T.sign d a) k q '' unglued q
    have he : openBase T (d+1) v = nodeEmbedding T d a '' V := by
      dsimp only [V]
      rw [image_image]
      rfl
    rw [he]
    have hV : V ⊆ unglued (T.kinkCount d a) :=
      (image_subset_range _ _).trans (range_cap_subset_unglued (T.sign d a) k q)
    exact isOpen_image_in_open_range (isClosedEmbedding_nodeEmbedding T d a).isEmbedding
      (isOpen_cap_unglued (T.sign d a) k q) hV (ih a)

/-- The whole closed child lands in the parent's open base image. -/
theorem region_child_subset_openBase (T : LevelTree) (d : ℕ) (v : Vertex T (d+1)) :
    region T (d+1) v ⊆ openBase T d (CassonGeometricControl.parent T d v) := by
  rintro _ ⟨x,rfl⟩
  let a := (T.children d v).1
  let k := (T.children d v).2
  let q := T.kinkCount (d+1) v
  refine ⟨cap (T.sign d a) k q x, ?_, rfl⟩
  exact range_cap_subset_unglued (T.sign d a) k q (mem_range_self x)

theorem wholeChildStrictNesting_holds : WholeChildStrictNesting := by
  intro T d v
  let a := CassonGeometricControl.parent T d v
  exact (region_child_subset_openBase T d v).trans
    (interior_maximal (openBase_subset_region T d a) (isOpen_openBase T d a))

/-- Supplies the literal nesting field for the accepted defining regions. -/
theorem definingRegionsStrictNesting_holds : DefiningRegionsStrictNesting := by
  intro T n v
  exact wholeChildStrictNesting_holds T (n+1) v

end Poincare4D.CassonDesignRealization.ArbitraryTree
