import ActualMultiChildShellConnectivity

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Metric Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDepthDesign (stdPath continuous_stdPath injective_stdPath stdPath_interior
  isOpen_image_interiorP ancestor stdPath_ancestor relStd relStd_succ_interior nested_or_disjoint
  disjoint_stdPath)

abbrev ShellVertex (T : LevelTree) := Σ n : ℕ, Vertex T n

/-- A strict descendant along the original tree port equivalences. -/
def shellStrictDescendant (T : LevelTree) (a b : ShellVertex T) : Prop :=
  ∃ (e : ℕ) (h : a.1 + (e+1) = b.1), ancestor T a.1 (e+1) (h.symm ▸ b.2) = a.2

def shellVertexTube (T : LevelTree) (a : ShellVertex T) : Set Parameters :=
  range (stdPath T a.1 a.2)

theorem shellStrictDescendant_tubeInterior (T : LevelTree) {a b : ShellVertex T}
    (hd : shellStrictDescendant T a b) :
    shellVertexTube T b ⊆ interior (shellVertexTube T a) := by
  rcases a with ⟨d,v⟩
  rcases b with ⟨l,w⟩
  rcases hd with ⟨e,h,ha⟩
  change d+(e+1)=l at h
  subst l
  change ancestor T d (e+1) w = v at ha
  have hopen := isOpen_image_interiorP (continuous_stdPath T d v) (injective_stdPath T d v)
    (stdPath_interior T d v)
  refine Subset.trans ?_ (interior_maximal (image_subset_range _ _) hopen)
  rintro _ ⟨p,rfl⟩
  change stdPath T (d+(e+1)) w p ∈ _
  rw [stdPath_ancestor,ha]
  exact ⟨relStd T d (e+1) w p,relStd_succ_interior T d e w p,rfl⟩

theorem shellVertexTube_disjoint_of_incomparable (T : LevelTree) {a b : ShellVertex T}
    (hne : a ≠ b) (hab : ¬ shellStrictDescendant T a b) (hba : ¬ shellStrictDescendant T b a) :
    Disjoint (shellVertexTube T a) (shellVertexTube T b) := by
  rcases a with ⟨d,v⟩
  rcases b with ⟨l,w⟩
  rcases lt_trichotomy d l with hlt | he | hgt
  · obtain ⟨e,h'⟩ := Nat.exists_eq_add_of_lt hlt
    have h : l=d+(e+1) := by omega
    clear h'
    subst l
    obtain hv | hv := nested_or_disjoint T d (e+1) v w
    · exact False.elim (hab ⟨e,rfl,hv⟩)
    · exact hv.symm
  · subst l
    have hv : v ≠ w := fun e => hne (congrArg (fun p => (⟨d,p⟩ : ShellVertex T)) e)
    exact disjoint_stdPath T d hv
  · obtain ⟨e,h'⟩ := Nat.exists_eq_add_of_lt hgt
    have h : d=l+(e+1) := by omega
    clear h'
    subst d
    obtain hv | hv := nested_or_disjoint T l (e+1) w v
    · exact False.elim (hba ⟨e,rfl,hv⟩)
    · exact hv

theorem shellStrictDescendant_frontier_pathConnected (T : LevelTree) {a b : ShellVertex T}
    (hd : shellStrictDescendant T a b) :
    IsPathConnected (frontier (shellVertexTube T b)) := by
  rcases b with ⟨l,w⟩
  cases l with
  | zero =>
    obtain ⟨e,h,_⟩ := hd
    change a.1+(e+1)=0 at h
    omega
  | succ l => exact literalSuccessorTube_frontier_pathConnected T l w

/-- The actual subtree prefix cut at a finite chosen antichain of
descendants. Each chosen tube stays with its full frontier. -/
def actualAntichainShell (T : LevelTree) (root : ShellVertex T)
    (leaves : Finset (ShellVertex T)) : Set Parameters :=
  shellVertexTube T root \ ⋃ a ∈ leaves, interior (shellVertexTube T a)

theorem actualAntichainShell_pathConnected (T : LevelTree) (root : ShellVertex T)
    (leaves : Finset (ShellVertex T))
    (hdesc : ∀ a ∈ leaves, shellStrictDescendant T root a)
    (hanti : ∀ a ∈ leaves, ∀ b ∈ leaves, a ≠ b → ¬ shellStrictDescendant T a b) :
    PathConnectedSpace (actualAntichainShell T root leaves) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sdiff_finset_interiors
    (literalStageTube_pathConnected T root.1 root.2) leaves (shellVertexTube T)
  · intro a ha
    exact (isCompact_range (continuous_stdPath T a.1 a.2)).isClosed
  · exact fun a ha => shellStrictDescendant_tubeInterior T (hdesc a ha)
  · intro a ha b hb hne
    exact shellVertexTube_disjoint_of_incomparable T hne (hanti a ha b hb hne)
      (hanti b hb a ha hne.symm)
  · exact fun a _ => literalStageTube_interior_nonempty T a.1 a.2
  · exact fun a ha => shellStrictDescendant_frontier_pathConnected T (hdesc a ha)

end Poincare4D.ActualFrontier
