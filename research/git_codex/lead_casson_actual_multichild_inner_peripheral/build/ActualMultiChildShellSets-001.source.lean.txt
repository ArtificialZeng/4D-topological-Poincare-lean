import ActualUnaryShellRadialGuard

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Function Metric
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀ parameterGauge)
open ActualDesignDatum (childChart continuous_childChart injective_childChart childChart_interior
  range_stdPattern_eq stdPattern_eq_chart parameterGauge_involutive)
open ActualDepthDesign (stdPath stdPath_succ continuous_stdPath injective_stdPath
  disjoint_stdPath stdPath_interior interiorP isOpen_image_interiorP)

def portChild (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) : Vertex T (n+1) :=
  (T.children n).symm ⟨v,k⟩

theorem portChild_read (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) :
    T.children n (portChild T n v k) = ⟨v,k⟩ :=
  (T.children n).apply_symm_apply _

def portChildTube (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) : Set Parameters :=
  range (stdPath T (n+1) (portChild T n v k))

def multiChildShell (T : LevelTree) (n : ℕ) (v : Vertex T n) : Set Parameters :=
  range (stdPath T n v) \ ⋃ j, interior (portChildTube T n v j)

def filledChildShell (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) : Set Parameters :=
  range (stdPath T n v) \ interior (portChildTube T n v k)

theorem portChildTube_subset_parent (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) :
    portChildTube T n v k ⊆ interior (range (stdPath T n v)) := by
  have he := ActualDesignComponents.std_child_interior T n (portChild T n v k)
  rw [portChild_read] at he
  exact he

theorem portChildTube_disjoint (T : LevelTree) (n : ℕ) (v : Vertex T n)
    {j k : Fin (T.kinkCount n v)} (h : j ≠ k) :
    Disjoint (portChildTube T n v j) (portChildTube T n v k) := by
  apply disjoint_stdPath T (n+1)
  intro he
  apply h
  have hf := congrArg (T.children n) he
  rw [portChild_read,portChild_read] at hf
  cases hf
  rfl

theorem multiChildShell_subset_filled (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) : multiChildShell T n v ⊆ filledChildShell T n v k := by
  intro x hx
  exact ⟨hx.1,fun h => hx.2 (mem_iUnion.mpr ⟨k,h⟩)⟩

/-- Filling the full literal sibling tori leaves exactly the actual
parent with the selected child's open interior removed. -/
theorem filledChildShell_eq_union_siblings (T : LevelTree) (n : ℕ)
    (v : Vertex T n) (k : Fin (T.kinkCount n v)) :
    filledChildShell T n v k =
      multiChildShell T n v ∪ ⋃ j : {j // j ≠ k}, portChildTube T n v j.val := by
  classical
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ ⋃ j, interior (portChildTube T n v j)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      have hne : j ≠ k := fun hEq => hx.2 (hEq ▸ hj)
      exact Or.inr (mem_iUnion.mpr ⟨⟨j,hne⟩,interior_subset hj⟩)
    · exact Or.inl ⟨hx.1,h⟩
  · rintro (hx | hx)
    · exact multiChildShell_subset_filled T n v k hx
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact ⟨interior_subset (portChildTube_subset_parent T n v j.val hj),
        fun h => disjoint_left.mp (portChildTube_disjoint T n v j.property) hj (interior_subset h)⟩

def selectedHostPlacement (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) : Parameters → Parameters :=
  stdPath T n v ∘ childChart (T.sign n v) k

theorem continuous_selectedHostPlacement (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) : Continuous (selectedHostPlacement T n v k) :=
  (continuous_stdPath T n v).comp (continuous_childChart _ k)

theorem injective_selectedHostPlacement (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) : Injective (selectedHostPlacement T n v k) :=
  (injective_stdPath T n v).comp (injective_childChart _ k)

theorem portChild_param_read (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) (a : Parameters) :
    stdPath T (n+1) (portChild T n v k) a =
      selectedHostPlacement T n v k
        (signedTubeParam₀ (xor (T.sign n v k) true) (parameterGauge true (T.sign n v k) a)) := by
  rw [stdPath_succ, portChild_read]
  exact congrArg (stdPath T n v) (stdPattern_eq_chart (T.sign n v) k a)

theorem portChildTube_eq_placement_image (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) :
    portChildTube T n v k =
      selectedHostPlacement T n v k '' range (signedTubeParam₀ (xor (T.sign n v k) true)) := by
  unfold portChildTube selectedHostPlacement
  rw [stdPath_succ, portChild_read, range_comp, range_stdPattern_eq, image_image]
  rfl

theorem selectedHostPlacement_preimage_child (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) :
    selectedHostPlacement T n v k ⁻¹' portChildTube T n v k =
      range (signedTubeParam₀ (xor (T.sign n v k) true)) := by
  rw [portChildTube_eq_placement_image, preimage_image_eq _ (injective_selectedHostPlacement T n v k)]

theorem portChildTube_subset_host_interior (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) :
    portChildTube T n v k ⊆ interior (range (selectedHostPlacement T n v k)) := by
  have ho := isOpen_image_interiorP (continuous_selectedHostPlacement T n v k)
    (injective_selectedHostPlacement T n v k) (fun p _ =>
      stdPath_interior T n v _ (childChart_interior (T.sign n v) k p))
  refine Subset.trans ?_ (interior_maximal (image_subset_range _ _) ho)
  rw [portChildTube_eq_placement_image]
  exact image_mono (fun _ ⟨a,ha⟩ => ha ▸ signedTubeParam₀_strict_ambient _ a)

end Poincare4D.ActualFrontier
