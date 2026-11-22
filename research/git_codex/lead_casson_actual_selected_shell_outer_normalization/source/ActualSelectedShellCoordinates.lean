import ActualSelectedShellAmbient
import ActualWhiteheadOuterGroup

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Metric Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualDesignOpenCharts (toPair childHomeo_toPair)
open ActualDepthDesign (stdPath)
open ActualDesignDatum (childChart signedTube_parent_radius_bound continuous_toPair_parameter
  injective_toPair_parameter prototypeExterior)

private def equivClosedRawDisk : Parameters ≃ₜ rawRadialClosedDisk 2 where
  toFun p := ⟨toPair p,mem_closedBall_zero_iff.mp p.2.property⟩
  invFun := closedParametersOfRaw
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toPair_parameter.subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

/-- This is the original closed parent parameter solid torus, with its full
outer torus fixed and the actual selected host read on all radius-one points. -/
theorem exists_selectedParentNormalization {m : ℕ} (sign : Fin m → Bool) (k : Fin m) :
    ∃ H : Parameters ≃ₜ Parameters,
      (∀ p, ‖(p.2 : ℂ)‖ = 2 → H p = p) ∧
      (∀ p, ‖(p.2 : ℂ)‖ ≤ 1 → H p = childChart sign k p) := by
  obtain ⟨H,hout,hin⟩ := exists_selectedShellAmbientNormalization sign k
  have hClosed (p : Real.Angle × ℂ) : p ∈ rawRadialClosedDisk 2 ↔ H p ∈ rawRadialClosedDisk 2 := by
    change ‖p.2‖ ≤ 2 ↔ ‖(H p).2‖ ≤ 2
    constructor
    · intro hp
      by_contra h
      have he : H (H p) = H p := hout (H p) (le_of_lt (lt_of_not_ge h))
      exact h ((H.injective he).symm ▸ hp)
    · intro hp
      by_contra h
      rw [hout p (le_of_lt (lt_of_not_ge h))] at hp
      exact h hp
  let J := H.subtype hClosed
  let e := equivClosedRawDisk
  refine ⟨e.trans (J.trans e.symm),?_,?_⟩
  · intro p hp
    apply injective_toPair_parameter
    change H (toPair p) = toPair p
    exact hout _ hp.ge
  · intro p hp
    apply injective_toPair_parameter
    change H (toPair p) = toPair (childChart sign k p)
    rw [hin _ hp,childHomeo_toPair]

def selectedParentNormalization {m : ℕ} (sign : Fin m → Bool) (k : Fin m) :
    Parameters ≃ₜ Parameters :=
  Classical.choose (exists_selectedParentNormalization sign k)

theorem selectedParentNormalization_outer {m : ℕ} (sign : Fin m → Bool) (k : Fin m)
    (p : Parameters) (hp : ‖(p.2 : ℂ)‖ = 2) :
    selectedParentNormalization sign k p = p :=
  (Classical.choose_spec (exists_selectedParentNormalization sign k)).1 p hp

theorem selectedParentNormalization_inner {m : ℕ} (sign : Fin m → Bool) (k : Fin m)
    (p : Parameters) (hp : ‖(p.2 : ℂ)‖ ≤ 1) :
    selectedParentNormalization sign k p = childChart sign k p :=
  (Classical.choose_spec (exists_selectedParentNormalization sign k)).2 p hp

variable (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v))

def selectedParentCoordinates : Parameters ≃ₜ range (stdPath T n v) :=
  (selectedParentNormalization (T.sign n v) k).trans (parentPortCoordinates T n v)

theorem selectedParentCoordinates_outer (p : Parameters) (hp : ‖(p.2 : ℂ)‖ = 2) :
    (selectedParentCoordinates T n v k p).val = stdPath T n v p := by
  change stdPath T n v (selectedParentNormalization (T.sign n v) k p) = _
  rw [selectedParentNormalization_outer _ _ p hp]

theorem selectedParentCoordinates_prototype (p : Parameters) :
    (selectedParentCoordinates T n v k (signedTubeParam₀ (xor (T.sign n v k) true) p)).val =
      selectedHostPlacement T n v k (signedTubeParam₀ (xor (T.sign n v k) true) p) := by
  have h := (signedTube_parent_radius_bound (xor (T.sign n v k) true) p).trans
    (by norm_num : (1/4+1/64 : ℝ) ≤ 1)
  change stdPath T n v (selectedParentNormalization (T.sign n v) k _) = _
  rw [selectedParentNormalization_inner _ _ _ h]
  rfl

theorem selectedParentCoordinates_child_image :
    (fun p => (selectedParentCoordinates T n v k p).val) ''
        range (signedTubeParam₀ (xor (T.sign n v k) true)) = portChildTube T n v k := by
  rw [portChildTube_eq_placement_image]
  apply image_congr
  rintro p ⟨a,rfl⟩
  exact selectedParentCoordinates_prototype T n v k a

private theorem preimage_interior_inside {X : Type*} [TopologicalSpace X] {A B : Set X}
    (h : B ⊆ interior A) : (Subtype.val : A → X) ⁻¹' interior B =
      interior ((Subtype.val : A → X) ⁻¹' B) := by
  let i : A → X := Subtype.val
  apply le_antisymm (preimage_interior_subset_interior_preimage continuous_subtype_val)
  intro z hz
  obtain ⟨O,ho,he⟩ := isOpen_induced_iff.mp (isOpen_interior (s := i ⁻¹' B))
  have hzB : z.val ∈ B := show z ∈ i ⁻¹' B from interior_subset hz
  have hzO : z.val ∈ O := by
    change z ∈ i ⁻¹' O
    rw [he]
    exact hz
  have hs : O ∩ interior A ⊆ B := by
    intro x hx
    let y : A := ⟨x,interior_subset hx.2⟩
    have hy : y ∈ i ⁻¹' O := hx.1
    rw [he] at hy
    exact show y ∈ i ⁻¹' B from interior_subset hy
  exact interior_maximal hs (ho.inter isOpen_interior) ⟨hzO,h hzB⟩

theorem selectedParentCoordinates_preimage_child_interior :
    (fun p => (selectedParentCoordinates T n v k p).val) ⁻¹'
        interior (portChildTube T n v k) =
      interior (range (signedTubeParam₀ (xor (T.sign n v k) true))) := by
  let E := selectedParentCoordinates T n v k
  let i : range (stdPath T n v) → Parameters := Subtype.val
  have hi : Injective (fun p => (E p).val) := Subtype.val_injective.comp E.injective
  change E ⁻¹' (i ⁻¹' interior (portChildTube T n v k)) = _
  rw [preimage_interior_inside (portChildTube_subset_parent T n v k),
    E.isOpenMap.preimage_interior_eq_interior_preimage E.continuous]
  apply congrArg interior
  change (fun p => (E p).val) ⁻¹' _ = _
  rw [← selectedParentCoordinates_child_image T n v k]
  exact preimage_image_eq _ hi

private def exteriorSubtypeHomeomorph {X : Type*} [TopologicalSpace X] (A B : Set X) :
    {p : A // p.val ∉ B} ≃ₜ (A \ B : Set X) where
  toFun p := ⟨p.val.val,p.val.property,p.property⟩
  invFun p := ⟨⟨p.val,p.property.1⟩,p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The full original parent exterior, with only the selected open child removed. -/
def selectedFilledShellHomeomorph :
    prototypeExterior (xor (T.sign n v k) true) ≃ₜ filledChildShell T n v k :=
  ((selectedParentCoordinates T n v k).subtype (fun p => by
    change (p ∉ interior (range (signedTubeParam₀ (xor (T.sign n v k) true)))) ↔
      (p ∉ (fun x => (selectedParentCoordinates T n v k x).val) ⁻¹' interior (portChildTube T n v k))
    rw [selectedParentCoordinates_preimage_child_interior])).trans (exteriorSubtypeHomeomorph _ _)

theorem selectedFilledShellHomeomorph_read (p : prototypeExterior (xor (T.sign n v k) true)) :
    (selectedFilledShellHomeomorph T n v k p).val =
      (selectedParentCoordinates T n v k p.val).val :=
  rfl

end Poincare4D.ActualFrontier
