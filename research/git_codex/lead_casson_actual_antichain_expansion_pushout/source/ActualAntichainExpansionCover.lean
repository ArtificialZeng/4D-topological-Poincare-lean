import ActualAntichainExpansionMargins

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier.AntichainExpansion
open Set Topology Function Metric
open FiniteBranchingPlumbingTower (LevelTree)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignDatum (PrototypeAmbient)
open ActualDepthDesign (continuous_stdPath)

variable {T : LevelTree} (E : AntichainExpansion T) (W : E.RadialWindow)

theorem oldShell_closed : IsClosed E.oldShell :=
  (isCompact_range (continuous_stdPath T E.root.1 E.root.2)).isClosed.sdiff
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior)

def leftOpen : Set E.total :=
  (Subtype.val : E.total → Parameters) ⁻¹' (E.closedDisk W.lower)ᶜ

def rightOpen : Set E.total :=
  (Subtype.val : E.total → Parameters) ⁻¹' E.openDisk W.upper

theorem leftOpen_open : IsOpen (E.leftOpen W) :=
  (E.closedDisk_compact W.lower (E.lower_inside W)).isClosed.isOpen_compl.preimage continuous_subtype_val

theorem rightOpen_open : IsOpen (E.rightOpen W) :=
  (E.openDisk_open W.upper).preimage continuous_subtype_val

theorem cover_union : E.leftOpen W ∪ E.rightOpen W = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x.val ∈ E.closedDisk W.lower
  · exact Or.inr (E.closedDisk_subset_openDisk (W.lower_lt.trans W.upper_lt) hx)
  · exact Or.inl hx

def oldIntoTotal : C(E.oldShell,E.total) :=
  ContinuousMap.inclusion subset_union_left

def newIntoTotal : C(E.newShell,E.total) :=
  ContinuousMap.inclusion subset_union_right

theorem old_mem_leftOpen {x : E.total} (hx : x.val ∈ E.oldShell) : x ∈ E.leftOpen W := by
  rintro ⟨p,hp,he⟩
  have hpOld : E.collarChart p ∈ E.oldShell := by rw [he]; exact hx
  have h := (E.collar_in_prefix_iff p).mp hpOld
  exact (not_le_of_gt (W.lower_lt.trans_le h)) hp

theorem new_mem_rightOpen {x : E.total} (hx : x.val ∈ E.newShell) : x ∈ E.rightOpen W := by
  apply E.closedDisk_subset_openDisk W.upper_lt
  rw [E.closedDisk_two]
  exact hx.1

def rawAnnulus : Set PrototypeAmbient := {p | W.lower < ‖p.2‖ ∧ ‖p.2‖ < W.upper}

/-- The open overlap is the complete charted annulus at the selected
original frontier, with all other compact tubes outside the chart. -/
def overlapHomeomorph : E.rawAnnulus W ≃ₜ (E.leftOpen W ∩ E.rightOpen W : Set _) := by
  let c := E.collarChart
  let H := E.collarChart_openEmbedding.isEmbedding.toHomeomorph
  let S := E.leftOpen W ∩ E.rightOpen W
  let f₀ : E.rawAnnulus W → E.chartGuard :=
    fun p => ⟨p.val,W.upper_inside (show ‖p.val.2‖ ≤ W.upper from p.property.2.le)⟩
  let g₀ : S → range c := fun x => by
    refine ⟨x.val.val,?_⟩
    obtain ⟨p,_,hp⟩ := x.property.2
    exact ⟨p,hp⟩
  let g : S → E.chartGuard := H.symm ∘ g₀
  have hg (x : S) : c (g x) = x.val.val := congrArg Subtype.val (H.apply_symm_apply (g₀ x))
  have hgc : Continuous g := H.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  refine
    { toFun := fun p => ⟨⟨c (f₀ p),E.collar_in_total_of_lower W (f₀ p) p.property.1.le⟩,?_,?_⟩
      invFun := fun x => ⟨(g x).val,?_,?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := (continuous_subtype_val.comp hgc).subtype_mk _ }
  · exact fun h => (not_le_of_gt p.property.1) ((E.mem_closedDisk_iff (f₀ p) W.lower).mp h)
  · exact (E.mem_openDisk_iff (f₀ p) W.upper).mpr p.property.2
  · apply lt_of_not_ge
    intro h
    apply x.property.1
    rw [← hg x]
    exact (E.mem_closedDisk_iff (g x) W.lower).mpr h
  · apply (E.mem_openDisk_iff (g x) W.upper).mp
    rw [hg x]
    exact x.property.2
  · intro p
    apply Subtype.ext
    change (g _).val = (f₀ p).val
    refine congrArg (Subtype.val : E.chartGuard → PrototypeAmbient) ?_
    exact E.collarChart_openEmbedding.injective (hg _)
  · intro x
    exact Subtype.ext (Subtype.ext (hg x))
  · exact ((c.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _).subtype_mk _

theorem overlapHomeomorph_read (p : E.rawAnnulus W) :
    (E.overlapHomeomorph W p).val.val =
      E.collarChart ⟨p.val,W.upper_inside (show ‖p.val.2‖ ≤ W.upper from p.property.2.le)⟩ :=
  rfl

end Poincare4D.ActualFrontier.AntichainExpansion
