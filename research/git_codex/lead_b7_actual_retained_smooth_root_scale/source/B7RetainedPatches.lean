import B7RetainedRoot

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Metric
open scoped ContinuousMap
namespace Poincare4D.B7RetainedScale

open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open PlacementContractR3 (Stage rootMark)
open Thm51Rows34 (blockIn_injective)
open PlacementContract (negativeFace positiveFace)
open GlobalSelfPlumbing (normalRadius)
open SmoothStageLead SeamCompression B7Thinning B7Theorem42Actual
open DifferentialGeometry.Topology
open B7Parent (NormalDisk zeroRead closedImage openImage closedPatch openPatch patchCoordinates)

abbrev Retained (Q : LevelTree) := retained Q (half Q) (half_pos Q) (half_lt_one Q)
abbrev OldScale (Q : LevelTree) := B7OffSeam.cylinderScale (Q := Q)
abbrev collar (Q : LevelTree) (k : RootPort Q) := (certifiedCollars Q).seam (rootSeam Q k)
abbrev delta (Q : LevelTree) (k : RootPort Q) := (rootSeam Q k).delta
abbrev seamRadius (Q : LevelTree) (k : RootPort Q) := delta Q k / 2

def portIndex (Q : LevelTree) (k : RootPort Q) : B7Parent.RootSeam Q 3 :=
  ⟨rootSeam Q k,rfl⟩

theorem portIndex_injective (Q : LevelTree) : Injective (portIndex Q) := by
  intro k j he
  have hj := congrArg (fun x : B7Parent.RootSeam Q 3 => B7BBranch.seamPort x.val) he
  simp only [portIndex,B7BBranch.seamPort_theorem42RootSeam] at hj
  exact Fin.ext (congrArg (fun a : PortIndex Q 0 => a.2.val) hj)

structure RootRooms (Q : LevelTree) where
  radius : RootPort Q → ℝ
  lower : ∀ k, delta Q k < radius k
  upper : ∀ k, radius k < delta Q k + (collar Q k).ε
  away : ∀ k, Disjoint (closedImage (collar Q k) (radius k)) (range (rootMark Q 3))
  disjoint : Pairwise (fun i j => Disjoint (closedImage (collar Q i) (radius i))
    (closedImage (collar Q j) (radius j)))

/-- Certified expanded rooms at all original root ports. -/
def rootRooms (Q : LevelTree) : RootRooms Q := by
  let F := B7Parent.exists_simultaneous_expanded_parentPatches
    (fun i : B7Parent.RootSeam Q 3 => (certifiedCollars Q).seam i.val)
  let e := F.choose
  have h := F.choose_spec
  refine ⟨fun k => delta Q k + e (portIndex Q k),?_,?_,?_,?_⟩
  · intro k
    linarith [(h.1 (portIndex Q k)).1]
  · intro k
    have he : e (portIndex Q k) < (collar Q k).ε := (h.1 (portIndex Q k)).2.1
    linarith
  · exact fun k => (h.1 (portIndex Q k)).2.2.1
  · intro i j hij
    change Disjoint
      (closedImage ((certifiedCollars Q).seam (portIndex Q i).val) ((portIndex Q i).val.delta + e (portIndex Q i)))
      (closedImage ((certifiedCollars Q).seam (portIndex Q j).val) ((portIndex Q j).val.delta + e (portIndex Q j)))
    exact h.2 (i := portIndex Q i) (j := portIndex Q j) (fun he => hij (portIndex_injective Q he))

variable {Q : LevelTree} (D : RootRooms Q) (k : RootPort Q)

def carrier : Set (RootPositive Q) :=
  (fun p : RootPositive Q => rootIn Q p.val) ⁻¹' closedImage (collar Q k) (D.radius k)

def openCarrier : Set (RootPositive Q) :=
  (fun p : RootPositive Q => rootIn Q p.val) ⁻¹' openImage (collar Q k) (D.radius k)

theorem closed_carrier : IsClosed (carrier D k) :=
  (B7Parent.isCompact_closedImage (collar Q k) (D.upper k)).isClosed.preimage
    ((rootIn Q).continuous.comp continuous_subtype_val)

def boundaryBack : C(RootPositive Q, B7Parent.ParentBoundary (rootSeam Q k)) :=
  ⟨fun p => (seamToRoot Q k).symm (positiveIn Q p),
    (seamToRoot Q k).symm.continuous.comp (positiveIn Q).continuous⟩

theorem boundaryBack_stage (p : RootPositive Q) :
    B7Parent.boundaryIn (rootSeam Q k) (boundaryBack k p) = rootIn Q p.val := by
  rw [← seamToRoot_stage Q k]
  change rootBoundaryIn Q ((seamToRoot Q k) ((seamToRoot Q k).symm (positiveIn Q p))) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem open_openCarrier : IsOpen (openCarrier D k) := by
  have he : openCarrier D k = boundaryBack k ⁻¹' openPatch (collar Q k) (D.radius k) := by
    ext p
    change rootIn Q p.val ∈ openImage (collar Q k) (D.radius k) ↔
      B7Parent.boundaryIn _ (boundaryBack k p) ∈ openImage (collar Q k) (D.radius k)
    rw [boundaryBack_stage]
  rw [he]
  exact (B7Parent.isOpen_openPatch (collar Q k) (D.upper k).le).preimage (boundaryBack k).continuous

theorem openCarrier_subset : openCarrier D k ⊆ carrier D k := by
  rintro p ⟨x,hx,he⟩
  exact ⟨x,(show ‖x.2‖ < D.radius k from hx).le,he⟩

theorem disjoint_carrier (D : RootRooms Q) : Pairwise (fun i j => Disjoint (carrier D i) (carrier D j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro p hi hj
  exact disjoint_left.mp (D.disjoint hij) hi hj

theorem avoids_negative {p : RootPositive Q} (hp : p ∈ carrier D k) :
    p.val ∉ negativeFace (RootSign Q) := by
  rintro ⟨t,ht⟩
  exact (disjoint_left.mp (D.away k)) hp ⟨t,congrArg (rootIn Q) ht⟩

def back (p : carrier D k) : closedPatch (collar Q k) (D.radius k) :=
  ⟨boundaryBack k p.val, by
    change B7Parent.boundaryIn _ (boundaryBack k p.val) ∈ closedImage (collar Q k) (D.radius k)
    rw [boundaryBack_stage]
    exact p.property⟩

def coords (p : carrier D k) : loopCircle × NormalDisk (D.radius k) :=
  (patchCoordinates (collar Q k) (D.upper k)).symm (back D k p)

theorem continuous_coords : Continuous (coords D k) :=
  (patchCoordinates (collar Q k) (D.upper k)).symm.continuous.comp
    (((boundaryBack k).continuous.comp continuous_subtype_val).subtype_mk _)

def point (p : loopCircle × NormalDisk (D.radius k)) : RootPositive Q := by
  let b := (patchCoordinates (collar Q k) (D.upper k) p)
  let v := seamToRoot Q k b.val
  have h : rootBoundaryIn Q v ∈ closedImage (collar Q k) (D.radius k) := by
    rw [seamToRoot_stage]
    exact b.property
  refine ⟨v.val,subset_closure ⟨v.property,?_⟩⟩
  rintro ⟨x,hx⟩
  exact disjoint_left.mp (D.away k) h ⟨x,congrArg (rootIn Q) hx⟩

theorem point_mem (p : loopCircle × NormalDisk (D.radius k)) : point D k p ∈ carrier D k := by
  change rootBoundaryIn Q (seamToRoot Q k
    ((patchCoordinates (collar Q k) (D.upper k)) p).val) ∈ closedImage (collar Q k) (D.radius k)
  rw [seamToRoot_stage]
  exact ((patchCoordinates (collar Q k) (D.upper k)) p).property

theorem coords_point (p : loopCircle × NormalDisk (D.radius k)) :
    coords D k ⟨point D k p,point_mem D k p⟩ = p := by
  unfold coords
  apply (patchCoordinates (collar Q k) (D.upper k)).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change (seamToRoot Q k).symm (seamToRoot Q k _) = _
  rw [Homeomorph.symm_apply_apply]

theorem point_coords (p : carrier D k) : point D k (coords D k p) = p.val := by
  apply Subtype.ext
  change (seamToRoot Q k ((patchCoordinates (collar Q k) (D.upper k)) (coords D k p)).val).val = _
  rw [coords,Homeomorph.apply_symm_apply]
  change (seamToRoot Q k ((seamToRoot Q k).symm (positiveIn Q p.val))).val = _
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem point_stage (t : ℝ) (z : NormalDisk (D.radius k)) :
    rootIn Q (point D k ((t : loopCircle),z)).val = zeroRead (collar Q k) (t,z.val) := by
  change rootBoundaryIn Q (seamToRoot Q k ((patchCoordinates (collar Q k) (D.upper k)) ((t : loopCircle),z)).val) = _
  rw [seamToRoot_stage,B7Parent.boundaryIn_patchCoordinates]

theorem point_open_iff (p : loopCircle × NormalDisk (D.radius k)) :
    point D k p ∈ openCarrier D k ↔ ‖p.2.val‖ < D.radius k := by
  change rootBoundaryIn Q (seamToRoot Q k ((patchCoordinates (collar Q k) (D.upper k)) p).val) ∈ openImage (collar Q k) (D.radius k) ↔ _
  rw [seamToRoot_stage]
  exact B7Parent.patchCoordinates_mem_open (collar Q k) (D.upper k) p

theorem attaching_mem_carrier (j : RootPort Q)
    (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q j))) :
    rootAttach Q j p ∈ carrier D j := by
  change rootIn Q (rootAttach Q j p).val ∈ closedImage (collar Q j) (D.radius j)
  rw [rootAttach_stage]
  obtain ⟨t,_,hz,he⟩ := B7Parent.exists_zeroRead_mark (collar Q j) p
  exact ⟨_,hz.trans (D.lower j).le,he⟩

/-- On the chosen original port carrier the retained set is the closed
half-radius normal disk, with the phase untouched. -/
theorem point_retained_iff (p : loopCircle × NormalDisk (D.radius k)) :
    point D k p ∈ Retained Q ↔ ‖p.2.val‖ ≤ seamRadius Q k := by
  obtain ⟨t,ht⟩ := (QuotientAddGroup.mk_surjective (α := ℝ)
    (s := AddSubgroup.zmultiples (1 : ℝ))) p.1
  rcases p with ⟨phase,z⟩
  change (t : loopCircle) = phase at ht
  subst phase
  let C := collar Q k
  let δ := delta Q k
  let L := half Q (rootPort Q k)
  have hL : L = (1:ℝ)/2 := rfl
  have hδ : 0 < δ := C.ε_pos.trans C.ε_lt
  have hR : 0 < normalRadius := by norm_num [normalRadius]
  have hz := mem_closedBall_zero_iff.mp z.property
  constructor
  · intro hp
    rcases hp with hp | hp
    · obtain ⟨j,w,hw⟩ := mem_iUnion.mp hp
      have hj : j = k := by
        by_contra hn
        have hpc : point D k ((t : loopCircle),z) ∈ carrier D j :=
          hw ▸ attaching_mem_carrier D j (compressMark (half Q (rootPort Q j)) (half_pos Q _) (half_lt_one Q _) w)
        exact disjoint_left.mp (disjoint_carrier D hn) hpc (point_mem D k _)
      subst j
      let w' := compressMark L (half_pos Q _) (half_lt_one Q _) w
      obtain ⟨u,_,hu,he⟩ := B7Parent.exists_zeroRead_mark C w'
      have hread : zeroRead C (u,(δ / normalRadius) • (w'.2 : ℂ)) =
          zeroRead C (t,z.val) := by
        rw [he,← rootAttach_stage Q k w',← point_stage D k t z]
        exact congrArg (fun x : RootPositive Q => rootIn Q x.val) hw
      have h1 := B7Parent.zeroCoord_mem_model C (hu.trans_lt (lt_add_of_pos_right _ C.ε_pos)) (t := u)
      have h2 := B7Parent.zeroCoord_mem_model C (hz.trans_lt (D.upper k)) (t := t)
      have heq := (C.inj _ h1 _ h2 hread).1
      change z.val = (δ / normalRadius) • (L • (w.2 : ℂ)) at heq
      rw [heq, norm_smul, norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos (div_pos hδ hR),abs_of_pos (half_pos Q (rootPort Q k))]
      have hwR := mem_closedBall_zero_iff.mp w.2.property
      calc
        _ ≤ δ / normalRadius * (L * normalRadius) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwR (half_pos Q _).le) (div_pos hδ hR).le
        _ = seamRadius Q k := by change _ = δ/2; rw [hL]; field_simp
    · exact (avoids_negative D k (point_mem D k _) hp).elim
  · intro hp
    let q : ℂ × ℂ := ((t : ℂ), (2 : ℝ) • z.val)
    have hq : ‖q.2‖ ≤ δ := by
      change ‖(2 : ℝ) • z.val‖ ≤ δ
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2 : ℝ))]
      change ‖z.val‖ ≤ δ/2 at hp
      linarith
    obtain ⟨u,v,_,_,hv₁,hv₂,_,he,_⟩ :=
      depthZero_read C 1 (half_pos Q (rootPort Q k)) (half_lt_one Q (rootPort Q k))
        (Complex.ofReal_im t) hq
    have hv : v = compressMark L (half_pos Q _) (half_lt_one Q _) u := Prod.ext hv₁ (Subtype.ext hv₂)
    have hk : compressCoord 1 L q = ((t : ℂ), z.val) := by
      apply Prod.ext
      · rfl
      change (scale 1 L 0) • ((2 : ℝ) • z.val) = z.val
      simp [scale,hL]
    have hread : rootIn Q (rootAttach Q k (compressMark L (half_pos Q _) (half_lt_one Q _) u)).val =
        rootIn Q (point D k ((t : loopCircle),z)).val := by
      rw [rootAttach_stage,← hv,← he,hk,point_stage]
      rfl
    have heq := Thm51Rows34.blockIn_injective Q 3 0 (Nat.zero_le 3) (FiniteBranchingPlumbingTower.rootVertex Q) hread
    exact Or.inl (mem_iUnion.mpr ⟨k,u,Subtype.ext heq⟩)

end Poincare4D.B7RetainedScale
