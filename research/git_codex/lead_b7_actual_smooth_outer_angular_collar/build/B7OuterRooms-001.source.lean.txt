import B7OuterMotion

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.B7OuterCollar

open FiniteBranchingPlumbingTower (LevelTree)
open B7Thinning B7RetainedScale
open B7Parent (NormalDisk)
open DifferentialGeometry.Topology
open B7AngularRepair (Rooms)

variable {Q : LevelTree} {I : Rooms Q} (W : OuterRooms I)

private def readRadius (k : RootPort Q) (p : carrier (rootRooms Q) k) : ℝ :=
  ‖(coords (rootRooms Q) k p).2.val‖

private theorem continuous_readRadius (k : RootPort Q) : Continuous (readRadius (Q := Q) k) :=
  (continuous_subtype_val.comp (continuous_coords (rootRooms Q) k).snd).norm

private def readOpenRadius (k : RootPort Q) (p : openCarrier (rootRooms Q) k) : ℝ :=
  readRadius k ⟨p.val,openCarrier_subset (rootRooms Q) k p.property⟩

/-- The added annulus is open in the actual positive face, and its radial
width is exactly the chosen outer bound. -/
def outerWindow (k : RootPort Q) : Set (RootPositive Q) :=
  Subtype.val '' (readOpenRadius k ⁻¹' Ioi ((rootRooms Q).radius k - (W k).value))

theorem isOpen_outerWindow (k : RootPort Q) : IsOpen (outerWindow W k) := by
  let D := rootRooms Q
  have hc : Continuous (readOpenRadius (Q := Q) k) :=
    (continuous_readRadius k).comp (continuous_subtype_val.subtype_mk _)
  exact (open_openCarrier D k).isOpenMap_subtype_val _ (isOpen_Ioi.preimage hc)

theorem point_mem_outerWindow (k : RootPort Q)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k))
    (hlo : (rootRooms Q).radius k - (W k).value < ‖q.2.val‖)
    (hhi : ‖q.2.val‖ < (rootRooms Q).radius k) :
    point (rootRooms Q) k q ∈ outerWindow W k := by
  let D := rootRooms Q
  have ho : point D k q ∈ openCarrier D k := (point_open_iff D k q).2 hhi
  refine ⟨⟨_,ho⟩,?_,rfl⟩
  change D.radius k - (W k).value < ‖(coords D k ⟨point D k q,openCarrier_subset D k ho⟩).2.val‖
  rwa [coords_point]

theorem windows_disjoint (k j : RootPort Q) :
    Disjoint (outerWindow W k) (B7AngularRepair.bendWindow I j) := by
  rw [disjoint_left]
  rintro p ⟨x,hx,hxp⟩ ⟨y,hy,hyp⟩
  let D := rootRooms Q
  have hxK : p ∈ carrier D k := openCarrier_subset D k (hxp ▸ x.property)
  have hyJ : p ∈ carrier D j := openCarrier_subset D j (hyp ▸ y.property)
  by_cases h : j = k
  · subst j
    have he : (⟨x.val,openCarrier_subset D k x.property⟩ : carrier D k) =
        ⟨y.val,openCarrier_subset D k y.property⟩ := Subtype.ext (hxp.trans hyp.symm)
    change D.radius k - (W k).value <
      ‖(coords D k ⟨x.val,openCarrier_subset D k x.property⟩).2.val‖ at hx
    change ‖(coords D k ⟨y.val,openCarrier_subset D k y.property⟩).2.val‖ ∈
      Ioo (delta Q k - (I k).value) (delta Q k + (I k).value) at hy
    rw [he] at hx
    linarith [hy.2,(W k).separate]
  · exact disjoint_left.mp (disjoint_carrier D h) hyJ hxK

open Lean in
local macro "acceptedMoveOff" : term =>
  pure (mkIdent (((`_private.B7BendMotion).num 0 |>.str "Poincare4D" |>.str "B7AngularRepair").str "repairedMove_off"))

theorem move_agrees_off_outerWindows (u : unitInterval) (p : RootPositive Q)
    (hp : ∀ k, p ∉ outerWindow W k) :
    (motion W).move (u,p) = (B7AngularRepair.repairedMotion I).move (u,p) := by
  let D := rootRooms Q
  by_cases hc : ∃ k, p ∈ carrier D k
  · obtain ⟨k,hk⟩ := hc
    let q := coords D k ⟨p,hk⟩
    have he : point D k q = p := point_coords D k ⟨p,hk⟩
    rw [← he]
    by_cases hn : ‖q.2.val‖ ≤ D.radius k - (W k).value
    · exact move_agrees_below W k u q hn
    · have hr : ¬ ‖q.2.val‖ < D.radius k := fun h =>
        hp k (he ▸ point_mem_outerWindow W k q (lt_of_not_ge hn) h)
      exact move_agrees_boundary W k u q (le_antisymm
        (mem_closedBall_zero_iff.mp q.2.property) (le_of_not_gt hr))
  · have hh : ∀ k, p ∉ carrier D k := fun k hk => hc ⟨k,hk⟩
    rw [move_off W u p hh]
    exact (acceptedMoveOff I (p := (u,p)) hh).symm

private def coreCarrier (k : RootPort Q) : Set (RootPositive Q) :=
  Subtype.val '' (readRadius k ⁻¹' Iic ((rootRooms Q).radius k - (W k).value/2))

private theorem closed_coreCarrier (k : RootPort Q) : IsClosed (coreCarrier W k) :=
  (closed_carrier (rootRooms Q) k).isClosedMap_subtype_val _
    (isClosed_Iic.preimage (continuous_readRadius k))

/-- This ambient positive-face neighborhood includes both sides of the
boundary of the selected closed room and avoids all other rooms. -/
def identityRoom (k : RootPort Q) : Set (RootPositive Q) :=
  (coreCarrier W k ∪ ⋃ j : {j : RootPort Q // j ≠ k}, carrier (rootRooms Q) j.val)ᶜ

theorem isOpen_identityRoom (k : RootPort Q) : IsOpen (identityRoom W k) := by
  let other (j : {j : RootPort Q // j ≠ k}) : Set (RootPositive Q) :=
    carrier (rootRooms Q) j.val
  have hother : IsClosed (⋃ j, other j) :=
    isClosed_iUnion_of_finite (ι := {j : RootPort Q // j ≠ k}) (s := other)
      (fun j => closed_carrier (rootRooms Q) j.val)
  change IsOpen (coreCarrier W k ∪ ⋃ j, other j)ᶜ
  exact ((closed_coreCarrier W k).union hother).isOpen_compl

theorem point_mem_identityRoom (k : RootPort Q)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k))
    (hq : (rootRooms Q).radius k - (W k).value/2 < ‖q.2.val‖) :
    point (rootRooms Q) k q ∈ identityRoom W k := by
  let D := rootRooms Q
  have hmem := point_mem D k q
  rintro (⟨p,hp,he⟩ | hother)
  · have hh : p = (⟨point D k q,hmem⟩ : carrier D k) := Subtype.ext he
    change ‖(coords D k p).2.val‖ ≤ D.radius k - (W k).value/2 at hp
    rw [hh,coords_point] at hp
    exact (not_le_of_gt hq) hp
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hother
    exact disjoint_left.mp (disjoint_carrier D j.property) hj hmem

theorem identity_radius (k : RootPort Q) (p : carrier (rootRooms Q) k)
    (hp : p.val ∈ identityRoom W k) :
    (rootRooms Q).radius k - (W k).value/2 < ‖(coords (rootRooms Q) k p).2.val‖ := by
  by_contra! hn
  exact hp (Or.inl ⟨p,hn,rfl⟩)

theorem identity_avoids_other (k : RootPort Q) {p : RootPositive Q}
    (hp : p ∈ identityRoom W k) {j : RootPort Q} (hj : j ≠ k) :
    p ∉ carrier (rootRooms Q) j :=
  fun hm => hp (Or.inr (mem_iUnion.mpr ⟨⟨j,hj⟩,hm⟩))

theorem move_eq_id_on_room (k : RootPort Q) (u : unitInterval) {p : RootPositive Q}
    (hp : p ∈ identityRoom W k) : (motion W).move (u,p) = (u,p) := by
  let D := rootRooms Q
  by_cases h : p ∈ carrier D k
  · let q := coords D k ⟨p,h⟩
    have hcut := identity_radius W k ⟨p,h⟩ hp
    have he : point D k q = p := point_coords D k ⟨p,h⟩
    rw [← he]
    exact move_identity W k u q hcut.le
  · apply move_off W u p
    intro j hj
    by_cases he : j = k
    · exact h (he ▸ hj)
    · exact identity_avoids_other W k hp he hj

/-- Every boundary point in the accepted port coordinate lies in the
actual open identity room. -/
theorem boundary_mem_identityRoom (k : RootPort Q)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k))
    (hq : ‖q.2.val‖ = (rootRooms Q).radius k) :
    point (rootRooms Q) k q ∈ identityRoom W k :=
  point_mem_identityRoom W k q (by rw [hq]; linarith [(W k).pos])

end Poincare4D.B7OuterCollar
