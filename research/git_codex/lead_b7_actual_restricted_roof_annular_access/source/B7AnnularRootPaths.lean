import B7AnnularPathDetour
import B7AnnularCornerFree
import B7AnnularRooms

/-! Complete root-side exterior paths using the original marked replacement rooms. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
namespace Poincare4D.B7AnnularAccess
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7RestrictedRoof
open B7WholeExterior (positiveExterior positiveExterior_eq negativeCorner childExterior)
open B7Thinning (RootPort rootPort newAttach)
open B7Theorem42Actual (half half_pos half_lt_one certifiedCollars childMap actualPlacement adjustedFamily)
open B7RoofCover (seam torus face_branch_overlap)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
local notation "D" => radii h41 G pin
local notation "J" => coverInput G pin

include h41 in
/-- Each actual removed closed attaching mark is inside its own open detour tube. -/
theorem removed_mark_inside (k : RootPort Q) {r : ℝ}
    (hδ : (1 / 2 : ℝ) * (seam Q (rootPort Q k)).val.delta < r)
    (hr : r ≤ (seam Q (rootPort Q k)).val.delta) :
    B7Roof.positiveFace Q ∩ newAttach Q (half Q) (half_pos Q) (half_lt_one Q) k ⊆
      openTube G pin (rootPort Q k) r := by
  intro x hx
  let a := rootPort Q k
  have hchild : x ∈ range (childMap h41 G pin (certifiedCollars Q) a) :=
    ((Set.ext_iff.mp (B7WholeExterior.oldRoot_inter_child h41 G pin (certifiedCollars Q) k) x).2 hx.2).2
  have hb := ((adjustedFamily h41 G pin (certifiedCollars Q)).child a).range_subset hchild
  have hh : x ∈ torus Q a := (Set.ext_iff.mp (face_branch_overlap D a) x).1 ⟨hx.1,hb⟩
  have hn : x ∉ outside h41 G pin := by
    intro he
    exact he ((Set.ext_iff.mp (actualPlacement h41 G pin).whole_image x).2
      (Or.inr (mem_iUnion.mpr ⟨a,hchild⟩)))
  change x ∈ SmoothStageLead.closedSeam Q 3 (seam Q a).val at hh
  rw [← B7Parent.closedImage_delta ((J).collar a)] at hh
  obtain ⟨⟨t,z⟩,hd,rfl⟩ := hh
  have hl : ‖z‖ ≤ (1 / 2 : ℝ) * (seam Q a).val.delta :=
    le_of_not_gt (fun hz => hn ((zero_torus_outside_iff h41 G pin a t hd).2 hz))
  exact (zeroRead_mem_open_iff G pin a hr t hd).2 (hl.trans_lt hδ)

include h41 G pin in
/-- Any two surviving points of the original positive face have an exterior connector.
Each temporary closed detour tube is chosen to miss both given endpoints. -/
theorem positiveExterior_join {x y : Stage Q 3}
    (hx : x ∈ positiveExterior Q) (hy : y ∈ positiveExterior Q) :
    JoinedIn (positiveExterior Q) x y := by
  have hc (p : Stage Q 3) (hp : p ∈ positiveExterior Q) : p ∈ cornerFree Q :=
    ⟨hp.1,fun h => hp.2 (Or.inr h)⟩
  let x₀ : cornerFree Q := ⟨x,hc x hx⟩
  let y₀ : cornerFree Q := ⟨y,hc y hy⟩
  obtain ⟨r,hr⟩ := simultaneous_endpoint_rooms h41 G pin
    ((Set.ext_iff.mp (positiveExterior_eq h41 G pin) x).1 hx).2
    ((Set.ext_iff.mp (positiveExterior_eq h41 G pin) y).1 hy).2
  let K (a : PortIndex Q 0) : Set ↥(cornerFree Q) := Subtype.val ⁻¹' closedTube G pin a (r a)
  let U (a : PortIndex Q 0) : Set ↥(cornerFree Q) := Subtype.val ⁻¹' openTube G pin a (r a)
  have ho (a : PortIndex Q 0) : IsOpen (U a) := by
    obtain ⟨V,hV,he⟩ := openTube_trace G pin a (hr a).2.1.le
    have htrace : U a = Subtype.val ⁻¹' V := by
      ext p
      have hf := p.property.1
      exact ⟨fun hp => ((Set.ext_iff.mp he p.val).1 ⟨hp,hf⟩).1,
        fun hp => ((Set.ext_iff.mp he p.val).2 ⟨hp,hf⟩).1⟩
    rw [htrace]
    exact hV.preimage continuous_subtype_val
  have hk (a : PortIndex Q 0) : IsClosed (K a) :=
    (closedTube_isClosed G pin a (hr a).2.1.le).preimage continuous_subtype_val
  have hb (a : PortIndex Q 0) : IsPathConnected (K a \ U a) := by
    have hδ := B7RoofCover.seam_delta_pos J a
    have hpos : 0 < r a := lt_trans (by positivity : 0 < (1 / 2 : ℝ) * (seam Q a).val.delta)
      (hr a).1
    let : PathConnectedSpace ↥(closedTube G pin a (r a) \ openTube G pin a (r a)) :=
      isPathConnected_iff_pathConnectedSpace.mp (tube_boundary_pathConnected h41 G pin a hpos (hr a).2.1.le)
    let e := B7Exterior.relativeHomeo
      (show closedTube G pin a (r a) \ openTube G pin a (r a) ⊆ cornerFree Q from
        sdiff_subset.trans (closedTube_safe_corner h41 G pin a (hr a).2.1.le))
    exact isPathConnected_iff_pathConnectedSpace.mpr e.pathConnectedSpace
  have hd : Pairwise fun a b => Disjoint (K a) (K b) := by
    intro a b hab
    exact (closedTube_disjoint h41 G pin r (fun c => (hr c).2.1.le) hab).preimage Subtype.val
  have h0 : Joined x₀ y₀ := (cornerFree_join Q x₀.property y₀.property).joined_subtype
  have h1 := joinedIn_remove_finite U K h0 ho hk
    (fun a => preimage_mono (openTube_subset_closed G pin a (r a))) hb hd
    (fun a => (hr a).2.2.1) (fun a => (hr a).2.2.2)
  refine (h1.map continuous_subtype_val.continuousOn).mono ?_
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨p.property.1,?_⟩
  rintro (hm | hc)
  · obtain ⟨k,hk⟩ := mem_iUnion.mp hm
    let a := rootPort Q k
    have hbad := removed_mark_inside h41 G pin k (hr a).1 (hr a).2.1.le ⟨p.property.1,hk⟩
    exact (mem_iInter.mp hp a) hbad
  · exact p.property.2 hc

/-- A chosen complete connector between exact surviving positive-face points. -/
def positiveExteriorPath (x y : positiveExterior Q) : Path x y :=
  (positiveExterior_join h41 G pin x.property y.property).joined_subtype.somePath

include h41 G pin in
theorem positiveExterior_pathConnected_of_nonempty (h : (positiveExterior Q).Nonempty) :
    IsPathConnected (positiveExterior Q) :=
  isPathConnected_iff.mpr ⟨h,fun _ hx _ hy => positiveExterior_join h41 G pin hx hy⟩

def anchorFace (a : PortIndex Q 0) : positiveExterior Q :=
  ⟨(annularAnchor h41 G pin a).val,
    (Set.ext_iff.mp (positiveExterior_eq h41 G pin) _).2
      ⟨((Set.ext_iff.mp (face_branch_overlap D a) _).2 (annularAnchor h41 G pin a).property.1).1,
        (annularAnchor h41 G pin a).property.2⟩⟩

/-- The connector starts at the specified exterior point and ends at the exact accepted anchor. -/
def rootAnnularPath (x : positiveExterior Q) (a : PortIndex Q 0) :
    Path x (anchorFace h41 G pin a) :=
  positiveExteriorPath h41 G pin x (anchorFace h41 G pin a)

end Poincare4D.B7AnnularAccess
