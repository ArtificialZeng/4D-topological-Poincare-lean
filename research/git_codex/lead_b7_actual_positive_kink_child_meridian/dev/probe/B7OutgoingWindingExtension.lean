import B7ChildOutgoingGeometry
import B7PeripheralWinding
import B7RoofCoverPasting

/-! Circle-valued winding candidates extend precisely when the original outgoing longitudes read zero. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.B7ChildOutgoing

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex)
open DifferentialGeometry.Topology (loopCircle)
open PlacementContractR3 (Stage)
open GlobalPlumbingCore (normalZero)

variable {Q : LevelTree} (a : PortIndex Q 0)
local notation "T" => B7A.tree Q a
local notation "R" => rootExterior T
local notation "A" => Exterior T

theorem rootExterior_subset : R ⊆ (rootCore T)ᶜ := fun _ h => h.2

def rootToExterior : C(↥R,A) := ContinuousMap.inclusion (rootExterior_subset a)

def branchToExterior (w : Vertex T 1) : C(↥(upperBranch T w),A) :=
  ContinuousMap.inclusion (upperBranch_off_core a w)

def torusOnRoot (w : Vertex T 1) : C(OutgoingParams T w,↥R) :=
  ⟨fun p => ⟨attach T w p,((Set.ext_iff.mp (exterior_root_branch_overlap a w) _).2
    (mem_range_self p)).1⟩,(attach T w).continuous.subtype_mk _⟩

def torusOnBranch (w : Vertex T 1) : C(OutgoingParams T w,↥(upperBranch T w)) :=
  ⟨fun p => ⟨childMark T w p,childMark_mem_branch T w p⟩,
    (childMark T w).continuous.subtype_mk _⟩

theorem torus_in_exterior_same (w : Vertex T 1) :
    (rootToExterior a).comp (torusOnRoot a w) =
      (branchToExterior a w).comp (torusOnBranch a w) := by
  apply ContinuousMap.ext
  intro p
  exact Subtype.ext (DFunLike.congr_fun (attach_eq_childMark T w) p)

theorem torusOnBranch_closedEmbedding (w : Vertex T 1) :
    IsClosedEmbedding (torusOnBranch a w) := by
  apply (torusOnBranch a w).continuous.isClosedEmbedding
  intro x y he
  apply (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark ((T).sign 1 w)).injective
  exact (SmoothStageLead.isEmbedding_blockIn T 2 1 (by decide) w).injective (congrArg Subtype.val he)

abbrev OutgoingDisk (w : Vertex T 1) := FiniteKinkCore.SourceDisk ((T).kinkCount 1 w)

def outgoingCoreFilling (w : Vertex T 1) : C(OutgoingDisk a w,↥(upperBranch T w)) := by
  let f := (PlacementContractR3.blockIn T 2 1 (by decide) w).comp
    (FiniteKinkCore.coreDisk ((T).sign 1 w))
  have hm (p : OutgoingDisk a w) : f p ∈ upperBranch T w :=
    mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨rfl,mem_range_self _⟩⟩⟩
  exact ⟨fun p => ⟨f p,hm p⟩, f.continuous.subtype_mk hm⟩

def outgoingDiskBoundary (w : Vertex T 1) : C(loopCircle,OutgoingDisk a w) :=
  ⟨fun θ =>
    let z := (FiniteOuterCoordinates.circleCoordinate ((T).kinkCount 1 w)).symm θ
    ⟨z.val,sphere_subset_closedBall z.property⟩,
    (continuous_subtype_val.comp (FiniteOuterCoordinates.circleCoordinate ((T).kinkCount 1 w)).symm.continuous).subtype_mk _⟩

theorem outgoingLongitude_fills (w : Vertex T 1) :
    (torusOnBranch a w).comp (longitudeParam ((T).kinkCount 1 w)) =
      (outgoingCoreFilling a w).comp (outgoingDiskBoundary a w) := by
  apply ContinuousMap.ext
  intro θ
  apply Subtype.ext
  let z := (FiniteOuterCoordinates.circleCoordinate ((T).kinkCount 1 w)).symm θ
  change PlacementContractR3.blockIn T 2 1 (by decide) w
      (FiniteCorrectedOuterMark.correctedMark ((T).sign 1 w) (z,normalZero)) =
    PlacementContractR3.blockIn T 2 1 (by decide) w
      (FiniteKinkCore.coreDisk ((T).sign 1 w) ⟨z.val,sphere_subset_closedBall z.property⟩)
  rw [FiniteCorrectedOuterMark.correctedMark_center,FiniteKinkCore.core_outerCircle]

def outgoingLongitudeWinding (f : C(↥R,loopCircle)) (w : Vertex T 1) : ℤ :=
  winding ((f.comp (torusOnRoot a w)).comp (longitudeParam ((T).kinkCount 1 w)))

theorem outgoingMeridianWinding_zero (f : C(↥R,loopCircle)) (w : Vertex T 1) :
    winding ((f.comp (torusOnRoot a w)).comp (meridianParam ((T).kinkCount 1 w))) = 0 :=
  meridian_winding_zero _ _

theorem childLongitudeWinding_zero (w : Vertex T 1) (f : C(↥(upperBranch T w),loopCircle)) :
    winding ((f.comp (torusOnBranch a w)).comp (longitudeParam ((T).kinkCount 1 w))) = 0 := by
  let d := outgoingDiskBoundary a w
  let j := outgoingCoreFilling a w
  obtain ⟨x⟩ : Nonempty (OutgoingDisk a w) := ⟨d 0⟩
  let : ContractibleSpace (OutgoingDisk a w) :=
    (convex_closedBall _ _).contractibleSpace ⟨x.val,x.property⟩
  change winding (f.comp ((torusOnBranch a w).comp (longitudeParam ((T).kinkCount 1 w)))) = 0
  rw [outgoingLongitude_fills]
  exact winding_zero_of_simplyConnected d (f.comp j)

private theorem compact_upperBranch (w : Vertex T 1) : IsCompact (upperBranch T w) := by
  change IsCompact (Row4Design.branchSet T 1 ((T).children 0 w))
  rw [← B7A.into_range T ((T).children 0 w) 1]
  exact isCompact_range (B7A.into T ((T).children 0 w) 1).continuous

theorem extends_on_branch_iff (f : C(↥R,loopCircle)) (w : Vertex T 1) :
    (∃ g : C(↥(upperBranch T w),loopCircle), g.comp (torusOnBranch a w) = f.comp (torusOnRoot a w)) ↔
      outgoingLongitudeWinding a f w = 0 := by
  constructor
  · rintro ⟨g,hg⟩
    unfold outgoingLongitudeWinding
    rw [← hg]
    exact childLongitudeWinding_zero a w g
  · intro hw
    obtain ⟨r,hr⟩ := (solidTorus_lift_iff _ _).2 hw
    let : CompactSpace ↥(upperBranch T w) := isCompact_iff_compactSpace.mp (compact_upperBranch a w)
    obtain ⟨e,he⟩ := r.exists_extension (torusOnBranch_closedEmbedding a w)
    refine ⟨realQuotient.comp e,?_⟩
    change realQuotient.comp (e.comp (torusOnBranch a w)) = _
    change e.comp (torusOnBranch a w) = r at he
    rw [he]
    exact hr

private def pieces : Option (Vertex T 1) → Set (Stage T 2)
  | none => R
  | some w => upperBranch T w

private theorem pieceCover (x : A) : ∃ i, x.val ∈ pieces a i := by
  have hx : x.val ∈ R ∪ ⋃ w : Vertex T 1, upperBranch T w := exterior_cover a ▸ x.property
  rcases hx with h | h
  · exact ⟨none,h⟩
  · obtain ⟨w,hw⟩ := mem_iUnion.mp h
    exact ⟨some w,hw⟩

private theorem pieces_relativeClosed (i : Option (Vertex T 1)) :
    IsClosed (Subtype.val ⁻¹' pieces a i : Set A) := by
  cases i with
  | none =>
    have he : (Subtype.val ⁻¹' pieces a none : Set A) = Subtype.val ⁻¹' range (rootBlock T) := by
      ext x
      exact ⟨fun h => h.1,fun h => ⟨h,x.property⟩⟩
    rw [he]
    exact (isCompact_range (rootBlock T).continuous).isClosed.preimage continuous_subtype_val
  | some w => exact (compact_upperBranch a w).isClosed.preimage continuous_subtype_val

private def pieceMaps (f : C(↥R,loopCircle))
    (g : ∀ w : Vertex T 1, C(↥(upperBranch T w),loopCircle)) :
    ∀ i, C(↥(pieces a i),loopCircle)
  | none => f
  | some w => g w

private theorem pieces_agree (f : C(↥R,loopCircle))
    (g : ∀ w : Vertex T 1, C(↥(upperBranch T w),loopCircle))
    (hg : ∀ w, (g w).comp (torusOnBranch a w) = f.comp (torusOnRoot a w))
    (i j : Option (Vertex T 1)) {x : Stage T 2} (hi : x ∈ pieces a i) (hj : x ∈ pieces a j) :
    pieceMaps a f g i ⟨x,hi⟩ = pieceMaps a f g j ⟨x,hj⟩ := by
  have both (w : Vertex T 1) (hR : x ∈ R) (hB : x ∈ upperBranch T w) :
      f ⟨x,hR⟩ = g w ⟨x,hB⟩ := by
    have hm := (Set.ext_iff.mp (exterior_root_branch_overlap a w) x).mp ⟨hR,hB⟩
    obtain ⟨p,rfl⟩ := hm
    have eq : childMark T w p = attach T w p := (DFunLike.congr_fun (attach_eq_childMark T w) p).symm
    exact (DFunLike.congr_fun (hg w) p).symm.trans (congrArg (g w) (Subtype.ext eq))
  cases i with
  | none => cases j with
    | none => rfl
    | some w => exact both w hi hj
  | some v => cases j with
    | none => exact (both v hj hi).symm
    | some w =>
      by_cases he : v = w
      · subst w
        rfl
      · exact False.elim ((disjoint_left.mp
          (B7BBranch.branchSet_pairwise_disjoint T 1
            (fun h => he (((T).children 0).injective h)))) hi hj)

private theorem paste_extensions (f : C(↥R,loopCircle))
    (g : ∀ w : Vertex T 1, C(↥(upperBranch T w),loopCircle))
    (hg : ∀ w, (g w).comp (torusOnBranch a w) = f.comp (torusOnRoot a w)) :
    ∃ F : C(A,loopCircle), F.comp (rootToExterior a) = f := by
  let F : A → loopCircle := fun x =>
    pieceMaps a f g (pieceCover a x).choose ⟨x.val,(pieceCover a x).choose_spec⟩
  have hF (x : A) (i) (hi : x.val ∈ pieces a i) :
      F x = pieceMaps a f g i ⟨x.val,hi⟩ :=
    pieces_agree a f g hg _ _ _ _
  have hc : Continuous F := by
    apply B7RoofCover.continuous_of_finite_closed_cover
      (fun i => Subtype.val ⁻¹' pieces a i : Option (Vertex T 1) → Set A)
      (pieces_relativeClosed a) (pieceCover a)
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    let k : ↥(Subtype.val ⁻¹' pieces a i : Set A) → ↥(pieces a i) :=
      fun x => ⟨x.val.val,x.property⟩
    have hk : Continuous k :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact ((pieceMaps a f g i).continuous.comp hk).congr (fun x => (hF x.val i x.property).symm)
  refine ⟨⟨F,hc⟩,?_⟩
  apply ContinuousMap.ext
  intro x
  exact hF (rootToExterior a x) none x.property

theorem winding_candidate_extends_iff (f : C(↥R,loopCircle)) :
    (∃ F : C(A,loopCircle), F.comp (rootToExterior a) = f) ↔
      ∀ w : Vertex T 1, outgoingLongitudeWinding a f w = 0 := by
  constructor
  · rintro ⟨F,hF⟩ w
    apply (extends_on_branch_iff a f w).1
    refine ⟨F.comp (branchToExterior a w),?_⟩
    change F.comp ((branchToExterior a w).comp (torusOnBranch a w)) =
      f.comp (torusOnRoot a w)
    rw [← torus_in_exterior_same, ← hF]
    rfl
  · intro h
    choose g hg using fun w : Vertex T 1 => (extends_on_branch_iff a f w).2 (h w)
    exact paste_extensions a f g hg

end Poincare4D.B7ChildOutgoing
