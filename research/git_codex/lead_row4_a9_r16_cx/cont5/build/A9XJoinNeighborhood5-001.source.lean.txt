import A9XJoinSupport5
import A9XNegativeBendChart4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

theorem joinSupport_interior_of_mark {Q : LevelTree} (a : PortIndex Q 1)
    (U : Set (BendMarkSphere a)) (hU : IsOpen U) (hsub : U ⊆ joinSupportMarks a)
    (w : BendMarkSphere a) (hw : w ∈ U) (u : unitInterval) (hu : 0 < u.val) :
    bendSourcePoint w u ∈ interior (joinSupport a) := by
  let r := FiniteKinkPorts.outerRadius (childCount Q 1 a)
  let hr : 0 < r := FiniteKinkPorts.outerRadius_pos _
  let D := {z : Plane | r/2 ≤ ‖z‖}
  let R := supportRadialMark hr
  have hOp : IsOpen (R ⁻¹' U) := hU.preimage R.continuous
  obtain ⟨V,hV,hEq⟩ := isOpen_induced_iff.mp hOp
  let z := bendSourcePoint w u
  have hz : r ≤ ‖z‖ := bendSourcePoint_mem_exterior w u hu
  have hrad : r/2 < ‖z‖ := (half_lt_self hr).trans_le hz
  let p : D := ⟨z,hrad.le⟩
  have he : R p = w := congrArg Prod.fst (bendSourcePoint_coordinates w u hu)
  have hp : p ∈ Subtype.val ⁻¹' V := by
    rw [hEq]
    change R p ∈ U
    rwa [he]
  let W := V ∩ {v : Plane | r/2 < ‖v‖}
  have hW : IsOpen W := hV.inter (isOpen_lt continuous_const continuous_norm)
  have hsubW : W ⊆ joinSupport a := by
    rintro v ⟨hv,hv'⟩
    have hv'' : r/2 < ‖v‖ := hv'
    let q : D := ⟨v,hv''.le⟩
    have hq : q ∈ Subtype.val ⁻¹' V := hv
    rw [hEq] at hq
    exact ⟨q,hsub hq,rfl⟩
  exact mem_interior.mpr ⟨W,hsubW,hW,hp,hrad⟩

/-- The support contains a neighbourhood of the whole ordinary join
curve, including its finite end on the attaching circle. -/
theorem ordinaryJoin_interior_joinSupport {Q : LevelTree} (a : PortIndex Q 1)
    (j : Bool) (u : unitInterval) (hu : 0 < u.val) :
    bendSourcePoint (ordinaryMarkReal a j 0) u ∈ interior (joinSupport a) := by
  refine joinSupport_interior_of_mark a (ordinaryOpenMark a j) (ordinaryOpenMark_open a j)
    ?_ (ordinaryMarkReal a j 0) ?_ u hu
  · intro w hw
    have h := ordinaryOpenMark_subset a j hw
    cases j
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  · have hb := (joinBandWidth_bounds (Q.sign 1 a.1 a.2)).1
    exact ⟨0,⟨neg_lt_zero.mpr hb,hb⟩,rfl⟩

theorem negativeBends_interior_joinSupport {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (u : unitInterval) (hu : 0 < u.val) :
    let o : LeftBendParameter := ⟨0,by norm_num [leftBendInterval],by norm_num [leftBendInterval]⟩
    bendSourcePoint (leftBendMark a o) u ∈ interior (joinSupport a) ∧
      bendSourcePoint (rightBendMark a o) u ∈ interior (joinSupport a) := by
  let o : LeftBendParameter := ⟨0,by norm_num [leftBendInterval],by norm_num [leftBendInterval]⟩
  have hL : leftBendMark a o ∈ leftBendOpenMark a :=
    ⟨0,by norm_num [leftBendOpenInterval],rfl⟩
  have hR : rightBendMark a o ∈ rightBendOpenMark a := by
    change reflectBendMark a (reflectBendMark a (leftBendMark a o)) ∈ leftBendOpenMark a
    rwa [reflectBendMark_involutive a]
  constructor
  · apply joinSupport_interior_of_mark a _ (leftBendOpenMark_open a) _ _ hL u hu
    intro w hw
    right
    simpa [hs] using (Or.inl (leftBendOpenMark_subset a hw) :
      w ∈ leftBendClosedMark a ∪ rightBendClosedMark a)
  · apply joinSupport_interior_of_mark a _ (rightBendOpenMark_open a) _ _ hR u hu
    intro w hw
    right
    simpa [hs] using (Or.inr (rightBendOpenMark_subset a hw) :
      w ∈ leftBendClosedMark a ∪ rightBendClosedMark a)

end Poincare4D.A9X
