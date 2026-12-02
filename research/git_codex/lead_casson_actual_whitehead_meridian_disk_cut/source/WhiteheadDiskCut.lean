import WhiteheadDiskCutFreeProduct
import WhiteheadDiskCutParent
import WhiteheadDiskCutBoundary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Topology CategoryTheory
open DifferentialGeometry.Topology.VanKampen
open ActualSignedRamifiedDesignBridge (Parameters)

private def selectedEndEquiv {Y : Type} [TopologicalSpace Y] {A : Set Y}
    (x : FundamentalGroupoidOn Y A) : End x ≃* FundamentalGroup Y x.val.as where
  toFun f := End.of f.asHom.val
  invFun f := End.of ⟨f.asHom, (Subgroupoid.mem_full_iff _).mpr
    ⟨(Subgroupoid.mem_full_objs_iff _).mp x.2, (Subgroupoid.mem_full_objs_iff _).mp x.2⟩⟩
  left_inv _ := End.ext (Subtype.ext rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {d : C(Disk, Parameters)} (c : BoundaryBicollar d)

theorem parent_mul_comm (x y : ParentGroup c) : x * y = y * x := by
  let e := (selectedEndEquiv (pX c false)).trans (parentWinding (mark c false))
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

theorem cut_eq_one (h : Joined (markU c false) (markU c true)) (g : CutGroup c) :
    g = 1 := by
  by_contra hg
  apply factors_do_not_commute c g hg
  let e := parentFreeProduct c h
  apply e.symm.injective
  exact (map_mul e.symm _ _).trans ((parent_mul_comm c _ _).trans (map_mul e.symm _ _).symm)

/-- The actual complement of the embedded disk is simply connected when
its two collar marks can be joined in that complement. -/
theorem complement_simplyConnected (h : Joined (markU c false) (markU c true)) :
    SimplyConnectedSpace (complement d) := by
  have := complement_pathConnected c h
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun x p => ?_⟩
  let e := (selectedEndEquiv (pL c false)).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (markU c false) x)
  have he : e.symm (FundamentalGroup.fromPath ⟦p⟧) = 1 := cut_eq_one c h _
  have hp : FundamentalGroup.fromPath ⟦p⟧ = 1 :=
    e.apply_symm_apply _ |>.symm.trans ((congrArg e he).trans (map_one e))
  exact Quotient.exact (congrArg FundamentalGroup.toPath hp)

/-- The same signed Whitehead core meets the actual disk if a path in the cut
connects the two sides of its boundary-product bicollar. -/
theorem signedCore_intersects_of_joined_marks (b : Bool)
    (h : Joined (markU c false) (markU c true)) : Intersects b d :=
  intersects_of_simplyConnected b (complement_simplyConnected c h)

include c in
/-- Outer-boundary nonseparation suffices for the literal compression disk.
The residual surface theorem is the implication from essential boundary
to path-connectedness of this exact boundary complement. -/
theorem signedCore_intersects_of_outerBoundary_pathConnected (b : Bool)
    (h : IsPathConnected (outerBoundary \ range d)) : Intersects b d :=
  signedCore_intersects_of_joined_marks c b (marks_joined_in_complement c h)

/-- Consumer for the remaining surface theorem and the literal essential
boundary supplied by a compression disk construction. -/
theorem signedCore_intersects_of_essentialBoundary (b : Bool)
    (nonseparation : EssentialBoundaryNonseparation) (ess : EssentialBoundary c) :
    Intersects b d :=
  signedCore_intersects_of_outerBoundary_pathConnected c b (nonseparation d c ess)

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
