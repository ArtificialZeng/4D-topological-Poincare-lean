import B7RestrictedPortMarked
import B7RestrictedPortWhisker

/-! Transport the same ambient comparison from a surviving root-side common basepoint. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology CategoryTheory
open scoped ContinuousMap
namespace Poincare4D.B7RestrictedPort

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7WholeExterior (positiveExterior)
open B7RestrictedRoof (radii positive_subset_principal)
open B7AnnularAccess (faceToOldRoof rootAnnularPath oldRootWhiskerViaAnnulus oldAnnularSlide)

private theorem pathTransport_trans {X : Type} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) (u : FundamentalGroup X x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (p.trans q) u =
      FundamentalGroup.fundamentalGroupMulEquivOfPath q
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p u) := by
  let P : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y :=
    (Groupoid.isoEquivHom ..).symm (Path.Homotopic.Quotient.mk p)
  let Q : FundamentalGroupoid.mk y ≅ FundamentalGroupoid.mk z :=
    (Groupoid.isoEquivHom ..).symm (Path.Homotopic.Quotient.mk q)
  let R : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk z :=
    (Groupoid.isoEquivHom ..).symm (Path.Homotopic.Quotient.mk (p.trans q))
  have hr : R = P.trans Q := Iso.ext (Path.Homotopic.Quotient.mk_trans p q)
  change R.conj u = Q.conj (P.conj u)
  rw [hr, Iso.trans_conj]

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
variable (F : Set (PortIndex Q 0)) (a : PortIndex Q 0)
local notation "b" => stepAnchor h41 G pin F a
local notation "b₀" => B7RoofCover.stepAnchor (radii h41 G pin) F a

def positiveIntoStep : C(↥(positiveExterior Q), ↥(stepSpace h41 G pin F a)) :=
  ContinuousMap.inclusion ((positive_subset_principal h41 G pin).trans
    (subset_union_left.trans subset_union_left))

def commonRootStepPath (x : positiveExterior Q) :
    Path (positiveIntoStep h41 G pin F a x) b :=
  ((rootAnnularPath h41 G pin x a).map (positiveIntoStep h41 G pin F a).continuous).cast
    rfl (Subtype.ext rfl)

def comparisonToRoof : C(↥(stepSpace h41 G pin F a), ↥(B7Roof.roof Q)) :=
  (oldStepToRoof h41 G pin F a).comp (toOldStep h41 G pin F a)

theorem commonRootStepPath_to_roof (x : positiveExterior Q) :
    (commonRootStepPath h41 G pin F a x).map (comparisonToRoof h41 G pin F a).continuous =
      (rootAnnularPath h41 G pin x a).map (faceToOldRoof Q).continuous := by
  apply Path.ext
  funext t
  exact Subtype.ext rfl

/-- After mapping into the old roof, transport from a surviving common base uses the
original correction loop at the joint, with its original conjugation direction. -/
theorem compareStep_common_transport (x : positiveExterior Q)
    (hx : faceToOldRoof Q x = commonBase h41 G pin)
    (u : FundamentalGroup ↥(stepSpace h41 G pin F a) (positiveIntoStep h41 G pin F a x)) :
    let d := FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (conjugatingLoop h41 G pin F a x hx))
    FundamentalGroup.map (oldStepToRoof h41 G pin F a) b₀
        (compareStep h41 G pin F a
          (FundamentalGroup.fundamentalGroupMulEquivOfPath (commonRootStepPath h41 G pin F a x) u)) =
      d * FundamentalGroup.fundamentalGroupMulEquivOfPath (commonWhiskerAt h41 G pin F a x hx)
        (FundamentalGroup.map (comparisonToRoof h41 G pin F a) (positiveIntoStep h41 G pin F a x) u) *
        d⁻¹ := by
  dsimp only
  let j := oldStepToRoof h41 G pin F a
  let f := toOldStep h41 G pin F a
  let p := commonRootStepPath h41 G pin F a x
  let w := FundamentalGroup.fundamentalGroupMulEquivOfPath p u
  change FundamentalGroup.map j b₀
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (stepSlide h41 G pin F a)
      (FundamentalGroup.map f b w)) = _
  rw [map_baseChange, stepSlide_to_roof]
  have hc := DFunLike.congr_fun (B7Exterior.pi1_map_comp f j b) w
  rw [show FundamentalGroup.map j (f b) (FundamentalGroup.map f b w) =
    FundamentalGroup.map (comparisonToRoof h41 G pin F a) b w from hc.symm]
  change FundamentalGroup.fundamentalGroupMulEquivOfPath (oldAnnularSlide G pin h41 a)
    (FundamentalGroup.map (comparisonToRoof h41 G pin F a) b
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p u)) = _
  rw [map_baseChange]
  let v : FundamentalGroup ↥(B7Roof.roof Q) (faceToOldRoof Q x) :=
    FundamentalGroup.map (comparisonToRoof h41 G pin F a) (positiveIntoStep h41 G pin F a x) u
  let q : Path (faceToOldRoof Q x) (B7AnnularAccess.oldAnchorRoof G pin h41 a) :=
    (rootAnnularPath h41 G pin x a).map (faceToOldRoof Q).continuous
  have hpath := commonRootStepPath_to_roof h41 G pin F a x
  have hv := congrArg (fun s : Path (faceToOldRoof Q x) (B7AnnularAccess.oldAnchorRoof G pin h41 a) =>
    FundamentalGroup.fundamentalGroupMulEquivOfPath s v) hpath
  exact (congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath (oldAnnularSlide G pin h41 a)) hv).trans
    ((pathTransport_trans q (oldAnnularSlide G pin h41 a) v).symm.trans
      (commonWhisker_transport h41 G pin F a x hx v))

end Poincare4D.B7RestrictedPort
