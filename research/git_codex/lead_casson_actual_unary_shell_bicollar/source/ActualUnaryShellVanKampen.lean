import ActualUnaryShellDeformation
import ActualUnaryShellBasedSquare
import DifferentialGeometry.Topology.VanKampen.Based

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Function CategoryTheory
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualDesignDatum (innerPeripheralBase fundamentalGroup_map_comp_apply)
open DifferentialGeometry.Topology.VanKampen

universe u

private def shellInclusionPi1 {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ShellDeformation X Y) (y : Y) :
    FundamentalGroup Y y ≃* FundamentalGroup X (R.inclusion y) :=
  MulEquiv.ofBijective (FundamentalGroup.map R.inclusion y) (by
    let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv R.homotopyEquiv.symm
    constructor
    · intro a b h
      apply CategoryTheory.End.ext
      exact E.fullyFaithfulFunctor.map_injective
        (congrArg (fun z : FundamentalGroup X (R.inclusion y) => z.asHom) h)
    · intro b
      obtain ⟨a,ha⟩ := E.fullyFaithfulFunctor.map_surjective
        (X := FundamentalGroupoid.mk y) (Y := FundamentalGroupoid.mk y) b.asHom
      exact ⟨CategoryTheory.End.of a,CategoryTheory.End.ext ha⟩)

private def mulEquivGroupIso {X Y : Type u} [Group X] [Group Y] (e : X ≃* Y) :
    GrpCat.of X ≅ GrpCat.of Y where
  hom := GrpCat.ofHom e.toMonoidHom
  inv := GrpCat.ofHom e.symm.toMonoidHom
  hom_inv_id := by apply GrpCat.hom_ext; apply MonoidHom.ext; intro x; exact e.symm_apply_apply x
  inv_hom_id := by apply GrpCat.hom_ext; apply MonoidHom.ext; intro y; exact e.apply_symm_apply y

private theorem mapOfEq_at_same_point {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (x : X) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  apply MonoidHom.ext
  intro a
  obtain ⟨p,hp⟩ := Quotient.mk_surjective a.toPath
  have he : FundamentalGroup.fromPath ⟦p⟧ = a := by rw [hp]
  rw [← he,FundamentalGroup.mapOfEq_apply]
  rfl

private def shellDeformationIso {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ShellDeformation X Y) (y : Y) :
    GrpCat.of (FundamentalGroup Y y) ≅ GrpCat.of (FundamentalGroup X (R.inclusion y)) :=
  mulEquivGroupIso (shellInclusionPi1 R y)

/-- Reading either actual open leg through the radial retraction
recovers the original entire pointed mark. -/
theorem unaryShellRetractedMarks (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    ((unaryShellLeftDeformation T b d e W).retract.comp
        (interToLeft (unaryShellCoverLeft T b d e W) (unaryShellCoverRight T b d e W))).comp
        (unaryShellMarkIntoOverlap T b d e W) = unaryShellLeftMark T b d e W.unary ∧
    ((unaryShellRightDeformation T b d e W).retract.comp
        (interToRight (unaryShellCoverLeft T b d e W) (unaryShellCoverRight T b d e W))).comp
        (unaryShellMarkIntoOverlap T b d e W) = adjacentSignedShellOuterMark T b (d+e) W.unary := by
  constructor
  · exact ContinuousMap.ext fun p => (unaryShellLeftDeformation T b d e W).retract_inclusion
      (unaryShellLeftMark T b d e W.unary p)
  · exact ContinuousMap.ext fun p => (unaryShellRightDeformation T b d e W).retract_inclusion
      (adjacentSignedShellOuterMark T b (d+e) W.unary p)

/-- The correctly based van Kampen square of the actual finite
enlargements, at the exact original physical torus mark. -/
theorem unaryShellOpenBasedPushout (T : LevelTree) (b : End T) (d e : ℕ)
    (hu : UnarySignedTail T b d) (W : UnaryShellRadialWindow T b (d+e)) :
    basedGroupSquareIsPushoutStatement (unaryShellCoverLeft T b d e W)
      (unaryShellCoverRight T b d e W) (unaryShellMarkedTotal T b d e W innerPeripheralBase)
      (unaryShellMarkedTotal_in_overlap T b d e W innerPeripheralBase) := by
  let := unaryShellLeftCover_pathConnected T b d e hu W
  let := unaryShellRightCover_pathConnected T b d e hu W
  let := unaryShellOverlap_pathConnected T b d e W
  exact fundamentalGroup_isPushout _ _ (unaryShellCoverLeft_open T b d e W)
    (unaryShellCoverRight_open T b d e W) (unaryShellCover_union T b d e W) _ _

/-- Transport all four exact based arrows to the original closed shells
through the same three radial deformation equivalences. -/
theorem unaryClosedShellBasedPushout_of_radialWindow (T : LevelTree) (b : End T) (d e : ℕ)
    (hu : UnarySignedTail T b d) (W : UnaryShellRadialWindow T b (d+e)) :
    UnaryClosedShellBasedPushout T b d e W.unary := by
  let U := unaryShellCoverLeft T b d e W
  let V := unaryShellCoverRight T b d e W
  let x := unaryShellMarkedTotal T b d e W innerPeripheralBase
  let hx := unaryShellMarkedTotal_in_overlap T b d e W innerPeripheralBase
  let a := unaryShellLeftMark T b d e W.unary
  let c := adjacentSignedShellOuterMark T b (d+e) W.unary
  let RU := unaryShellLeftDeformation T b d e W
  let RV := unaryShellRightDeformation T b d e W
  let RW := unaryShellOverlapDeformation T b d e W
  have h := unaryShellOpenBasedPushout T b d e hu W
  change IsPushout (fundamentalGroupInterToLeft U V x hx) (fundamentalGroupInterToRight U V x hx)
    (fundamentalGroupLeftToAmbient U x hx.1) (fundamentalGroupRightToAmbient V x hx.2) at h
  unfold UnaryClosedShellBasedPushout
  refine h.of_iso' (shellDeformationIso RW innerPeripheralBase)
    (shellDeformationIso RU (a innerPeripheralBase))
    (shellDeformationIso RV (c innerPeripheralBase)) (Iso.refl _) ?_ ?_ ?_ ?_
  · change GrpCat.ofHom (FundamentalGroup.map RW.inclusion innerPeripheralBase) ≫
      GrpCat.ofHom (FundamentalGroup.mapOfEq (interToLeft U V) (interToLeft_overlapBasepoint U V x hx)) =
      GrpCat.ofHom (FundamentalGroup.map a innerPeripheralBase) ≫
      GrpCat.ofHom (FundamentalGroup.map RU.inclusion (a innerPeripheralBase))
    rw [mapOfEq_at_same_point]
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro q
    exact (fundamentalGroup_map_comp_apply RW.inclusion (interToLeft U V) _ q).symm.trans
      (fundamentalGroup_map_comp_apply a RU.inclusion _ q)
  · change GrpCat.ofHom (FundamentalGroup.map RW.inclusion innerPeripheralBase) ≫
      GrpCat.ofHom (FundamentalGroup.mapOfEq (interToRight U V) (interToRight_overlapBasepoint U V x hx)) =
      GrpCat.ofHom (FundamentalGroup.map c innerPeripheralBase) ≫
      GrpCat.ofHom (FundamentalGroup.map RV.inclusion (c innerPeripheralBase))
    rw [mapOfEq_at_same_point]
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro q
    exact (fundamentalGroup_map_comp_apply RW.inclusion (interToRight U V) _ q).symm.trans
      (fundamentalGroup_map_comp_apply c RV.inclusion _ q)
  · rw [Iso.refl_hom,Category.comp_id]
    change GrpCat.ofHom (FundamentalGroup.map RU.inclusion (a innerPeripheralBase)) ≫
      GrpCat.ofHom (FundamentalGroup.mapOfEq (subsetToAmbient U) (leftBasepoint_toAmbient U x hx.1)) =
      GrpCat.ofHom (FundamentalGroup.map (unaryShellLeftInclusion T b d e) (a innerPeripheralBase))
    rw [mapOfEq_at_same_point]
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro q
    exact (fundamentalGroup_map_comp_apply RU.inclusion (subsetToAmbient U) _ q).symm
  · rw [Iso.refl_hom,Category.comp_id]
    change GrpCat.ofHom (FundamentalGroup.map RV.inclusion (c innerPeripheralBase)) ≫
      GrpCat.ofHom (FundamentalGroup.mapOfEq (subsetToAmbient V) (rightBasepoint_toAmbient V x hx.2)) =
      GrpCat.ofHom (FundamentalGroup.map (unaryShellRightInclusion T b d e) (c innerPeripheralBase))
    rw [mapOfEq_at_same_point]
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro q
    exact (fundamentalGroup_map_comp_apply RV.inclusion (subsetToAmbient V) _ q).symm

theorem unaryClosedShellBasedPushout (T : LevelTree) (b : End T) (d e : ℕ)
    (hu : UnarySignedTail T b d) :
    UnaryClosedShellBasedPushout T b d e (hu _ (by omega)) := by
  obtain ⟨W⟩ := exists_unaryShellRadialWindow T b (d+e) (hu _ (by omega))
  exact unaryClosedShellBasedPushout_of_radialWindow T b d e hu W

end Poincare4D.ActualFrontier
