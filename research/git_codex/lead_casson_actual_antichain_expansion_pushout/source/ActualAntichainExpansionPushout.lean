import ActualAntichainExpansionDeformations
import DifferentialGeometry.Topology.VanKampen.Based

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier.AntichainExpansion
open Set Topology Function CategoryTheory
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree)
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

variable {T : LevelTree} (E : AntichainExpansion T)

theorem total_eq_replaced_holes :
    E.total = shellVertexTube T E.root \
      ((⋃ b ∈ E.leaves, ⋃ _ : b ≠ E.address, interior (shellVertexTube T b)) ∪
        ⋃ j, interior (portChildTube T (E.depth+1) E.vertex j)) :=
  actualAntichainShell_union_multiChildShell T E.root E.leaves E.address E.selected E.desc E.anti

/-- All four arrows are maps of the literal old and new shell inclusions,
based at the same original common torus mark. -/
def ClosedBasedPushout : Prop :=
  IsPushout
    (GrpCat.ofHom (FundamentalGroup.map E.leftMark innerPeripheralBase))
    (GrpCat.ofHom (FundamentalGroup.map E.rightMark innerPeripheralBase))
    (GrpCat.ofHom (FundamentalGroup.map E.oldIntoTotal (E.leftMark innerPeripheralBase)))
    (GrpCat.ofHom (FundamentalGroup.map E.newIntoTotal (E.rightMark innerPeripheralBase)))

theorem retractedMarks (W : E.RadialWindow) :
    ((E.leftDeformation W).retract.comp (interToLeft (E.leftOpen W) (E.rightOpen W))).comp
      (E.markIntoOverlap W) = E.leftMark ∧
    ((E.rightDeformation W).retract.comp (interToRight (E.leftOpen W) (E.rightOpen W))).comp
      (E.markIntoOverlap W) = E.rightMark := by
  constructor
  · exact ContinuousMap.ext fun p => (E.leftDeformation W).retract_inclusion (E.leftMark p)
  · exact ContinuousMap.ext fun p => (E.rightDeformation W).retract_inclusion (E.rightMark p)

theorem openBasedPushout (W : E.RadialWindow) :
    basedGroupSquareIsPushoutStatement (E.leftOpen W) (E.rightOpen W)
      (E.markedTotal innerPeripheralBase) (E.markInOverlap W innerPeripheralBase) := by
  let := E.leftOpen_pathConnected W
  let := E.rightOpen_pathConnected W
  let := E.overlap_pathConnected W
  exact fundamentalGroup_isPushout _ _ (E.leftOpen_open W) (E.rightOpen_open W) (E.cover_union W) _ _

/-- The actual based pushout across the expansion of one selected literal
frontier tube. The three radial deformations transfer the open square. -/
theorem closedBasedPushout_of_radialWindow (W : E.RadialWindow) : E.ClosedBasedPushout := by
  let U := E.leftOpen W
  let V := E.rightOpen W
  let x := E.markedTotal innerPeripheralBase
  let hx := E.markInOverlap W innerPeripheralBase
  let a := E.leftMark
  let c := E.rightMark
  let RU := E.leftDeformation W
  let RV := E.rightDeformation W
  let RW := E.overlapDeformation W
  have h := E.openBasedPushout W
  change IsPushout (fundamentalGroupInterToLeft U V x hx) (fundamentalGroupInterToRight U V x hx)
    (fundamentalGroupLeftToAmbient U x hx.1) (fundamentalGroupRightToAmbient V x hx.2) at h
  unfold ClosedBasedPushout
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
      GrpCat.ofHom (FundamentalGroup.map E.oldIntoTotal (a innerPeripheralBase))
    rw [mapOfEq_at_same_point]
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro q
    exact (fundamentalGroup_map_comp_apply RU.inclusion (subsetToAmbient U) _ q).symm
  · rw [Iso.refl_hom,Category.comp_id]
    change GrpCat.ofHom (FundamentalGroup.map RV.inclusion (c innerPeripheralBase)) ≫
      GrpCat.ofHom (FundamentalGroup.mapOfEq (subsetToAmbient V) (rightBasepoint_toAmbient V x hx.2)) =
      GrpCat.ofHom (FundamentalGroup.map E.newIntoTotal (c innerPeripheralBase))
    rw [mapOfEq_at_same_point]
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro q
    exact (fundamentalGroup_map_comp_apply RV.inclusion (subsetToAmbient V) _ q).symm

theorem closedBasedPushout : E.ClosedBasedPushout := by
  obtain ⟨W⟩ := E.exists_radialWindow
  exact E.closedBasedPushout_of_radialWindow W

end Poincare4D.ActualFrontier.AntichainExpansion
