import A9XGeneratorNative3
import A9XPositiveSeam4

noncomputable section
set_option autoImplicit false
open Set Topology Metric
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open GlobalSelfPlumbing (normalRadius portRadius)

abbrev ClosedCoreCross := KinkyPlumbing.closedCrossSet normalRadius portRadius

def rawCoreStage {Q : LevelTree} (a : PortIndex Q 1) : C(ClosedCoreCross,Stage Q 2) :=
  ⟨fun p => blockIn Q 2 1 one_le_two a.1
    (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2
      ((BlockSpineConstruction.localCoordinates (Q.sign 1 a.1 a.2)).symm p)),
    (blockIn Q 2 1 one_le_two a.1).continuous.comp
      ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion (Q.sign 1 a.1) a.2).continuous.comp
        (BlockSpineConstruction.localCoordinates (Q.sign 1 a.1 a.2)).symm.continuous)⟩

theorem rawCoreStage_off_lower {Q : LevelTree} (a : PortIndex Q 1) (p : ClosedCoreCross)
    (h₁ : p.val.1 ≠ 0) (h₂ : p.val.2 ≠ 0) :
    rawCoreStage a p ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  let s := Q.sign 1 a.1
  let L := BlockSpineConstruction.localCoordinates (s a.2)
  let q := FiniteKinkPlumbing.localInclusion s a.2 (L.symm p)
  have hq : q ∉ FiniteKinkRetraction.coreSet s := by
    intro h
    have h' : q ∈ PlacementContract.ActualCore s := by
      change q ∈ range (FiniteKinkCore.coreDisk s)
      rwa [FiniteKinkRetraction.range_coreDisk]
    have ha := (BlockSpineConstruction.local_core_iff s ⟨a.2,L.symm p⟩).mp h'
    change (L (L.symm p)).val.1 = 0 ∨ (L (L.symm p)).val.2 = 0 at ha
    rw [L.apply_symm_apply] at ha
    exact ha.elim h₁ h₂
  let x := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 a.1 q
  intro ha
  exact (ThreeStageMeridian.child_mem Q a.1 q hq).2
    (spine_pullback Q x (rawCoreStage a p) (by rwa [r2_spines_eq]) (compare_block Q 1 a.1 q))

theorem rawCoreStage_generator {Q : LevelTree} (a : PortIndex Q 1) (t u : unitInterval)
    (p : ClosedCoreCross)
    (hp : p.val = generatorLocalFlowCoords (Q.sign 1 a.1 a.2) t u) :
    rawCoreStage a p = extendedCoreCylinderStage Q a (localCylinderPortParam a t u) := by
  let b := Q.sign 1 a.1 a.2
  let L := BlockSpineConstruction.localCoordinates b
  let q := GlobalPlumbingRetraction.localHomotopy b (unitInterval.symm u,generatorLocalPatch b t)
  have he : L.symm p = q := by
    apply L.injective
    rw [L.apply_symm_apply]
    exact Subtype.ext (hp.trans (generatorLocalFlowCoords_read b t u).symm)
  change blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.localInclusion _ a.2 (L.symm p)) =
    blockIn Q 2 1 one_le_two a.1
      (connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a (localCylinderPortParam a t u))
  rw [connecting_localGenerator,he]

theorem rawCoreStage_strict {Q : LevelTree} (a : PortIndex Q 1) (p : ClosedCoreCross)
    (hp : unscaleGenerator p.val ∈ strictStrip) :
    rawCoreStage a p = strictStageRead a ⟨unscaleGenerator p.val,hp⟩ := by
  let L := BlockSpineConstruction.localCoordinates (Q.sign 1 a.1 a.2)
  change blockIn Q 2 1 one_le_two a.1
      (FiniteKinkPlumbing.localInclusion _ a.2 (L.symm p)) =
    blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.localInclusion _ a.2
      (L.symm ⟨stripScaling (unscaleGenerator p.val),_⟩))
  apply congrArg (blockIn Q 2 1 one_le_two a.1)
  apply congrArg (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2)
  exact congrArg L.symm (Subtype.ext (stripScaling_unscaleGenerator p.val).symm)

end Poincare4D.A9X
