import A9XNativeChart
import R34Row4R2

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2 PlacementContractR3
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def stripScaling : FourSpace →L[ℝ] FourSpace :=
  (normalRadius • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    (ThreeStageMeridian.faceRadius • ContinuousLinearMap.snd ℝ ℂ ℂ)

private theorem stripScaling_injective : Function.Injective stripScaling := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h₁ : normalRadius • x.1 = 0 := congrArg Prod.fst hx
  have h₂ : ThreeStageMeridian.faceRadius • x.2 = 0 := congrArg Prod.snd hx
  exact Prod.ext ((smul_eq_zero.mp h₁).resolve_left (by norm_num [normalRadius]))
    ((smul_eq_zero.mp h₂).resolve_left (by
      norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius]))

private theorem strictScaling_bounds (x : strictStrip) :
    ‖(stripScaling x.val).1‖ < normalRadius ∧ ‖(stripScaling x.val).2‖ < portRadius := by
  have hn : ‖x.val.1‖ < 1 := x.property.1
  have hf : ‖x.val.2‖ < 4 / 3 := x.property.2.1
  constructor
  · change ‖normalRadius • x.val.1‖ < normalRadius
    rw [norm_smul]
    norm_num [normalRadius] at *
    linarith
  · change ‖ThreeStageMeridian.faceRadius • x.val.2‖ < portRadius
    rw [norm_smul]
    norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius] at *
    linarith

private def origPatch {Q : LevelTree} (a : PortIndex Q 1) (x : strictStrip) :
    GlobalSelfPlumbing.LocalPatch (Q.sign 1 a.1 a.2) :=
  (ThreeStageSmoothAtlas.homeo (Q.sign 1 a.1) a.2).symm
    ⟨stripScaling x.val, Or.inr ⟨(strictScaling_bounds x).1.le,(strictScaling_bounds x).2.le⟩⟩

def rightPort {Q : LevelTree} (a : PortIndex Q 1) : FiniteKinkPorts.Label (Q.kinkCount 1 a.1) :=
  (a.2,true)

def nativeStageLinear {Q : LevelTree} (a : PortIndex Q 1) : FourSpace →L[ℝ] FourSpace :=
  (ThreeStageSmoothAtlas.portMap (Q.sign 1 a.1) (rightPort a)).comp stripScaling

def nativeStageCoord {Q : LevelTree} (a : PortIndex Q 1) (x : FourSpace) : FourSpace :=
  nativeStageLinear a x + (FiniteKinkPorts.center (rightPort a),0)

theorem nativeStageCoord_hasFDerivAt {Q : LevelTree} (a : PortIndex Q 1) (x : FourSpace) :
    HasFDerivAt (nativeStageCoord a) (nativeStageLinear a) x :=
  (nativeStageLinear a).hasFDerivAt.add_const _

theorem nativeStageLinear_injective {Q : LevelTree} (a : PortIndex Q 1) :
    Function.Injective (nativeStageLinear a) := by
  have hi : Function.Involutive (ThreeStageSmoothAtlas.portMap (Q.sign 1 a.1) (rightPort a)) :=
    ThreeStageSmoothAtlas.portMap_portMap (Q.sign 1 a.1) (rightPort a)
  exact hi.injective.comp stripScaling_injective

theorem nativeStageCoord_mem {Q : LevelTree} (a : PortIndex Q 1) (x : strictStrip) :
    nativeStageCoord a x.val ∈ ThreeStageSmoothAtlas.blockSrc (some (rightPort a)) := by
  have hb := strictScaling_bounds x
  change dist (nativeStageCoord a x.val).1 (FiniteKinkPorts.center (rightPort a)) < 1 / 2 ∧
      ‖(nativeStageCoord a x.val).2‖ < normalRadius
  simp only [nativeStageCoord,nativeStageLinear,ContinuousLinearMap.comp_apply,
    ThreeStageSmoothAtlas.portMap,rightPort,ite_true,
    Prod.fst_add,Prod.snd_add,add_zero,dist_eq_norm,add_sub_cancel_right]
  change ‖KinkyPlumbing.planeTwist _ (stripScaling x.val).2‖ < 1 / 2 ∧
    ‖KinkyPlumbing.planeTwist _ (stripScaling x.val).1‖ < normalRadius
  simp only [KinkyPlumbing.norm_planeTwist]
  exact ⟨hb.2.trans (by norm_num [portRadius]),hb.1⟩

def strictStageRead {Q : LevelTree} (a : PortIndex Q 1) (x : strictStrip) : Stage Q 2 :=
  (row3InwardStripMap Q a (inclusion strictStrip_inward x)).val

/-- The strict native coordinates are the affine read of the actual
right-port block chart required by the consumer's smooth stage. -/
theorem strictStageRead_blockChart {Q : LevelTree} (a : PortIndex Q 1) (x : strictStrip) :
    strictStageRead a x =
      blockIn Q 2 1 one_le_two a.1
        (ThreeStageSmoothAtlas.blockMap (Q.sign 1 a.1) (some (rightPort a))
          ⟨nativeStageCoord a x.val,nativeStageCoord_mem a x⟩).val := by
  have hp : ((ThreeStageSmoothAtlas.homeo (Q.sign 1 a.1) a.2) (origPatch a x) : FourSpace) =
      stripScaling x.val :=
    congrArg Subtype.val ((ThreeStageSmoothAtlas.homeo (Q.sign 1 a.1) a.2).apply_symm_apply _)
  have hd : ThreeStageSmoothAtlas.diskPoint (Q.sign 1 a.1) (rightPort a) (origPatch a x) =
      nativeStageCoord a x.val := by
    change ThreeStageSmoothAtlas.portMap (Q.sign 1 a.1) (rightPort a)
      ((ThreeStageSmoothAtlas.homeo (Q.sign 1 a.1) a.2) (origPatch a x)).val + _ = _
    rw [hp]
    rfl
  have hs : ThreeStageSmoothAtlas.diskPoint (Q.sign 1 a.1) (rightPort a) (origPatch a x) ∈
      ThreeStageSmoothAtlas.diskSource (rightPort a) := hd ▸ nativeStageCoord_mem a x
  change blockIn Q 2 1 one_le_two a.1
      (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2 (origPatch a x)) =
    blockIn Q 2 1 one_le_two a.1
      (ThreeStageSmoothAtlas.diskChart (Q.sign 1 a.1) (rightPort a) ⟨_,nativeStageCoord_mem a x⟩)
  have he := ThreeStageSmoothAtlas.diskChart_diskPoint (Q.sign 1 a.1) (rightPort a) (origPatch a x) hs
  exact congrArg (blockIn Q 2 1 one_le_two a.1) ((congrArg _ (Subtype.ext hd)).symm.trans he).symm

end Poincare4D.A9X
