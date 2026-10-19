import Poincare4D.FiniteTubeCoreCoordinates
import Poincare4D.LocalArcProjection
import Poincare4D.FiniteKinkCoreGraph

/-! The actual core graph projection kills the whole local center arc,
including both negative-sign joins, and retains its precise kink index. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkTubeGenerators
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteKinkGeneratorTubes FiniteKinkCore
open TwoKinkGeneratorTubes (oldLocalCore)
variable {n:ℕ}
theorem local_core_retraction_re_zero (negative:Bool) (t:I) :
    let p:=GlobalPlumbingRetraction.localHomotopy negative (1,oldLocalCore negative t)
    (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) p).1.re=0 ∧
      (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) p).2.re=0 := by
  dsimp only
  rw [TwoKinkTubeGenerators.localHomotopy_one_realization]
  have ho : KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius)
      (oldLocalCore negative t)=
    BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates negative
      (BoundaryPeriodicLocal.longitudinal negative t,0,0)) :=
    congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius≤portRadius)).apply_symm_apply _)
  rw [ho]
  exact TwoKinkTubeGenerators.local_zero_retraction_re_zero negative (BoundaryPeriodicLocal.longitudinal negative t)

abbrev CoreImage (sign : Fin n→Bool) := FiniteKinkCoreGraph.CoreImage sign

def graphCollapse (sign : Fin n→Bool) : C(CoreImage sign,CoreImage sign) :=
  ⟨fun y=>FiniteKinkCoreGraph.homotopyFun sign (1,y),
    (FiniteKinkCoreGraph.continuous_homotopyFun sign).comp (continuous_const.prodMk continuous_id)⟩

def graphCollapseHomotopy (sign : Fin n→Bool) : (ContinuousMap.id (CoreImage sign)).Homotopy (graphCollapse sign) where
  toFun:=FiniteKinkCoreGraph.homotopyFun sign
  continuous_toFun:=FiniteKinkCoreGraph.continuous_homotopyFun sign
  map_zero_left:=FiniteKinkCoreGraph.homotopyFun_zero sign
  map_one_left:=fun _=>rfl

theorem graphCollapse_core (sign : Fin n→Bool) (x : SourceDisk n) :
    graphCollapse sign (FiniteKinkCoreGraph.coreImageMap sign x)=
      FiniteKinkCoreGraph.coreImageMap sign (FiniteKinkCoreGraph.sourceProjection n x) := by
  change FiniteKinkCoreGraph.homotopyFun sign (1,FiniteKinkCoreGraph.coreImageMap sign x)=_
  rw [FiniteKinkCoreGraph.homotopyFun_coreImageMap,FiniteKinkCoreGraph.sourceHomotopy_one]

theorem core_sourceHolePoint (sign : Fin n→Bool) (k:Fin n) (b:Bool) (z : GlobalPlumbingCore.SmallDisk) :
    coreDisk sign (FiniteKinkRetraction.sourceHolePoint (k,b) z)=
      FiniteKinkPlumbing.localInclusion sign k (GlobalPlumbingCore.localAxis (sign k) b z) := by
  rw [core_on_holePiece sign (k,b)
    ⟨_,FiniteKinkRetraction.sourceHolePoint_mem_hole (k,b) z⟩]
  unfold holeCore
  rw [FiniteKinkRetraction.holeCoordinate_sourceHolePoint]

theorem sourceProjection_hole_re_zero (a : FiniteKinkPorts.Label n) (z : GlobalPlumbingCore.SmallDisk)
    (hz : (z:Plane).re=0) :
    FiniteKinkCoreGraph.sourceProjection n (FiniteKinkRetraction.sourceHolePoint a z)=sourceCenter a := by
  have hp : FiniteKinkCoreGraph.parameter n (FiniteKinkRetraction.sourceHolePoint a z)=
      FiniteKinkCoreGraph.parameter n (sourceCenter a) := by
    apply Subtype.ext
    change (FiniteKinkPorts.center a+(z:Plane)).re=(FiniteKinkPorts.center a).re
    rw [Complex.add_re,hz,add_zero]
  change FiniteKinkCoreGraph.axisInclusion n (FiniteKinkCoreGraph.parameter n _)=_
  rw [hp]
  exact FiniteKinkCoreGraph.sourceProjection_center a

theorem graphCollapse_local_pure_imag (sign : Fin n→Bool) (k:Fin n)
    (p : LocalPatch (sign k)) (hp : p∈GlobalPlumbingCore.localAxes (sign k))
    (hre : (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius≤portRadius) p).1.re=0 ∧
      (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius≤portRadius) p).2.re=0)
    (y : CoreImage sign) (hy : (y:FiniteKinkPlumbing.Space sign)=FiniteKinkPlumbing.localInclusion sign k p) :
    graphCollapse sign y=FiniteKinkCoreGraph.coreImageMap sign (sourceCenter (k,true)) := by
  obtain ⟨b,z,rfl⟩ := (GlobalPlumbingCore.localAxes_iff (sign k) p).mp hp
  have hz : (z:Plane).re=0 := by
    rw [GlobalPlumbingCore.localAxis_realization] at hre
    cases b
    · exact hre.1
    · have hr:=hre.2
      cases hneg:sign k <;> simpa [hneg,KinkyPlumbing.signedSwap_apply,KinkyPlumbing.planeTwist] using hr
  have he : y=FiniteKinkCoreGraph.coreImageMap sign (FiniteKinkRetraction.sourceHolePoint (k,b) z) := by
    apply Subtype.ext
    exact hy.trans (core_sourceHolePoint sign k b z).symm
  rw [he,graphCollapse_core,sourceProjection_hole_re_zero (k,b) z hz]
  cases b
  · apply Subtype.ext
    exact core_centers_eq sign k
  · rfl

/-- The full negative phase arc and both seams are covered by the actual
local axes formula; no sign-specific branch is omitted. -/
theorem graphCollapse_projected_first_half (sign : Fin n→Bool) (k:Fin n) (t : I) :
    graphCollapse sign (projectedCoreCircle sign k (((t:ℝ)/2:ℝ):loopCircle))=
      FiniteKinkCoreGraph.coreImageMap sign (sourceCenter (k,true)) := by
  let p:=GlobalPlumbingRetraction.localHomotopy (sign k)
    (1,oldLocalCore (sign k) t)
  apply graphCollapse_local_pure_imag sign k p
    (GlobalPlumbingRetraction.localHomotopy_one_mem_axes (sign k) _)
    (local_core_retraction_re_zero (sign k) t)
  exact projectedCoreCircle_first_half sign k t

end Poincare4D.FiniteKinkTubeGenerators
