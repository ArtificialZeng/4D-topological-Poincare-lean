import Poincare4D.LocalArcProjection

/-! The actual core graph projection kills the whole local center arc,
including both negative-sign joins, and retains its precise kink index. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkTubeGenerators
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open TwoKinkGeneratorTubes TwoKinkCore
abbrev CoreImage (sign : Bool→Bool) := TwoKinkCoreGraph.CoreImage sign

def graphCollapse (sign : Bool→Bool) : C(CoreImage sign,CoreImage sign) :=
  ⟨fun y=>TwoKinkCoreGraph.homotopyFun sign (1,y),
    (TwoKinkCoreGraph.continuous_homotopyFun sign).comp (continuous_const.prodMk continuous_id)⟩

def graphCollapseHomotopy (sign : Bool→Bool) : (ContinuousMap.id (CoreImage sign)).Homotopy (graphCollapse sign) where
  toFun:=TwoKinkCoreGraph.homotopyFun sign
  continuous_toFun:=TwoKinkCoreGraph.continuous_homotopyFun sign
  map_zero_left:=TwoKinkCoreGraph.homotopyFun_zero sign
  map_one_left:=fun _=>rfl

theorem graphCollapse_core (sign : Bool→Bool) (x : SourceDisk) :
    graphCollapse sign (TwoKinkCoreGraph.coreImageMap sign x)=
      TwoKinkCoreGraph.coreImageMap sign (TwoKinkCoreGraph.sourceProjection x) := by
  change TwoKinkCoreGraph.homotopyFun sign (1,TwoKinkCoreGraph.coreImageMap sign x)=_
  rw [TwoKinkCoreGraph.homotopyFun_coreImageMap,TwoKinkCoreGraph.sourceHomotopy_one]

theorem core_sourceHolePoint (sign : Bool→Bool) (k b : Bool) (z : GlobalPlumbingCore.SmallDisk) :
    coreDisk sign (TwoKinkRetraction.sourceHolePoint (k,b) z)=
      TwoKinkPlumbing.localInclusion sign k (GlobalPlumbingCore.localAxis (sign k) b z) := by
  rw [core_on_holePiece sign (k,b)
    ⟨_,TwoKinkRetraction.sourceHolePoint_mem_hole (k,b) z⟩]
  unfold holeCore
  rw [TwoKinkRetraction.holeCoordinate_sourceHolePoint]

theorem sourceProjection_hole_re_zero (a : TwoKinkPorts.Label) (z : GlobalPlumbingCore.SmallDisk)
    (hz : (z:Plane).re=0) :
    TwoKinkCoreGraph.sourceProjection (TwoKinkRetraction.sourceHolePoint a z)=sourceCenter a := by
  have hp : TwoKinkCoreGraph.parameter (TwoKinkRetraction.sourceHolePoint a z)=
      TwoKinkCoreGraph.parameter (sourceCenter a) := by
    apply Subtype.ext
    change max _ (min _ (TwoKinkPorts.center a+(z:Plane)).re)=max _ (min _ (TwoKinkPorts.center a).re)
    rw [Complex.add_re,hz,add_zero]
  change TwoKinkCoreGraph.axisInclusion (TwoKinkCoreGraph.parameter _)=_
  rw [hp]
  exact TwoKinkCoreGraph.sourceProjection_center a

theorem graphCollapse_local_pure_imag (sign : Bool→Bool) (k : Bool)
    (p : LocalPatch (sign k)) (hp : p∈GlobalPlumbingCore.localAxes (sign k))
    (hre : (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius≤portRadius) p).1.re=0 ∧
      (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius≤portRadius) p).2.re=0)
    (y : CoreImage sign) (hy : (y:TwoKinkPlumbing.Space sign)=TwoKinkPlumbing.localInclusion sign k p) :
    graphCollapse sign y=TwoKinkCoreGraph.coreImageMap sign (sourceCenter (k,false)) := by
  obtain ⟨b,z,rfl⟩ := (GlobalPlumbingCore.localAxes_iff (sign k) p).mp hp
  have hz : (z:Plane).re=0 := by
    rw [GlobalPlumbingCore.localAxis_realization] at hre
    cases b
    · exact hre.1
    · have hr:=hre.2
      cases hneg:sign k <;> simpa [hneg,KinkyPlumbing.signedSwap_apply,KinkyPlumbing.planeTwist] using hr
  have he : y=TwoKinkCoreGraph.coreImageMap sign (TwoKinkRetraction.sourceHolePoint (k,b) z) := by
    apply Subtype.ext
    exact hy.trans (core_sourceHolePoint sign k b z).symm
  rw [he,graphCollapse_core,sourceProjection_hole_re_zero (k,b) z hz]
  cases b
  · rfl
  · apply Subtype.ext
    exact (core_centers_eq sign k).symm

/-- The full negative phase arc and both seams are covered by the actual
local axes formula; no sign-specific branch is omitted. -/
theorem graphCollapse_projected_first_half (sign : Bool→Bool) (k : Bool) (t : I) :
    graphCollapse sign (projectedCoreCircle sign k (((t:ℝ)/2:ℝ):loopCircle))=
      TwoKinkCoreGraph.coreImageMap sign (sourceCenter (k,false)) := by
  let p:=GlobalPlumbingRetraction.localHomotopy (sign k)
    (1,LocalPlumbingPortSwap.localPortSwap (sign k) (oldLocalCore (sign k) t))
  apply graphCollapse_local_pure_imag sign k p
    (GlobalPlumbingRetraction.localHomotopy_one_mem_axes (sign k) _)
    (swapped_local_core_retraction_re_zero (sign k) t)
  exact projectedCoreCircle_first_half sign k t

end Poincare4D.TwoKinkTubeGenerators
