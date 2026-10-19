import Poincare4D.CoreGraphCollapse
import Poincare4D.TwoKinkCoreCircles

/-! Exact positive-direction real source parameter of the returned outside
arc. Its endpoints are computed, not supplied as degree or orientation data. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkTubeGenerators
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open TwoKinkGeneratorTubes TwoKinkCore

theorem squeeze_unit_bound {x : ℝ} (hx : |x|≤1) : |squeeze x|≤1/2 := by
  have hh:=abs_le.mp hx
  apply abs_le.mpr
  by_cases hl:x≤-(3/4)
  · rw [squeeze_left hl]
    constructor <;> linarith
  · by_cases hr:3/4≤x
    · rw [squeeze_right hr]
      constructor <;> linarith
    · rw [squeeze_middle (by linarith) (by linarith)]
      constructor <;> linarith

theorem returned_squeeze_bound (t : I) :
    |squeeze (1-2*BoundaryPeriodicOutside.smoothstep (1-(t:ℝ)))|≤1/2 := by
  apply squeeze_unit_bound
  have hs:=BoundaryPeriodicOutside.smoothstep_mem (unitInterval.symm t).2
  change 0≤BoundaryPeriodicOutside.smoothstep (1-(t:ℝ)) ∧
    BoundaryPeriodicOutside.smoothstep (1-(t:ℝ))≤1 at hs
  apply abs_le.mpr
  constructor <;> linarith [hs.1,hs.2]

def outsideParameter : C(I,I) :=
  ⟨fun t=>⟨1/2+squeeze (1-2*BoundaryPeriodicOutside.smoothstep (1-(t:ℝ))),by
      have hb:=abs_le.mp (returned_squeeze_bound t)
      constructor <;> linarith [hb.1,hb.2]⟩,by
    apply Continuous.subtype_mk
    unfold squeeze BoundaryPeriodicOutside.smoothstep
    fun_prop⟩

theorem outsideParameter_zero : outsideParameter 0=0 := by
  apply Subtype.ext
  norm_num [outsideParameter,BoundaryPeriodicOutside.smoothstep,squeeze]

theorem outsideParameter_one : outsideParameter 1=1 := by
  apply Subtype.ext
  norm_num [outsideParameter,BoundaryPeriodicOutside.smoothstep,squeeze]

def outsideSource (negative k : Bool) (t : I) : SourceDisk :=
  ⟨((compressedOutside k (oldOutsideCore negative (unitInterval.symm t))).1:Plane),
    (compressedOutside k (oldOutsideCore negative (unitInterval.symm t))).1.2.1⟩

theorem outsideSource_mem_outerPiece (negative k : Bool) (t : I) :
    outsideSource negative k t∈outerPiece :=
  (compressedOutside k (oldOutsideCore negative (unitInterval.symm t))).1.2

theorem projectedCoreCircle_outsideSource (sign : Bool→Bool) (k : Bool) (t : I) :
    projectedCoreCircle sign k (((1+(t:ℝ))/2:ℝ):loopCircle)=
      TwoKinkCoreGraph.coreImageMap sign (outsideSource (sign k) k t) := by
  apply Subtype.ext
  rw [projectedCoreCircle_second_half]
  change TwoKinkPlumbing.outsideInclusion sign
    (TwoKinkRetraction.outsideHomotopy (1,compressedOutside k (oldOutsideCore (sign k) (unitInterval.symm t))))=
      coreDisk sign (outsideSource (sign k) k t)
  rw [core_on_outerPiece sign ⟨_,outsideSource_mem_outerPiece (sign k) k t⟩]
  apply congrArg (TwoKinkPlumbing.outsideInclusion sign)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [TwoKinkRetraction.outsideHomotopy,GlobalPlumbingRetraction.normalContraction,
      GlobalPlumbingCore.normalZero]

theorem outsideSource_re (negative k : Bool) (t : I) :
    (outsideSource negative k t:Plane).re=(groupCenter k).re+
      squeeze (1-2*BoundaryPeriodicOutside.smoothstep (1-(t:ℝ))) := by
  change (shiftedCompression k (BoundaryPeriodicOutside.gamma (unitInterval.symm t) 0)).re=_
  rw [shiftedCompression_re,BoundaryPeriodicOutside.gamma_core_re]
  rfl

theorem sourceProjection_outsideSource (negative k : Bool) (t : I) :
    TwoKinkCoreGraph.sourceProjection (outsideSource negative k t)=
      TwoKinkCoreCircles.connector k (outsideParameter t) := by
  have hb: (outsideSource negative k t:Plane).re∈Icc (-(3/2):ℝ) (3/2) := by
    rw [outsideSource_re]
    have hs:=abs_le.mp (returned_squeeze_bound t)
    cases k <;> norm_num [groupCenter] <;> constructor <;> linarith [hs.1,hs.2]
  apply Subtype.ext
  rw [TwoKinkCoreCircles.connector_coe]
  change ((Set.projIcc (-(3/2):ℝ) (3/2) (by norm_num)
    (outsideSource negative k t:Plane).re:ℝ):Plane)=_
  rw [Set.projIcc_of_mem (by norm_num) hb]
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    rw [outsideSource_re]
    change (groupCenter k).re+_= (if k then 1 else -1)-1/2+
      (1/2+squeeze (1-2*BoundaryPeriodicOutside.smoothstep (1-(t:ℝ))))
    cases k <;> simp [groupCenter] <;> ring
  · rfl

theorem graphCollapse_projected_second_half (sign : Bool→Bool) (k : Bool) (t : I) :
    graphCollapse sign (projectedCoreCircle sign k (((1+(t:ℝ))/2:ℝ):loopCircle))=
      TwoKinkCoreGraph.coreImageMap sign (TwoKinkCoreCircles.connector k (outsideParameter t)) := by
  rw [projectedCoreCircle_outsideSource,graphCollapse_core,sourceProjection_outsideSource]

end Poincare4D.TwoKinkTubeGenerators
