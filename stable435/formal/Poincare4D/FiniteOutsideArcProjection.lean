import Poincare4D.FiniteCoreGraphCollapse
import Poincare4D.FiniteKinkCoreCircles

/-! Exact positive-direction real source parameter of the returned outside
arc. Its endpoints are computed, not supplied as degree or orientation data. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkTubeGenerators
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteKinkGeneratorTubes FiniteKinkCore
open TwoKinkGeneratorTubes (oldOutsideCore)
variable {n:ℕ}

/-- The actual returned Bezier base gives this endpoint-preserving parameter. -/
def outsideParameter : C(I,I) :=
  ⟨fun t=>⟨1-BoundaryPeriodicOutside.smoothstep (1-(t:ℝ)),by
      have hs:=BoundaryPeriodicOutside.smoothstep_mem (unitInterval.symm t).2
      change 0≤BoundaryPeriodicOutside.smoothstep (1-(t:ℝ)) ∧
        BoundaryPeriodicOutside.smoothstep (1-(t:ℝ))≤1 at hs
      constructor <;> linarith [hs.1,hs.2]⟩,by
    apply Continuous.subtype_mk
    unfold BoundaryPeriodicOutside.smoothstep
    fun_prop⟩

theorem outsideParameter_zero : outsideParameter 0=0 := by
  apply Subtype.ext
  norm_num [outsideParameter,BoundaryPeriodicOutside.smoothstep]

theorem outsideParameter_one : outsideParameter 1=1 := by
  apply Subtype.ext
  norm_num [outsideParameter,BoundaryPeriodicOutside.smoothstep]

def outsideSource (negative:Bool) (k:Fin n) (t : I) : SourceDisk n :=
  ⟨((translatedOutside k (oldOutsideCore negative (unitInterval.symm t))).1:Plane),
    (translatedOutside k (oldOutsideCore negative (unitInterval.symm t))).1.2.1⟩

theorem outsideSource_mem_outerPiece (negative:Bool) (k:Fin n) (t : I) :
    outsideSource negative k t∈outerPiece n :=
  (translatedOutside k (oldOutsideCore negative (unitInterval.symm t))).1.2

theorem projectedCoreCircle_outsideSource (sign : Fin n→Bool) (k:Fin n) (t : I) :
    projectedCoreCircle sign k (((1+(t:ℝ))/2:ℝ):loopCircle)=
      FiniteKinkCoreGraph.coreImageMap sign (outsideSource (sign k) k t) := by
  apply Subtype.ext
  rw [projectedCoreCircle_second_half]
  change FiniteKinkPlumbing.outsideInclusion sign
    (FiniteKinkRetraction.outsideHomotopy n (1,translatedOutside k (oldOutsideCore (sign k) (unitInterval.symm t))))=
      coreDisk sign (outsideSource (sign k) k t)
  rw [core_on_outerPiece sign ⟨_,outsideSource_mem_outerPiece (sign k) k t⟩]
  apply congrArg (FiniteKinkPlumbing.outsideInclusion sign)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [FiniteKinkRetraction.outsideHomotopy,GlobalPlumbingRetraction.normalContraction,
      GlobalPlumbingCore.normalZero]

theorem outsideSource_re (negative:Bool) (k:Fin n) (t:I) :
    (outsideSource negative k t:Plane).re=4*(k:ℝ)+
      (1-2*BoundaryPeriodicOutside.smoothstep (1-(t:ℝ))) := by
  change (translation k (BoundaryPeriodicOutside.gamma (unitInterval.symm t) 0)).re=_
  rw [translation_re,BoundaryPeriodicOutside.gamma_core_re]
  rfl

theorem sourceProjection_outsideSource (negative:Bool) (k:Fin n) (t:I) :
    FiniteKinkCoreGraph.sourceProjection n (outsideSource negative k t)=
      FiniteKinkCoreCircles.connector k (outsideParameter t) := by
  apply Subtype.ext
  rw [FiniteKinkCoreCircles.connector_coe]
  change (((outsideSource negative k t:Plane).re:ℝ):Plane)=_
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    rw [outsideSource_re]
    change 4*(k:ℝ)+(1-2*BoundaryPeriodicOutside.smoothstep (1-(t:ℝ)))=
      4*(k:ℝ)-1+2*(1-BoundaryPeriodicOutside.smoothstep (1-(t:ℝ)))
    ring
  · rfl

theorem graphCollapse_projected_second_half (sign : Fin n→Bool) (k:Fin n) (t : I) :
    graphCollapse sign (projectedCoreCircle sign k (((1+(t:ℝ))/2:ℝ):loopCircle))=
      FiniteKinkCoreGraph.coreImageMap sign (FiniteKinkCoreCircles.connector k (outsideParameter t)) := by
  rw [projectedCoreCircle_outsideSource,graphCollapse_core,sourceProjection_outsideSource]

end Poincare4D.FiniteKinkTubeGenerators
