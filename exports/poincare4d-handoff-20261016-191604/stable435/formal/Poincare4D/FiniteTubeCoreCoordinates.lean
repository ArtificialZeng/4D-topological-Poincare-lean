import Poincare4D.FiniteTubeBoundaryInterior
import Poincare4D.TubeCoreCoordinates
import Poincare4D.FiniteKinkCoreRange

/-! Actual full center-circle arc coordinates. Translation preserves the two
old port labels and their complete parameters. No framing convention or
orientation of a free-group basis is asserted here. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkGeneratorTubes
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open TwoKinkGeneratorTubes (oldLocalCore oldOutsideCore old_core_first_half old_core_second_half
  oldLocalCore_formula oldOutsideCore_formula)
variable {n:ℕ}

theorem coreCircle_first_half (sign : Fin n→Bool) (k : Fin n) (t : I) :
    coreCircle sign k (((t:ℝ)/2:ℝ):loopCircle)=
      FiniteKinkPlumbing.localInclusion sign k
        (oldLocalCore (sign k) t) := by
  have he : coordinateLift sign k ((((t:ℝ)/2:ℝ):loopCircle),center sign k)=
      adjunctionCell (FiniteKinkPlumbing.localPorts sign) commonPort ⟨k,oldLocalCore (sign k) t⟩ := by
    apply (isOpenEmbedding_oldMap sign).injective
    rw [coreCircle_oldCoordinates,oldMap_local,old_core_first_half,oldLocalCore_formula]
  change actualMap sign (coordinateLift sign k ((((t:ℝ)/2:ℝ):loopCircle),center sign k))=_
  rw [he,actualMap_local]

theorem coreCircle_second_half (sign : Fin n→Bool) (k : Fin n) (t : I) :
    coreCircle sign k (((1+(t:ℝ))/2:ℝ):loopCircle)=
      FiniteKinkPlumbing.outsideInclusion sign
        (translatedOutside k (oldOutsideCore (sign k) (unitInterval.symm t))) := by
  have he : coordinateLift sign k ((((1+(t:ℝ))/2:ℝ):loopCircle),center sign k)=
      adjunctionLower (i:=FiniteKinkPlumbing.localPorts sign) commonPort
        ⟨k,oldOutsideCore (sign k) (unitInterval.symm t)⟩ := by
    apply (isOpenEmbedding_oldMap sign).injective
    rw [coreCircle_oldCoordinates,oldMap_outside,old_core_second_half,oldOutsideCore_formula]
  change actualMap sign (coordinateLift sign k ((((1+(t:ℝ))/2:ℝ):loopCircle),center sign k))=_
  rw [he,actualMap_outside]

theorem translatedCore_base (negative:Bool) (k:Fin n) (t:I) :
    ((translatedOutside k (oldOutsideCore negative t)).1:Plane)=
      translation k (BoundaryPeriodicOutside.gamma t 0) := rfl

/-- Exact local-arc reading under the actual whole-space core homotopy. -/
theorem coreProjection_first_half (sign : Fin n→Bool) (k : Fin n) (t u : I) :
    FiniteKinkRetraction.homotopyFun sign (u,coreCircle sign k (((t:ℝ)/2:ℝ):loopCircle))=
      FiniteKinkPlumbing.localInclusion sign k
        (GlobalPlumbingRetraction.localHomotopy (sign k)
          (u,oldLocalCore (sign k) t)) := by
  rw [coreCircle_first_half,FiniteKinkRetraction.homotopyFun_local]

/-- Exact outside-arc reading: its translated base remains fixed and
its entire normal contracts by `1-u`; time one lies on the actual core. -/
theorem coreProjection_second_half (sign : Fin n→Bool) (k : Fin n) (t u : I) :
    FiniteKinkRetraction.homotopyFun sign (u,coreCircle sign k (((1+(t:ℝ))/2:ℝ):loopCircle))=
      FiniteKinkPlumbing.outsideInclusion sign
        (FiniteKinkRetraction.outsideHomotopy n
          (u,translatedOutside k (oldOutsideCore (sign k) (unitInterval.symm t)))) := by
  rw [coreCircle_second_half,FiniteKinkRetraction.homotopyFun_outside]

/-- The literal projection of the new center circle into the already
constructed actual core image. -/
theorem coreProjection_mem_range (sign:Fin n→Bool) (k:Fin n) (z:loopCircle) :
    FiniteKinkRetraction.homotopyFun sign (1,coreCircle sign k z)∈range (FiniteKinkCore.coreDisk sign) := by
  rw [FiniteKinkRetraction.range_coreDisk]
  exact FiniteKinkRetraction.homotopyFun_one_mem_core sign _

def projectedCoreCircle (sign : Fin n→Bool) (k : Fin n) :
    C(loopCircle,range (FiniteKinkCore.coreDisk sign)) where
  toFun z := ⟨FiniteKinkRetraction.homotopyFun sign (1,coreCircle sign k z),
    coreProjection_mem_range sign k z⟩
  continuous_toFun := ((FiniteKinkRetraction.continuous_homotopyFun sign).comp
    (continuous_const.prodMk (coreCircle sign k).continuous)).subtype_mk _

theorem projectedCoreCircle_first_half (sign : Fin n→Bool) (k : Fin n) (t : I) :
    (projectedCoreCircle sign k (((t:ℝ)/2:ℝ):loopCircle):FiniteKinkPlumbing.Space sign)=
      FiniteKinkPlumbing.localInclusion sign k
        (GlobalPlumbingRetraction.localHomotopy (sign k)
          (1,oldLocalCore (sign k) t)) :=
  coreProjection_first_half sign k t 1

theorem projectedCoreCircle_second_half (sign : Fin n→Bool) (k : Fin n) (t : I) :
    (projectedCoreCircle sign k (((1+(t:ℝ))/2:ℝ):loopCircle):FiniteKinkPlumbing.Space sign)=
      FiniteKinkPlumbing.outsideInclusion sign
        (FiniteKinkRetraction.outsideHomotopy n
          (1,translatedOutside k (oldOutsideCore (sign k) (unitInterval.symm t)))) :=
  coreProjection_second_half sign k t 1

end Poincare4D.FiniteKinkGeneratorTubes
