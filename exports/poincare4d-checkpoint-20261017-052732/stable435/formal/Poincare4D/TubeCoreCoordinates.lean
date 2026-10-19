import Poincare4D.TubeBoundaryInterior
import Poincare4D.TwoKinkRetraction

/-! Exact two-arc coordinates of both actual tube centers, together with
pointwise formulas for the already proved actual whole-space core
retraction. No free-basis or preferred-framing assertion is made. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkGeneratorTubes
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing

theorem old_core_first_half (negative : Bool) (t : I) :
    BoundaryPeriodicFamily.coreCircle negative (((t:ℝ)/2:ℝ):loopCircle)=
      BoundaryPeriodicFamily.localFamily negative (t,BoundaryPeriodicFamily.zeroTransverse) := by
  let s : I := ⟨(t:ℝ)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
  change BoundaryPeriodicFamily.periodicFamily negative
    (((s:ℝ):loopCircle),BoundaryPeriodicFamily.zeroTransverse)=_
  rw [BoundaryPeriodicFamily.periodicFamily_interval]
  simp only [ParametricCirclePasting.closedPath,Path.trans_apply]
  rw [dite_eq_left (by change (t:ℝ)/2≤1/2;linarith [t.2.2])]
  apply congrArg (fun a : I=>BoundaryPeriodicFamily.localFamily negative (a,BoundaryPeriodicFamily.zeroTransverse))
  apply Subtype.ext
  change 2*((t:ℝ)/2)=(t:ℝ)
  ring

theorem old_core_second_half (negative : Bool) (t : I) :
    BoundaryPeriodicFamily.coreCircle negative (((1+(t:ℝ))/2:ℝ):loopCircle)=
      BoundaryPeriodicFamily.outsideFamily negative (unitInterval.symm t,BoundaryPeriodicFamily.zeroTransverse) := by
  let s : I := ⟨(1+(t:ℝ))/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
  change BoundaryPeriodicFamily.periodicFamily negative
    (((s:ℝ):loopCircle),BoundaryPeriodicFamily.zeroTransverse)=_
  rw [BoundaryPeriodicFamily.periodicFamily_interval]
  simp only [ParametricCirclePasting.closedPath,Path.trans_apply]
  split_ifs with h
  · have ht : t=0 := Subtype.ext (by change (t:ℝ)=0;change (1+(t:ℝ))/2≤1/2 at h;linarith [t.2.1])
    subst t
    change BoundaryPeriodicFamily.localFamily negative (⟨2*((1+(0:ℝ))/2),_⟩,BoundaryPeriodicFamily.zeroTransverse)=_
    have he : (⟨2*((1+(0:ℝ))/2),by norm_num⟩:I)=1 := Subtype.ext (by norm_num)
    rw [he,BoundaryPeriodicFamily.faces_one,unitInterval.symm_zero]
  · apply congrArg (fun a : I=>BoundaryPeriodicFamily.outsideFamily negative (a,BoundaryPeriodicFamily.zeroTransverse))
    apply Subtype.ext
    change 1-(2*((1+(t:ℝ))/2)-1)=1-(t:ℝ)
    ring

def oldLocalCore (negative : Bool) (t : I) : LocalPatch negative :=
  GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
    (BoundaryPeriodicLocal.physicalPoint
      (BoundaryPeriodicLocal.localCoordinates negative
        (BoundaryPeriodicLocal.longitudinal negative t,0,0))
      (BoundaryPeriodicLocal.sigma_mem_of_between negative _ _ _
        (BoundaryPeriodicLocal.longitudinal_mem negative t) (by simpa using BoundaryPeriodicLocal.gap_pos)))

theorem oldLocalCore_formula (negative : Bool) (t : I) :
    localInclusion negative (oldLocalCore negative t)=
      (BoundaryPeriodicFamily.localFamily negative (t,BoundaryPeriodicFamily.zeroTransverse):Space negative) := rfl

def oldOutsideCore (negative : Bool) (t : I) : CorridorOutside :=
  (⟨(BoundaryPeriodicFamily.outsidePoint negative t BoundaryPeriodicFamily.zeroTransverse).1,
    gamma_core_mem_corridor t⟩,
    (BoundaryPeriodicFamily.outsidePoint negative t BoundaryPeriodicFamily.zeroTransverse).2)

theorem oldOutsideCore_formula (negative : Bool) (t : I) :
    outsideInclusion negative (oldOutside (oldOutsideCore negative t))=
      (BoundaryPeriodicFamily.outsideFamily negative (t,BoundaryPeriodicFamily.zeroTransverse):Space negative) := rfl

theorem coreCircle_first_half (sign : Bool→Bool) (k : Bool) (t : I) :
    coreCircle sign k (((t:ℝ)/2:ℝ):loopCircle)=
      TwoKinkPlumbing.localInclusion sign k
        (LocalPlumbingPortSwap.localPortSwap (sign k) (oldLocalCore (sign k) t)) := by
  have he : coordinateLift sign k ((((t:ℝ)/2:ℝ):loopCircle),center sign k)=
      adjunctionCell (TwoKinkPlumbing.localPorts sign) commonPort ⟨k,oldLocalCore (sign k) t⟩ := by
    apply (isOpenEmbedding_oldMap sign).injective
    rw [coreCircle_oldCoordinates,oldMap_local,old_core_first_half,oldLocalCore_formula]
  change actualMap sign (coordinateLift sign k ((((t:ℝ)/2:ℝ):loopCircle),center sign k))=_
  rw [he,actualMap_local]

theorem coreCircle_second_half (sign : Bool→Bool) (k : Bool) (t : I) :
    coreCircle sign k (((1+(t:ℝ))/2:ℝ):loopCircle)=
      TwoKinkPlumbing.outsideInclusion sign
        (compressedOutside k (oldOutsideCore (sign k) (unitInterval.symm t))) := by
  have he : coordinateLift sign k ((((1+(t:ℝ))/2:ℝ):loopCircle),center sign k)=
      adjunctionLower (i:=TwoKinkPlumbing.localPorts sign) commonPort
        ⟨k,oldOutsideCore (sign k) (unitInterval.symm t)⟩ := by
    apply (isOpenEmbedding_oldMap sign).injective
    rw [coreCircle_oldCoordinates,oldMap_outside,old_core_second_half,oldOutsideCore_formula]
  change actualMap sign (coordinateLift sign k ((((1+(t:ℝ))/2:ℝ):loopCircle),center sign k))=_
  rw [he,actualMap_outside]

/-- Exact local-arc reading under the actual whole-space core homotopy. -/
theorem coreProjection_first_half (sign : Bool→Bool) (k : Bool) (t u : I) :
    TwoKinkRetraction.homotopyFun sign (u,coreCircle sign k (((t:ℝ)/2:ℝ):loopCircle))=
      TwoKinkPlumbing.localInclusion sign k
        (GlobalPlumbingRetraction.localHomotopy (sign k)
          (u,LocalPlumbingPortSwap.localPortSwap (sign k) (oldLocalCore (sign k) t))) := by
  rw [coreCircle_first_half,TwoKinkRetraction.homotopyFun_local]

/-- Exact outside-arc reading: its real squeezed base remains fixed and
its entire normal contracts by `1-u`; time one lies on the actual core. -/
theorem coreProjection_second_half (sign : Bool→Bool) (k : Bool) (t u : I) :
    TwoKinkRetraction.homotopyFun sign (u,coreCircle sign k (((1+(t:ℝ))/2:ℝ):loopCircle))=
      TwoKinkPlumbing.outsideInclusion sign
        (TwoKinkRetraction.outsideHomotopy
          (u,compressedOutside k (oldOutsideCore (sign k) (unitInterval.symm t)))) := by
  rw [coreCircle_second_half,TwoKinkRetraction.homotopyFun_outside]

theorem compressedCore_base (negative k : Bool) (t : I) :
    ((compressedOutside k (oldOutsideCore negative t)).1:Plane)=
      shiftedCompression k (BoundaryPeriodicOutside.gamma t 0) := rfl

/-- The literal projection of the new center circle into the already
constructed actual core image. -/
def projectedCoreCircle (sign : Bool→Bool) (k : Bool) :
    C(loopCircle,range (TwoKinkCore.coreDisk sign)) :=
  ⟨fun z=>⟨TwoKinkRetraction.homotopyFun sign (1,coreCircle sign k z),by
      rw [TwoKinkRetraction.range_coreDisk]
      exact TwoKinkRetraction.homotopyFun_one_mem_core sign _⟩,
    ((TwoKinkRetraction.continuous_homotopyFun sign).comp
      (continuous_const.prodMk (coreCircle sign k).continuous)).subtype_mk _⟩

theorem projectedCoreCircle_first_half (sign : Bool→Bool) (k : Bool) (t : I) :
    (projectedCoreCircle sign k (((t:ℝ)/2:ℝ):loopCircle):TwoKinkPlumbing.Space sign)=
      TwoKinkPlumbing.localInclusion sign k
        (GlobalPlumbingRetraction.localHomotopy (sign k)
          (1,LocalPlumbingPortSwap.localPortSwap (sign k) (oldLocalCore (sign k) t))) :=
  coreProjection_first_half sign k t 1

theorem projectedCoreCircle_second_half (sign : Bool→Bool) (k : Bool) (t : I) :
    (projectedCoreCircle sign k (((1+(t:ℝ))/2:ℝ):loopCircle):TwoKinkPlumbing.Space sign)=
      TwoKinkPlumbing.outsideInclusion sign
        (TwoKinkRetraction.outsideHomotopy
          (1,compressedOutside k (oldOutsideCore (sign k) (unitInterval.symm t)))) :=
  coreProjection_second_half sign k t 1

end Poincare4D.TwoKinkGeneratorTubes
