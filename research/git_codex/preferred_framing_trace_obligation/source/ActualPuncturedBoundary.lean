import FiniteRawBoundaryFilling

/-! The actual physical boundary with only its original outer attaching core
deleted. All peripheral maps below land in that actual subtype. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.PreferredFramingTraceObligation
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FramingInvariant
open GlobalPlumbingPushOff (NormalDisk)
open ActualFiniteRawBoundaryFilling (RawBoundary boundaryCore)
variable {n : ℕ}

def outerCoreSet (s : Fin n → Bool) : Set (RawBoundary s) := range (boundaryCore s)

abbrev Exterior (s : Fin n → Bool) := {y : RawBoundary s // y ∉ outerCoreSet s}

def outerBoundary (s : Fin n → Bool) : C(FiniteKinkPorts.OuterTorus n,RawBoundary s) :=
  ⟨fun p => ⟨FiniteKinkPlumbing.outerMark s p,
      ActualRawCorrectedTraceBridge.rawOuter_mem_boundary s p⟩,
    (FiniteKinkPlumbing.isClosedEmbedding_outerMark s).continuous.subtype_mk _⟩

theorem outerBoundary_mem_core_iff (s : Fin n → Bool)
    (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) (w : NormalDisk) :
    outerBoundary s (z,w) ∈ outerCoreSet s ↔ (w : Plane) = 0 := by
  constructor
  · rintro ⟨θ,hθ⟩
    have h := (FiniteKinkPlumbing.isClosedEmbedding_outerMark s).injective
      (congrArg Subtype.val hθ)
    exact (congrArg (fun p : FiniteKinkPorts.OuterTorus n => (p.2 : Plane)) h).symm
  · intro hw
    refine ⟨FiniteOuterCoordinates.circleCoordinate n z, ?_⟩
    apply Subtype.ext
    change FiniteKinkPlumbing.outerMark s
      ((FiniteOuterCoordinates.circleCoordinate n).symm
        (FiniteOuterCoordinates.circleCoordinate n z),GlobalPlumbingCore.normalZero) = _
    rw [Homeomorph.symm_apply_apply]
    apply congrArg (FiniteKinkPlumbing.outerMark s)
    exact congrArg (fun u : NormalDisk => (z,u)) (Subtype.ext hw.symm)

def outerPunctured (s : Fin n → Bool) :
    C(loopCircle × PuncturedDisk normalRadius,Exterior s) :=
  ⟨fun p => ⟨outerBoundary s ((FiniteOuterCoordinates.circleCoordinate n).symm p.1,p.2.val),
      fun h => p.2.property ((outerBoundary_mem_core_iff s _ _).mp h)⟩,
    ((outerBoundary s).continuous.comp
      (((FiniteOuterCoordinates.circleCoordinate n).symm.continuous.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

theorem outerPunctured_original (s : Fin n → Bool)
    (θ : loopCircle) (w : PuncturedDisk normalRadius) :
    ((outerPunctured s (θ,w)).val : FiniteKinkPlumbing.Space s) =
      FiniteKinkPlumbing.outerMark s ((FiniteOuterCoordinates.circleCoordinate n).symm θ,w.val) := rfl

def positiveNormal : PuncturedDisk normalRadius :=
  positivePoint normalRadius normalRadius (by norm_num [normalRadius]) le_rfl

def longitudeMap (s : Fin n → Bool) : C(loopCircle,Exterior s) :=
  (outerPunctured s).comp ⟨fun θ => (θ,positiveNormal),continuous_id.prodMk continuous_const⟩

def meridianMap (s : Fin n → Bool) : C(loopCircle,Exterior s) :=
  (outerPunctured s).comp
    ⟨fun θ => (0,rotatedNormal normalRadius 1 positiveNormal θ),
      continuous_const.prodMk (rotatedNormal normalRadius 1 positiveNormal).continuous⟩

def peripheralBase (s : Fin n → Bool) : Exterior s := longitudeMap s 0

theorem meridianMap_zero (s : Fin n → Bool) : meridianMap s 0 = peripheralBase s := by
  change outerPunctured s (0,rotatedNormal normalRadius 1 positiveNormal 0) = _
  rw [rotatedNormal_zero]
  rfl

def longitudeLoop (s : Fin n → Bool) : Path (peripheralBase s) (peripheralBase s) :=
  baseCircleLoop.map (longitudeMap s).continuous

def meridianLoop (s : Fin n → Bool) : Path (peripheralBase s) (peripheralBase s) :=
  (baseCircleLoop.map (meridianMap s).continuous).cast
    (meridianMap_zero s).symm (meridianMap_zero s).symm

theorem longitudeLoop_original (s : Fin n → Bool) (t : unitInterval) :
    ((longitudeLoop s t).val : FiniteKinkPlumbing.Space s) =
      FiniteKinkPlumbing.outerMark s
        ((FiniteOuterCoordinates.circleCoordinate n).symm (baseCircleLoop t),positiveNormal.val) := rfl

theorem meridianLoop_original (s : Fin n → Bool) (t : unitInterval) :
    ((meridianLoop s t).val : FiniteKinkPlumbing.Space s) =
      FiniteKinkPlumbing.outerMark s
        ((FiniteOuterCoordinates.circleCoordinate n).symm 0,
          (rotatedNormal normalRadius 1 positiveNormal (baseCircleLoop t)).val) := rfl

/-- The precise preimage of the actual deleted-core boundary under the original
outside quotient injection; membership is not additional geometric input. -/
def outsideExteriorSet (s : Fin n → Bool) : Set (FiniteKinkPorts.Outside n) :=
  {p | ∃ y : Exterior s, (y.val : FiniteKinkPlumbing.Space s) =
    FiniteKinkPlumbing.outsideInclusion s p}

abbrev OutsideExterior (s : Fin n → Bool) := outsideExteriorSet s

theorem outside_normal_ne_zero (s : Fin n → Bool) (p : OutsideExterior s) :
    ((p.val.2 : NormalDisk) : Plane) ≠ 0 := by
  intro hz
  obtain ⟨y,hy⟩ := p.property
  have hb : p.val ∈ FiniteKinkBoundary.outsideBoundary :=
    (FiniteKinkBoundary.outsideInclusion_mem_iff s p.val).mp (by rw [←hy]; exact y.val.property)
  have hbase : ‖(p.val.1 : Plane)‖ = FiniteKinkPorts.outerRadius n := by
    rcases (FiniteKinkBoundary.outsideBoundary_iff p.val).mp hb with h | h
    · exact h
    · rw [hz,norm_zero] at h
      norm_num [normalRadius] at h
  let z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n) :=
    ⟨p.val.1,mem_sphere_zero_iff_norm.mpr hbase⟩
  have he : FiniteKinkPorts.outerMark (z,GlobalPlumbingCore.normalZero) = p.val := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      exact hz.symm
  apply y.property
  refine ⟨FiniteOuterCoordinates.circleCoordinate n z, ?_⟩
  apply Subtype.ext
  change FiniteKinkPlumbing.outerMark s
    ((FiniteOuterCoordinates.circleCoordinate n).symm
      (FiniteOuterCoordinates.circleCoordinate n z),GlobalPlumbingCore.normalZero) = _
  rw [Homeomorph.symm_apply_apply]
  change FiniteKinkPlumbing.outsideInclusion s
    (FiniteKinkPorts.outerMark (z,GlobalPlumbingCore.normalZero)) = _
  rw [he]
  exact hy.symm

/-- A continuous normal-phase formula on the WHOLE actual outside preimage.
This is not yet a detector on the quotient: local plumbing glue is separate. -/
def outsideNormalPhase (s : Fin n → Bool) : C(OutsideExterior s,Circle) :=
  (normalPhase normalRadius).comp
    ⟨fun p => ⟨p.val.2,outside_normal_ne_zero s p⟩,
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩

theorem outsideNormalPhase_formula (s : Fin n → Bool) (p : OutsideExterior s) :
    (outsideNormalPhase s p : Plane) =
      (p.val.2 : Plane) / (‖(p.val.2 : Plane)‖ : ℂ) := rfl

end Poincare4D.PreferredFramingTraceObligation
