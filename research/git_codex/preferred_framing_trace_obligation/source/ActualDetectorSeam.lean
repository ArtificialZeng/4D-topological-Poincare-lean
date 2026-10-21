import ActualLocalDetector

/-! Actual port-rim maps on both sides of the original quotient, landing in
the deleted-core space. The remaining detector seam equality is stated on
the entire torus, not just either core circle. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.PreferredFramingTraceObligation
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FramingInvariant unitInterval
open ActualFiniteRawBoundaryFilling (RawBoundary)
open GlobalPlumbingPushOff (NormalDisk)

abbrev PortRim := sphere (0 : Plane) portRadius × sphere (0 : Plane) normalRadius

def rimParameter (p : PortRim) : Torus :=
  (p.1,⟨p.2,sphere_subset_closedBall p.2.property⟩)

theorem continuous_rimParameter : Continuous rimParameter :=
  continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

def outsideRimPoint (s b : Bool) (p : PortRim) : RawBoundary (oneSign s) :=
  ⟨FiniteKinkPlumbing.outsideInclusion (oneSign s)
      (FiniteKinkPorts.outsidePort ⟨((0 : Fin 1),b),rimParameter p⟩),by
    rw [FiniteKinkBoundary.outsideInclusion_mem_iff,
      FiniteKinkBoundary.outsidePort_mem_boundary_iff]
    exact mem_sphere_zero_iff_norm.mp p.2.property⟩

theorem outsideRimPoint_not_core (s b : Bool) (p : PortRim) :
    outsideRimPoint s b p ∉ outerCoreSet (oneSign s) := by
  rintro ⟨θ,hθ⟩
  have hraw := congrArg Subtype.val hθ
  have he : FiniteKinkPorts.outerMark
      ((FiniteOuterCoordinates.circleCoordinate 1).symm θ,GlobalPlumbingCore.normalZero) =
      FiniteKinkPorts.outsidePort ⟨((0 : Fin 1),b),rimParameter p⟩ :=
    (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion (oneSign s)).injective hraw
  have hn := congrArg (fun q : FiniteKinkPorts.Outside 1 => (q.2 : Plane)) he
  change (0 : Plane) = (p.2 : Plane) at hn
  have hb := mem_sphere_zero_iff_norm.mp p.2.property
  rw [←hn,norm_zero] at hb
  norm_num [normalRadius] at hb

def outsidePortRim (s b : Bool) : C(PortRim,OutsideExterior (oneSign s)) where
  toFun p := ⟨FiniteKinkPorts.outsidePort ⟨((0 : Fin 1),b),rimParameter p⟩,
    ⟨⟨outsideRimPoint s b p,outsideRimPoint_not_core s b p⟩,rfl⟩⟩
  continuous_toFun := ((FiniteKinkPorts.continuous_outsidePort 1).comp
    (continuous_sigmaMk.comp continuous_rimParameter)).subtype_mk _

def localPortRim (s b : Bool) : C(PortRim,LocalBoundary s) where
  toFun p := ⟨localPorts s (b,rimParameter p),by
    have h := (FiniteKinkBoundary.localPorts_mem_boundary_iff (oneSign s)
      ⟨((0 : Fin 1),b),rimParameter p⟩).mpr
        (mem_sphere_zero_iff_norm.mp p.2.property)
    exact h⟩
  continuous_toFun := ((continuous_localPorts s).comp
    (continuous_const.prodMk continuous_rimParameter)).subtype_mk _

theorem local_boundary_mem (s : Bool) (q : LocalBoundary s) :
    FiniteKinkPlumbing.localInclusion (oneSign s) 0 q.val ∈
      FiniteKinkBoundary.boundarySet (oneSign s) :=
  (FiniteKinkBoundary.localInclusion_mem_iff (oneSign s) 0 q.val).mpr q.property

def localBoundaryPoint (s : Bool) (q : LocalBoundary s) : RawBoundary (oneSign s) :=
  ⟨FiniteKinkPlumbing.localInclusion (oneSign s) 0 q.val,local_boundary_mem s q⟩

theorem localBoundaryPoint_not_core (s : Bool) (q : LocalBoundary s) :
    localBoundaryPoint s q ∉ outerCoreSet (oneSign s) := by
  rintro ⟨θ,hθ⟩
  have hraw := congrArg Subtype.val hθ
  exact disjoint_left.mp (FiniteKinkPlumbing.disjoint_outerMark_locals (oneSign s))
    ⟨_,rfl⟩ ⟨⟨0,q.val⟩,hraw.symm⟩

def localToExterior (s : Bool) : C(LocalBoundary s,Exterior (oneSign s)) where
  toFun q := ⟨localBoundaryPoint s q,localBoundaryPoint_not_core s q⟩
  continuous_toFun :=
    (((FiniteKinkPlumbing.isClosedEmbedding_localInclusion (oneSign s) 0).continuous.comp
      continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Exact pointwise seam identity in the actual punctured boundary. -/
theorem actual_port_seam (s b : Bool) (p : PortRim) :
    localToExterior s (localPortRim s b p) =
      outsideToExterior (oneSign s) (outsidePortRim s b p) := by
  apply Subtype.ext
  apply Subtype.ext
  exact FiniteKinkPlumbing.port_coherence (oneSign s)
    ⟨((0 : Fin 1),b),rimParameter p⟩

/-- OPEN numerical seam obligation for the two explicit detector pieces. -/
def ActualDetectorPortCompatibility (s : Bool) : Prop :=
  ∀ b (p : PortRim), localDetector s (localPortRim s b p) =
    outsideDetector s (outsidePortRim s b p)

/-- OPEN quotient descent: output is a continuous map on the SAME actual
punctured boundary, with every point of both literal pieces retained. -/
def ActualWholeDetectorQuestion (s : Bool) : Prop :=
  ∃ D : C(Exterior (oneSign s),Circle),
    (∀ p, D (outsideToExterior (oneSign s) p) = outsideDetector s p) ∧
    (∀ q, D (localToExterior s q) = localDetector s q)

end Poincare4D.PreferredFramingTraceObligation
