import OriginalPortRayAllPorts
import OriginalPortRayEnds
import OriginalPortRayNegative

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalPortRay
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing FiniteKinkGeneratorTubes
open ActualReembeddingContract ActualKinkyBlockMappingCylinder
open ActualStageSpineRelativeCollapse ActualAttachingCoreNDR ActualBlockPortRelativeCollapse
open ActualMultiportCoreNDR
variable {n : ℕ}

/-- Admissible scalar radii are actually supplied on each original port. -/
theorem exists_original_port_parameters (sign : Fin n → Bool) (k : Fin n) :
    ∃ W R : ℝ, ExplicitFiniteGeneratorTubes.radius sign k < R ∧ R<W ∧ 0<R ∧
      univ ×ˢ closedBall (0 : Plane) W ⊆ originalOpenCoordinates sign k := by
  obtain ⟨W,hW,hscope⟩ := exists_original_larger_radius sign k
  refine ⟨W,(ExplicitFiniteGeneratorTubes.radius sign k+W)/2,?_,?_,?_,hscope⟩
  · linarith
  · linarith
  · have hpos := ExplicitFiniteGeneratorTubes.radius_pos sign k
    linarith

/-- Exact local original-port consumer. This supplies a local chart of unique
positive rays with ALL boundary parameters, together with the real old-ray
coverage. It is intentionally NOT the full all-height Stage MC target. -/
def originalPortRayLocalTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (W R : ℝ)
    (hscope : univ ×ˢ closedBall (0 : Plane) W ⊆ originalOpenCoordinates sign k)
    (hR : 0<R) (hRW : R<W) (hsmall : ExplicitFiniteGeneratorTubes.radius sign k < R),
    (∀ (z : loopCircle) (q : NormalDirection) (t : unitInterval),
      portRay sign k W R hscope hR hRW hsmall (z,(q,(0,t))) =
        ExplicitFiniteGeneratorTubes.tube sign k (z,seamNormal sign k q t)) ∧
    (∀ (z : loopCircle) (q : NormalDirection) (t : unitInterval),
      portRay sign k W R hscope hR hRW hsmall (z,(q,(1,t))) =
        coordinateRay sign k W R hscope hR hRW (z,(q,(1,t)))) ∧
    (∀ (z : loopCircle) (q : NormalDirection) (u : unitInterval),
      portRay sign k W R hscope hR hRW hsmall (z,(q,(u,1))) =
        (widePositiveChart sign k W hscope (z,annulusNormal sign k W R hRW hsmall q u)).val) ∧
    (∀ (z : loopCircle) (q : NormalDirection) (u : unitInterval),
      portRay sign k W R hscope hR hRW hsmall (z,(q,(u,0))) ∈ portSpine sign k) ∧
    (∀ (z : loopCircle) (q : NormalDirection) (u t : unitInterval), (0:ℝ)<t →
      portRay sign k W R hscope hR hRW hsmall (z,(q,(u,t))) ∉ allPortSpine sign) ∧
    (∀ (z : loopCircle) (q : NormalDirection) (u t : unitInterval), (0:ℝ)<t →
      portRay sign k W R hscope hR hRW hsmall (z,(q,(u,t))) ∉ negativeFace sign) ∧
    Injective (positivePortRay sign k W R hscope hR hRW hsmall) ∧
    range (positivePortRay sign k W R hscope hR hRW hsmall) =
      range (oldCoordinateRay sign k W R hscope hRW)

theorem originalPortRayLocalTarget_holds : originalPortRayLocalTarget := by
  intro n sign k W R hscope hR hRW hsmall
  exact ⟨portRay_inner sign k W R hscope hR hRW hsmall,
    portRay_outer sign k W R hscope hR hRW hsmall,
    portRay_one sign k W R hscope hR hRW hsmall,
    portRay_zero_mem sign k W R hscope hR hRW hsmall,
    portRay_positive_avoids_all sign k W R hscope hR hRW hsmall,
    portRay_not_negative sign k W R hscope hR hRW hsmall,
    positivePortRay_injective sign k W R hscope hR hRW hsmall,
    positivePortRay_range sign k W R hscope hR hRW hsmall⟩

#print axioms originalPortRayLocalTarget_holds
end Poincare4D.ActualOriginalPortRay
