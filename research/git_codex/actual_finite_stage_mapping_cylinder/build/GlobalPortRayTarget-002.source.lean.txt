import OriginalPortRayRaw
import MultiportAnnular
import Mathlib.Topology.LocallyFinite

/-! Full original all-port block-ray obligation. No ray geometry is assumed.
This is the block producer for the finite Stage mapping cylinder, not the
all-height induction or the Freedman reembedding theorem. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualGlobalPortRay
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualKinkyBlockMappingCylinder ActualStageSpineRelativeCollapse
open ActualMultiportAnnularNext ActualMultiportAnnularProof ActualOriginalPortRay
open PortPositiveRetimingNext (PosTime)
open PortPositiveRetimingProof (toUnit)
variable {n : ℕ} (sign : Fin n → Bool) (W R : Fin n → ℝ)
variable (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆ originalOpenCoordinates sign k)
variable (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)

abbrev Cut := cut sign

def annularBase (k : Fin n) (p : loopCircle × (NormalDirection × unitInterval)) : Cut sign :=
  ⟨(annulusHomeomorph sign W R hscope hr hRW k p).val,by
    change (annulusHomeomorph sign W R hscope hr hRW k p).val ∈ cut sign
    rw [cut_eq sign W R hscope hr hRW]
    exact Or.inr (mem_iUnion.mpr ⟨k,(annulusHomeomorph sign W R hscope hr hRW k p).property⟩)⟩

structure ExpandedRayData where
  ray : C(Cut sign × unitInterval,Block sign)
  on_exterior : ∀ (b : Cut sign), b.val ∈ exterior sign W R hscope → ∀ t,
    ray (b,t) = blockRay sign (b.val,t)
  on_annulus : ∀ (k : Fin n) (z : loopCircle) (q : NormalDirection) (u t : unitInterval),
    ray (annularBase sign W R hscope hr hRW k (z,(q,u)),t) =
      portRay sign k (W k) (R k) (hscope k)
        ((ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)) (hRW k) (hr k) (z,(q,(u,t)))
  zero : ∀ b, ray (b,0) ∈ ActualMultiportCoreNDR.allPortSpine sign
  one : ∀ b, ray (b,1) = b.val.val
  positive_injective : Injective (fun p : Cut sign × PosTime => ray (p.1,toUnit p.2))
  positive_away : ∀ (b : Cut sign) (t : PosTime),
    ray (b,toUnit t) ∉ ActualMultiportCoreNDR.allPortSpine sign
  positive_cover : ∀ x : Block sign, x ∉ ActualMultiportCoreNDR.allPortSpine sign →
    ∃ (b : Cut sign) (t : PosTime), ray (b,toUnit t) = x
  negative_unchanged : ∀ (b : Cut sign), b.val.val ∈ negativeFace sign → ∀ t,
    ray (b,t) = blockRay sign (b.val,t)

def globalPortRayTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (W R : Fin n → ℝ)
    (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆ originalOpenCoordinates sign k)
    (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k),
    Nonempty (ExpandedRayData sign W R hscope hr hRW)
end Poincare4D.ActualGlobalPortRay
