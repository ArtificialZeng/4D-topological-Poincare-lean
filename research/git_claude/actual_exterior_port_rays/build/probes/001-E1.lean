import ExteriorPortRaysTarget
import OriginalPortRayAllPorts
import OriginalPortRayNegative
import MultiportAnnular

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualExteriorPortRaysProof
open Set Metric Topology Function DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane)
open ActualStageSpineRelativeCollapse (widePositiveChart originalOpenCoordinates isOpenEmbedding_widePositiveChart)
open ActualKinkyBlockMappingCylinder (blockRay blockRay_zero blockProjection positiveRay positiveRay_injective
  positiveRay_away positiveRay_cover)
open ActualOriginalPortRay (PositiveCoordinates NormalDirection positivePortRay normalPoint diskInclusion
  positivePortRay_cover)
open PortPositiveRetimingNext (PosTime PuncturedClosedDisk)
open PortPositiveRetimingProof (toUnit)
open ActualMultiportAnnularNext (exterior wideOpen)

variable {n : ℕ} (sign : Fin n → Bool) (W R : Fin n → ℝ)
  (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k)
  (hscope : ∀ k, univ ×ˢ closedBall (0 : Plane) (W k) ⊆ originalOpenCoordinates sign k)

include hr hRW in
/-- Every original port center circle lies in its `wideOpen`. -/
theorem center_mem_wideOpen (k : Fin n) (z : loopCircle) :
    ActualAttachingCoreNDR.originalPositiveTube sign k (z,ExplicitFiniteGeneratorTubes.center sign k) ∈
      wideOpen sign W R hscope k := by
  have hrW := (hr k).trans (hRW k)
  refine ⟨_,?_,(ActualMultiportAnnularProof.originalTube_eq_chart sign W hscope k hrW z _).symm⟩
  change ‖((ExplicitFiniteGeneratorTubes.center sign k : closedBall (0:Plane) _) : Plane)‖ < R k
  change ‖(0 : Plane)‖ < R k
  rw [norm_zero]
  exact (ExplicitFiniteGeneratorTubes.radius_pos sign k).trans (hr k)

include hr hRW in
/-- **Clause 1.** -/
theorem exterior_avoids (b : ActualReembeddingContract.PositiveBoundary sign) (hb : b ∈ exterior sign W R hscope)
    (t : PosTime) : blockRay sign (b,toUnit t) ∉ ActualMultiportCoreNDR.allPortSpine sign := by
  have haw : blockRay sign (b,toUnit t) ∉ range (FiniteKinkCore.coreDisk sign) := positiveRay_away sign (b,t)
  rintro (hc|⟨j,z,t',he⟩)
  · exact haw hc
  · by_cases ht : (t' : ℝ) = 0
    · have ht' : t' = 0 := Subtype.ext ht
      rw [ht',blockRay_zero] at he
      exact haw (he ▸ (blockProjection sign
        (ActualAttachingCoreNDR.originalPositiveTube sign j (z,ExplicitFiniteGeneratorTubes.center sign j))).property)
    · have htp : (0:ℝ) < t' := lt_of_le_of_ne t'.property.1 (Ne.symm ht)
      have hbase := ActualOriginalPortRay.blockRay_positive_base_eq sign _ b t' (toUnit t) htp t.property.1 he
      apply hb
      refine mem_iUnion.mpr ⟨j,?_⟩
      rw [← hbase]
      exact center_mem_wideOpen sign W R hr hRW hscope j z

end Poincare4D.ActualExteriorPortRaysProof
