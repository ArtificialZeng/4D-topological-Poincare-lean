import BlockNegativeCollapseMain
import BlockNegativeCollapseRaw

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualBlockNegativeFaceCollapse
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualKinkyBlockMappingCylinder RelativeMappingCylinderCollapse
open DifferentialGeometry.Topology.Homotopy (StrongDeformationRetract)
variable {n : ℕ}


/-- Actual producer at the complete original raw type. -/
theorem actual_original_negative_face_collapse :
  ∀ (n : ℕ) (sign : Fin n → Bool),
    ∃ (D : NDRData (PositiveBoundary sign) (edge sign))
      (H : C(I × Block sign,Block sign))
      (R : StrongDeformationRetract (coreAndNegative sign)),
      (∀ x, H (0,x) = x) ∧
      (∀ (s : I) x, x ∈ coreAndNegative sign → H (s,x) = x) ∧
      (∀ x, H (1,x) ∈ coreAndNegative sign) ∧
      (∀ (s : I) (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n))
        (w : GlobalPlumbingPushOff.NormalDisk),
        H (s,FiniteCorrectedOuterMark.correctedMark sign (z,w)) =
          FiniteCorrectedOuterMark.correctedMark sign (z,w)) ∧
      (∀ (s : I) (b : PositiveBoundary sign) (t : I),
        H (s,blockRay sign (b,t)) = blockRay sign (cylinderMotion D (s,(b,t)))) ∧
      R.homotopy.toHomotopy.toContinuousMap = H ∧
      (∀ x, (R.retraction x).val = H (1,x)) := exactRaw actualBlockNegativeFaceCollapseTarget_holds

/-- Same SDR, with the entire original corrected solid-torus parameter space fixed
pointwise, and the original mapping-cylinder rays retained. -/
theorem exists_full_marked_retract (n : ℕ) (sign : Fin n → Bool) :
    ∃ (D : NDRData (PositiveBoundary sign) (edge sign))
      (R : StrongDeformationRetract (coreAndNegative sign)),
      (∀ (s : I) (p : FiniteKinkPorts.OuterTorus n),
        R.homotopy (s,FiniteCorrectedOuterMark.correctedMark sign p) =
          FiniteCorrectedOuterMark.correctedMark sign p) ∧
      (∀ (s : I) (b : PositiveBoundary sign) (t : I),
        R.homotopy (s,blockRay sign (b,t)) =
          blockRay sign (cylinderMotion D (s,(b,t)))) := by
  obtain ⟨D,H,R,_,_,_,hmark,hray,hRH,_⟩ :=
    actualBlockNegativeFaceCollapseTarget_holds n sign
  refine ⟨D,R,?_,?_⟩
  · intro s p
    change R.homotopy.toHomotopy.toContinuousMap
      (s,FiniteCorrectedOuterMark.correctedMark sign p) = _
    rw [hRH]
    exact hmark s p.1 p.2
  · intro s b t
    change R.homotopy.toHomotopy.toContinuousMap (s,blockRay sign (b,t)) = _
    rw [hRH]
    exact hray s b t

end Poincare4D.ActualBlockNegativeFaceCollapse
