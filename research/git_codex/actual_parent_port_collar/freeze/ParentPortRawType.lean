import ParentPortCollarTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualParentPortCollar
open Set Metric Topology Function ContinuousMap unitInterval
open GlobalSelfPlumbing ActualReembeddingContract ActualAttachingCoreNDR
open ActualKinkyBlockMappingCylinder CoreFramedTubeBridge

def rawParentPortCollar : Prop :=
  ∀ (n m : ℕ) (sign : Fin n → Bool) (k : Fin n),
    ∃ c : C(FiniteKinkPorts.OuterTorus m × I,FiniteKinkPlumbing.Space sign),
      IsClosedEmbedding c ∧
      (∀ a,c (a,0)=explicitAttachMap sign (fun _=>m) k a) ∧
      (∀ s : I,IsOpen (c '' {p | ‖(p.1.2:Plane)‖<normalRadius ∧ (p.2:ℝ)<s})) ∧
      (∀ a t,c (a,t)=blockRay sign
        (originalPositiveTube sign k
          (FiniteOuterCoordinates.torusCoordinates m (ExplicitFiniteGeneratorTubes.radius sign k)
            (ExplicitFiniteGeneratorTubes.radius_pos sign k) a),inwardHeight t))

end Poincare4D.ActualParentPortCollar
