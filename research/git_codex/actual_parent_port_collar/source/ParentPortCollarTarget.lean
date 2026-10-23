import KinkyBlockCylinderMain
import AttachingCoreNDRTarget
import ActualAttachingTubeConsumer

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualParentPortCollar
open Set Metric Topology Function ContinuousMap unitInterval
open GlobalSelfPlumbing ActualReembeddingContract ActualAttachingCoreNDR
open ActualKinkyBlockMappingCylinder CoreFramedTubeBridge

/-- This fixed half-height never meets the collapsed endpoint of the original MC. -/
def inwardHeight (t : I) : I := ⟨1-(t:ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

/-- All original normal parameters, including their boundary, are retained. -/
def actualParentPortCollarTarget : Prop :=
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
