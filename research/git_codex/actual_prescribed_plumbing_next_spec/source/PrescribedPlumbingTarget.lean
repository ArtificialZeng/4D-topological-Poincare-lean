import PrescribedThickeningFinal
import GlobalPlumbingConsumers
import LocalDiffeomorphRoom

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedPlumbingNextSpec
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualPrescribedThickeningNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}

/-- Literal original H with its original centered source coordinates. -/
def centeredH (H : ℂ × ℂ → X) (x : ℂ) (p : Ambient) : X := H (x+p.1,p.2)

/-- The actual nonlinear source-coordinate transition. It is meaningful on
left.target where the middle value lies in right.source; the output law retains
that domain condition explicitly. -/
def conjugatedTransition (left right : PartialDiffeomorph ICoord ICoord Ambient Ambient ∞)
    (L R : TriangularChange) (p : Ambient) : Ambient :=
  right (plumbingTransition L R (left.symm p))

/-- OUTPUT only: exact local geometry on two branches of the SAME prescribed H.
No favorable normal frame or replacement map appears in these data. -/
structure SameHPairNormalization (Tn : PrescribedThickening d S O u)
    (P : IsolatedDoublePointPacket d S) (i : P.representatives) (δ ρ : ℝ) where
  left_jet : BranchJet Tn.H d i.val.val.1 (H0 (P.normal_form i))
  right_jet : BranchJet Tn.H d i.val.val.2 (H1 (P.normal_form i))
  left : PartialDiffeomorph ICoord ICoord Ambient Ambient ∞
  right : PartialDiffeomorph ICoord ICoord Ambient Ambient ∞
  left_domain : ball (0:ℂ) δ ×ˢ ball (0:ℂ) ρ ⊆ left.source
  right_domain : ball (0:ℂ) δ ×ˢ ball (0:ℂ) ρ ⊆ right.source
  left_axis : ∀ a∈ball (0:ℂ) δ,left (a,0)=(a,0)
  right_axis : ∀ a∈ball (0:ℂ) δ,right (a,0)=(a,0)
  left_center_jet : fderiv ℝ left (0,0)=ContinuousLinearMap.id ℝ Ambient
  right_center_jet : fderiv ℝ right (0,0)=ContinuousLinearMap.id ℝ Ambient
  left_room : ∀ p∈left.source,
    i.val.val.1+(left p).1∈Tn.omega∩interior S ∧ (left p).2∈ball (0:ℂ) Tn.radius
  right_room : ∀ p∈right.source,
    i.val.val.2+(right p).1∈Tn.omega∩interior S ∧ (right p).2∈ball (0:ℂ) Tn.radius
  left_chart : MapsTo left_jet.change.Lambda left.source (P.normal_form i).chart.target
  right_chart : MapsTo (fun p=>((right_jet.change.Lambda p).2,(right_jet.change.Lambda p).1))
    right.source (P.normal_form i).chart.target
  left_matches : ∀ p∈left.source,
    centeredH Tn.H i.val.val.1 (left p)=H0 (P.normal_form i) (left_jet.change.Lambda p)
  right_matches : ∀ p∈right.source,
    centeredH Tn.H i.val.val.2 (right p)=H1 (P.normal_form i) (right_jet.change.Lambda p)
  left_open_embedding : IsOpenEmbedding (fun p:left.target=>centeredH Tn.H i.val.val.1 p.val)
  right_open_embedding : IsOpenEmbedding (fun p:right.target=>centeredH Tn.H i.val.val.2 p.val)
  actual_collision : ∀ p∈left.target,∀ q∈right.target,
    (centeredH Tn.H i.val.val.1 p=centeredH Tn.H i.val.val.2 q ↔
      plumbingTransition left_jet.change right_jet.change (left.symm p)∈right.source ∧
      q=conjugatedTransition left right left_jet.change right_jet.change p)

/-- Raw finite SAME-H producer, retaining actual original source centers and
prescribed native vector. The nonlinear charts and triangular jets are outputs,
not caller-supplied normalization/collision successes. -/
def sameHPrescribedFinitePlumbingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (_hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (_hS : IsCompact S) (_hi : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (O : Set ℂ) (u : ∀ z:ℂ,TangentSpace JFour (d z))
    (_hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (Tn : PrescribedThickening d S O u) (P : IsolatedDoublePointPacket d S)
    (_hcenters : ∀ i:P.representatives,i.val.val.1∈interior S ∧ i.val.val.2∈interior S),
    ∃ δ ρ : ℝ,0<δ ∧ 0<ρ ∧ ρ<Tn.radius ∧
      (∀ i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior S ∧
        sourceClosedBall i.val.val.2 δ⊆interior S) ∧
      ∀ i:P.representatives,Nonempty (SameHPairNormalization Tn P i δ ρ)

#print axioms centeredH
#print axioms conjugatedTransition
#print axioms sameHPrescribedFinitePlumbingTarget
end Poincare4D.ActualPrescribedPlumbingNextSpec
