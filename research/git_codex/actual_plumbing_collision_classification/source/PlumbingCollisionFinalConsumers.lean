import PlumbingCollisionQuotient
import PlumbingCollisionBoundary
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPlumbingCollisionClassification
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem exact_prescribed_quotient_target : actualPlumbingQuotientTarget :=
  actualPlumbingQuotientTarget_holds

/-- Expanded SAME-H prescribed quotient consumer, with explicit kernel proof,
closed embedding and zero formula. -/
theorem expanded_prescribed_quotient_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (hS : IsCompact S)
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P),
    ∃ r : ℝ,0<r ∧ r<G.rho ∧
      (∀ p q : CompactParameters S r,
        (prescribedPlumbingSetoid G r).r p q ↔ G.H p.val=G.H q.val) ∧
      ∃ e : PrescribedPlumbingQuotient G r → X,IsClosedEmbedding e ∧
        (∀ p : CompactParameters S r,e (Quotient.mk _ p)=G.H p.val) ∧
        (∀ p : CompactParameters S r,p.val.2=0 → e (Quotient.mk _ p)=d p.val.1)
 := actualPlumbingQuotientTarget_holds

/-- Literal original inputs choose G ONCE and descend that exact G.H. -/
theorem expanded_original_raw_quotient_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S)
    [ContractibleSpace S]
    (hr : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hi : ∀ z∈S, JFour.IsInteriorPoint (d z)) (P : IsolatedDoublePointPacket d S)
    (hcenters : ∀ i : P.representatives, i.val.val.1∈interior S ∧ i.val.val.2∈interior S),
    ∃ G : CompatiblePlumbingData d S P,
    ∃ r : ℝ,0<r ∧ r<G.rho ∧
      (∀ p q : CompactParameters S r,
        (prescribedPlumbingSetoid G r).r p q ↔ G.H p.val=G.H q.val) ∧
      ∃ e : PrescribedPlumbingQuotient G r → X,IsClosedEmbedding e ∧
        (∀ p : CompactParameters S r,e (Quotient.mk _ p)=G.H p.val) ∧
        (∀ p : CompactParameters S r,p.val.2=0 → e (Quotient.mk _ p)=d p.val.1)
 := by
  intro X _ _ _ _ d hd S hS _ hr hi P hcenters
  obtain ⟨G⟩ := ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds X d hd S hS hr hi P hcenters
  exact ⟨G,actualPlumbingQuotientTarget_holds X d S hS P G⟩

end Poincare4D.ActualPlumbingCollisionClassification
