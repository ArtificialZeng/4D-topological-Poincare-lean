import ProtectedMarkedWholeCutTarget
import InverseNormalDiskMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProtectedMarkedWholeCut
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGProtectedAmbientCollar
open ActualSameGNormalDiskRounding ActualSameGInverseNormalDiskControl
open ActualUnitCapWholeOuterMark ActualOriginalFiniteSourceFootNormalization
open ActualRealizedPlumbingCut ActualWholeFiniteCutComparison ActualPlumbingCutPresentation
open ActualAnnularNormalJetIsotopy

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  (Dov : SameGMarkedOverlap cap g C P G c β a S R U)

/-- Invertibility and the common support bound imply genuine U invariance;
no openness or successful invariant-set hypothesis is added. -/
theorem protected_ambient_maps_U (B : ProtectedAmbientCollar Dov) (t : ℝ) :
    MapsTo (B.H t) U U := by
  intro x hx
  by_contra hy
  have hs : B.H t x∉B.support := fun hm => hy (B.support_in_U hm)
  have heq : x=B.H t x :=
    ((B.H t).symm_apply_apply x).symm.trans ((B.outside_support t).2 hs)
  exact hy (heq ▸ hx)

theorem protectedMarkedWholeCutFactoryTarget_holds : protectedMarkedWholeCutFactoryTarget := by
  intro X _ _ _ _ cap g C P G c β a S R U Dov B n κ sign hSupply rmax hrmax
  obtain ⟨K⟩ := inverseNormalDiskControlTarget_holds X cap g C P G c β a S R U
    Dov B.sigma B.sigma_pos
  have hupper : 0<min rmax K.radius := lt_min hrmax K.radius_pos
  obtain ⟨aCut,rCut,haCut,hr,hrbound,hra,Rc,hRU,⟨D⟩⟩ := hSupply (min rmax K.radius) hupper
  have hrmax' : rCut<rmax :=
    (lt_of_lt_of_le hrbound (min_le_left _ _)).trans_le (min_le_left _ _)
  have hrho : rCut<G.rho := lt_of_lt_of_le hrbound (min_le_right _ _)
  have hrK : rCut<K.radius :=
    (lt_of_lt_of_le hrbound (min_le_left _ _)).trans_le (min_le_right _ _)
  have hhalf : rCut/2≤K.radius := by linarith
  have hinverse : ∀ (theta : Circle) (w : closedBall (0:ℂ) (rCut/2)),
      (circleNormalBlock Dov theta).inverse w.val∈closedBall (0:ℂ) B.sigma := by
    intro theta w
    exact K.inverse_into theta w.val ((closedBall_subset_closedBall hhalf) w.property)
  refine ⟨aCut,rCut,haCut,hr,lt_min hrmax' hrho,hra,Rc,⟨{
    toUnitWholeOuterMarkData := D
    original_in_U := hRU
    inverse_into := hinverse
    transported_closed := ?_
    transported_in_U := ?_
    initial := ?_
    outer_marked := ?_ }⟩⟩
  · intro t
    exact (B.H t).toHomeomorph.isClosedEmbedding.comp D.comparison.realization_closed
  · intro t
    rintro _ ⟨q,rfl⟩
    apply protected_ambient_maps_U Dov B t
    exact hRU ⟨Rc.cut (D.comparison.equiv.symm q),rfl⟩
  · intro q
    rw [B.initial]
    rfl
  · intro theta w
    rw [D.outer_eq theta w]
    have hj : fibreNormalJet Dov.coordinates
        (theta.val,(circleNormalBlock Dov theta).inverse w.val)=(theta.val,w.val) := by
      apply Prod.ext
      · rfl
      · exact K.left_inverse theta w.val
    have ht := B.terminal theta.val theta.property
      ((circleNormalBlock Dov theta).inverse w.val) (hinverse theta w)
    rw [hj] at ht
    exact ht

end Poincare4D.ActualProtectedMarkedWholeCut
#print axioms Poincare4D.ActualProtectedMarkedWholeCut.protectedMarkedWholeCutFactoryTarget_holds
