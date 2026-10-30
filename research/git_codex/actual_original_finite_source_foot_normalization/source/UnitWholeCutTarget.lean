import ActualFiniteSourceFootTarget
import CommonReflectedRadialTarget
import WholeFiniteCutConsumers

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSourceFootNormalization
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualPlumbingCutPresentation
open ActualWholeFiniteCutComparison ActualLocalSignedQuotient
open ActualRealizedPlumbingCut ActualPlumbingCollisionClassification

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- All intermediate maps are actual outputs on the SAME supplied G/cut,
not a successful source transport or whole-cut homeomorphism premise. -/
structure UnitWholeCutData (cap : ℂ → X)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (a r : ℝ) (ha : CutRadius G a) (n : ℕ) (κ : P.representatives ≃ Fin n)
    (sign : Fin n → Bool) (R : RealizedCut G a r ha) where
  sourceNormalization : ActualSourceFootNormalization cap P G a ha n κ
  χ : ℂ ≃ₜ ℂ
  zero : χ 0=0
  cut_radius : χ '' closedBall (0:ℂ) a=closedBall 0 GlobalSelfPlumbing.portRadius
  normal_radius : χ '' closedBall (0:ℂ) (r/2)=closedBall 0 GlobalSelfPlumbing.normalRadius
  conjugation : ∀ z, χ (star z)=star (χ z)
  outer_sphere : ∀ z, ‖z‖=a → χ z=(GlobalSelfPlumbing.portRadius/a) • star z
  inner_normal : ∀ z, ‖z‖≤r/2 → χ z=(GlobalSelfPlumbing.normalRadius/(r/2)) • star z
  outside : Outside G a r ≃ₜ FiniteKinkPorts.Outside n
  trace : Trace P a r ≃ₜ FiniteKinkPorts.Trace n
  localPieces : LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign
  outside_formula : ∀ p, (outside p).1=sourceNormalization.outside p.1 ∧
    (outside p).2.val=χ p.2.val
  trace_formula : ∀ (i : P.representatives) (side : Bool) (u : sphere (0:ℂ) a)
    (w : closedBall (0:ℂ) (r/2)),
      trace ⟨(i,side),(u,w)⟩=⟨(κ i,side),
        (sphereTransport χ a _ cut_radius u,setTransport χ _ _ normal_radius w)⟩
  comparison : WholeFiniteCutComparison G a r ha n sign localPieces outside R

def unitWholeCutTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P)
    (n : ℕ) (κ : P.representatives ≃ Fin n)
    (a r : ℝ) (ha : CutRadius G a) (_hr : 0<r) (_hra : r/2<a)
    (sign : Fin n → Bool)
    (_hSwap : ∀ i,plumbingTransition (G.jets.left i).change (G.jets.right i).change=
      KinkyPlumbing.signedSwap (sign (κ i)))
    (R : RealizedCut G a r ha),Nonempty (UnitWholeCutData cap P G a r ha n κ sign R)

end Poincare4D.ActualOriginalFiniteSourceFootNormalization
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.unitWholeCutTarget
