import GammaNonlinearMain
import ProtectedAmbientMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPrescribedGammaComplementHomotopy
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGProtectedAmbientCollar
open ActualAnnularNormalJetIsotopy ActualSameGNormalInverseComparison
open ActualIntegerFramingObstruction ActualPrescribedGammaNonlinearWinding

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}

def protectedComplement (cap g : ℂ → X) (C : Set ℂ) (U : Set X) : Set X :=
  {x | x∈U ∧ x∉cap '' disk ∧ x∉g '' C}

/-- The true graph point in the ORIGINAL source-circle parameter, not its
drifting inverse-coordinate base. -/
def graphPoint (G : CompatiblePlumbingData cap disk P)
    {M : MarkedBoundaryFrame cap c β} (D : NormalizedMarkedComparison cap P G c β M)
    (r : ℝ) (θ : Circle) : X := G.H ((θ:ℂ),r • (D.reading θ).val)

structure GammaComplementHomotopyData
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (B : ProtectedAmbientCollar Dov) (M : MarkedBoundaryFrame cap c β)
    (D : NormalizedMarkedComparison cap P G c β M) where
  radius : ℝ
  radius_pos : 0<radius
  radius_lt : radius<B.sigma
  path : ∀ (r : ℝ),0<r → r<radius → C(unitInterval × Circle,protectedComplement cap g C U)
  initial : ∀ (r : ℝ) (hr : 0<r) (hlt : r<radius) (θ : Circle),
    (path r hr hlt (0,θ)).val=graphPoint G D r θ
  terminal : ∀ (r : ℝ) (hr : 0<r) (hlt : r<radius) (θ : Circle),
    (path r hr hlt (1,θ)).val=markedBoundaryPhysical c β ((θ:ℂ),r • (1:ℂ))
  ambient : ∀ (r : ℝ) (hr : 0<r) (hlt : r<radius) (q : unitInterval × Circle),
    (path r hr hlt q).val=B.H (q.1:ℝ) (graphPoint G D r q.2)
  winding : ∀ (r : ℝ) (hr : 0<r) (_hlt : r<radius),
    integerWinding (scaledReading r hr D.reading)=D.integer.value

/-- SAME existing B is retained; every full-cap/g avoidance and actual
pointwise graph-to-Gamma homotopy is an output, not a success premise. -/
def prescribedGammaComplementTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (B : ProtectedAmbientCollar Dov) (M : MarkedBoundaryFrame cap c β)
    (D : NormalizedMarkedComparison cap P G c β M),
    Nonempty (GammaComplementHomotopyData Dov B M D)

end Poincare4D.ActualPrescribedGammaComplementHomotopy
#print axioms Poincare4D.ActualPrescribedGammaComplementHomotopy.prescribedGammaComplementTarget
