import SameGAmbientMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGProtectedAmbientCollar
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGSupportedAmbientCollar
open ActualAnnularCompactSupportedIsotopy

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}

def oldMarkedDomain (Dov : SameGMarkedOverlap cap g C P G c β a S R U) : Set (ℂ × ℂ) :=
  markedBoundaryAnnulus Dov.placed.placed.child.delta ×ˢ
    ball (0:ℂ) Dov.placed.placed.child.radius

def protectedPhysical (Dov : SameGMarkedOverlap cap g C P G c β a S R U) : Set X :=
  markedBoundaryPhysical c β '' oldMarkedDomain Dov

def protectedCoordinates (Dov : SameGMarkedOverlap cap g C P G c β a S R U) : Set (ℂ × ℂ) :=
  Dov.chart.source ∩ Dov.chart ⁻¹' protectedPhysical Dov

/-- Actual open carrier, excluding the ENTIRE opposing image and recognizing
every point of the WHOLE original cap by its unchanged true zero coordinate. -/
structure ProtectedMarkedCarrier
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U) where
  physical_open : IsOpen (protectedPhysical Dov)
  physical_in_U : protectedPhysical Dov ⊆ U
  physical_no_g : Disjoint (protectedPhysical Dov) (g '' C)
  coordinate_open : IsOpen (protectedCoordinates Dov)
  coordinate_in_old : protectedCoordinates Dov ⊆
    Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius
  axis_in_coordinate : (fun z : ℂ => (z,(0:ℂ))) '' sphere (0:ℂ) 1 ⊆
    protectedCoordinates Dov
  cap_in_physical : ∀ x∈disk,cap x∈protectedPhysical Dov →
    (x,(0:ℂ))∈Dov.chart.source ∧ Dov.chart (x,0)=cap x

structure ProtectedAmbientCollar
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    extends SameGSupportedAmbientCollar cap g C P G c β a S R U Dov where
  support_in_marked : support ⊆ protectedPhysical Dov
  fixed_cap : ∀ (t : ℝ) (x : ℂ),x∈disk → H t (cap x)=cap x
  inverse_fixed_cap : ∀ (t : ℝ) (x : ℂ),x∈disk → (H t).symm (cap x)=cap x
  fixed_g : ∀ (t : ℝ) (y : ℂ),y∈C → H t (g y)=g y
  inverse_fixed_g : ∀ (t : ℝ) (y : ℂ),y∈C → (H t).symm (g y)=g y

def protectedMarkedCarrierTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U),
    Nonempty (ProtectedMarkedCarrier Dov)

def protectedAmbientCollarTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (_hfree : G.jets.free.H=G.H)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U),
    Nonempty (ProtectedAmbientCollar Dov)

end Poincare4D.ActualSameGProtectedAmbientCollar
