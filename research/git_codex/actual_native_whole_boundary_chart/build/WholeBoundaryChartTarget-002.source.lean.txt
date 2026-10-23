import PrescribedQuotientRoom
import OriginalInteriorMaps
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeWholeBoundaryChart
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualCollarImmersionBridge
open WholeWhitneyCollar ActualMatchedWhitneyCollar SameRichCollarGenericDisk
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- A single genuine four-dimensional partial diffeomorphism around the WHOLE
zero boundary. The zero formula retains the same disk, even where the global
representative is not a chart. Product rooms can be restricted into any given
ambient neighborhood of the entire boundary. No prescribed framing is asserted. -/
def WholeBoundaryChart
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (d : ℂ → X) (S Γ : Set ℂ) : Prop :=
  ∃ Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞,
    Γ ×ˢ ({0} : Set ℂ) ⊆ Φ.source ∧
    (∀ z ∈ S, Φ (z,0) = d z) ∧
    ∀ V : Set X, IsOpen V → d '' Γ ⊆ V →
      ∃ U : Set ℂ, IsOpen U ∧ Γ ⊆ U ∧
        ∃ r : ℝ, 0 < r ∧ U ×ˢ ball (0 : ℂ) r ⊆ Φ.source ∧
          MapsTo Φ (U ×ˢ ball (0 : ℂ) r) V ∧
          ∀ z ∈ U, Φ (z,0) = d z

/-- Immersion on a contractible compact core and injectivity ONLY on its
specified compact boundary suffice. The whole disk need not be embedded. -/
def compactBoundaryChartTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X), ContMDiff IPlane JFour ∞ d →
    ∀ S : Set ℂ, IsCompact S → ∀ [ContractibleSpace S],
    (∀ z ∈ S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z ∈ S, JFour.IsInteriorPoint (d z)) →
    ∀ Γ : Set ℂ, IsCompact Γ → Γ.Nonempty → Γ ⊆ S →
    InjOn d Γ → WholeBoundaryChart d S Γ

/-- Original protected immersed disk, with its literal lens and frontier.
All successful chart/thickening/contractibility/injectivity inputs are supplied
internally from this same B; no replacement by a more favorable disk. -/
def originalWholeBoundaryChartTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b)
    (C : WholeCollar O T Q S a b A) (F : C(Lens,X))
    (N : Set WholeWhitneyCollar.Plane) (B : ProtectedGenericDisk C F N),
    WholeBoundaryChart B.beta (planeCoordinates ⁻¹' lens)
      (planeCoordinates ⁻¹' frontier lens)

end Poincare4D.ActualNativeWholeBoundaryChart
