import RealizedCutCore
import ConstructedNormalFamily

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRealizedCutCallerConfinement
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualDoublePointNormalForm ActualDoublePointPlumbing
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation ActualRealizedPlumbingCut
open ActualPlumbingCollisionClassification OriginalRawGenericWhitneyFilling

/-- Entire actual realized quotient cut inside an arbitrary caller, retaining
SAME d/S/P/G and all old cut/zero/boundary data. No orientation or successful
cut/containment input; no source contractibility or nonemptiness premise. -/
def realizedCutInsideOpenTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (_hS : IsCompact S)
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P)
    (U : Set X), IsOpen U → d '' S ⊆ U → ∀ rmax : ℝ, 0 < rmax →
    ∃ (a r : ℝ) (ha : CutRadius G a), 0 < r ∧ r < min rmax G.rho ∧
      ∃ Rc : RealizedCut G a r ha, range Rc.realization ⊆ U

end Poincare4D.ActualRealizedCutCallerConfinement
#print axioms Poincare4D.ActualRealizedCutCallerConfinement.realizedCutInsideOpenTarget
