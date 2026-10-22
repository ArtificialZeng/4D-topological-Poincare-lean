import WholeFiniteCutCore
import FiniteCoreMain
import Poincare4D.FiniteKinkCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteCoreIdentification
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient
open ActualRealizedPlumbingCut ActualPlumbingCollisionClassification DifferentialGeometry.Topology
open ActualWholeFiniteCutComparison

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}


/-- Literal raw consumer of the frozen original-geometry target. -/
theorem finiteCoreIdentification_expanded :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P) (n : ℕ) (κ : P.representatives ≃ Fin n)
    (a r : ℝ) (ha : CutRadius G a) (hr : 0<r) (hra : r/2<a)
    (h : S ≃ₜ closedBall (0:ℂ) (FiniteKinkPorts.outerRadius n))
    (B : OutsideBase G a ≃ₜ FiniteKinkPorts.Base n)
    (hBmap : ∀ z, (B z).val=(h z.val).val)
    (χ : ℂ ≃ₜ ℂ) (hχ0 : χ 0=0)
    (hA : χ '' closedBall (0:ℂ) a=closedBall 0 GlobalSelfPlumbing.portRadius)
    (hB : χ '' closedBall (0:ℂ) (r/2)=closedBall 0 GlobalSelfPlumbing.normalRadius)
    (hc : ∀ z, χ (Complex.conjCLE z)=Complex.conjCLE (χ z)),
    (∀ u, ‖u‖=a → χ u=(GlobalSelfPlumbing.portRadius/a) • star u) →
    (∀ (i : P.representatives) (side : Bool) (u : ℂ) (hu : ‖u‖≤a),
      (h ⟨center (i,side)+u,interior_subset (source_interior_radius G ha (i,side)
        (by simpa [dist_eq_norm] using hu))⟩).val=
      FiniteKinkPorts.center (κ i,side)+(GlobalSelfPlumbing.portRadius/a) • star u) →
    ∀ (sign : Fin n → Bool),
    (∀ i, plumbingTransition (G.jets.left i).change (G.jets.right i).change=
      KinkyPlumbing.signedSwap (sign (κ i))) →
    ∀ R : RealizedCut G a r ha,
    ∃ (O : Outside G a r ≃ₜ FiniteKinkPorts.Outside n)
      (L : LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign)
      (C : WholeFiniteCutComparison G a r ha n sign L O R),
      CoreIdentification G κ a r ha h χ sign R C
 :=
  finiteCoreIdentificationTarget_holds

#print axioms finiteCoreIdentification_expanded
end Poincare4D.ActualFiniteCoreIdentification
