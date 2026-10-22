import WholeFiniteOuterCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWholeFiniteOuterMark
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient
open ActualRealizedPlumbingCut ActualPlumbingCollisionClassification DifferentialGeometry.Topology
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
open ActualWholeWhitneyBoundarySection CollarFillingInsertion
open ActualWholeFiniteCutComparison ActualOriginalOuterMark

theorem raw_whole_finite_outer_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (P : IsolatedDoublePointPacket d complexLens)
    (G : CompatiblePlumbingData d complexLens P) (n : ℕ) (κ : P.representatives ≃ Fin n)
    (a r : ℝ) (ha : CutRadius G a) (hr : 0<r) (hra : r/2<a)
    (h : complexLens ≃ₜ closedBall (0:ℂ) (FiniteKinkPorts.outerRadius n))
    (hl : ∀ t : unitInterval, (h (sourceLensHomeo.symm (lensDiam t))).val =
      (FiniteKinkPorts.outerRadius n) • (semicirclePoint t true).val)
    (hu : ∀ t : unitInterval, (h (sourceLensHomeo.symm (lensUpper t))).val =
      (FiniteKinkPorts.outerRadius n) • (semicirclePoint t false).val)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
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
      (T : Trace P a r ≃ₜ FiniteKinkPorts.Trace n)
      (L : LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign),
      (∀ p, (O p).1=B p.1 ∧ (O p).2.val=χ p.2.val) ∧
      (∀ (i : P.representatives) (side : Bool) (u : sphere (0:ℂ) a)
        (w : closedBall (0:ℂ) (r/2)),
        T ⟨(i,side),(u,w)⟩=⟨(κ i,side),(sphereTransport χ a _ hA u,setTransport χ _ _ hB w)⟩) ∧
      ∃ C : WholeFiniteCutComparison G a r ha n sign L O R,
        ∀ (θ : Circle) (w : closedBall (0:ℂ) (r/2)),
          realizedMap R C.equiv (FiniteKinkPlumbing.outerMark sign (standardOuter n χ hB θ w))=
            G.H (boundaryParameter e θ w).val
 := wholeFiniteOuterTarget_holds

#print axioms raw_whole_finite_outer_consumer
end Poincare4D.ActualWholeFiniteOuterMark
