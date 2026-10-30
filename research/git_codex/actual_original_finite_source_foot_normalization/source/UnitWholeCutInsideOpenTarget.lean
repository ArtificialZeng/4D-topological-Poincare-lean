import UnitWholeCutTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSourceFootNormalization
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualPlumbingCutPresentation
open ActualRealizedPlumbingCut

/-- A concrete SAME-G realized cut and whole finite comparison inside the caller's
actual U. The cut source radius is chosen first, normal radius strictly later. -/
def unitWholeCutInsideOpenTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P) (U : Set X)
    (_hU : IsOpen U) (_hImage : cap '' disk ⊆ U)
    (n : ℕ) (κ : P.representatives ≃ Fin n) (sign : Fin n → Bool)
    (_hSwap : ∀ i,plumbingTransition (G.jets.left i).change (G.jets.right i).change=
      KinkyPlumbing.signedSwap (sign (κ i))) (rmax : ℝ), 0<rmax →
    ∃ (a r : ℝ) (ha : CutRadius G a),
      0<r ∧ r<min rmax G.rho ∧ r/2<a ∧
      ∃ R : RealizedCut G a r ha,
        range R.realization ⊆ U ∧ Nonempty (UnitWholeCutData cap P G a r ha n κ sign R)

end Poincare4D.ActualOriginalFiniteSourceFootNormalization
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.unitWholeCutInsideOpenTarget
