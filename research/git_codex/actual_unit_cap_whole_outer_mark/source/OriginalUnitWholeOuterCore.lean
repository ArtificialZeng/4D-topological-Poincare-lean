import OriginalUnitWholeOuterTarget
import UnitCapOuterTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalUnitWholeOuterAssembly
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualOriginalCanonicalBoundaryJet
open ActualOriginalBoundaryNonlinearAssembly ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark
open ActualSupportedSourceCoreControl

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Preserve the SAME normalized G-prime, instantiate actual enumeration/signs,
and supply concrete whole cuts in its SAME old caller U at every positive bound. -/
theorem normalizedRealizedWithUnitWholeOuter_of_inside
    (hInside : unitWholeOuterInsideOpenTarget)
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} (hOpen : IsOpen U) (hCore : originalCore cap g disk C ⊆ U)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (hNorm : NormalizedRealizedWithNonlinearOverlap cap g C P G U c β a) :
    NormalizedRealizedWithUnitWholeOuter cap g C P G U c β a := by
  rcases hNorm with ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,hoverlap⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,hoverlap,?_⟩
  let : Fintype P.representatives := P.representatives_finite.fintype
  let n := Fintype.card P.representatives
  let κ : P.representatives ≃ Fin n := Fintype.equivFin P.representatives
  let sign : Fin n → Bool := fun k => decide (ActualTriangularPlumbingIsotopy.normalDet (G.jets.left (κ.symm k)).change < 0)
  have hImage : cap '' disk ⊆ U := by
    rintro q ⟨z,hz,rfl⟩
    exact hCore (Or.inl ⟨z,hz,rfl⟩)
  have hSwap : ∀ i, plumbingTransition (G'.jets.left i).change (G'.jets.right i).change=
      KinkyPlumbing.signedSwap (sign (κ i)) := by
    intro i
    change plumbingTransition (G'.jets.left i).change (G'.jets.right i).change =
      KinkyPlumbing.signedSwap (decide (ActualTriangularPlumbingIsotopy.normalDet
        (G.jets.left (κ.symm (κ i))).change < 0))
    rw [κ.symm_apply_apply i]
    exact hswap i
  exact hInside X cap P G' U hOpen hImage n κ sign hSwap

/-- Drop only the concrete whole-cut callback, preserving every old witness. -/
theorem normalizedRealizedWithUnitWholeOuter_forget
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ} :
    NormalizedRealizedWithUnitWholeOuter cap g C P G U c β a →
      NormalizedRealizedWithNonlinearOverlap cap g C P G U c β a := by
  rintro ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,hoverlap,_hWholeCut⟩
  exact ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,hoverlap⟩

end Poincare4D.ActualOriginalUnitWholeOuterAssembly
#print axioms Poincare4D.ActualOriginalUnitWholeOuterAssembly.normalizedRealizedWithUnitWholeOuter_of_inside
#print axioms Poincare4D.ActualOriginalUnitWholeOuterAssembly.normalizedRealizedWithUnitWholeOuter_forget
