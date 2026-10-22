import NativeBoundaryMain

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeBoundaryNumericTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open NativeDistinctTargets NativeBoundaryTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- OUTPUT only: genuine closed single-critical windows. This is not a
pairing or coverage assertion for cancellation windows. -/
structure NumericWindows (h : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ) where
  radius : criticalSet h→ℝ
  window : ∀ p,IsolatedEventWindow h f₀ f₁ p.val (radius p)
  disjoint : Pairwise (fun p q=>Disjoint
    (Icc (h p.val-radius p) (h p.val+radius p))
    (Icc (h q.val-radius q) (h q.val+radius q)))
  locallyFinite : LocallyFinite (fun p=>Icc (h p.val-radius p) (h p.val+radius p))

/-- TRUE optional numerical-family target, frozen before its proof. -/
def nativeBoundaryNumericWindowsTarget : Prop :=
  ∀ [_resident : Nonempty P] (D₀ : OriginalMorseData U g f₀ f₁),
    ∃ (h : CappedCylinder (U:Set P)→ℝ) (Dh : OriginalMorseData U h f₀ f₁),
      Preservation g h ∧ (∀ x,|h x-g x|<(1:ℝ)/2) ∧ InjOn h (criticalSet g) ∧
      EndSeparated g h f₀ f₁ ∧ Nonempty (NumericWindows h f₀ f₁)

#print nativeBoundaryNumericWindowsTarget
end Poincare4D.NativeBoundaryNumericTargets
