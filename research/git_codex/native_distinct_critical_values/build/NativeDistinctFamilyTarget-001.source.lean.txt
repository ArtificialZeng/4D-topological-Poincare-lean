import NativeDistinctCountable

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeDistinctFamilyTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier NativeDistinctTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- OUTPUT: true spatially disjoint, locally finite corrections of the
original g, not disjoint numerical windows. Coincident old heights are allowed. -/
structure SpatialFamily (D₀ : OriginalMorseData U g f₀ f₁) where
  h : criticalSet g→CappedCylinder (U:Set P)→ℝ
  data : ∀ p,OriginalMorseData U (h p) f₀ f₁
  K : criticalSet g→Set (CappedCylinder (U:Set P))
  compact : ∀ p,IsCompact (K p)
  interior : ∀ p x,x∈K p→nativeModel.IsInteriorPoint x
  band : ∀ p,K p⊆g ⁻¹' Ioo (g p.val-1) (g p.val+1)
  centre : ∀ p,p.val∈K p
  unique : ∀ p x,x∈K p→IsCriticalPointAt nativeModel g x→x=p.val
  outside : ∀ p,EqOn (h p) g (K p)ᶜ
  preserved : ∀ p,Preservation g (h p)
  small : ∀ p x,|h p x-g x|<(1:ℝ)/2
  disjoint : Pairwise (fun p q=>Disjoint (K p) (K q))
  locallyFinite : LocallyFinite K
  values : Injective (fun p=>h p p.val)

/-- TRUE CP2 spatial-family target, before its construction. -/
def nativeSpatialFamilyTarget : Prop :=
  ∀ D₀ : OriginalMorseData U g f₀ f₁,Nonempty (SpatialFamily D₀)

#print nativeSpatialFamilyTarget
end Poincare4D.NativeDistinctFamilyTargets
