import NativeCancelPairStripTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeFiniteDisjointCancelTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Only original native data. No modified function, reach, new Flow or
successful cancellation certificate is stored in this family member. -/
structure RawCancelPair (g : CappedCylinder (U:Set P)→ℝ) (a b : ℝ) where
  p : CappedCylinder (U:Set P)
  q : CappedCylinder (U:Set P)
  D : GradientLikeStrip fiveModel g a b {p,q}
  F : RelativeGradientFlow D
  hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))
  hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))
  ε : ℝ
  hε : 0<ε
  good : F.nativeGoodPairAt ε p q hp hq
  chart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2
  gap : g p+2*ε<g q

/-- Literal same-W global and per-window output; no individual ModifiedWithin
claim is made about the global result outside just one window. -/
def BatchConclusion {ι : Type} (a b : ι→ℝ) (g' : CappedCylinder (U:Set P)→ℝ) : Prop :=
  ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g' ∧
  EqOn g' g (g ⁻¹' (⋃ i, Ioo (a i) (b i)))ᶜ ∧
  (∀ i, g' ⁻¹' Ioo (a i) (b i)=g ⁻¹' Ioo (a i) (b i) ∧
    g' ⁻¹' Icc (a i) (b i)=g ⁻¹' Icc (a i) (b i)) ∧
  (∀ i, MorseStrip fiveModel g' (a i) (b i)) ∧
  ∀ x, g' x∈(⋃ i, Ioo (a i) (b i)) → ¬ IsCriticalPointAt fiveModel g' x

/-- A finite family of original native pairs in disjoint CLOSED numerical
windows admits one cancellation function on the original capped cylinder. -/
def nativeFiniteDisjointCancelTarget : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ι→ℝ)
    (_data : ∀ i, RawCancelPair (U:=U) g (a i) (b i))
    (_hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (_disjoint : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))),
    ∃ g' : CappedCylinder (U:Set P)→ℝ, BatchConclusion (g:=g) a b g'

end Poincare4D.NativeRelativeCriticalSwap.NativeFiniteDisjointCancelTargets
