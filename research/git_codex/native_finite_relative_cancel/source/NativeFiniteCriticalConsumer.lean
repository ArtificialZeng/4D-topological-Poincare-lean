import NativeFiniteCriticalFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeFiniteCriticalConsumer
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

/-- Expanded original raw family, including every D/F/good-pair field;
the conclusion also expands BatchConclusion. No success certificate is input. -/
theorem exact_original_raw
    (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ι→ℝ)
    (p q : ι→CappedCylinder (U:Set P))
    (D : ∀ i, GradientLikeStrip fiveModel g (a i) (b i) {p i,q i})
    (F : ∀ i, RelativeGradientFlow (D i))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : ∀ i, p i∈({p i,q i}:Finset (CappedCylinder (U:Set P))))
    (hq : ∀ i, q i∈({p i,q i}:Finset (CappedCylinder (U:Set P))))
    (ε : ι→ℝ) (hε : ∀ i, 0<ε i)
    (good : ∀ i, (F i).nativeGoodPairAt (ε i) (p i) (q i) (hp i) (hq i))
    (chart : ∀ i r hr, ((D i).chart r hr).r₀^2<2*ε i ∧
      8*ε i<(D i).rm r hr^2)
    (gap : ∀ i, g (p i)+2*ε i<g (q i))
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))) :
    ∃ g' : CappedCylinder (U:Set P)→ℝ,
      ((ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g' ∧
      EqOn g' g (g ⁻¹' (⋃ i, Ioo (a i) (b i)))ᶜ ∧
      (∀ i, g' ⁻¹' Ioo (a i) (b i)=g ⁻¹' Ioo (a i) (b i) ∧
        g' ⁻¹' Icc (a i) (b i)=g ⁻¹' Icc (a i) (b i)) ∧
      (∀ i, MorseStrip fiveModel g' (a i) (b i)) ∧
      ∀ x, g' x∈(⋃ i, Ioo (a i) (b i)) → ¬ IsCriticalPointAt fiveModel g' x) ∧
      EqOn g' g (range (bottom (U:Set P))∪range (top (U:Set P)))) ∧
      (∀ x, IsCriticalPointAt fiveModel g' x ↔
        IsCriticalPointAt fiveModel g x ∧ g x∉(⋃ i, Ioo (a i) (b i))) ∧
      ∀ x, IsCriticalPointAt fiveModel g x → g x∉(⋃ i, Ioo (a i) (b i)) →
        morseIndex fiveModel g' x=morseIndex fiveModel g x := by
  exact NativeFiniteCriticalFinal.nativeFiniteCriticalSetTarget_holds
    ι a b (fun i => {
      p := p i, q := q i, D := D i, F := F i, hp := hp i, hq := hq i,
      ε := ε i, hε := hε i, good := good i, chart := chart i, gap := gap i }) hg hd



end Poincare4D.NativeRelativeCriticalSwap.NativeFiniteCriticalConsumer
