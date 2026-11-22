import E1ASelection
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSlice

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport
open DifferentialGeometry.Manifold.RegularLevel
open CompactTriadInterface (Corner5 triadModel)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A chart on the shell subtype, with its coordinate functions extending
smoothly to an open subset of the same ambient cylinder. -/
structure ShellLocalChart {S : Set (W U)} (C : Set (W U)) (x : S) where
  chart : OpenPartialHomeomorph S Corner5
  center : x ∈ chart.source
  domain : Opens (W U)
  forward : W U → Euclidean4 × EuclideanSpace ℝ (Fin 1)
  forward_smooth : ContMDiffOn nativeModel 𝓘(ℝ, Euclidean4 × EuclideanSpace ℝ (Fin 1))
    ∞ forward domain
  source_in : ∀ y ∈ chart.source, y.val ∈ domain
  forward_eq : ∀ y ∈ chart.source, forward y.val = triadModel (chart y)
  inverse_smooth : ContMDiffOn triadModel nativeModel ∞
    (fun z => (chart.symm z).val) chart.target
  corner : ((chart x).1.val 0 = 0 ∧ (chart x).2.val 0 = 0) ↔ x.val ∈ C

variable {S C : Set (W U)} (D : ∀ x : S, ShellLocalChart C x)

theorem ShellLocalChart.transition {x y : S}
    (A : ShellLocalChart C x) (B : ShellLocalChart C y) :
    ContMDiffOn triadModel triadModel ∞ (A.chart.symm.trans B.chart)
      (A.chart.symm.trans B.chart).source := by
  have hinv : ContMDiffOn triadModel nativeModel ∞ (fun z => (A.chart.symm z).val)
      (A.chart.symm.trans B.chart).source :=
    A.inverse_smooth.mono inter_subset_left
  have hcomp := B.forward_smooth.comp hinv
    (fun z hz => B.source_in (A.chart.symm z) hz.2)
  have hr : MapsTo (B.forward ∘ fun z => (A.chart.symm z).val)
      (A.chart.symm.trans B.chart).source (range triadModel) := by
    intro z hz
    change B.forward (A.chart.symm z).val ∈ range triadModel
    rw [B.forward_eq (A.chart.symm z) hz.2]
    exact mem_range_self _
  apply (triadModel.contMDiffOn_symm.comp hcomp hr).congr
  intro z hz
  change B.chart (A.chart.symm z) = triadModel.symm (B.forward (A.chart.symm z).val)
  rw [B.forward_eq (A.chart.symm z) hz.2]
  exact (triadModel.left_inv _).symm

@[reducible] def shellChartedSpace : ChartedSpace Corner5 S where
  atlas := range fun x => (D x).chart
  chartAt x := (D x).chart
  mem_chart_source x := (D x).center
  chart_mem_atlas x := mem_range_self x

theorem shellIsManifold :
    letI := shellChartedSpace D
    IsManifold triadModel ∞ S := by
  letI := shellChartedSpace D
  apply isManifold_of_contDiffOn triadModel ∞ S
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  exact contDiffOn_of_contMDiffOn_modelSpace triadModel ((D x).transition (D y))

theorem shellInclusionSmooth :
    letI := shellChartedSpace D
    ContMDiff triadModel nativeModel ∞ (Subtype.val : S → W U) := by
  letI := shellChartedSpace D
  letI : IsManifold triadModel ∞ S := shellIsManifold D
  intro x
  have he : ContMDiffAt triadModel triadModel ∞ (D x).chart x :=
    contMDiffOn_chart.contMDiffAt ((D x).chart.open_source.mem_nhds (D x).center)
  have hi := (D x).inverse_smooth.contMDiffAt
    ((D x).chart.open_target.mem_nhds ((D x).chart.map_source (D x).center))
  apply (hi.comp x he).congr_of_eventuallyEq
  filter_upwards [(D x).chart.open_source.mem_nhds (D x).center] with y hy
  exact congrArg Subtype.val ((D x).chart.left_inv hy).symm

theorem shellInclusionTangent :
    letI := shellChartedSpace D
    ∀ x : S, Injective (mfderiv triadModel nativeModel (Subtype.val : S → W U) x) := by
  letI := shellChartedSpace D
  letI : IsManifold triadModel ∞ S := shellIsManifold D
  intro x
  let E := Euclidean4 × EuclideanSpace ℝ (Fin 1)
  let v : S → W U := Subtype.val
  have hf := ((D x).forward_smooth.contMDiffAt
    ((D x).domain.isOpen.mem_nhds ((D x).source_in x (D x).center))).mdifferentiableAt (by simp)
  have hv := (shellInclusionSmooth D x).mdifferentiableAt (by simp)
  have heq : (D x).forward ∘ v =ᶠ[𝓝 x] extChartAt triadModel x := by
    filter_upwards [(D x).chart.open_source.mem_nhds (D x).center] with y hy
    exact (D x).forward_eq y hy
  have h := mfderiv_comp (I := triadModel) (I' := nativeModel) (I'' := 𝓘(ℝ, E)) x hf hv
  rw [heq.mfderiv_eq, mfderiv_extChartAt_self] at h
  intro a b hab
  have h' := congrArg (mfderiv nativeModel 𝓘(ℝ, E) (D x).forward (v x)) hab
  change ((mfderiv nativeModel 𝓘(ℝ, E) (D x).forward (v x)).comp
    (mfderiv triadModel nativeModel v x)) a =
    ((mfderiv nativeModel 𝓘(ℝ, E) (D x).forward (v x)).comp
    (mfderiv triadModel nativeModel v x)) b at h'
  rw [← h] at h'
  exact h'

def unroundedShellOfCharts (hc : IsCompact S) (hn : (interior S).Nonempty) :
    UnroundedShell S C where
  piece :=
    { charts := shellChartedSpace D
      manifold := shellIsManifold D
      inclusion_smooth := shellInclusionSmooth D
      inclusion_tangent := shellInclusionTangent D }
  compact := hc
  nonempty := hn
  corner_eq x := (D x).corner

end Poincare4D.H2F
