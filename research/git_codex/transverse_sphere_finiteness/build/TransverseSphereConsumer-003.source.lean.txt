import CompactCoincidenceFiniteness
import NativeCleanSphereArcsConsumer
import SmoothTangentChartAdapter

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.TransverseSphereFiniteness
universe u
open CleanSphereArcs ActualWhitneyCircle

/-- The old clean-arc producer now consumes differential chart data instead
of an assumed finite intersection. The original ambient and ranges are kept. -/
theorem chartTransverseCleanArcsTarget_holds : chartTransverseCleanArcsTarget.{u} := by
  intro V _ _ f g hf hg ht x y hx hy hxy
  exact cleanSphereSheetArcsTarget_holds V f g hf hg
    (image_intersection_finite f g (coincidencePairs_finite f g ht)) x y hx hy hxy

/-- Genuine smooth-manifold differential data produce finite full coincidence
and image-intersection sets, including targets with a boundary/corner model. -/
theorem manifold_transverse_finite {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ Euclidean4 H) {V : Type u} [TopologicalSpace V] [T2Space V]
    [ChartedSpace H V] (f g : C(SphereTwo,V))
    (hf : ContMDiff (𝓡 2) J ∞ f) (hg : ContMDiff (𝓡 2) J ∞ g)
    (ht : ManifoldTangentTransverse J f g) :
    (coincidencePairs f g).Finite ∧ (range f ∩ range g).Finite := by
  have hp := extended_coincidencePairs_finite J f g
    (manifold_tangent_transverse_extended_chart J f g hf hg ht)
  exact ⟨hp,image_intersection_finite f g hp⟩

theorem manifold_transverse_clean_arcs {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ Euclidean4 H) {V : Type u} [TopologicalSpace V] [T2Space V]
    [ChartedSpace H V] (f g : C(SphereTwo,V))
    (hf : ContMDiff (𝓡 2) J ∞ f) (hg : ContMDiff (𝓡 2) J ∞ g)
    (hfi : Injective f) (hgi : Injective g) (ht : ManifoldTangentTransverse J f g)
    (x y : V) (hx : x ∈ range f ∩ range g) (hy : y ∈ range f ∩ range g) (hxy : x ≠ y) :
    ∃ A : CleanArcPair V, SphereSheetArcConclusion f g x y A :=
  cleanSphereSheetArcsTarget_holds V f g hfi hgi
    (manifold_transverse_finite J f g hf hg ht).2 x y hx hy hxy

theorem manifoldTransverseSphereTarget_holds : manifoldTransverseSphereTarget.{u} := by
  intro H _ J V _ _ _ _ f g hf hg hfi hgi ht
  exact ⟨(manifold_transverse_finite J f g hf hg ht).1,
    (manifold_transverse_finite J f g hf hg ht).2,
    manifold_transverse_clean_arcs J f g hf hg hfi hgi ht⟩

theorem smoothTransverseSphereTarget_holds : smoothTransverseSphereTarget.{u} := by
  intro V _ _ _ _ f g hf hg hfi hgi ht
  exact ⟨(manifold_transverse_finite 𝓘(ℝ,Euclidean4) f g hf hg ht).2,
    manifold_transverse_clean_arcs 𝓘(ℝ,Euclidean4) f g hf hg hfi hgi ht⟩

section Native
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualDETLevelComponent DifferentialGeometry.Topology.Morse
open ActualRegularMiddleLevelSmooth
variable {P : Type} [TopologicalSpace P]
  [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
  [T2Space P] [SecondCountableTopology P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual same-W consumer. Strict chart transversality supplies the former
finite-intersection input. Component simple connectivity remains named input;
the disk produced here is continuous, with no immersion or framing claim. -/
theorem native_transverse_sphere_whitney_core
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
    (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
      ¬IsCriticalPointAt nativeModel g w.val)
    (hrB : ∀ p : P, g (bottom (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
        (fun z : P => g (bottom (U : Set P) z)) p)
    (hrT : ∀ p : U, g (top (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
        (fun z : U => g (top (U : Set P) z)) p)
    (f h : C(SphereTwo,FullLevel U g c)) (hf : Injective f) (hh : Injective h)
    (ht : ChartTransverse f h) (x y : FullLevel U g c)
    (hx : x ∈ range f ∩ range h) (hy : y ∈ range f ∩ range h) (hxy : x ≠ y)
    (hSC : ActualWorkingComponentSC U g c x) :
    ∃ A : CleanArcPair (FullLevel U g c), SphereSheetArcConclusion f h x y A ∧
      ComponentEnvironment U g c x ∧
      ∃ k : C(Circle,LevelComponent U g c x), IsClosedEmbedding k ∧
        (∀ z, (k z).val = circleMap A z) ∧
        ∃ D : C(ClosedDisk,LevelComponent U g c x),
          ∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ = k z := by
  obtain ⟨A,hA⟩ := chartTransverseCleanArcsTarget_holds _ f h hf hh ht x y hx hy hxy
  have hzero : A.left 0 = x := hA.1
  subst x
  refine ⟨A,hA,?_⟩
  exact actual_component_whitney_circle_core U g hg c hrI hrB hrT A hSC

/-- On the ORIGINAL full regular level of the SAME capped W, using exactly
its already-constructed smooth half-space atlas. The missing on-W sphere
placement and common-tangent transversality remain explicit geometric inputs.
Finiteness and clean arcs are outputs. No boundaryless-W input is introduced. -/
theorem native_smooth_transverse_sphere_whitney_core
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
    (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
      ¬IsCriticalPointAt nativeModel g w.val)
    (hrB : ∀ p : P, g (bottom (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z : P => g (bottom (U : Set P) z)) p)
    (hrT : ∀ p : U, g (top (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z : U => g (top (U : Set P) z)) p)
    (f h : C(SphereTwo,FullLevel U g c)) (hf : Injective f) (hh : Injective h)
    (hgeom :
      let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
      ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f ∧ ContMDiff (𝓡 2) (𝓡∂ 4) ∞ h ∧
        ManifoldTangentTransverse (𝓡∂ 4) f h)
    (x y : FullLevel U g c) (hx : x ∈ range f ∩ range h)
    (hy : y ∈ range f ∩ range h) (hxy : x ≠ y)
    (hSC : ActualWorkingComponentSC U g c x) :
    (range f ∩ range h).Finite ∧
    ∃ A : CleanArcPair (FullLevel U g c), SphereSheetArcConclusion f h x y A ∧
      ComponentEnvironment U g c x ∧
      ∃ k : C(Circle,LevelComponent U g c x), IsClosedEmbedding k ∧
        (∀ z, (k z).val = circleMap A z) ∧
        ∃ D : C(ClosedDisk,LevelComponent U g c x),
          ∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ = k z := by
  let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
  have hfinite := (manifold_transverse_finite (𝓡∂ 4) f h hgeom.1 hgeom.2.1 hgeom.2.2).2
  refine ⟨hfinite,?_⟩
  obtain ⟨A,hA⟩ := cleanSphereSheetArcsTarget_holds _ f h hf hh hfinite x y hx hy hxy
  have hzero : A.left 0 = x := hA.1
  subst x
  refine ⟨A,hA,?_⟩
  exact actual_component_whitney_circle_core U g hg c hrI hrB hrT A hSC

end Native
end Poincare4D.TransverseSphereFiniteness
