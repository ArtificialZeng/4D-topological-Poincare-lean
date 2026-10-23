import LocalStationaryCleanCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualLocalNativeStationaryChartClean
open CleanArcRealization WhitneyBoundaryRealization
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualCollarImmersionBridge
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- Fully expanded native consumer, with exactly the frozen geometric inputs. -/
theorem actual_local_native_clean_stationary_chart_from_fibers
    {X H N : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ Plane H}
    (f : N → X) (hf : IsClosedMap f)
    (a : PartialDiffeomorph I IPlane N Plane ∞)
    (δ S : Plane → X)
    (D₀ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (hcentral₀ : ∀ t∈Icc (-1 : ℝ) 1,boundaryAxis t∈D₀.source)
    (hzero₀ : ∀ z : Plane,(z,0)∈D₀.source → D₀ (z,0)=δ (UpperArc.radial z))
    (hsheet₀ : ∀ t v : ℝ,((t : Plane),(v : Plane)*Complex.I)∈D₀.source →
      S (t : Plane)=δ (UpperArc.circle t) →
      D₀ ((t : Plane),(v : Plane)*Complex.I)=S (⟨t,v⟩ : Plane))
    (htarget : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈a.target)
    (hformula : ∀ u∈a.target,S u=f (a.symm u))
    (J : Set ℝ) (hJ : IsOpen J) (hIJ : Icc (-1 : ℝ) 1⊆J)
    (hshared : ∀ t∈J,S (t : Plane)=δ (UpperArc.circle t))
    (hfull : ∀ t∈Icc (-1 : ℝ) 1,∀ x : N,f x=δ (UpperArc.circle t) →
      x∈a.source ∧ a x=(t : Plane)) :
    ∃ D : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞,
    ∃ ε : ℝ,0<ε ∧
      (D : FourSpace → X)=D₀ ∧
      (∀ z : Plane,(z,0)∈D.source → D (z,0)=δ (UpperArc.radial z)) ∧
      (∀ t∈Icc (-1 : ℝ) 1,∀ v : ℝ,∀ w : Plane,
        max |v| ‖w‖≤ε → ((⟨t,v⟩ : Plane),w)∈D.source) ∧
      (∀ p∈D.source,D p∈range f ↔ Complex.normSq (UpperArc.radial p.1)=1 ∧ p.2.re=0) :=
  localNativeStationaryChartCleanTarget_holds f hf a δ S D₀ hcentral₀ hzero₀ hsheet₀
    htarget hformula J hJ hIJ hshared hfull

#print axioms Poincare4D.ActualLocalNativeStationaryChartClean.actual_local_native_clean_stationary_chart_from_fibers
end Poincare4D.ActualLocalNativeStationaryChartClean
