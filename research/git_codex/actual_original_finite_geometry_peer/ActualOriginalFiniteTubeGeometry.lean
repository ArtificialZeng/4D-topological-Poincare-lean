import ActualOriginalSmoothSphereTubes
import ActualSeparatedNormalProducts

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.OriginalSmoothSphereTubes
open DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleAttachment ProperJointHandles
open OriginalCountableMorseDecomposition CountableMorseSupplier RefinedHandleCollars
open FiniteNormalTubeSeparation

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}

/-- The whole existing belt/attaching target family in actual W, with its
original zero sections and complete physical end boxes. -/
def HasActualStageSeparation (R : OriginalRealization U) (n : ℕ) : Prop :=
  let F := R.inputs.family n
  ∃epsilon : TubeIndex (U:=U) (g:=R.function)
      (a:=R.inputs.buffer n) (b:=R.inputs.level (n+1)) → ℝ,
    (∀i, 0<epsilon i ∧ epsilon i≤tubeRadius F i) ∧
    Pairwise (fun i j => Disjoint (restrictedCarrier F i (epsilon i))
      (restrictedCarrier F j (epsilon j))) ∧
    (∀i, Disjoint (restrictedCarrier F i (epsilon i)) (endRegion U F.bottom F.top)) ∧
    ∀i s, originalZero F i s∈restrictedCarrier F i (epsilon i)

theorem actual_stage_separation (R : OriginalRealization U) (n : ℕ) :
    HasActualStageSeparation R n :=
  exists_actual_finite_separated_normal_products (R.inputs.family n)

/-- One original-input realization supplies all stagewise geometric data.
Separation is in actual W at the original individual sphere levels; this
does not assert separation after transport into a common working level. -/
theorem exists_original_realization_with_finite_smooth_geometry
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃U : Opens ({p}ᶜ : Set M), ∃R : OriginalRealization U,
          ∀n, HasActualStageSeparation R n ∧
            ∀q : {x : CappedCylinder (U:Set ({p}ᶜ:Set M)) |
              R.function x∈Icc (R.inputs.buffer n) (R.inputs.level (n+1)) ∧
                IsCriticalPointAt nativeModel R.function x},
              HasActualSmoothSphereTubes ((R.inputs.family n).interior.D q) ∧
              Nonempty (ActualHandleCollars ((R.inputs.family n).interior.D q)) := by
  obtain ⟨c,hc,U,R,hR⟩ := exists_original_realization_with_smooth_sphere_tubes h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c,hc,U,R,fun n => ⟨actual_stage_separation R n,hR n⟩⟩

end Poincare4D.OriginalSmoothSphereTubes
