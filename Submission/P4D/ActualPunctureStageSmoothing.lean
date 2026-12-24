import Submission.P4D.Port436
import Submission.P4D.ActualPunctureStageOpenImmersion

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual stage data supply the original existence-only open-immersion input
and hence the existing smooth-atlas consumer, on the unchanged topology. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap Manifold ContDiff
open LashofRegularGermSSet (Parameter)
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
namespace LashofRegularFamilyOpenImmersionEndgame

/-- The formal-input quantifiers in the existing consumer do not require the
new local homeomorphism to equal their prescribed continuous base map.
The genuine local map has been constructed from the supplied actual stages. -/
theorem actual_puncture_open_immersion_input_of_whole_old_stages
    {M ι : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M)
    (c : ι → OpenPartialHomeomorph Euclidean4 ({p}ᶜ : Set M))
    (hc : ∀ i, closedBall (0 : Euclidean4) 2 ⊆ (c i).source)
    (hsep : Pairwise fun i j => Disjoint
      (c i '' closedBall (0 : Euclidean4) 2) (c j '' closedBall (0 : Euclidean4) 2))
    (hLF : LocallyFinite fun i => c i '' closedBall (0 : Euclidean4) 2)
    (K : CompactExhaustion ({p}ᶜ : Set M)) (D : ℕ → Set ({p}ᶜ : Set M))
    (hD : ∀ n, D n ⊆ D (n+1))
    (J : ℕ → Type) [∀ n, Finite (J n)] (select : ∀ n, J n → ι)
    (hcover : ∀ n, K (n+1) \
      (⋃ j : J n, c (select n j) '' closedBall (0 : Euclidean4) 1) ⊆ D n)
    (f : ∀ n, LashofRegularGerms.Representative (Parameter ⦋0⦌) ({p}ᶜ : Set M) Euclidean4 (D n))
    : letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
        TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ,isOpen_compl_singleton⟩)
      ∀ (H : ∀ n, FormalRepresentative (E := Euclidean4) unitInterval
          ({p}ᶜ : Set M) Euclidean4 (D n)),
        (∀ n, WholeOldRepresentativeAgreement (f n) (H n) (f (n+1)) (H (n+1))) →
        PunctureSmoothing.ActualPunctureOpenImmersionInput p := by
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ,isOpen_compl_singleton⟩)
  intro H hOld
  have hg := exists_actual_puncture_localHomeomorph_of_whole_old_stages
    h p c hc hsep hLF K D hD J select hcover f H hOld
  exact fun _ _ _ _ _ _ => hg

/-- Conditional only on the enumerated actual stages and original hole
geometry: the original puncture admits a smooth atlas for its given topology.
No global regular map, immersion or tangent-triviality premise is introduced. -/
theorem exists_actual_puncture_smoothing_of_whole_old_stages
    {M ι : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M)
    (c : ι → OpenPartialHomeomorph Euclidean4 ({p}ᶜ : Set M))
    (hc : ∀ i, closedBall (0 : Euclidean4) 2 ⊆ (c i).source)
    (hsep : Pairwise fun i j => Disjoint
      (c i '' closedBall (0 : Euclidean4) 2) (c j '' closedBall (0 : Euclidean4) 2))
    (hLF : LocallyFinite fun i => c i '' closedBall (0 : Euclidean4) 2)
    (K : CompactExhaustion ({p}ᶜ : Set M)) (D : ℕ → Set ({p}ᶜ : Set M))
    (hD : ∀ n, D n ⊆ D (n+1))
    (J : ℕ → Type) [∀ n, Finite (J n)] (select : ∀ n, J n → ι)
    (hcover : ∀ n, K (n+1) \
      (⋃ j : J n, c (select n j) '' closedBall (0 : Euclidean4) 1) ⊆ D n)
    (f : ∀ n, LashofRegularGerms.Representative (Parameter ⦋0⦌) ({p}ᶜ : Set M) Euclidean4 (D n))
    : letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
        TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ,isOpen_compl_singleton⟩)
      ∀ (H : ∀ n, FormalRepresentative (E := Euclidean4) unitInterval
          ({p}ᶜ : Set M) Euclidean4 (D n)),
        (∀ n, WholeOldRepresentativeAgreement (f n) (H n) (f (n+1)) (H (n+1))) →
        ∃ atlas : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
          let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := atlas
          IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := by
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ,isOpen_compl_singleton⟩)
  intro H hOld
  exact PunctureSmoothing.exists_actual_puncture_smoothing_of_open_immersion h p
    (actual_puncture_open_immersion_input_of_whole_old_stages
      h p c hc hsep hLF K D hD J select hcover f H hOld)

#print axioms actual_puncture_open_immersion_input_of_whole_old_stages
#print axioms exists_actual_puncture_smoothing_of_whole_old_stages
end LashofRegularFamilyOpenImmersionEndgame
