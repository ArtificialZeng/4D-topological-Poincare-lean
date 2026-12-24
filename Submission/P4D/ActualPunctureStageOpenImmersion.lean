import Submission.P4D.Port436
import Submission.P4D.RegularFamilySlices
import Submission.P4D.ActualGlobalFormalSeed
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.OpenImmersionConsumer
import Mathlib.Geometry.Manifold.Metrizable

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The exact original puncture consumer. Metric, compactness and puncture
contractibility are derived from the original homotopy-sphere input. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap Manifold ContDiff
open LashofHandleContract (RegularFamily)
open LashofRegularGermSSet (Parameter)
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofPerforatedExhaustionInteriorCover
namespace LashofRegularFamilyOpenImmersionEndgame

/-- On the original topology and induced puncture atlas, actual compatible
stages give a local homeomorphism. No regular global map is an input. -/
theorem exists_actual_puncture_localHomeomorph_of_whole_old_stages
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
        ∃ g : ({p}ᶜ : Set M) → Euclidean4, IsLocalHomeomorph g := by
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ,isOpen_compl_singleton⟩)
  intro H hOld
  let : CompactSpace M := compactSpace_of_homotopyEquiv_sphere4 h
  let : SecondCountableTopology M := secondCountableTopology_of_homotopyEquiv_sphere4 h
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euclidean4 M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, Euclidean4) M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let : ContractibleSpace ({p}ᶜ : Set M) :=
    contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4 h p
  obtain ⟨_,G,_⟩ := exists_original_puncture_regular_family_of_whole_old_stages
    p c hc hsep hLF K D hD J select hcover f H hOld
  let a : Parameter ⦋0⦌ := Classical.choice inferInstance
  exact ⟨fun x => G.eval (a,x),isLocalHomeomorph_eval_slice G a⟩

#print axioms exists_actual_puncture_localHomeomorph_of_whole_old_stages
end LashofRegularFamilyOpenImmersionEndgame
