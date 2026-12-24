import Submission.P4D.Port436
import Submission.P4D.PunctureStageRegularGlobalization

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Direct actual-stage adapter. No additional mathematical input is inserted:
whole-old representative equality supplies the required regular germ equation. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped Simplicial ContinuousMap
open LashofHandleContract (RegularFamily)
open LashofRegularGermSSet (Parameter)
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofInteriorCarrierRegularGluing
namespace LashofPerforatedExhaustionInteriorCover

/-- Consume the actual full-old stage retention rather than requiring its
already-derived regular germ consequence separately. The E atlas is precisely
the one in the supplied formal stage representatives. -/
theorem exists_original_puncture_regular_family_of_whole_old_stages
    {E M Q ι : Type} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] [MetricSpace M] [CompactSpace M] [ChartedSpace E4 M]
    [TopologicalSpace Q] (p : M) [ContractibleSpace ({p}ᶜ : Set M)]
    [ChartedSpace E ({p}ᶜ : Set M)] [ChartedSpace E Q]
    (c : ι → OpenPartialHomeomorph E4 ({p}ᶜ : Set M))
    (hc : ∀ i, closedBall (0 : E4) 2 ⊆ (c i).source)
    (hsep : Pairwise fun i j => Disjoint
      (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2))
    (hLF : LocallyFinite fun i => c i '' closedBall (0 : E4) 2)
    (K : CompactExhaustion ({p}ᶜ : Set M)) (D : ℕ → Set ({p}ᶜ : Set M))
    (hD : ∀ n, D n ⊆ D (n+1))
    (J : ℕ → Type) [∀ n, Finite (J n)] (select : ∀ n, J n → ι)
    (hcover : ∀ n, K (n+1) \
      (⋃ j : J n, c (select n j) '' closedBall (0 : E4) 1) ⊆ D n)
    (f : ∀ n, LashofRegularGerms.Representative (Parameter ⦋0⦌) ({p}ᶜ : Set M) Q (D n))
    (H : ∀ n, FormalRepresentative (E := E) unitInterval ({p}ᶜ : Set M) Q (D n))
    (hOld : ∀ n, WholeOldRepresentativeAgreement (f n) (H n) (f (n+1)) (H (n+1))) :
    ∃ (Ψ : C(unitInterval × ({p}ᶜ : Set M), ({p}ᶜ : Set M)))
      (G : RegularFamily (Parameter ⦋0⦌) ({p}ᶜ : Set M) Q),
      (∀ x, Ψ (0,x) = x) ∧
      (∀ t, IsOpenEmbedding (fun x => Ψ (t,x))) ∧
      Disjoint (range (fun x => Ψ (1,x)))
        (⋃ i, c i '' closedBall (0 : E4) 1) ∧
      ∀ (n : ℕ) (a : Parameter ⦋0⦌) (x : ({p}ᶜ : Set M))
        (hx : Ψ (1,x) ∈ interior (D n)),
        G.eval (a,x) = (f n).family.eval
          (a,⟨Ψ (1,x),(f n).contains (interior_subset hx)⟩) := by
  apply exists_original_puncture_regular_family_of_stages p c hc hsep hLF K D hD J select hcover f
  intro n
  exact (LashofFiniteOriginalShellAssembly.restriction_germs_of_wholeOldRepresentativeAgreement
    (hD n) (f n) (H n) (f (n+1)) (H (n+1)) (hOld n)).1

#print axioms exists_original_puncture_regular_family_of_whole_old_stages
end LashofPerforatedExhaustionInteriorCover
