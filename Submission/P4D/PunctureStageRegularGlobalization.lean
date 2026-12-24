import Submission.P4D.Port436
import Submission.P4D.PerforatedExhaustionInteriorCover
import Submission.P4D.OriginalPunctureWholeHoles

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Consume the original whole-hole push-off after actual carrier-interior
gluing. The endpoint has a genuine open-embedding corestriction into Omega. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped Simplicial ContinuousMap
open LashofHandleContract (RegularFamily)
open LashofRegularGermSSet (Parameter)
open LashofInteriorCarrierRegularGluing
namespace LashofPerforatedExhaustionInteriorCover
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Conditional on an ACTUAL stage sequence and its actual perforated
exhaustion cover, construct a regular family on the original puncture.
Neither a global regular family nor a push-off is assumed. -/
theorem exists_original_puncture_regular_family_of_stages
    {M Q ι : Type} [MetricSpace M] [CompactSpace M] [ChartedSpace E4 M]
    [TopologicalSpace Q] (p : M) [ContractibleSpace ({p}ᶜ : Set M)]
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
    (hstep : ∀ n, LashofLocalGermRestriction.restrict (hD n)
      (LashofRegularGerms.germ (f (n+1))) = LashofRegularGerms.germ (f n)) :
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
  have hclosed : ∀ i, IsClosed (c i '' closedBall (0 : E4) 1) := by
    intro i
    exact ((isCompact_closedBall (0 : E4) 1).image_of_continuousOn
      ((c i).continuousOn.mono ((closedBall_subset_closedBall (by norm_num)).trans
        (hc i)))).isClosed
  have hInside := hole_compl_subset_iUnion_interior K D
    (fun i => c i '' closedBall (0 : E4) 1) hclosed J select hcover
  obtain ⟨F,hF⟩ := exists_regular_family_on_interior_union D hD f hstep
  obtain ⟨Ψ,hΨ₀,hΨopen,hΨomit⟩ :=
    OriginalPunctureWholeHoles.exists_original_puncture_whole_holes_pushoff p c hc hsep hLF
  have hRange : ∀ x : ({p}ᶜ : Set M), Ψ (1,x) ∈ interiorUnion D := by
    intro x
    apply hInside
    exact fun hx => (disjoint_left.mp hΨomit) ⟨x,rfl⟩ hx
  let j : ({p}ᶜ : Set M) → interiorUnion D := fun x => ⟨Ψ (1,x),hRange x⟩
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp _ (interiorUnion D).isOpen.isOpenEmbedding_subtypeVal (hΨopen 1)
  let G : RegularFamily (Parameter ⦋0⦌) ({p}ᶜ : Set M) Q :=
    { eval := ⟨fun z => F.eval (z.1,j z.2),
        F.eval.continuous.comp (continuous_fst.prodMk (hj.continuous.comp continuous_snd))⟩
      regular := F.regular.comp
        ((Homeomorph.refl (Parameter ⦋0⦌)).isOpenEmbedding.prodMap hj).isLocalHomeomorph }
  refine ⟨Ψ,G,hΨ₀,hΨopen,hΨomit,?_⟩
  intro n a x hx
  exact hF n a (Ψ (1,x)) hx

#print axioms exists_original_puncture_regular_family_of_stages
end LashofPerforatedExhaustionInteriorCover
