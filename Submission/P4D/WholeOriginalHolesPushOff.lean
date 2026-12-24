import Submission.P4D.Port436
import Submission.P4D.OriginalHoleFamilyFitting
import Submission.P4D.PushOffConjugation

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! An actual push-off omitting the SAME original whole closed holes.
The anchored family, ambient fitting and isotopy are all produced; none is
supplied as an input. Generic conjugation is DeepSeek DS016, not duplicated. -/
noncomputable section
set_option autoImplicit false
namespace WholeOriginalHolesPushOff
open Set Metric Topology
open LashofTubeAssembly LashofTubeAssembly.AnchoredFlatChartFamily

/-- From the original bounded-end collar family, produce an actual continuous
push-off, initially identity, with open-embedding slices and endpoint range
avoiding the SAME original closed unit chart balls. -/
theorem exists_whole_original_holes_pushoff {M ι : Type*}
    [TopologicalSpace M] [T2Space M] [Countable ι]
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ) (hR : 0 < R)
    (q : ι → P0) (hbound : ∀ i, ‖(q i : E4)‖ < R)
    (c : ι → OpenPartialHomeomorph E4 ({u 0}ᶜ : Set M))
    (hc : ∀ i, closedBall (0 : E4) 2 ⊆ (c i).source)
    (hsep : Pairwise (fun i j => Disjoint
      (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2)))
    (hLF : LocallyFinite (fun i => c i '' closedBall (0 : E4) 2))
    (hcenter : ∀ i, c i 0 = PunctureClosedMargin.punctureMap u hu (q i)) :
    ∃ Ψ : C(unitInterval × ({u 0}ᶜ : Set M), ({u 0}ᶜ : Set M)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding (fun x => Ψ (t, x))) ∧
      Disjoint (range (fun x => Ψ (1, x))) (⋃ i, c i '' closedBall (0 : E4) 1) := by
  obtain ⟨A, _, G, hGB, _, _, _⟩ :=
    exists_original_holes_fitted_family u hu R hR q hbound c hc hsep hLF hcenter
  obtain ⟨F, hF0, hFopen, hFD⟩ := A.toFlatChartFamily.toGlobalIsotopy
  have hInside : G '' (⋃ i, c i '' closedBall (0 : E4) 1) ⊆
      ⋃ i, A.toChartFamilyData.D i := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, hGB i (mem_image_of_mem G hi)⟩
  have h := PushOffConjugation.conjugate_avoids_original G F hF0 hFopen
    (⋃ i, c i '' closedBall (0 : E4) 1) (⋃ i, A.toChartFamilyData.D i) hInside hFD
  exact ⟨PushOffConjugation.conjugate G F,
    fun x => congrFun h.1 x, h.2.1, h.2.2⟩
end WholeOriginalHolesPushOff
