import Submission.P4D.Port436
import Submission.P4D.OriginalPointEndData
import Submission.P4D.OriginalEndNormalization
import Submission.P4D.OriginalChartCompression
import Submission.P4D.WholeOriginalHolesPushOff
import Submission.P4D.PushOffConjugation
import Mathlib.Geometry.Manifold.HasGroupoid

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Push off the same original whole closed holes in the original puncture.
The chart at p, countability, normalization and bounded-end coordinates are all
produced. The original subtype metric and topology are never replaced. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace OriginalPunctureWholeHoles
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Actual whole-hole omission at the original puncture, with no supplied end
chart, countability, normalized centers, homeomorphism or push-off. -/
theorem exists_original_puncture_whole_holes_pushoff
    {M ι : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace E4 M]
    (p : M) [ContractibleSpace ({p}ᶜ : Set M)]
    (c : ι → OpenPartialHomeomorph E4 ({p}ᶜ : Set M))
    (hc : ∀ i, closedBall (0 : E4) 2 ⊆ (c i).source)
    (hsep : Pairwise (fun i j => Disjoint
      (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2)))
    (hLF : LocallyFinite (fun i => c i '' closedBall (0 : E4) 2)) :
    ∃ Ψ : C(unitInterval × ({p}ᶜ : Set M), ({p}ᶜ : Set M)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding (fun x => Ψ (t, x))) ∧
      Disjoint (range (fun x => Ψ (1, x)))
        (⋃ i, c i '' closedBall (0 : E4) 1) := by
  have hf := DSOriginalChartCompression.center_injective c hsep
  have hfLF := DSOriginalChartCompression.locallyFinite_centers c hLF
  obtain ⟨u, hu, hu0, _, hcount⟩ :=
    OriginalPointEndData.exists_point_end_data p (fun i => c i 0) hfLF
  letI : Countable ι := hcount
  subst p
  -- Only the atlas is inherited from the actual open subset; its subtype
  -- metric and topology remain the original ones throughout.
  let U : TopologicalSpace.Opens M := ⟨{u 0}ᶜ, isClosed_singleton.isOpen_compl⟩
  letI : ChartedSpace E4 ({u 0}ᶜ : Set M) :=
    inferInstanceAs (ChartedSpace E4 U)
  obtain ⟨H, q, _, hmap, _, _, hbound, _, _⟩ :=
    OriginalEndNormalization.exists_end_normalization u hu
      (fun i => c i 0) hf hfLF 1 (by norm_num)
  let c' := DSOriginalChartCompression.transportedChart c H
  have hc' : ∀ i, closedBall (0 : E4) 2 ⊆ (c' i).source :=
    DSOriginalChartCompression.closedBall_subset_transportedChart_source c H hc
  have hsep' : Pairwise (fun i j => Disjoint
      (c' i '' closedBall (0 : E4) 2) (c' j '' closedBall (0 : E4) 2)) :=
    DSOriginalChartCompression.pairwise_disjoint_transportedCarriers c H hsep
  have hLF' : LocallyFinite (fun i => c' i '' closedBall (0 : E4) 2) :=
    DSOriginalChartCompression.locallyFinite_transportedCarriers c H hLF
  have hcenter' (i : ι) :
      c' i 0 = PunctureClosedMargin.punctureMap u hu (q i) := by
    have he : PunctureClosedMargin.punctureMap u hu (q i) =
        DSEndCenterControl.punctureMap u hu (q i) := by
      apply Subtype.ext
      rfl
    exact (DSOriginalChartCompression.transportedChart_zero c H i).trans
      ((hmap i).symm.trans he.symm)
  obtain ⟨F, hF0, hFopen, hFomit⟩ :=
    WholeOriginalHolesPushOff.exists_whole_original_holes_pushoff
      u hu 1 (by norm_num) q hbound c' hc' hsep' hLF' hcenter'
  have hInside : H '' (⋃ i, c i '' closedBall (0 : E4) 1) ⊆
      ⋃ i, c' i '' closedBall (0 : E4) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr ⟨i, ?_⟩
    change H x ∈ DSOriginalChartCompression.transportedChart c H i ''
      closedBall (0 : E4) 1
    rw [DSOriginalChartCompression.transportedChart_image_closedBall_one]
    exact mem_image_of_mem H hi
  have h := PushOffConjugation.conjugate_avoids_original H F hF0 hFopen
    (⋃ i, c i '' closedBall (0 : E4) 1)
    (⋃ i, c' i '' closedBall (0 : E4) 1) hInside hFomit
  exact ⟨PushOffConjugation.conjugate H F,
    fun x => congrFun h.1 x, h.2.1, h.2.2⟩

end OriginalPunctureWholeHoles
