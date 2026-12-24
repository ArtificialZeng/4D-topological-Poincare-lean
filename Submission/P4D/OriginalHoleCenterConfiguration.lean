import Submission.P4D.Port436
import Submission.P4D.PunctureClosedMargin

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The ORIGINAL carrier geometry supplies center injectivity and local finiteness;
these are not extra hypotheses on a newly selected family of points. -/
noncomputable section
set_option autoImplicit false
namespace WholeOriginalHolesPushOff
open Set Metric Topology
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev P0 := ({0}ᶜ : Set E4)

/-- Original disjoint closed carriers force their ORIGINAL centers to be distinct. -/
theorem injective_chart_centers {M ι : Type*} [TopologicalSpace M]
    (c : ι → OpenPartialHomeomorph E4 M)
    (hsep : Pairwise (fun i j => Disjoint
      (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2))) :
    Function.Injective (fun i => c i 0) := by
  intro i j he
  by_contra hij
  apply Set.disjoint_left.mp (hsep hij)
    (mem_image_of_mem (c i) (show (0 : E4) ∈ closedBall 0 2 by simp))
  change c i 0 = c j 0 at he
  rw [he]
  exact mem_image_of_mem (c j) (by simp)

/-- Local finiteness of the ORIGINAL carriers gives local finiteness of their centers. -/
theorem locallyFinite_chart_centers {M ι : Type*} [TopologicalSpace M]
    (c : ι → OpenPartialHomeomorph E4 M)
    (hLF : LocallyFinite (fun i => c i '' closedBall (0 : E4) 2)) :
    LocallyFinite (fun i => ({c i 0} : Set M)) := by
  apply hLF.subset
  intro i x hx
  rw [mem_singleton_iff] at hx
  subst x
  exact mem_image_of_mem (c i) (by simp)

/-- Pull the SAME original centers back through the actual punctured chart. -/
theorem original_coordinate_configuration {M ι : Type*}
    [TopologicalSpace M] [T2Space M]
    (u : E4 → M) (hu : IsOpenEmbedding u) (q : ι → P0)
    (c : ι → OpenPartialHomeomorph E4 ({u 0}ᶜ : Set M))
    (hsep : Pairwise (fun i j => Disjoint
      (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2)))
    (hLF : LocallyFinite (fun i => c i '' closedBall (0 : E4) 2))
    (hcenter : ∀ i, c i 0 = PunctureClosedMargin.punctureMap u hu (q i)) :
    Function.Injective q ∧ LocallyFinite (fun i => ({q i} : Set P0)) := by
  let v := PunctureClosedMargin.punctureMap u hu
  have hv := PunctureClosedMargin.isOpenEmbedding_punctureMap u hu
  refine ⟨?_, ?_⟩
  · intro i j hq
    apply injective_chart_centers c hsep
    exact (hcenter i).trans ((congrArg v hq).trans (hcenter j).symm)
  · have h := (locallyFinite_chart_centers c hLF).preimage_continuous hv.continuous
    have he : (fun i => v ⁻¹' ({c i 0} : Set ({u 0}ᶜ : Set M))) =
        (fun i => ({q i} : Set P0)) := by
      funext i
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      rw [hcenter i]
      exact hv.injective.eq_iff
    change LocallyFinite (fun i => v ⁻¹' ({c i 0} : Set ({u 0}ᶜ : Set M))) at h
    rwa [he] at h
end WholeOriginalHolesPushOff
