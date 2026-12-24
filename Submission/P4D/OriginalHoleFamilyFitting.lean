import Submission.P4D.Port436
import Submission.P4D.OriginalHoleCenterConfiguration
import Submission.P4D.OriginalCenterRayFamily
import Submission.P4D.OriginalHoleFamilyCompression

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual fitting for the SAME original holes: the family and the compressing
homeomorphism are produced, not supplied as premises. This is the intermediate
geometric output consumed by DS016's separate generic conjugation. -/
noncomputable section
set_option autoImplicit false
namespace WholeOriginalHolesPushOff
open Set Metric Topology
open LashofTubeAssembly LashofTubeAssembly.AnchoredFlatChartFamily

/-- Original collar carriers produce both the actual anchored family and an actual
ambient correction that fits the WHOLE original closed unit holes into its disks. -/
theorem exists_original_holes_fitted_family {M ι : Type*}
    [TopologicalSpace M] [T2Space M] [Countable ι]
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ) (hR : 0 < R)
    (q : ι → P0) (hbound : ∀ i, ‖(q i : E4)‖ < R)
    (c : ι → OpenPartialHomeomorph E4 ({u 0}ᶜ : Set M))
    (hc : ∀ i, closedBall (0 : E4) 2 ⊆ (c i).source)
    (hsep : Pairwise (fun i j => Disjoint
      (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2)))
    (hLF : LocallyFinite (fun i => c i '' closedBall (0 : E4) 2))
    (hcenter : ∀ i, c i 0 = PunctureClosedMargin.punctureMap u hu (q i)) :
    ∃ A : AnchoredFlatChartFamily ({u 0}ᶜ : Set M) 3 ι,
      (∀ i, A.p i = c i 0) ∧
      ∃ G : ({u 0}ᶜ : Set M) ≃ₜ ({u 0}ᶜ : Set M),
        (∀ i, G '' (c i '' closedBall (0 : E4) 1) ⊆ A.toChartFamilyData.D i) ∧
        (∀ i, G (c i 0) = c i 0) ∧
        (∀ i, G '' (c i '' closedBall (0 : E4) 2) = c i '' closedBall (0 : E4) 2) ∧
        (∀ x, x ∉ ⋃ i, c i '' closedBall (0 : E4) 2 → G x = x) := by
  obtain ⟨hinj, hqLF⟩ := original_coordinate_configuration u hu q c hsep hLF hcenter
  obtain ⟨A, hAcenter, _, _⟩ :=
    OriginalCenterRayFamily.exists_original_anchored_family u hu R hR q hinj hqLF hbound
  have hAc (i : ι) : A.p i = c i 0 := (hAcenter i).trans (hcenter i).symm
  have hWin (i : ι) : c i 0 ∈ interior (A.toChartFamilyData.D i) := by
    rw [← hAc i]
    exact A.center_mem_interior_D i
  obtain ⟨G, hG, hGc, hGcarrier, hGout⟩ :=
    OriginalHoleFamilyCompression.exists_locallyFinite_original_ball_compression
      c hc hsep hLF (fun i => interior (A.toChartFamilyData.D i))
      (fun _ => isOpen_interior) hWin
  exact ⟨A, hAc, G, fun i => (hG i).trans interior_subset, hGc, hGcarrier, hGout⟩
end WholeOriginalHolesPushOff
