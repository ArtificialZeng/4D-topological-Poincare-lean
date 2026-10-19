import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# DS-011 (proposed): transplanting a chart-supported model homeomorphism

Given an open embedding `u : E4 → M` and a homeomorphism `h` of `E4` fixing every point outside a
compact `K`, the conjugation `y ↦ u (h (u⁻¹ y))` on `range u`, extended by the identity outside, is a
homeomorphism of `M` fixing everything outside `u '' K`.  This is the manifold-layer step of the
slide/trumpet assembly.
-/

open Set Metric
open Classical

noncomputable section

namespace DSTubeModel

abbrev E3 := EuclideanSpace ℝ (Fin 3)

abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {X : Type*} [TopologicalSpace X] [Nonempty X] {M : Type*} [TopologicalSpace M] [T2Space M]
  {u : X → M}

/-- The transplant of a model homeomorphism supported in a compact set through an open embedding. -/
theorem exists_transplant (hu : Topology.IsOpenEmbedding u) (h : X ≃ₜ X)
    {K : Set X} (hK : IsCompact K) (hsupp : ∀ z, z ∉ K → h z = z) :
    ∃ H : M ≃ₜ M, (∀ z : X, H (u z) = u (h z)) ∧ ∀ y : M, y ∉ u '' K → H y = y := by
  classical
  -- the inverse chart
  let χ : M → X := fun y => (hu.toOpenPartialHomeomorph).symm y
  have he_target : (hu.toOpenPartialHomeomorph).target = range u :=
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target u hu
  have he_apply : ∀ z : X, (hu.toOpenPartialHomeomorph) z = u z := fun z =>
    congrFun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply u hu) z
  have hχ_u : ∀ y ∈ range u, u (χ y) = y := by
    intro y hy
    have hy' : y ∈ (hu.toOpenPartialHomeomorph).target := by rw [he_target]; exact hy
    have h := (hu.toOpenPartialHomeomorph).right_inv hy'
    calc u (χ y) = (hu.toOpenPartialHomeomorph) (χ y) := (he_apply (χ y)).symm
      _ = y := h
  have hu_χ : ∀ z : X, χ (u z) = z := by
    intro z
    have hsrc : (hu.toOpenPartialHomeomorph).source = univ :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source u hu
    have hz : z ∈ (hu.toOpenPartialHomeomorph).source := by
      rw [hsrc]; exact mem_univ z
    have h1 : χ (u z) = (hu.toOpenPartialHomeomorph).symm ((hu.toOpenPartialHomeomorph) z) := by
      simp only [χ]
      rw [he_apply]
    exact h1.trans ((hu.toOpenPartialHomeomorph).left_inv hz)
  have hχ_cont : ContinuousOn χ (range u) := by
    have h := (hu.toOpenPartialHomeomorph).symm.continuousOn_toFun
    have hsrc : (hu.toOpenPartialHomeomorph).symm.source =
        (hu.toOpenPartialHomeomorph).target := (hu.toOpenPartialHomeomorph).symm_source
    rw [hsrc, he_target] at h
    exact h
  have hsupp' : ∀ z, z ∉ K → h.symm z = z := by
    intro z hz
    have h1 : h z = z := hsupp z hz
    calc h.symm z = h.symm (h z) := by rw [h1]
      _ = z := h.symm_apply_apply z
  -- the total maps
  let F : M → M := fun y => if y ∈ range u then u (h (χ y)) else y
  let G : M → M := fun y => if y ∈ range u then u (h.symm (χ y)) else y
  have hF_apply : ∀ y, F y = if y ∈ range u then u (h (χ y)) else y := fun y => rfl
  have hG_apply : ∀ y, G y = if y ∈ range u then u (h.symm (χ y)) else y := fun y => rfl
  have hFG : Function.LeftInverse G F := by
    intro y
    by_cases hy : y ∈ range u
    · have hFy : F y = u (h (χ y)) := by
        rw [hF_apply y, if_pos hy]
      rw [hFy]
      have hmem : u (h (χ y)) ∈ range u := ⟨h (χ y), rfl⟩
      have hGy : G (u (h (χ y))) = u (h.symm (χ (u (h (χ y))))) := by
        rw [hG_apply (u (h (χ y))), if_pos hmem]
      rw [hGy, hu_χ (h (χ y)), h.symm_apply_apply, hχ_u y hy]
    · have hFy : F y = y := by
        rw [hF_apply y, if_neg hy]
      rw [hFy, hG_apply y, if_neg hy]
  have hGF : Function.RightInverse G F := by
    intro y
    by_cases hy : y ∈ range u
    · have hGy : G y = u (h.symm (χ y)) := by
        rw [hG_apply y, if_pos hy]
      rw [hGy]
      have hmem : u (h.symm (χ y)) ∈ range u := ⟨h.symm (χ y), rfl⟩
      have hFy : F (u (h.symm (χ y))) = u (h (χ (u (h.symm (χ y))))) := by
        rw [hF_apply (u (h.symm (χ y))), if_pos hmem]
      rw [hFy, hu_χ (h.symm (χ y)), h.apply_symm_apply, hχ_u y hy]
    · have hGy : G y = y := by
        rw [hG_apply y, if_neg hy]
      rw [hGy, hF_apply y, if_neg hy]
  -- the open cover
  have hO1 : IsOpen (u '' univ) := hu.isOpenMap univ isOpen_univ
  have hKclosed : IsClosed (u '' K) := (hK.image hu.continuous).isClosed
  have hO2 : IsOpen (u '' K)ᶜ := hKclosed.isOpen_compl
  have hsub_range : u '' K ⊆ u '' univ := Set.image_mono (subset_univ K)
  have hF_O1 : EqOn F (fun y => u (h (χ y))) (u '' univ) := by
    intro y hy
    have hyr : y ∈ range u := image_subset_range u univ hy
    rw [hF_apply y, if_pos hyr]
  have hχ_O1 : ContinuousOn χ (u '' univ) := hχ_cont.mono (image_subset_range u univ)
  have hcont_O1 : ContinuousOn (fun y => u (h (χ y))) (u '' univ) :=
    hu.continuous.comp_continuousOn (h.continuous.comp_continuousOn hχ_O1)
  have hF_O2 : EqOn F id (u '' K)ᶜ := by
    intro y hy
    show F y = y
    by_cases hyr : y ∈ range u
    · have hout : χ y ∉ K := by
        intro hc
        exact hy ⟨χ y, hc, by rw [hχ_u y hyr]⟩
      rw [hF_apply y, if_pos hyr, hsupp (χ y) hout, hχ_u y hyr]
    · rw [hF_apply y, if_neg hyr]
  have hcont_O2 : ContinuousOn F (u '' K)ᶜ := continuousOn_id.congr hF_O2
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ u '' univ
    · exact ContinuousAt.congr (hcont_O1.continuousAt (hO1.mem_nhds hy))
        (hF_O1.eventuallyEq_of_mem (hO1.mem_nhds hy)).symm
    · have hy2 : y ∈ (u '' K)ᶜ := by
        by_contra hc
        exact hy (hsub_range (by simpa using hc))
      exact ContinuousAt.congr continuousAt_id
        (hF_O2.eventuallyEq_of_mem (hO2.mem_nhds hy2)).symm
  have hG_O1 : EqOn G (fun y => u (h.symm (χ y))) (u '' univ) := by
    intro y hy
    have hyr : y ∈ range u := image_subset_range u univ hy
    rw [hG_apply y, if_pos hyr]
  have hcont_O1G : ContinuousOn (fun y => u (h.symm (χ y))) (u '' univ) :=
    hu.continuous.comp_continuousOn (h.symm.continuous.comp_continuousOn hχ_O1)
  have hG_O2 : EqOn G id (u '' K)ᶜ := by
    intro y hy
    show G y = y
    by_cases hyr : y ∈ range u
    · have hout : χ y ∉ K := by
        intro hc
        exact hy ⟨χ y, hc, by rw [hχ_u y hyr]⟩
      rw [hG_apply y, if_pos hyr, hsupp' (χ y) hout, hχ_u y hyr]
    · rw [hG_apply y, if_neg hyr]
  have hcont_O2G : ContinuousOn G (u '' K)ᶜ := continuousOn_id.congr hG_O2
  have hcontG : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ u '' univ
    · exact ContinuousAt.congr (hcont_O1G.continuousAt (hO1.mem_nhds hy))
        (hG_O1.eventuallyEq_of_mem (hO1.mem_nhds hy)).symm
    · have hy2 : y ∈ (u '' K)ᶜ := by
        by_contra hc
        exact hy (hsub_range (by simpa using hc))
      exact ContinuousAt.congr continuousAt_id
        (hG_O2.eventuallyEq_of_mem (hO2.mem_nhds hy2)).symm
  refine ⟨Homeomorph.mk (Equiv.mk F G hFG hGF) hcont hcontG, ?_, ?_⟩
  · intro z
    show F (u z) = u (h z)
    have hz : u z ∈ range u := ⟨z, rfl⟩
    rw [hF_apply (u z), if_pos hz, hu_χ z]
  · intro y hy
    show F y = y
    by_cases hyr : y ∈ range u
    · have hout : χ y ∉ K := by
        intro hc
        exact hy ⟨χ y, hc, by rw [hχ_u y hyr]⟩
      rw [hF_apply y, if_pos hyr, hsupp (χ y) hout, hχ_u y hyr]
    · rw [hF_apply y, if_neg hyr]

end DSTubeModel
