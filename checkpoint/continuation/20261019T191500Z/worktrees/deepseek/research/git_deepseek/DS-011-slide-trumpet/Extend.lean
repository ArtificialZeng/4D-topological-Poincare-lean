import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# DS-011 (proposed): the one-step ray-chart extension, self-contained module

This module combines the transplant (`exists_transplant`) and the ray-chart interface so that the
one-step extension can be stated and proved in one place.  It also records the key compatibility
lemma: the transplanted slide fixes the ray points whose axis preimage lies outside the support.
-/

open Set Metric
open Classical

noncomputable section

namespace DSTubeModel

abbrev E3 := EuclideanSpace ℝ (Fin 3)

abbrev E4 := EuclideanSpace ℝ (Fin 4)

abbrev Model := ℝ × E3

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

open Set Metric

noncomputable section

namespace DSTubeModel

variable {M : Type*} [TopologicalSpace M]

/-- A chart of `M` straightening the ray `γ` on the parameter set `I`. -/
structure RayChart (γ : ℝ → M) (I : Set ℝ) where
  /-- the chart's domain -/
  U : Set M
  /-- the domain is open -/
  isOpen : IsOpen U
  /-- the chart, to the model -/
  φ : U ≃ₜ Model
  /-- the ray meets the domain on `I` -/
  mem : ∀ s ∈ I, γ s ∈ U
  /-- the chart straightens the ray to the axis -/
  straight : ∀ s, ∀ h : s ∈ I, φ ⟨γ s, mem s h⟩ = (s, 0)

namespace RayChart

variable {γ : ℝ → M} {I : Set ℝ} (Ψ : RayChart γ I)

/-- The preimage of a model set under the chart (as the image of its inverse). -/
def pre (A : Set Model) : Set M := Subtype.val '' (Ψ.φ.symm '' A)

/-- The straight point's coordinates: `γ s` maps to `(s, 0)`. -/
theorem apply_ray {s : ℝ} (h : s ∈ I) : Ψ.φ ⟨γ s, Ψ.mem s h⟩ = (s, 0) :=
  Ψ.straight s h

/-- The ray point as the inverse image of the axis. -/
theorem ray_eq {s : ℝ} (h : s ∈ I) :
    (⟨γ s, Ψ.mem s h⟩ : Ψ.U) = Ψ.φ.symm (s, 0) := by
  rw [← Ψ.apply_ray h]
  exact (Ψ.φ.symm_apply_apply _).symm

/-- Membership in the preimage at a ray parameter. -/
theorem mem_pre_ray {s : ℝ} (h : s ∈ I) {A : Set Model} :
    γ s ∈ Ψ.pre A ↔ (s, 0) ∈ A := by
  constructor
  · rintro ⟨y, ⟨z, hz, hzy⟩, hval⟩
    have hy : y = ⟨γ s, Ψ.mem s h⟩ := Subtype.ext hval
    have hz' : z = (s, 0) := by
      calc z = Ψ.φ (Ψ.φ.symm z) := (Ψ.φ.apply_symm_apply z).symm
        _ = Ψ.φ y := by rw [hzy]
        _ = Ψ.φ ⟨γ s, Ψ.mem s h⟩ := by rw [hy]
        _ = (s, 0) := Ψ.apply_ray h
    rwa [hz'] at hz
  · intro hA
    refine ⟨Ψ.φ.symm (s, 0), ⟨(s, 0), hA, rfl⟩, ?_⟩
    have h1 : Ψ.φ.symm (s, 0) = ⟨γ s, Ψ.mem s h⟩ := by
      rw [← Ψ.apply_ray h]
      exact Ψ.φ.symm_apply_apply ⟨γ s, Ψ.mem s h⟩
    rw [h1]

/-- The chart's inverse of an axis point lies in the domain (a `Ψ.U`-typed point). -/
def symm_axis_point (t : ℝ) : Ψ.U := Ψ.φ.symm (t, 0)

theorem symm_axis_apply (t : ℝ) : Ψ.φ (Ψ.symm_axis_point t) = (t, 0) :=
  Ψ.φ.apply_symm_apply (t, 0)


/-- The preimage of a compact model set is compact in `M` (continuous image of a compact set).  This
is the support compactness used by `exists_transplant`. -/
theorem isCompact_pre {K : Set Model} (hK : IsCompact K) : IsCompact (Ψ.pre K) :=
  (hK.image Ψ.φ.symm.continuous).image continuous_subtype_val

theorem pre_mono {A B : Set Model} (hAB : A ⊆ B) : Ψ.pre A ⊆ Ψ.pre B := by
  rintro y ⟨u, ⟨z, hz, hzy⟩, hval⟩
  exact ⟨u, ⟨z, hAB hz, hzy⟩, hval⟩


/-- A chart transformed by an ambient homeomorphism that fixes the ray points on `I` is again a chart
on `I`.  This is how the transplant rebuilds the chart after sliding the model. -/
def of_comp (Ψ : RayChart γ I) (H : M ≃ₜ M) (hH : ∀ s ∈ I, H (γ s) = γ s) :
    RayChart γ I where
  U := H '' Ψ.U
  isOpen := (Homeomorph.isOpenMap H) Ψ.U Ψ.isOpen
  φ := (H.image Ψ.U).symm.trans Ψ.φ
  mem s h := ⟨γ s, Ψ.mem s h, hH s h⟩
  straight s h := by
    show Ψ.φ ((H.image Ψ.U).symm ⟨γ s, ⟨γ s, Ψ.mem s h, hH s h⟩⟩) = (s, 0)
    have h1 : (⟨γ s, ⟨γ s, Ψ.mem s h, hH s h⟩⟩ : ↥(H '' Ψ.U)) =
        (H.image Ψ.U) ⟨γ s, Ψ.mem s h⟩ := by
      apply Subtype.ext
      exact (hH s h).symm
    rw [h1, Homeomorph.symm_apply_apply]
    exact Ψ.straight s h


/-- Restrict a chart to a smaller parameter set. -/
def restrict {I J : Set ℝ} (h : J ⊆ I) (Ψ : RayChart γ I) : RayChart γ J where
  U := Ψ.U
  isOpen := Ψ.isOpen
  φ := Ψ.φ
  mem s hs := Ψ.mem s (h hs)
  straight s hs := Ψ.straight s (h hs)


/-- The inclusion of an open subtype is an open embedding. -/
theorem subtype_val_isOpenEmbedding {U : Set M} (hU : IsOpen U) :
    Topology.IsOpenEmbedding (Subtype.val : U → M) :=
  Topology.IsOpenEmbedding.mk Topology.IsEmbedding.subtypeVal (by rwa [Subtype.range_val])

/-- The chart's inverse composed with the inclusion is an open embedding `Model → M`; this is the
form required by `exists_transplant`. -/
theorem chart_isOpenEmbedding (Ψ : RayChart γ I) :
    Topology.IsOpenEmbedding (fun p : Model => (Ψ.φ.symm p : M)) :=
  (subtype_val_isOpenEmbedding Ψ.isOpen).comp (Homeomorph.isOpenEmbedding Ψ.φ.symm)

/-- The chart carries the axis to the ray. -/
theorem ray_image_axis {s : ℝ} (h : s ∈ I) :
    (fun p : Model => (Ψ.φ.symm p : M)) (s, 0) = γ s := by
  show (Ψ.φ.symm (s, 0) : M) = γ s
  have h1 := Ψ.ray_eq h
  rw [← h1]

end RayChart

/-- The transplanted slide fixes the ray points whose axis preimage lies outside the support. -/
theorem RayChart.exists_transplant_chart {M : Type*} [TopologicalSpace M] [T2Space M]
    {γ : ℝ → M} {I : Set ℝ} (Ψ : RayChart γ I)
    {K : Set Model} (hK : IsCompact K)
    (σ : Model ≃ₜ Model) (hsupp : ∀ z, z ∉ K → σ z = z) :
    ∃ H : M ≃ₜ M, (∀ z : Model, H ((Ψ.φ.symm z : M)) = ((Ψ.φ.symm (σ z) : M)))
      ∧ ∀ s ∈ I, (s, 0) ∉ K → H (γ s) = γ s := by
  obtain ⟨H, hH, hfix⟩ := exists_transplant Ψ.chart_isOpenEmbedding σ hK hsupp
  refine ⟨H, hH, ?_⟩
  intro s hs hK'
  rw [← Ψ.ray_image_axis hs, hH, hsupp (s, 0) hK']

end DSTubeModel
