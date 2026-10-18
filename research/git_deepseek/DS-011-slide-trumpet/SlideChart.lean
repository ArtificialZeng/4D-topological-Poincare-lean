import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# DS-011 (proposed): slide + transplant + ray charts, self-contained

Combines the model slide (`exists_slide`), the transplant (`exists_transplant`) and the ray-chart
interface, and proves the transport lemma at the heart of the one-step extension: the transplanted
slide carries the ray points by the reparametrisation `f`.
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

open Set Metric

/-- The axial slide with taper radius `r`. -/
def slideFun (f : ℝ → ℝ) (r : ℝ) (p : Model) : Model :=
  ((1 - min 1 (‖p.2‖ / r)) * f p.1 + min 1 (‖p.2‖ / r) * p.1, p.2)

/-- The scalar taper. -/
def taper (r t : ℝ) : ℝ := min 1 (t / r)

theorem taper_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) : 0 ≤ taper r t := by
  unfold taper
  positivity

theorem taper_le_one (r t : ℝ) : taper r t ≤ 1 := by
  unfold taper
  exact min_le_left _ _

theorem taper_eq_one {r t : ℝ} (hr : 0 < r) (ht : r ≤ t) : taper r t = 1 := by
  unfold taper
  rw [min_eq_left]
  rw [le_div_iff₀ hr]
  linarith

/-- The one-variable interpolation `(1-c)·f + c·id`. -/
def fiberFun (f : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℝ := (1 - c) * f x + c * x

theorem fiberFun_strictMono {f : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hf : StrictMono f) : StrictMono (fiberFun f c) := by
  intro x y hxy
  by_cases hc : c = 1
  · subst hc
    simpa [fiberFun] using hxy
  · have hc1' : c < 1 := lt_of_le_of_ne hc1 hc
    have h1 : (1 - c) * f x < (1 - c) * f y := by
      have hpos : 0 < 1 - c := by linarith
      exact mul_lt_mul_of_pos_left (hf hxy) hpos
    have h2 : c * x ≤ c * y := mul_le_mul_of_nonneg_left (le_of_lt hxy) hc0
    show (1 - c) * f x + c * x < (1 - c) * f y + c * y
    linarith [h1, h2]

theorem fiberFun_continuous {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    Continuous (fiberFun f c) := by
  unfold fiberFun
  fun_prop



namespace DSTubeModel

open Filter

/-- Pointwise lower bound: a convex combination is at least the minimum of its parts. -/
theorem fiberFun_ge_min {f : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℝ) :
    min (f x) x ≤ fiberFun f c x := by
  have h1 : (1 - c) * min (f x) x ≤ (1 - c) * f x :=
    mul_le_mul_of_nonneg_left (min_le_left (f x) x) (by linarith)
  have h2 : c * min (f x) x ≤ c * x :=
    mul_le_mul_of_nonneg_left (min_le_right (f x) x) hc0
  have hsum : (1 - c) * min (f x) x + c * min (f x) x ≤ fiberFun f c x := by
    unfold fiberFun
    linarith
  rwa [show (1 - c) * min (f x) x + c * min (f x) x = min (f x) x by ring] at hsum

/-- Pointwise upper bound: a convex combination is at most the maximum of its parts. -/
theorem fiberFun_le_max {f : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℝ) :
    fiberFun f c x ≤ max (f x) x := by
  have h1 : (1 - c) * f x ≤ (1 - c) * max (f x) x :=
    mul_le_mul_of_nonneg_left (le_max_left (f x) x) (by linarith)
  have h2 : c * x ≤ c * max (f x) x :=
    mul_le_mul_of_nonneg_left (le_max_right (f x) x) hc0
  have hsum : fiberFun f c x ≤ (1 - c) * max (f x) x + c * max (f x) x := by
    unfold fiberFun
    linarith
  rwa [show (1 - c) * max (f x) x + c * max (f x) x = max (f x) x by ring] at hsum

/-- The interpolated map tends to `+∞` (resp. `-∞`) at `+∞` (resp. `-∞`). -/
theorem fiberFun_tendsto_atTop {f : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hftop : Tendsto f atTop atTop) (hbot : Tendsto f atBot atBot) :
    Tendsto (fiberFun f c) atTop atTop ∧ Tendsto (fiberFun f c) atBot atBot := by
  constructor
  · refine (Filter.tendsto_atTop (f := atTop) (m := fiberFun f c)).2 ?_
    intro A
    have h1 : ∀ᶠ x : ℝ in atTop, A ≤ f x := hftop.eventually (eventually_ge_atTop A)
    have h2 : ∀ᶠ x : ℝ in atTop, A ≤ x := eventually_ge_atTop A
    filter_upwards [h1, h2] with x hx1 hx2
    exact le_trans (le_min hx1 hx2) (fiberFun_ge_min hc0 hc1 x)
  · refine (Filter.tendsto_atBot (f := atBot) (m := fiberFun f c)).2 ?_
    intro A
    have h1 : ∀ᶠ x : ℝ in atBot, f x ≤ A := hbot.eventually (eventually_le_atBot A)
    have h2 : ∀ᶠ x : ℝ in atBot, x ≤ A := eventually_le_atBot A
    filter_upwards [h1, h2] with x hx1 hx2
    exact le_trans (fiberFun_le_max hc0 hc1 x) (max_le hx1 hx2)

/-- The interpolated map is surjective when `f` is a real order isomorphism. -/
theorem fiberFun_surjective (f : ℝ ≃o ℝ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Function.Surjective (fiberFun f c) := by
  intro y
  obtain ⟨htop, hbot⟩ := fiberFun_tendsto_atTop hc0 hc1
    (OrderIso.tendsto_atTop f) (OrderIso.tendsto_atBot f)
  obtain ⟨b, hb⟩ : ∃ b, y < fiberFun f c b :=
    (htop.eventually (eventually_gt_atTop y)).exists
  obtain ⟨a, ha⟩ : ∃ a, fiberFun f c a < y :=
    (hbot.eventually (eventually_lt_atBot y)).exists
  have hle : a ≤ b := by
    by_contra h
    push_neg at h
    have hmono : fiberFun f c b ≤ fiberFun f c a :=
      (fiberFun_strictMono hc0 hc1 f.strictMono).monotone (le_of_lt h)
    linarith
  have hcont : Continuous (fiberFun f c) := fiberFun_continuous f.continuous c
  have hmem : y ∈ Set.Icc (fiberFun f c a) (fiberFun f c b) := ⟨le_of_lt ha, le_of_lt hb⟩
  obtain ⟨x, hx⟩ := intermediate_value_univ a b hcont hmem
  exact ⟨x, hx⟩

/-- The interpolated map as a homeomorphism of `ℝ`. -/
noncomputable def fiberHomeo (f : ℝ ≃o ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fiberFun f c) (fiberFun_strictMono hc0 hc1 f.strictMono)
    (fiberFun_surjective f hc0 hc1)).toHomeomorph

theorem fiberHomeo_apply (f : ℝ ≃o ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℝ) :
    fiberHomeo f c hc0 hc1 x = fiberFun f c x := rfl



namespace DSTubeModel

/-- Pointwise form of the slide: fiber at `‖p.2‖`. -/
theorem slideFun_eq (f : ℝ → ℝ) (r : ℝ) (p : Model) :
    slideFun f r p = (fiberFun f (taper r ‖p.2‖) p.1, p.2) := by
  unfold slideFun fiberFun taper
  rfl

/-- Joint continuity of the interpolated map. -/
theorem continuous_fiberFun_joint {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun q : ℝ × ℝ => fiberFun f q.1 q.2) := by
  unfold fiberFun
  exact ((continuous_const.sub continuous_fst).mul (hf.comp continuous_snd)).add
    (continuous_fst.mul continuous_snd)

/-- The slide is a homeomorphism of the model when `f` is a real order isomorphism fixing the axis
outside `[a,b]`; it moves nothing outside `[a,b] × closedBall 0 r`. -/
theorem exists_slide (f : ℝ ≃o ℝ) {a b r : ℝ} (hr : 0 < r)
    (hf : ∀ s ∉ Set.Icc a b, f s = s) :
    ∃ σ : Model ≃ₜ Model, ⇑σ = slideFun f r ∧ (∀ s, σ (s, 0) = (f s, 0)) ∧
      ∀ p ∉ Set.Icc a b ×ˢ Metric.closedBall (0 : E3) r, σ p = p := by
  classical
  have hc_mem : ∀ t : ℝ, 0 ≤ t → 0 ≤ taper r t ∧ taper r t ≤ 1 :=
    fun t ht => ⟨taper_nonneg hr ht, taper_le_one r t⟩
  have htaper_cont : Continuous fun p : Model => taper r ‖p.2‖ := by
    unfold taper
    fun_prop
  -- injectivity
  have hinj : Function.Injective (slideFun f r) := by
    intro p q hpq
    have hpq' := hpq
    rw [slideFun_eq f r p, slideFun_eq f r q] at hpq'
    have hpair := (Prod.mk.injEq _ _ _ _).mp hpq'
    have h2 : p.2 = q.2 := hpair.2
    have h1 : fiberFun f (taper r ‖p.2‖) p.1 = fiberFun f (taper r ‖q.2‖) q.1 := hpair.1
    rw [h2] at h1
    have hx : p.1 = q.1 :=
      (fiberFun_strictMono (hc_mem ‖q.2‖ (norm_nonneg q.2)).1 (hc_mem ‖q.2‖ (norm_nonneg q.2)).2 f.strictMono).injective h1
    exact Prod.ext hx h2
  -- surjectivity
  have hsurj : Function.Surjective (slideFun f r) := by
    rintro ⟨y, z⟩
    refine ⟨((fiberHomeo f (taper r ‖z‖) (hc_mem ‖z‖ (norm_nonneg z)).1 (hc_mem ‖z‖ (norm_nonneg z)).2).symm y, z), ?_⟩
    rw [slideFun_eq]
    exact Prod.ext ((fiberHomeo f (taper r ‖z‖) (hc_mem ‖z‖ (norm_nonneg z)).1 (hc_mem ‖z‖ (norm_nonneg z)).2).apply_symm_apply y) rfl
  -- continuity
  have hcont : Continuous (slideFun f r) := by
    have hjoint : Continuous fun p : Model => fiberFun f (taper r ‖p.2‖) p.1 :=
      (continuous_fiberFun_joint f.continuous).comp
        (htaper_cont.prodMk continuous_fst)
    have hpair : Continuous fun p : Model => (fiberFun f (taper r ‖p.2‖) p.1, p.2) :=
      hjoint.prodMk continuous_snd
    rw [show slideFun f r = fun p : Model => (fiberFun f (taper r ‖p.2‖) p.1, p.2) from
      funext (fun p => slideFun_eq f r p)]
    exact hpair
  -- properness: the preimage of a compact set is closed and bounded
  have hproper : IsProperMap (slideFun f r) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hcont, ?_⟩
    intro K hK
    have hclosed : IsClosed ((slideFun f r) ⁻¹' K) := hK.isClosed.preimage hcont
    obtain ⟨My, hMy⟩ : ∃ My, ∀ y ∈ Prod.fst '' K, |y| ≤ My := by
      obtain ⟨R₁, hR₁⟩ :=
        (isBounded_iff_subset_closedBall (0 : ℝ)).mp (hK.image continuous_fst).isBounded
      exact ⟨R₁, fun y hy => by simpa [Real.dist_eq, dist_zero_right] using hR₁ hy⟩
    obtain ⟨Mz, hMz⟩ : ∃ Mz, ∀ z ∈ Prod.snd '' K, ‖z‖ ≤ Mz := by
      obtain ⟨R₂, hR₂⟩ :=
        (isBounded_iff_subset_closedBall (0 : E3)).mp (hK.image continuous_snd).isBounded
      exact ⟨R₂, fun z hz => by simpa [dist_zero_right] using hR₂ hz⟩
    have hbdd : Bornology.IsBounded ((slideFun f r) ⁻¹' K) := by
      rw [isBounded_iff_subset_closedBall (0 : Model)]
      refine ⟨max (max My (max |a| |b|)) Mz + 1, ?_⟩
      intro p hp
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      have hpK : slideFun f r p ∈ K := hp
      have hy : |(slideFun f r p).1| ≤ My :=
        hMy _ ⟨slideFun f r p, hpK, rfl⟩
      have hz : ‖(slideFun f r p).2‖ ≤ Mz :=
        hMz _ ⟨slideFun f r p, hpK, rfl⟩
      have hy' : |fiberFun f (taper r ‖p.2‖) p.1| ≤ My := by
        rwa [slideFun_eq] at hy
      have hz' : ‖p.2‖ ≤ Mz := by rwa [slideFun_eq] at hz
      constructor
      · -- first coordinate
        by_cases hin : p.1 ∈ Set.Icc a b
        · have hab : |p.1| ≤ max |a| |b| := by
            rw [abs_le]
            constructor
            · have hA : |a| ≤ max |a| |b| := le_max_left _ _
              linarith [neg_abs_le a, hin.1, hA]
            · have hB : |b| ≤ max |a| |b| := le_max_right _ _
              linarith [le_abs_self b, hin.2, hB]
          calc ‖p.1‖ = |p.1| := Real.norm_eq_abs p.1
            _ ≤ max |a| |b| := hab
            _ ≤ max (max My (max |a| |b|)) Mz + 1 := by
                have := le_max_right My (max |a| |b|)
                have := le_max_left (max My (max |a| |b|)) Mz
                linarith
        · have hfix : f p.1 = p.1 := hf p.1 hin
          have hff : fiberFun f (taper r ‖p.2‖) p.1 = p.1 := by
            unfold fiberFun
            rw [hfix]
            ring
          have hple : |p.1| ≤ My := by rwa [hff] at hy'
          calc ‖p.1‖ = |p.1| := Real.norm_eq_abs p.1
            _ ≤ My := hple
            _ ≤ max (max My (max |a| |b|)) Mz + 1 := by
                have := le_max_left My (max |a| |b|)
                have := le_max_left (max My (max |a| |b|)) Mz
                linarith
      · calc ‖p.2‖ ≤ Mz := hz'
          _ ≤ max (max My (max |a| |b|)) Mz + 1 := by
              have := le_max_right (max My (max |a| |b|)) Mz
              linarith
    exact isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩
  -- a proper map is closed
  have hclosedmap : IsClosedMap (slideFun f r) := hproper.isClosedMap
  -- the equivalence and the continuity of its inverse
  set e : Model ≃ Model := Equiv.ofBijective (slideFun f r) ⟨hinj, hsurj⟩ with he
  have he_apply : ∀ p, e p = slideFun f r p := fun p => rfl
  have hinv_cont : Continuous e.symm := by
    rw [continuous_def]
    intro U hU
    have hpre : e.symm ⁻¹' U = slideFun f r '' U := by
      ext y
      constructor
      · intro hy
        have h := e.apply_symm_apply y
        rw [he_apply (e.symm y)] at h
        exact ⟨e.symm y, hy, h⟩
      · rintro ⟨x, hx, rfl⟩
        show e.symm (e x) ∈ U
        rw [e.symm_apply_apply]
        exact hx
    rw [hpre]
    have hopen_image : slideFun f r '' U = (slideFun f r '' Uᶜ)ᶜ := by
      ext y
      constructor
      · intro hy hc
        obtain ⟨x, hx, hxe⟩ := hy
        obtain ⟨x', hx', hxe'⟩ := hc
        have hxx : x' = x := hinj (hxe'.trans hxe.symm)
        subst hxx
        exact hx' hx
      · intro hy
        obtain ⟨x, hx⟩ := hsurj y
        refine ⟨x, ?_, hx⟩
        by_contra hxU
        exact hy ⟨x, hxU, hx⟩
    rw [hopen_image]
    exact (hclosedmap Uᶜ hU.isClosed_compl).isOpen_compl
  refine ⟨Homeomorph.mk e hcont hinv_cont, ?_, ?_, ?_⟩
  · funext p
    exact he_apply p
  · intro s
    show slideFun f r (s, 0) = (f s, 0)
    rw [slideFun_eq]
    simp only [norm_zero, taper, zero_div, min_eq_right zero_le_one, fiberFun]
    norm_num
  · intro p hp
    show slideFun f r p = p
    rw [slideFun_eq f r p]
    by_cases h1 : p.1 ∈ Set.Icc a b
    · have h2 : p.2 ∉ Metric.closedBall (0 : E3) r := by
        intro h2
        exact hp ⟨h1, h2⟩
      have hz : r ≤ ‖p.2‖ := by
        by_contra h
        push_neg at h
        exact h2 (mem_closedBall_zero_iff.mpr (le_of_lt h))
      rw [taper_eq_one hr hz]
      simp only [fiberFun]
      norm_num
    · have hfix : f p.1 = p.1 := hf p.1 h1
      have : fiberFun f (taper r ‖p.2‖) p.1 = p.1 := by
        unfold fiberFun
        rw [hfix]
        ring
      simp only [this]

/-- The transplanted slide carries the ray by `f`: `H (γ s) = γ (f s)` whenever both parameters lie
in the chart's parameter set.  This is the transport lemma used by the one-step ray-chart extension. -/
theorem RayChart.transplant_slide_ray {M : Type*} [TopologicalSpace M] [T2Space M]
    {γ : ℝ → M} {I : Set ℝ} (Ψ : RayChart γ I) (f : ℝ ≃o ℝ)
    {a b r : ℝ} (hr : 0 < r) (hf : ∀ s ∉ Set.Icc a b, f s = s) :
    ∃ H : M ≃ₜ M, (∀ s ∈ I, f s ∈ I → H (γ s) = γ (f s)) ∧
      ∀ s ∈ I, (s, 0) ∉ Set.Icc a b ×ˢ Metric.closedBall (0 : E3) r → H (γ s) = γ s := by
  obtain ⟨σ, -, haxis, hsupp⟩ := exists_slide (f := f) hr hf
  have hsupp' : ∀ z : Model, z ∉ Set.Icc a b ×ˢ Metric.closedBall (0 : E3) r → σ z = z :=
    fun z hz => hsupp z hz
  have hK : IsCompact (Set.Icc a b ×ˢ Metric.closedBall (0 : E3) r) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : E3) r)
  obtain ⟨H, hH, hfix⟩ := RayChart.exists_transplant_chart Ψ hK σ hsupp'
  refine ⟨H, ?_, hfix⟩
  intro s hs hfs
  rw [← Ψ.ray_image_axis hs, hH, haxis]
  exact Ψ.ray_image_axis hfs

end DSTubeModel
