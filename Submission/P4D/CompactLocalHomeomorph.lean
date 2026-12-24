import Submission.P4D.Port436
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# Injective neighbourhoods of compact sets for local homeomorphisms

This is the compact-neighbourhood step in the nearby-immersion factorization
used by Lashof, Aarhus 1970, pp.310--311. It does not assume global injectivity
or properness. Applied to `(x,y) ↦ (x,f y)` near a compact part of the diagonal,
it provides a single actual local inverse branch for nearby maps.
-/

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {f : X → Y}

/-- The complement of distinct points with the same image is open for a
continuous locally injective map into a Hausdorff space. -/
theorem IsLocallyInjective.isOpen_eq_imp_eq (hf : IsLocallyInjective f)
    (hc : Continuous f) : IsOpen {p : X × X | f p.1 = f p.2 → p.1 = p.2} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  by_cases he : f p.1 = f p.2
  · obtain ⟨U, hU, hpU, hi⟩ := hf p.1
    have hp' : p.2 ∈ U := (hp he) ▸ hpU
    exact Filter.mem_of_superset ((hU.prod hU).mem_nhds ⟨hpU, hp'⟩)
      (fun q hq h => hi hq.1 hq.2 h)
  · have ho : IsOpen {q : X × X | f q.1 ≠ f q.2} :=
      (isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)).isOpen_compl
    exact Filter.mem_of_superset (ho.mem_nhds he) (fun q hq h => (hq h).elim)

/-- Injectivity on a compact set extends to an actual open neighbourhood
for a continuous locally injective map into a Hausdorff space. -/
theorem IsLocallyInjective.exists_open_injOn_of_isCompact (hf : IsLocallyInjective f)
    (hc : Continuous f) {K : Set X} (hK : IsCompact K) (hi : K.InjOn f) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ U.InjOn f := by
  obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ :=
    generalized_tube_lemma hK hK (hf.isOpen_eq_imp_eq hc)
      (fun _ hp => hi hp.1 hp.2)
  refine ⟨U ∩ V, hU.inter hV, fun x hx => ⟨hKU hx, hKV hx⟩, ?_⟩
  intro x hx y hy hxy
  exact @hUV (x, y) ⟨hx.1, hy.2⟩ hxy

/-- A local homeomorphism injective on a compact set restricts to an open
embedding on an actual open neighbourhood of that compact set. -/
theorem IsLocalHomeomorph.exists_open_isOpenEmbedding_of_isCompact
    (hf : IsLocalHomeomorph f) {K : Set X} (hK : IsCompact K) (hi : K.InjOn f) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ IsOpenEmbedding (U.domRestrict f) := by
  obtain ⟨U, hU, hKU, hiU⟩ :=
    hf.isLocallyInjective.exists_open_injOn_of_isCompact hf.continuous hK hi
  exact ⟨U, hU, hKU, .of_continuous_injective_isOpenMap
    (hf.continuous.comp continuous_subtype_val) (injOn_iff_injective.mp hiU)
    (hf.isOpenMap.comp hU.isOpenMap_subtype_val)⟩
