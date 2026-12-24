import Submission.P4D.Port436
import Submission.P4D.OriginalCenterCompression

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# DS-018 OriginalChartCompression

This module is the original-hole-preserving outer normalization stage after the accepted
`OriginalCenterCompression` kernel.  The input is a genuinely original family of charts
`c : ι → OpenPartialHomeomorph E4 M` on a contractible metric `E4`-manifold `M`, whose
literal closed radius-two carriers `c i '' closedBall 0 2` are pairwise disjoint and
locally finite.  There is no countability or nonemptiness assumption on `ι`.

The two hypotheses needed by the accepted center-compression kernel, injectivity of the
actual centers `i ↦ c i 0` and local finiteness of the singleton center family, are
*derived* here from the original carrier separation and local finiteness.  The kernel then
produces an actual homeomorphism `H` of `M` with compact moved closure, which moves every
original center into the prescribed nonempty open set `E` and fixes every center that was
already there.

The actual transported charts are the literal compositions
`(c i).trans H.toOpenPartialHomeomorph`.  The terminal theorem outputs this chart family
together with the exact full closed-ball image identities
`c' i '' closedBall 0 r = H '' (c i '' closedBall 0 r)` for all `r ≤ 2`, preservation of
the radius-two source inclusion, separation, local finiteness, compact support, and
good-center fixation.  No desired homeomorphism, chart, Newman datum, or additional
geometric hypothesis is supplied.

The method is only this outer normalization stage; it is not the full Freedman
topological Poincaré theorem.
-/

noncomputable section
set_option autoImplicit false

namespace DSOriginalChartCompression

open Set Metric Topology
open OriginalCenterCompression

variable {M ι : Type*} [MetricSpace M]

/-- The actual chart transported by the actual homeomorphism `H`: the literal composition
of the original chart with `H` viewed as an open partial homeomorphism of the whole space. -/
def transportedChart (c : ι → OpenPartialHomeomorph E4 M) (H : M ≃ₜ M) (i : ι) :
    OpenPartialHomeomorph E4 M :=
  (c i).trans H.toOpenPartialHomeomorph

/-- The transported chart is definitionally the literal composition. -/
theorem transportedChart_eq_trans (c : ι → OpenPartialHomeomorph E4 M) (H : M ≃ₜ M) (i : ι) :
    transportedChart c H i = (c i).trans H.toOpenPartialHomeomorph := rfl

/-- Transporting a chart by a homeomorphism does not change its source. -/
theorem transportedChart_source (c : ι → OpenPartialHomeomorph E4 M) (H : M ≃ₜ M) (i : ι) :
    (transportedChart c H i).source = (c i).source := by
  rw [transportedChart, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source]
  simp

/-- The transported chart acts by applying `H` to the original chart value, everywhere. -/
theorem transportedChart_apply (c : ι → OpenPartialHomeomorph E4 M) (H : M ≃ₜ M)
    (i : ι) (x : E4) :
    transportedChart c H i x = H (c i x) := by
  rw [transportedChart, OpenPartialHomeomorph.trans_apply,
    Homeomorph.toOpenPartialHomeomorph_apply]

/-- Exact full images: a transported chart sends any coordinate set to the `H`-image of the
original chart image.  No source restriction is needed. -/
theorem transportedChart_image (c : ι → OpenPartialHomeomorph E4 M) (H : M ≃ₜ M)
    (i : ι) (s : Set E4) :
    transportedChart c H i '' s = H '' (c i '' s) := by
  rw [transportedChart, OpenPartialHomeomorph.coe_trans, Set.image_comp]
  simp

/-- The exact image identity on every closed radius-`r` ball. -/
theorem transportedChart_image_closedBall (c : ι → OpenPartialHomeomorph E4 M) (H : M ≃ₜ M)
    (i : ι) (r : ℝ) :
    transportedChart c H i '' closedBall (0 : E4) r = H '' (c i '' closedBall (0 : E4) r) :=
  transportedChart_image c H i _

/-- Exact image identity for radius one. -/
theorem transportedChart_image_closedBall_one (c : ι → OpenPartialHomeomorph E4 M) (H : M ≃ₜ M)
    (i : ι) :
    transportedChart c H i '' closedBall (0 : E4) 1 = H '' (c i '' closedBall (0 : E4) 1) :=
  transportedChart_image_closedBall c H i 1

/-- Exact image identity for radius two. -/
theorem transportedChart_image_closedBall_two (c : ι → OpenPartialHomeomorph E4 M) (H : M ≃ₜ M)
    (i : ι) :
    transportedChart c H i '' closedBall (0 : E4) 2 = H '' (c i '' closedBall (0 : E4) 2) :=
  transportedChart_image_closedBall c H i 2

/-- The original center `c i 0` lies in its own literal original carrier. -/
theorem center_mem_carrier (c : ι → OpenPartialHomeomorph E4 M) (i : ι) :
    c i 0 ∈ c i '' closedBall (0 : E4) 2 :=
  ⟨0, by simp, rfl⟩

/-- Pairwise disjointness of the original radius-two carriers forces the actual original
centers to be injective. -/
theorem center_injective (c : ι → OpenPartialHomeomorph E4 M)
    (hdisj : Pairwise fun i j =>
      Disjoint (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2)) :
    Function.Injective fun i => c i 0 := by
  intro i j hij
  by_contra hne
  have hi : c i 0 ∈ c i '' closedBall (0 : E4) 2 := center_mem_carrier c i
  have hj : c i 0 ∈ c j '' closedBall (0 : E4) 2 := by
    simpa only [hij] using center_mem_carrier c j
  have hd : Disjoint (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2) :=
    hdisj hne
  rw [Set.disjoint_left] at hd
  exact hd hi hj

/-- Local finiteness of the original radius-two carriers forces local finiteness of the
actual singleton center family. -/
theorem locallyFinite_centers (c : ι → OpenPartialHomeomorph E4 M)
    (hLF : LocallyFinite fun i => c i '' closedBall (0 : E4) 2) :
    LocallyFinite fun i => ({c i 0} : Set M) :=
  hLF.subset fun i x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact center_mem_carrier c i

/-- The radius-two source inclusion is preserved by chart transport. -/
theorem closedBall_subset_transportedChart_source (c : ι → OpenPartialHomeomorph E4 M)
    (H : M ≃ₜ M) (hc : ∀ i, closedBall (0 : E4) 2 ⊆ (c i).source) (i : ι) :
    closedBall (0 : E4) 2 ⊆ (transportedChart c H i).source := by
  rw [transportedChart_source]
  exact hc i

/-- The transported chart sends the coordinate origin to the transported center. -/
theorem transportedChart_zero (c : ι → OpenPartialHomeomorph E4 M) (H : M ≃ₜ M) (i : ι) :
    transportedChart c H i 0 = H (c i 0) :=
  transportedChart_apply c H i 0

/-- A homeomorphism preserves disjointness of sets. -/
theorem disjoint_image (H : M ≃ₜ M) {s t : Set M} (h : Disjoint s t) :
    Disjoint (H '' s) (H '' t) := by
  rw [Set.disjoint_iff_inter_eq_empty] at h ⊢
  rw [← Set.image_inter H.injective, h, Set.image_empty]

/-- Pairwise disjointness of the original carriers is preserved by the actual transport. -/
theorem pairwise_disjoint_transportedCarriers (c : ι → OpenPartialHomeomorph E4 M) (H : M ≃ₜ M)
    (hdisj : Pairwise fun i j =>
      Disjoint (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2)) :
    Pairwise fun i j =>
      Disjoint (transportedChart c H i '' closedBall (0 : E4) 2)
        (transportedChart c H j '' closedBall (0 : E4) 2) := by
  intro i j hij
  rw [transportedChart_image, transportedChart_image]
  exact disjoint_image H (hdisj hij)

/-- Local finiteness of the original carriers is preserved by the actual transport. -/
theorem locallyFinite_transportedCarriers (c : ι → OpenPartialHomeomorph E4 M) (H : M ≃ₜ M)
    (hLF : LocallyFinite fun i => c i '' closedBall (0 : E4) 2) :
    LocallyFinite fun i => transportedChart c H i '' closedBall (0 : E4) 2 := by
  have h : LocallyFinite fun i => H '' (c i '' closedBall (0 : E4) 2) := by
    simpa only [Homeomorph.image_eq_preimage_symm] using
      hLF.preimage_continuous H.symm.continuous
  simpa only [transportedChart_image] using h

section Target

variable [ChartedSpace E4 M] [ContractibleSpace M]

/-- **Terminal theorem.**  Actual original chart compression.

From an original chart family whose literal radius-two carriers are pairwise disjoint and
locally finite, a nonempty open target `E`, and finitely many actual bad centers, produce a
single actual homeomorphism `H` of `M` with compact moved closure and the literal
transported chart family `c' = fun i => (c i).trans H.toOpenPartialHomeomorph`, such that:

* `H` moves every original center into `E` and fixes every original good center;
* every transported radius-two ball stays inside the transported chart source;
* `c' i 0 = H (c i 0)`;
* every full closed-ball image is exactly the `H`-image of the original chart image, for all
  `r ≤ 2` (in particular for radii one and two);
* the transported radius-two carriers remain pairwise disjoint and locally finite.

No desired homeomorphism, chart family, or extra geometric datum is an input. -/
theorem exists_original_chart_compression
    (c : ι → OpenPartialHomeomorph E4 M)
    (hc : ∀ i, closedBall (0 : E4) 2 ⊆ (c i).source)
    (hdisj : Pairwise fun i j =>
      Disjoint (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2))
    (hLF : LocallyFinite fun i => c i '' closedBall (0 : E4) 2)
    (E : Set M) (hE : IsOpen E) (hEn : E.Nonempty)
    (hbad : {i | c i 0 ∉ E}.Finite) :
    ∃ (H : M ≃ₜ M) (c' : ι → OpenPartialHomeomorph E4 M),
      c' = (fun i => (c i).trans H.toOpenPartialHomeomorph) ∧
      IsCompact (closure {x : M | H x ≠ x}) ∧
      (∀ i, H (c i 0) ∈ E) ∧
      (∀ i, c i 0 ∈ E → H (c i 0) = c i 0) ∧
      (∀ i, closedBall (0 : E4) 2 ⊆ (c' i).source) ∧
      (∀ i, c' i 0 = H (c i 0)) ∧
      (∀ i (r : ℝ), r ≤ 2 →
        c' i '' closedBall (0 : E4) r = H '' (c i '' closedBall (0 : E4) r)) ∧
      (Pairwise fun i j =>
        Disjoint (c' i '' closedBall (0 : E4) 2) (c' j '' closedBall (0 : E4) 2)) ∧
      LocallyFinite fun i => c' i '' closedBall (0 : E4) 2 := by
  classical
  obtain ⟨H, hK, hmem, hfix⟩ :=
    OriginalCenterCompression.exists_original_center_compression
      (fun i => c i 0) (center_injective c hdisj) (locallyFinite_centers c hLF)
      E hE hEn hbad
  refine ⟨H, transportedChart c H, rfl, hK, hmem, hfix, ?_, ?_, ?_, ?_, ?_⟩
  · exact closedBall_subset_transportedChart_source c H hc
  · exact transportedChart_zero c H
  · intro i r _
    exact transportedChart_image_closedBall c H i r
  · exact pairwise_disjoint_transportedCarriers c H hdisj
  · exact locallyFinite_transportedCarriers c H hLF

/-- Singleton identity-chart calibration with target `E = {x : E4 | 0 < x 0}`.

The single original chart is the identity chart and its original center `0` is genuinely
moved into `E`, so the produced homeomorphism is not the identity on the center.  The
transported chart is the literal composition with the produced `H`. -/
theorem identity_chart_singleton_calibration :
    ∃ (H : E4 ≃ₜ E4) (c' : Unit → OpenPartialHomeomorph E4 E4),
      c' = (fun _ => (OpenPartialHomeomorph.refl E4).trans H.toOpenPartialHomeomorph) ∧
      IsCompact (closure {x : E4 | H x ≠ x}) ∧
      H 0 ∈ {x : E4 | 0 < x 0} ∧
      H 0 ≠ 0 ∧
      c' Unit.unit 0 = H 0 ∧
      c' Unit.unit '' closedBall (0 : E4) 2 = H '' closedBall (0 : E4) 2 := by
  classical
  let E : Set E4 := {x | 0 < x 0}
  have hE : IsOpen E := isOpen_lt continuous_const (by fun_prop)
  have hEn : E.Nonempty := ⟨EuclideanSpace.single 0 1, by norm_num [E]⟩
  have hc : ∀ _ : Unit, closedBall (0 : E4) 2 ⊆ (OpenPartialHomeomorph.refl E4).source := by
    intro _
    simp
  have hdisj : Pairwise fun i j : Unit =>
      Disjoint ((OpenPartialHomeomorph.refl E4) '' closedBall (0 : E4) 2)
        ((OpenPartialHomeomorph.refl E4) '' closedBall (0 : E4) 2) := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  have hLF : LocallyFinite fun _ : Unit =>
      (OpenPartialHomeomorph.refl E4) '' closedBall (0 : E4) 2 :=
    locallyFinite_of_finite _
  have hbad : {i : Unit | (OpenPartialHomeomorph.refl E4) 0 ∉ E}.Finite := Set.toFinite _
  obtain ⟨H, c', hc', hK, hmem, -, -, hzero, himage, -, -⟩ :=
    exists_original_chart_compression (fun _ : Unit => OpenPartialHomeomorph.refl E4)
      hc hdisj hLF E hE hEn hbad
  have hcenter : H 0 ∈ E := hmem Unit.unit
  refine ⟨H, c', hc', hK, hcenter, ?_, ?_, ?_⟩
  · intro h
    have hlt : 0 < (H 0) 0 := hcenter
    rw [h] at hlt
    norm_num at hlt
  · exact hzero Unit.unit
  · simpa using himage Unit.unit 2 (le_refl 2)

/-- Empty index calibration: with no original charts at all and any nonempty open target,
the terminal theorem still produces an actual compactly supported homeomorphism of `M`.
No countability or nonemptiness of the index type is used. -/
theorem empty_index_calibration (E : Set M) (hE : IsOpen E) (hEn : E.Nonempty) :
    ∃ H : M ≃ₜ M, IsCompact (closure {x : M | H x ≠ x}) := by
  classical
  obtain ⟨H, c', -, hK, -⟩ :=
    exists_original_chart_compression (fun i : Empty => Empty.elim i)
      (by intro i; exact i.elim) (by intro i; exact i.elim)
      (locallyFinite_of_finite _) E hE hEn (Set.toFinite _)
  exact ⟨H, hK⟩

/-- Empty bad-index calibration: when every original center already lies in the nonempty
open set `E`, the terminal theorem still produces an actual compactly supported
homeomorphism, and every center (and every transported chart center) is fixed. -/
theorem all_centers_good_calibration
    (c : ι → OpenPartialHomeomorph E4 M)
    (hc : ∀ i, closedBall (0 : E4) 2 ⊆ (c i).source)
    (hdisj : Pairwise fun i j =>
      Disjoint (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2))
    (hLF : LocallyFinite fun i => c i '' closedBall (0 : E4) 2)
    (E : Set M) (hE : IsOpen E) (hEn : E.Nonempty)
    (hgood : ∀ i, c i 0 ∈ E) :
    ∃ (H : M ≃ₜ M) (c' : ι → OpenPartialHomeomorph E4 M),
      c' = (fun i => (c i).trans H.toOpenPartialHomeomorph) ∧
      IsCompact (closure {x : M | H x ≠ x}) ∧
      (∀ i, H (c i 0) = c i 0) ∧
      (∀ i, c' i 0 = c i 0) := by
  classical
  have hbad : {i | c i 0 ∉ E}.Finite :=
    Set.finite_empty.subset fun i hi => hi (hgood i)
  obtain ⟨H, c', hc', hK, -, hfix, -, hzero, -, -⟩ :=
    exists_original_chart_compression c hc hdisj hLF E hE hEn hbad
  exact ⟨H, c', hc', hK, fun i => hfix i (hgood i),
    fun i => (hzero i).trans (hfix i (hgood i))⟩

end Target

end DSOriginalChartCompression
