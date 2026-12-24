import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.SardTransversality
import Submission.P4D.Poincare4DModern.DiffTop.SmoothFlow
import Submission.P4D.Poincare4DModern.DiffTop.SurfaceImmersions4D
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldAmbientOperations
import Submission.P4D.Poincare4DModern.Core.DiscEmbeddingInterface

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Global 4-Manifold Transversality, Embedded Arcs, and Controlled Whitney Discs

This module lifts the local Euclidean 4D curve/surface general-position results of
`SardTransversality` and `SurfaceImmersions4D` to arbitrary smooth Hausdorff 4-manifolds
`M` (`IsManifold (𝓘(ℝ, Euc 4)) ∞ M`), providing:

1. **Part 1 — Smooth 2D Trace Predicate (`IsSmooth2DTrace`)**:
   - Characterizes subsets `S ⊆ M` whose chart traces on compact subsets of any atlas chart
     are covered by finitely many differentiable maps `u_j ⊆ ℝ² → ℝ⁴`.
   - Closed under subsets, finite sets, finite unions, `C¹` chart curves, and `C^∞` maps from
     compact smooth 2-manifolds (`ClosedD2`, `SphereS2`, etc.).

2. **Part 2 — Ball Avoidance & Embedded Arcs in Euclidean 4-Balls**:
   - `exists_point_in_ball_avoiding_2d_sheets`: by lower-dimensional Sard
     (`volume_image_eq_zero_of_lt`), every open 4-ball contains points avoiding any finite set
     of points and any finite collection of differentiable 2D sheets.
   - `exists_embedded_arc_in_ball_avoiding_4d`: inside any open 4-ball, connects distinct
     endpoints `a ≠ b` by a `C¹` embedded arc staying inside the ball whose open interior
     avoids finitely many differentiable 2D sheets (`exists_small_fixed_endpoint_embedded_curve_4d`).

3. **Part 3 — Global Controlled Embedded Arcs on Smooth 4-Manifolds**:
   - `exists_embedded_arc_avoiding_surfaces_4d`: given any continuous path `α : [0, 1] → W`
     with distinct endpoints in an open subset `W ⊆ M`, a smooth 2D trace `S ⊆ M`, and a
     continuous control map `r : M → HalfLine` with `ε : ControlRadius`, constructs a
     topologically embedded arc `γ : C(unitInterval, M)` (`Topology.IsEmbedding γ`) with the
     same endpoints, staying in `W`, whose open interior `γ '' Ioo 0 1` is disjoint from `S`,
     and with every point `γ t` within `< ε` of `α` in `[0, ∞)`.

4. **Part 4 — Whitney Loops and `(δ, 1)`-Controlled Whitney Discs**:
   - `whitneyLoop`: explicit continuous splicing of two paths `α₁, α₂ : [0, 1] → M` sharing
     endpoints `x, y` into a continuous loop `BoundaryS1 → M` with exact range
     `Set.range α₁ ∪ Set.range α₂`.
   - `exists_controlled_whitney_disc_of_arcs` and `exists_controlled_whitney_pairing_of_arcs`:
     applies `Core.IsDeltaOneConnected` to fill any `δ`-small pair of arcs into a
     `Core.ControlledWhitneyPairing`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open Set Metric Topology Function MeasureTheory unitInterval
open Poincare4DModern.Core
open scoped Manifold ContDiff

/-! ### Part 1: Smooth 2D Traces in Smooth 4-Manifolds -/

section Smooth2DTrace

/-- A subset `S ⊆ M` of a 4-manifold has a **smooth 2D trace** if on every compact subset `K` of
every atlas chart `e ∈ atlas (Euc 4) M`, `e '' (S ∩ K)` is covered by finitely many images of
differentiable maps from subsets of `Euc 2` to `Euc 4`. -/
def IsSmooth2DTrace {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    (S : Set M) : Prop :=
  ∀ (e : OpenPartialHomeomorph M (Euc 4)), e ∈ atlas (Euc 4) M →
    ∀ K : Set M, IsCompact K → K ⊆ e.source →
      ∃ (m : ℕ) (u : Fin m → Set (Euc 2)) (f : Fin m → Euc 2 → Euc 4),
        (∀ j, DifferentiableOn ℝ (f j) (u j)) ∧
        e '' (S ∩ K) ⊆ ⋃ j : Fin m, f j '' u j

lemma isSmooth2DTrace_empty {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] :
    IsSmooth2DTrace (∅ : Set M) := by
  intro _ _ _ _ _
  exact ⟨0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, by simp⟩

lemma isSmooth2DTrace_mono {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    {S T : Set M} (hST : S ⊆ T) (hT : IsSmooth2DTrace T) : IsSmooth2DTrace S := by
  intro e he K hK hKe
  obtain ⟨m, u, f, hf, hcov⟩ := hT e he K hK hKe
  exact ⟨m, u, f, hf, (Set.image_mono (Set.inter_subset_inter_left K hST)).trans hcov⟩

lemma isSmooth2DTrace_singleton {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    (x : M) : IsSmooth2DTrace ({x} : Set M) := by
  intro e _ _ _ _
  refine ⟨1, fun _ => {0}, fun _ _ => e x, fun _ => differentiableOn_const _, ?_⟩
  rintro y ⟨z, ⟨rfl, _⟩, rfl⟩
  exact Set.mem_iUnion.mpr ⟨0, 0, Set.mem_singleton 0, rfl⟩

lemma isSmooth2DTrace_union {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    {S T : Set M} (hS : IsSmooth2DTrace S) (hT : IsSmooth2DTrace T) :
    IsSmooth2DTrace (S ∪ T) := by
  intro e he K hK hKe
  obtain ⟨m₁, u₁, f₁, hf₁, hcov₁⟩ := hS e he K hK hKe
  obtain ⟨m₂, u₂, f₂, hf₂, hcov₂⟩ := hT e he K hK hKe
  refine ⟨m₁ + m₂, Fin.addCases u₁ u₂, Fin.addCases f₁ f₂, ?_, ?_⟩
  · intro j
    induction j using Fin.addCases with
    | left j₁ => simpa using hf₁ j₁
    | right j₂ => simpa using hf₂ j₂
  · rintro y ⟨z, ⟨hzS | hzT, hzK⟩, rfl⟩
    · obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp (hcov₁ ⟨z, ⟨hzS, hzK⟩, rfl⟩)
      exact Set.mem_iUnion.mpr ⟨Fin.castAdd m₂ j₁, by simpa using hj₁⟩
    · obtain ⟨j₂, hj₂⟩ := Set.mem_iUnion.mp (hcov₂ ⟨z, ⟨hzT, hzK⟩, rfl⟩)
      exact Set.mem_iUnion.mpr ⟨Fin.natAdd m₁ j₂, by simpa using hj₂⟩

lemma IsSmooth2DTrace.union {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    {S T : Set M} (hS : IsSmooth2DTrace S) (hT : IsSmooth2DTrace T) :
    IsSmooth2DTrace (S ∪ T) :=
  isSmooth2DTrace_union hS hT

lemma isSmooth2DTrace_biUnion_finset {M ι : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    (s : Finset ι) {S : ι → Set M} (hS : ∀ i ∈ s, IsSmooth2DTrace (S i)) :
    IsSmooth2DTrace (⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (isSmooth2DTrace_empty (M := M))
  | insert a s ha ih =>
    have heq : (⋃ i ∈ insert a s, S i) = S a ∪ ⋃ i ∈ s, S i := by
      ext x; simp
    rw [heq]
    exact isSmooth2DTrace_union (hS a (Finset.mem_insert_self a s))
      (ih fun i hi => hS i (Finset.mem_insert_of_mem hi))

lemma isSmooth2DTrace_finite {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    {F : Set M} (hF : F.Finite) : IsSmooth2DTrace F := by
  have heq : F = ⋃ x ∈ hF.toFinset, ({x} : Set M) := by
    ext y; simp
  rw [heq]
  exact isSmooth2DTrace_biUnion_finset hF.toFinset fun x _ => isSmooth2DTrace_singleton x

private lemma differentiableOn_chartTransition {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M (Euc n)}
    (he₁ : e₁ ∈ atlas (Euc n) M) (he₂ : e₂ ∈ atlas (Euc n) M) :
    DifferentiableOn ℝ (e₁.symm.trans e₂) (e₁.symm.trans e₂).source := by
  have hmem : e₁.symm.trans e₂ ∈ contDiffGroupoid ∞ (𝓘(ℝ, Euc n)) :=
    StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓘(ℝ, Euc n))) he₁ he₂
  intro x hx
  have hcd := hmem.1 x ⟨hx, Set.mem_range_self _⟩
  have hdiff := hcd.differentiableWithinAt (by simp)
  simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, Set.inter_univ,
    Set.preimage_id] using hdiff

/-- Any `C¹` curve segment `γ : ℝ → Euc 4` on `Icc a b` whose image lies in `e₀.target` for an
atlas chart `e₀ ∈ atlas (Euc 4) M` gives a subset `e₀.symm '' (γ '' Icc a b)` with
`IsSmooth2DTrace` on a smooth 4-manifold `M`. -/
lemma isSmooth2DTrace_chart_curve {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    [IsManifold (𝓘(ℝ, Euc 4)) ∞ M]
    {e₀ : OpenPartialHomeomorph M (Euc 4)} (he₀ : e₀ ∈ atlas (Euc 4) M)
    {a b : ℝ} {γ : ℝ → Euc 4} (hγ : ContDiff ℝ 1 γ)
    (hγ_sub : γ '' Icc a b ⊆ e₀.target) :
    IsSmooth2DTrace (e₀.symm '' (γ '' Icc a b)) := by
  intro e he K _ hKe
  let π0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let φ : Euc 2 → Euc 4 := fun x => γ (π0 x)
  have hφ_diff : Differentiable ℝ φ :=
    (hγ.differentiable one_ne_zero).comp π0.differentiable
  let tr : OpenPartialHomeomorph (Euc 4) (Euc 4) := e₀.symm.trans e
  have htr_diff : DifferentiableOn ℝ tr tr.source := differentiableOn_chartTransition he₀ he
  let u : Set (Euc 2) := {x : Euc 2 | x 0 ∈ Icc a b ∧ φ x ∈ tr.source}
  refine ⟨1, fun _ => u, fun _ => tr ∘ φ, ?_, ?_⟩
  · intro _
    exact htr_diff.comp hφ_diff.differentiableOn (fun _ hx => hx.2)
  · rintro y ⟨z, ⟨⟨w, ⟨t, ht, rfl⟩, rfl⟩, hzK⟩, rfl⟩
    let x : Euc 2 := WithLp.toLp 2 ![t, 0]
    have hx0 : x 0 = t := rfl
    have hwt : γ t ∈ e₀.target := hγ_sub ⟨t, ht, rfl⟩
    have htr_src : φ x ∈ tr.source := by
      change γ t ∈ e₀.symm.source ∩ e₀.symm ⁻¹' e.source
      exact ⟨hwt, hKe hzK⟩
    refine Set.mem_iUnion.mpr ⟨0, x, ⟨hx0.symm ▸ ht, htr_src⟩, ?_⟩
    rfl

/-- Any smooth map `F : N → M` from a compact smooth 2-manifold `N` (such as `SphereS2`) into a
smooth Hausdorff 4-manifold `M` has `IsSmooth2DTrace (Set.range F)`. -/
lemma isSmooth2DTrace_of_contMDiff_compact {N M : Type*}
    [TopologicalSpace N] [CompactSpace N] [ChartedSpace (Euc 2) N] [IsManifold (𝓘(ℝ, Euc 2)) ∞ N]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc 4) M] [IsManifold (𝓘(ℝ, Euc 4)) ∞ M]
    {F : N → M} (hF : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 4)) ∞ F) :
    IsSmooth2DTrace (Set.range F) := by
  classical
  intro e he K hK hKe
  have hC_cpt : IsCompact (F ⁻¹' K) :=
    (hK.isClosed.preimage hF.continuous).isCompact
  have hU_open : ∀ p : N, IsOpen ((chartAt (Euc 2) p).source ∩ F ⁻¹' e.source) := fun p =>
    (chartAt (Euc 2) p).open_source.inter (e.open_source.preimage hF.continuous)
  have hcov : F ⁻¹' K ⊆ ⋃ p ∈ F ⁻¹' K, (chartAt (Euc 2) p).source ∩ F ⁻¹' e.source := by
    intro p hp
    exact Set.mem_biUnion hp ⟨mem_chart_source (Euc 2) p, hKe hp⟩
  obtain ⟨sSet, _, hsSet_fin, hsSet_cov⟩ :=
    hC_cpt.elim_finite_subcover_image (fun p _ => hU_open p) hcov
  let s : Finset N := hsSet_fin.toFinset
  let pts : Fin s.card → N := fun j => (s.equivFin.symm j).1
  let c : Fin s.card → OpenPartialHomeomorph N (Euc 2) := fun j => chartAt (Euc 2) (pts j)
  let u : Fin s.card → Set (Euc 2) := fun j =>
    (c j).target ∩ (c j).symm ⁻¹' (F ⁻¹' e.source)
  let f : Fin s.card → Euc 2 → Euc 4 := fun j => e ∘ F ∘ (c j).symm
  refine ⟨s.card, u, f, ?_, ?_⟩
  · intro j z hz
    have hFz : F ((c j).symm z) ∈ e.source := hz.2
    let c0 := chartAt (Euc 2) ((c j).symm z)
    let e0 := chartAt (Euc 4) (F ((c j).symm z))
    have hmid : DifferentiableAt ℝ (e0 ∘ F ∘ c0.symm) (c0 ((c j).symm z)) := by
      have hm := (hF ((c j).symm z)).mdifferentiableAt (by simp)
      rw [mdifferentiableAt_iff] at hm
      simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
        differentiableWithinAt_univ] using hm.2
    have htrL : DifferentiableAt ℝ (c0 ∘ (c j).symm) z := by
      have hd := differentiableOn_chartTransition (chart_mem_atlas (Euc 2) (pts j))
        (chart_mem_atlas (Euc 2) ((c j).symm z))
      have hz_mem : z ∈ ((c j).symm.trans c0).source :=
        ⟨hz.1, mem_chart_source (Euc 2) ((c j).symm z)⟩
      exact (hd z hz_mem).differentiableAt (((c j).symm.trans c0).open_source.mem_nhds hz_mem)
    have htrR : DifferentiableAt ℝ (e ∘ e0.symm) (e0 (F ((c j).symm z))) := by
      have hd := differentiableOn_chartTransition (chart_mem_atlas (Euc 4) (F ((c j).symm z))) he
      have hw_mem : e0 (F ((c j).symm z)) ∈ (e0.symm.trans e).source :=
        ⟨e0.map_source (mem_chart_source (Euc 4) _), by
          simpa [e0.left_inv (mem_chart_source (Euc 4) _)] using hFz⟩
      exact (hd _ hw_mem).differentiableAt ((e0.symm.trans e).open_source.mem_nhds hw_mem)
    have hmidL : DifferentiableAt ℝ ((e0 ∘ F ∘ c0.symm) ∘ (c0 ∘ (c j).symm)) z := by
      have hc0_eq : (c0 ∘ (c j).symm) z = c0 ((c j).symm z) := rfl
      exact DifferentiableAt.comp z (hc0_eq ▸ hmid) htrL
    have hchain : DifferentiableAt ℝ ((e ∘ e0.symm) ∘ ((e0 ∘ F ∘ c0.symm) ∘ (c0 ∘ (c j).symm))) z := by
      have he0_eq : ((e0 ∘ F ∘ c0.symm) ∘ (c0 ∘ (c j).symm)) z = e0 (F ((c j).symm z)) := by
        simp only [Function.comp_apply, c0.left_inv (mem_chart_source (Euc 2) _)]
      exact DifferentiableAt.comp z (he0_eq ▸ htrR) hmidL
    have hev : ((e ∘ e0.symm) ∘ (e0 ∘ F ∘ c0.symm) ∘ (c0 ∘ (c j).symm)) =ᶠ[𝓝 z] (e ∘ F ∘ (c j).symm) := by
      have hU1 : IsOpen ((c j).symm.source ∩ (c j).symm ⁻¹' (c0.source ∩ F ⁻¹' e0.source)) :=
        (c j).continuousOn_symm.isOpen_inter_preimage (c j).open_target
          (c0.open_source.inter (e0.open_source.preimage hF.continuous))
      have hzU1 : z ∈ (c j).symm.source ∩ (c j).symm ⁻¹' (c0.source ∩ F ⁻¹' e0.source) :=
        ⟨hz.1, mem_chart_source (Euc 2) _, mem_chart_source (Euc 4) _⟩
      filter_upwards [hU1.mem_nhds hzU1] with w hw
      simp only [Function.comp_apply]
      rw [c0.left_inv hw.2.1, e0.left_inv hw.2.2]
    exact (hchain.congr_of_eventuallyEq hev.symm).differentiableWithinAt
  · rintro y ⟨_, ⟨⟨p, rfl⟩, hpK⟩, rfl⟩
    obtain ⟨q, hqs, hpq⟩ := Set.mem_iUnion₂.mp (hsSet_cov hpK)
    have hq_s : q ∈ s := hsSet_fin.mem_toFinset.mpr hqs
    let j : Fin s.card := s.equivFin ⟨q, hq_s⟩
    have hpts : pts j = q := by simp [pts, j]
    have hpc : p ∈ (c j).source := by simpa [c, hpts] using hpq.1
    refine Set.mem_iUnion.mpr ⟨j, c j p, ?_, ?_⟩
    · refine ⟨(c j).map_source hpc, ?_⟩
      change F ((c j).symm (c j p)) ∈ e.source
      rw [(c j).left_inv hpc]
      exact hpq.2
    · change e (F ((c j).symm (c j p))) = e (F p)
      rw [(c j).left_inv hpc]

/-- Any `C^∞` map `F : Euc 2 → M` restricted to `ClosedD2` (or any subset `A ⊆ Euc 2`) has
`IsSmooth2DTrace (F '' A)`! -/
lemma isSmooth2DTrace_of_contMDiff_euc2 {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold (𝓘(ℝ, Euc 4)) ∞ M]
    {F : Euc 2 → M} (hF : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 4)) ∞ F) (A : Set (Euc 2)) :
    IsSmooth2DTrace (F '' A) := by
  intro e he _ _ hKe
  let u : Set (Euc 2) := A ∩ F ⁻¹' e.source
  refine ⟨1, fun _ => u, fun _ => e ∘ F, ?_, ?_⟩
  · intro _ z hz
    let e0 := chartAt (Euc 4) (F z)
    have hFz : F z ∈ e.source := hz.2
    have hmid : DifferentiableAt ℝ (e0 ∘ F) z := by
      have hm := (hF z).mdifferentiableAt (by simp)
      rw [mdifferentiableAt_iff] at hm
      simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
        differentiableWithinAt_univ, chartAt_self_eq] using hm.2
    have htrR : DifferentiableAt ℝ (e ∘ e0.symm) (e0 (F z)) := by
      have hd := differentiableOn_chartTransition (chart_mem_atlas (Euc 4) (F z)) he
      have hw_mem : e0 (F z) ∈ (e0.symm.trans e).source :=
        ⟨e0.map_source (mem_chart_source (Euc 4) _), by
          simpa [e0.left_inv (mem_chart_source (Euc 4) _)] using hFz⟩
      exact (hd _ hw_mem).differentiableAt ((e0.symm.trans e).open_source.mem_nhds hw_mem)
    have hchain : DifferentiableAt ℝ ((e ∘ e0.symm) ∘ (e0 ∘ F)) z := htrR.comp z hmid
    have hev : ((e ∘ e0.symm) ∘ (e0 ∘ F)) =ᶠ[𝓝 z] (e ∘ F) := by
      filter_upwards [(e0.open_source.preimage hF.continuous).mem_nhds
        (mem_chart_source (Euc 4) (F z))] with w hw
      simp only [Function.comp_apply, e0.left_inv hw]
    exact (hchain.congr_of_eventuallyEq hev.symm).differentiableWithinAt
  · rintro y ⟨_, ⟨⟨z, hzA, rfl⟩, hzK⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨0, z, ⟨hzA, hKe hzK⟩, rfl⟩

end Smooth2DTrace

/-! ### Part 2: Euclidean 4-Ball Avoidance & Embedded Arcs -/

section BallAvoidanceAndArcs

/-- Inside ANY open 4-ball `Metric.ball c ρ ⊆ Euc 4`, there exists a point avoiding any finite
set `F` and any finite collection of differentiable 2D sheets `f j '' u j`. -/
theorem exists_point_in_ball_avoiding_2d_sheets
    {c : Euc 4} {ρ : ℝ} (hρ : 0 < ρ)
    {F : Set (Euc 4)} (hF : F.Finite)
    {m : ℕ} {u : Fin m → Set (Euc 2)} {f : Fin m → Euc 2 → Euc 4}
    (hf : ∀ j, DifferentiableOn ℝ (f j) (u j)) :
    ∃ y ∈ Metric.ball c ρ, y ∉ F ∧ ∀ j : Fin m, y ∉ f j '' u j := by
  have hzero_F : volume F = 0 := hF.measure_zero volume
  have hzero_u : volume (⋃ j : Fin m, f j '' u j) = 0 :=
    measure_iUnion_null fun j => volume_image_eq_zero_of_lt (by decide : 2 < 4) (hf j)
  have hzero_all : volume (F ∪ ⋃ j : Fin m, f j '' u j) = 0 :=
    measure_union_null hzero_F hzero_u
  have hball_ne : volume (Metric.ball c ρ) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hρ)
  have hnot_sub : ¬ Metric.ball c ρ ⊆ F ∪ ⋃ j : Fin m, f j '' u j := fun hsub =>
    hball_ne (measure_mono_null hsub hzero_all)
  obtain ⟨y, hy_ball, hy_not⟩ := Set.not_subset.1 hnot_sub
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hy_not
  exact ⟨y, hy_ball, hy_not.1, hy_not.2⟩

/-- Inside ANY open 4-ball `Metric.ball c ρ ⊆ Euc 4`, any two distinct points `a ≠ b` in the ball
can be joined by a `C¹` embedded arc `γ : ℝ → Euc 4` on `Icc 0 1` staying strictly inside
`Metric.ball c ρ` whose open interior `γ '' Ioo 0 1` avoids finitely many differentiable 2D sheets. -/
theorem exists_embedded_arc_in_ball_avoiding_4d
    {c : Euc 4} {ρ : ℝ}
    {a b : Euc 4} (ha : a ∈ Metric.ball c ρ) (hb : b ∈ Metric.ball c ρ) (hab : a ≠ b)
    {m : ℕ} {u : Fin m → Set (Euc 2)} {f : Fin m → Euc 2 → Euc 4}
    (hf : ∀ j, DifferentiableOn ℝ (f j) (u j)) :
    ∃ γ : ℝ → Euc 4,
      ContDiff ℝ 1 γ ∧
      γ 0 = a ∧ γ 1 = b ∧
      γ '' Icc 0 1 ⊆ Metric.ball c ρ ∧
      Set.InjOn γ (Icc 0 1) ∧
      Topology.IsEmbedding ((Icc (0 : ℝ) 1).domRestrict γ) ∧
      ∀ j : Fin m, Disjoint (γ '' Ioo 0 1) (f j '' u j) := by
  let γ₀ : ℝ → Euc 4 := fun t => (1 - t) • a + t • b
  have hγ₀_c1 : ContDiff ℝ 1 γ₀ :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  have hγ₀_deriv : ∀ t, deriv γ₀ t = b - a := by
    intro t
    have hs : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) • a) ((-1 : ℝ) • a) t := hs.smul_const a
    have h2 : HasDerivAt (fun s : ℝ => s • b) ((1 : ℝ) • b) t :=
      (hasDerivAt_id' t).smul_const b
    have hadd : HasDerivAt γ₀ ((-1 : ℝ) • a + (1 : ℝ) • b) t := h1.add h2
    rw [hadd.deriv]
    simp [sub_eq_add_neg, add_comm]
  have himm : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ₀ t ≠ 0 := by
    intro t _
    rw [hγ₀_deriv t]
    exact sub_ne_zero.mpr hab.symm
  have hend : γ₀ 0 ≠ γ₀ 1 := by
    simpa [γ₀] using hab
  let rmax : ℝ := max (dist a c) (dist b c)
  have hrmax_lt : rmax < ρ := max_lt (Metric.mem_ball.mp ha) (Metric.mem_ball.mp hb)
  have hε_pos : 0 < (ρ - rmax) / 4 := by linarith
  obtain ⟨v₁, v₂, hv₁, hv₂, h0, h1, hinj, _, hemb, hdisj⟩ :=
    exists_small_fixed_endpoint_embedded_curve_4d (a := 0) (b := 1) zero_lt_one
      hγ₀_c1 himm hend hf hε_pos
  let p : ℝ → ℝ := fun t => (t - 0) * (1 - t)
  let q : ℝ → ℝ := fun t => t * (t - 0) * (1 - t)
  let γ : ℝ → Euc 4 := fun t => γ₀ t + p t • v₁ + q t • v₂
  have hγ_c1 : ContDiff ℝ 1 γ := by
    have hp : ContDiff ℝ 1 p :=
      (contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)
    have hq : ContDiff ℝ 1 q :=
      (contDiff_id.mul (contDiff_id.sub contDiff_const)).mul (contDiff_const.sub contDiff_id)
    exact (hγ₀_c1.add (hp.smul contDiff_const)).add (hq.smul contDiff_const)
  have hγ_ball : γ '' Icc 0 1 ⊆ Metric.ball c ρ := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hγ₀_dist : dist (γ₀ t) c ≤ rmax := by
      have hconv : γ₀ t - c = (1 - t) • (a - c) + t • (b - c) := by
        simp only [γ₀, smul_sub, sub_smul, one_smul]
        abel
      rw [dist_eq_norm, hconv]
      calc ‖(1 - t) • (a - c) + t • (b - c)‖
          ≤ ‖(1 - t) • (a - c)‖ + ‖t • (b - c)‖ := norm_add_le _ _
        _ = (1 - t) * dist a c + t * dist b c := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0, dist_eq_norm, dist_eq_norm]
        _ ≤ (1 - t) * rmax + t * rmax := by
            have h1' := mul_le_mul_of_nonneg_left (le_max_left (dist a c) (dist b c))
              (sub_nonneg.mpr ht1)
            have h2' := mul_le_mul_of_nonneg_left (le_max_right (dist a c) (dist b c)) ht0
            linarith
        _ = rmax := by ring
    have hp_le : |p t| ≤ 1 := by
      have hp0 : 0 ≤ p t := by dsimp only [p]; nlinarith
      have hp1 : p t ≤ 1 := by dsimp only [p]; nlinarith
      rw [abs_of_nonneg hp0]; exact hp1
    have hq_le : |q t| ≤ 1 := by
      have hq_eq : q t = t * (t * (1 - t)) := by dsimp only [q]; ring
      have hpt0 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
      have hpt1 : t * (1 - t) ≤ 1 := by nlinarith
      have hq0 : 0 ≤ q t := by rw [hq_eq]; exact mul_nonneg ht0 hpt0
      have hq1 : q t ≤ 1 := by rw [hq_eq]; nlinarith
      rw [abs_of_nonneg hq0]; exact hq1
    have hpert : dist (γ t) (γ₀ t) ≤ |p t| * ‖v₁‖ + |q t| * ‖v₂‖ := by
      rw [dist_eq_norm]
      have hdiff : γ t - γ₀ t = p t • v₁ + q t • v₂ := by
        simp only [γ, add_assoc, add_sub_cancel_left]
      rw [hdiff]
      calc ‖p t • v₁ + q t • v₂‖
          ≤ ‖p t • v₁‖ + ‖q t • v₂‖ := norm_add_le _ _
        _ = |p t| * ‖v₁‖ + |q t| * ‖v₂‖ := by simp [norm_smul, Real.norm_eq_abs]
    have h1' : |p t| * ‖v₁‖ ≤ ‖v₁‖ := by
      nlinarith [norm_nonneg v₁]
    have h2' : |q t| * ‖v₂‖ ≤ ‖v₂‖ := by
      nlinarith [norm_nonneg v₂]
    have htri : dist (γ t) c ≤ dist (γ t) (γ₀ t) + dist (γ₀ t) c := dist_triangle _ _ _
    linarith
  exact ⟨γ, hγ_c1, by simp [γ, γ₀, p, q], by simp [γ, γ₀, p, q],
    hγ_ball, hinj, hemb, hdisj⟩

end BallAvoidanceAndArcs

/-! ### Part 3: Global Controlled Embedded Arcs on Smooth 4-Manifolds -/

section GlobalEmbeddedArcs4D

private lemma isOpen_chart_ball_img {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
    (e : OpenPartialHomeomorph M (Euc 4)) {c : Euc 4} {ρ : ℝ}
    (hsub : Metric.ball c ρ ⊆ e.target) :
    IsOpen (e.symm '' Metric.ball c ρ) := by
  have heq : e.symm '' Metric.ball c ρ = e.source ∩ e ⁻¹' Metric.ball c ρ := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e.map_target (hsub hz), by simpa [e.right_inv (hsub hz)] using hz⟩
    · rintro ⟨hy, hyb⟩
      exact ⟨e y, hyb, e.left_inv hy⟩
  rw [heq]
  exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball

private lemma isCompact_chart_closedBall_img {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc 4) M]
    (e : OpenPartialHomeomorph M (Euc 4)) {c : Euc 4} {ρ : ℝ}
    (hsub : Metric.closedBall c ρ ⊆ e.target) :
    IsCompact (e.symm '' Metric.closedBall c ρ) :=
  (isCompact_closedBall c ρ).image_of_continuousOn (e.continuousOn_symm.mono hsub)

/-- **Global Controlled Embedded Arc Theorem in Smooth 4-Manifolds**:
Let `M` be a smooth Hausdorff 4-manifold, `W ⊆ M` open, `α : C(unitInterval, M)` any continuous
path in `W` with `α 0 ≠ α 1`, `S ⊆ M` any smooth 2D trace (e.g. a finite union of `C^∞` immersed
surfaces and curves), and `r : M → HalfLine` a continuous control map with `ε : ControlRadius`.
Then there exists a **topological embedding** `γ : C(unitInterval, M)` (`Topology.IsEmbedding γ`)
such that:
1. `γ 0 = α 0` and `γ 1 = α 1`,
2. `∀ t, γ t ∈ W`,
3. `Disjoint (γ '' Set.Ioo (0 : unitInterval) 1) S` (the open interior avoids `S` completely!),
4. `∀ t, ∃ s : unitInterval, dist (r (γ t)) (r (α s)) < ε (r (α s)) ∧ dist (r (α s)) (r (γ t)) < ε (r (γ t))`! -/
theorem exists_embedded_arc_avoiding_surfaces_4d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 4) M] [IsManifold (𝓘(ℝ, Euc 4)) ∞ M]
    (r : M → HalfLine) (hr : Continuous r) (ε : ControlRadius)
    {W : Set M} (hW : IsOpen W)
    (α : C(unitInterval, M)) (hαW : ∀ t : unitInterval, α t ∈ W) (hα_ne : α 0 ≠ α 1)
    {S : Set M} (hS : IsSmooth2DTrace S) :
    ∃ γ : C(unitInterval, M),
      Topology.IsEmbedding γ ∧
      γ 0 = α 0 ∧
      γ 1 = α 1 ∧
      (∀ t : unitInterval, γ t ∈ W) ∧
      Disjoint (γ '' Set.Ioo (0 : unitInterval) 1) S ∧
      (∀ t : unitInterval, ∃ s : unitInterval,
        dist (r (γ t)) (r (α s)) < ε (r (α s)) ∧
        dist (r (α s)) (r (γ t)) < ε (r (γ t))) := by
  -- Step 1: Cover `α([0, 1])` by `ε`-controlled atlas chart balls inside `W`.
  have hball_at : ∀ t : unitInterval,
      ∃ (e : OpenPartialHomeomorph M (Euc 4)) (ρ : ℝ),
        e ∈ atlas (Euc 4) M ∧
        0 < ρ ∧
        α t ∈ e.source ∧
        Metric.closedBall (e (α t)) ρ ⊆ e.target ∧
        e.symm '' Metric.ball (e (α t)) ρ ⊆ W ∧
        HasControlDiameter r ε (e.symm '' Metric.ball (e (α t)) ρ) := by
    intro t
    obtain ⟨ρ, hρ, hcl, hsubW, hdiam⟩ := exists_small_chart_ball_at (n := 4) r hr ε (α t) hW (hαW t)
    exact ⟨chartAt (Euc 4) (α t), ρ, chart_mem_atlas (Euc 4) (α t), hρ,
      mem_chart_source (Euc 4) (α t), hcl, hsubW, hdiam⟩
  let Ucov : unitInterval → Set unitInterval := fun t =>
    let e := (hball_at t).choose
    let ρ := (hball_at t).choose_spec.choose
    α ⁻¹' (e.symm '' Metric.ball (e (α t)) ρ)
  have hUcov_open : ∀ t : unitInterval, IsOpen (Ucov t) := by
    intro t
    let e := (hball_at t).choose
    let ρ := (hball_at t).choose_spec.choose
    have hcl := (hball_at t).choose_spec.choose_spec.2.2.2.1
    exact (isOpen_chart_ball_img e (Metric.ball_subset_closedBall.trans hcl)).preimage α.continuous
  have hUcov_mem : ∀ t : unitInterval, t ∈ Ucov t := by
    intro t
    let e := (hball_at t).choose
    let ρ := (hball_at t).choose_spec.choose
    have hρ := (hball_at t).choose_spec.choose_spec.2.1
    have hs := (hball_at t).choose_spec.choose_spec.2.2.1
    exact ⟨e (α t), Metric.mem_ball_self hρ, e.left_inv hs⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hUcov_open
    (fun t _ => mem_iUnion.mpr ⟨t, hUcov_mem t⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hNeq : N = 0 := by omega
    rw [hNeq, Nat.cast_zero] at hN
    linarith [div_pos zero_lt_one hδ_pos]
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hstep_lt : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_real]
    have h1 := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  -- Step 2: Uniform partition knots `knot k = k / N ∈ [0, 1]` and per-subinterval chart balls `B k`.
  let knot : Fin (N + 1) → unitInterval := fun k =>
    ⟨(k.1 : ℝ) / (N : ℝ), by
      constructor
      · positivity
      · rw [div_le_one hN_real]
        exact_mod_cast Nat.le_of_lt_succ k.2⟩
  have hsub_ball : ∀ k : Fin N,
      ∃ t : unitInterval,
        ∀ s : unitInterval, (knot k.castSucc : ℝ) ≤ (s : ℝ) → (s : ℝ) ≤ (knot k.succ : ℝ) →
          s ∈ Ucov t := by
    intro k
    have hdiam : Metric.ball (knot k.castSucc) δ ⊆ Ucov (hleb (knot k.castSucc) (mem_univ _)).choose :=
      (hleb (knot k.castSucc) (mem_univ _)).choose_spec
    refine ⟨(hleb (knot k.castSucc) (mem_univ _)).choose, fun s hs1 hs2 => hdiam ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs1)]
    have hdiff : (knot k.succ : ℝ) - (knot k.castSucc : ℝ) = 1 / (N : ℝ) := by
      change ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) - (k.1 : ℝ) / (N : ℝ) = 1 / (N : ℝ)
      push_cast
      ring
    linarith
  let tPick : Fin N → unitInterval := fun k => (hsub_ball k).choose
  let eC : Fin N → OpenPartialHomeomorph M (Euc 4) := fun k => (hball_at (tPick k)).choose
  let ρC : Fin N → ℝ := fun k => (hball_at (tPick k)).choose_spec.choose
  let cC : Fin N → Euc 4 := fun k => eC k (α (tPick k))
  let BC : Fin N → Set M := fun k => (eC k).symm '' Metric.ball (cC k) (ρC k)
  have heC_atlas : ∀ k, eC k ∈ atlas (Euc 4) M := fun k =>
    (hball_at (tPick k)).choose_spec.choose_spec.1
  have hρC_pos : ∀ k, 0 < ρC k := fun k =>
    (hball_at (tPick k)).choose_spec.choose_spec.2.1
  have hclC_sub : ∀ k, Metric.closedBall (cC k) (ρC k) ⊆ (eC k).target := fun k =>
    (hball_at (tPick k)).choose_spec.choose_spec.2.2.2.1
  have hBC_subW : ∀ k, BC k ⊆ W := fun k =>
    (hball_at (tPick k)).choose_spec.choose_spec.2.2.2.2.1
  have hBC_diam : ∀ k, HasControlDiameter r ε (BC k) := fun k =>
    (hball_at (tPick k)).choose_spec.choose_spec.2.2.2.2.2
  have hBC_open : ∀ k, IsOpen (BC k) := fun k =>
    isOpen_chart_ball_img (eC k) (Metric.ball_subset_closedBall.trans (hclC_sub k))
  have hα_in_BC : ∀ (k : Fin N) (s : unitInterval),
      (knot k.castSucc : ℝ) ≤ (s : ℝ) → (s : ℝ) ≤ (knot k.succ : ℝ) → α s ∈ BC k :=
    fun k s hs1 hs2 => (hsub_ball k).choose_spec s hs1 hs2
  -- Step 3: Inductively select pairwise distinct waypoints `w : Fin (N + 1) → M` with
  -- `w 0 = α 0`, `w N = α 1`, interior waypoints avoiding `S`, and `w k, w (k+1) ∈ BC k`.
  have hwaypoints :
      ∀ m : ℕ, m ≤ N - 1 →
        ∃ w : Fin (m + 1) → M,
          w ⟨0, Nat.zero_lt_succ m⟩ = α 0 ∧
          (∀ i : Fin (m + 1), w i ≠ α 1) ∧
          Function.Injective w ∧
          (∀ i : Fin (m + 1), 0 < i.1 → w i ∉ S) ∧
          (∀ i : Fin (m + 1), (hi : i.1 < N) → w i ∈ BC ⟨i.1, hi⟩) ∧
          (∀ i : Fin (m + 1), (hi : 0 < i.1) → (hi' : i.1 - 1 < N) → w i ∈ BC ⟨i.1 - 1, hi'⟩) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ => α 0, rfl, fun _ => hα_ne, fun i j _ => Fin.ext (by omega),
        fun i hi => by omega, ?_, fun i hi _ => by omega⟩
      intro i hi
      have hmem := hα_in_BC ⟨0, hN_pos⟩ 0 (by simp [knot])
        (by change (0 : ℝ) ≤ ((0 + 1 : ℕ) : ℝ) / (N : ℝ); positivity)
      have hi0 : i.1 = 0 := Nat.lt_one_iff.mp i.2
      have hk : (⟨i.1, hi⟩ : Fin N) = ⟨0, hN_pos⟩ := Fin.ext hi0
      rwa [hk]
    | succ m ih =>
      obtain ⟨wprev, hw0, hw_ne1, hw_inj, hw_notS, hw_cur, hw_prev⟩ := ih (by omega)
      -- Pick `w_{m+1}` inside open `BC m ∩ BC (m+1)` avoiding `S ∪ {α 1} ∪ range wprev`.
      have hm_lt : m < N := by omega
      have hm1_lt : m + 1 < N := by omega
      let kprev : Fin N := ⟨m, hm_lt⟩
      let kcur : Fin N := ⟨m + 1, hm1_lt⟩
      let midPt : M := α (knot ⟨m + 1, by omega⟩)
      have hmid_prev : midPt ∈ BC kprev := by
        apply hα_in_BC kprev (knot ⟨m + 1, by omega⟩)
        · change (m : ℝ) / (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ)
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hN_real.le
        · exact le_rfl
      have hmid_cur : midPt ∈ BC kcur := by
        apply hα_in_BC kcur (knot ⟨m + 1, by omega⟩)
        · exact le_rfl
        · change ((m + 1 : ℕ) : ℝ) / (N : ℝ) ≤ ((m + 2 : ℕ) : ℝ) / (N : ℝ)
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (m + 1)) hN_real.le
      let O : Set M := BC kprev ∩ BC kcur
      have hO_open : IsOpen O := (hBC_open kprev).inter (hBC_open kcur)
      have hmid_O : midPt ∈ O := ⟨hmid_prev, hmid_cur⟩
      have hmid_src : midPt ∈ (eC kcur).source := by
        rcases hmid_cur with ⟨z, hz, hzeq⟩
        rw [← hzeq]
        exact (eC kcur).map_target (hclC_sub kcur (Metric.ball_subset_closedBall hz))
      have hO_tgt : IsOpen ((eC kcur).target ∩ (eC kcur).symm ⁻¹' O) :=
        (eC kcur).continuousOn_symm.isOpen_inter_preimage (eC kcur).open_target hO_open
      have hz0_mem : eC kcur midPt ∈ (eC kcur).target ∩ (eC kcur).symm ⁻¹' O :=
        ⟨(eC kcur).map_source hmid_src, by simpa [(eC kcur).left_inv hmid_src] using hmid_O⟩
      obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp hO_tgt (eC kcur midPt) hz0_mem
      have hcl_sub_tgt : Metric.closedBall (eC kcur midPt) (r0 / 2) ⊆ (eC kcur).target := fun z hz =>
        (hr0_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith)))).1
      let Kloc : Set M := (eC kcur).symm '' Metric.closedBall (eC kcur midPt) (r0 / 2)
      have hKloc_cpt : IsCompact Kloc := isCompact_chart_closedBall_img (eC kcur) hcl_sub_tgt
      have hKloc_src : Kloc ⊆ (eC kcur).source := by
        rintro _ ⟨z, hz, rfl⟩
        exact (eC kcur).map_target (hcl_sub_tgt hz)
      obtain ⟨ms, us, fs, hfs, hcov_s⟩ := hS (eC kcur) (heC_atlas kcur) Kloc hKloc_cpt hKloc_src
      let Fforb : Set (Euc 4) := eC kcur '' (({α 1} ∪ Set.range wprev) ∩ (eC kcur).source)
      have hFforb_fin : Fforb.Finite :=
        (((Set.finite_singleton (α 1)).union (Set.finite_range wprev)).subset
          Set.inter_subset_left).image (eC kcur)
      obtain ⟨y, hy_ball, hy_notF, hy_notS⟩ :=
        exists_point_in_ball_avoiding_2d_sheets (by linarith : 0 < r0 / 2) hFforb_fin hfs
      let wnew : M := (eC kcur).symm y
      have hy_cl : y ∈ Metric.closedBall (eC kcur midPt) (r0 / 2) := Metric.ball_subset_closedBall hy_ball
      have hy_r0 : y ∈ Metric.ball (eC kcur midPt) r0 :=
        Metric.ball_subset_ball (by linarith) hy_ball
      have hwnew_O : wnew ∈ O := (hr0_sub hy_r0).2
      have hwnew_K : wnew ∈ Kloc := ⟨y, hy_cl, rfl⟩
      have hwnew_src : wnew ∈ (eC kcur).source := hKloc_src hwnew_K
      have he_wnew : eC kcur wnew = y := (eC kcur).right_inv (hcl_sub_tgt hy_cl)
      have hwnew_notS : wnew ∉ S := fun hmem => by
        have hmem_img : y ∈ eC kcur '' (S ∩ Kloc) := ⟨wnew, ⟨hmem, hwnew_K⟩, he_wnew⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov_s hmem_img)
        exact hy_notS j hj
      have hwnew_ne1 : wnew ≠ α 1 := fun heq =>
        hy_notF ⟨wnew, ⟨Or.inl heq, hwnew_src⟩, he_wnew⟩
      have hwnew_notPrev : ∀ i : Fin (m + 1), wprev i ≠ wnew := fun i heq =>
        hy_notF ⟨wnew, ⟨Or.inr ⟨i, heq⟩, hwnew_src⟩, he_wnew⟩
      let w : Fin (m + 2) → M := fun i =>
        if h : i.1 < m + 1 then wprev ⟨i.1, h⟩ else wnew
      refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [w, dite_eq_left (Nat.zero_lt_succ m)]
        exact hw0
      · intro i
        by_cases hi : i.1 < m + 1
        · simp only [w, dite_eq_left hi]; exact hw_ne1 ⟨i.1, hi⟩
        · simp only [w, dite_eq_right hi]; exact hwnew_ne1
      · intro i j hij
        by_cases hi : i.1 < m + 1 <;> by_cases hj : j.1 < m + 1
        · simp only [w, dite_eq_left hi, dite_eq_left hj] at hij
          exact Fin.ext (by simpa using congrArg Fin.val (hw_inj hij))
        · simp only [w, dite_eq_left hi, dite_eq_right hj] at hij
          exact False.elim (hwnew_notPrev ⟨i.1, hi⟩ hij)
        · simp only [w, dite_eq_right hi, dite_eq_left hj] at hij
          exact False.elim (hwnew_notPrev ⟨j.1, hj⟩ hij.symm)
        · exact Fin.ext (by omega)
      · intro i hi
        by_cases hlt : i.1 < m + 1
        · simp only [w, dite_eq_left hlt]; exact hw_notS ⟨i.1, hlt⟩ hi
        · simp only [w, dite_eq_right hlt]; exact hwnew_notS
      · intro i hi
        by_cases hlt : i.1 < m + 1
        · simp only [w, dite_eq_left hlt]; exact hw_cur ⟨i.1, hlt⟩ hi
        · simp only [w, dite_eq_right hlt]
          have hieq : i.1 = m + 1 := by omega
          have hk : (⟨i.1, hi⟩ : Fin N) = kcur := Fin.ext hieq
          rw [hk]
          exact hwnew_O.2
      · intro i hi hi'
        by_cases hlt : i.1 < m + 1
        · simp only [w, dite_eq_left hlt]; exact hw_prev ⟨i.1, hlt⟩ hi hi'
        · simp only [w, dite_eq_right hlt]
          have hieq : i.1 = m + 1 := by omega
          have hk : (⟨i.1 - 1, hi'⟩ : Fin N) = kprev := Fin.ext (by dsimp [kprev]; omega)
          rw [hk]
          exact hwnew_O.1
  obtain ⟨w_init, hw_init0, hw_init_ne1, hw_init_inj, hw_init_notS, hw_init_cur, hw_init_prev⟩ :=
    hwaypoints (N - 1) le_rfl
  have hNm1 : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
  let w : Fin (N + 1) → M := fun i =>
    if h : i.1 < N then w_init ⟨i.1, by omega⟩ else α 1
  have hw_0 : w ⟨0, Nat.zero_lt_succ N⟩ = α 0 := by
    simp only [w, dite_eq_left hN_pos]
    exact hw_init0
  have hw_last : w ⟨N, Nat.lt_succ_self N⟩ = α 1 := by
    simp only [w, dite_eq_right (lt_irrefl N)]
  have hw_inj : Function.Injective w := by
    intro i j hij
    by_cases hi : i.1 < N <;> by_cases hj : j.1 < N
    · simp only [w, dite_eq_left hi, dite_eq_left hj] at hij
      have hidx := hw_init_inj hij
      exact Fin.ext (by simpa using congrArg Fin.val hidx)
    · simp only [w, dite_eq_left hi, dite_eq_right hj] at hij
      exact False.elim (hw_init_ne1 ⟨i.1, by omega⟩ hij)
    · simp only [w, dite_eq_right hi, dite_eq_left hj] at hij
      exact False.elim (hw_init_ne1 ⟨j.1, by omega⟩ hij.symm)
    · exact Fin.ext (by omega)
  have hw_notS : ∀ i : Fin (N + 1), 0 < i.1 → i.1 < N → w i ∉ S := by
    intro i hi0 hiN
    simp only [w, dite_eq_left hiN]
    exact hw_init_notS ⟨i.1, by omega⟩ hi0
  have hw_left : ∀ k : Fin N, w k.castSucc ∈ BC k := by
    intro k
    have hkN : k.castSucc.1 < N := k.2
    simp only [w, dite_eq_left hkN]
    exact hw_init_cur ⟨k.1, by omega⟩ k.2
  have hw_right : ∀ k : Fin N, w k.succ ∈ BC k := by
    intro k
    by_cases hlt : k.1 + 1 < N
    · simp only [w, Fin.val_succ, dite_eq_left hlt]
      have hmem := hw_init_prev ⟨k.1 + 1, by omega⟩ (Nat.succ_pos k.1) (by simp)
      have heq : (⟨k.1 + 1 - 1, by simp⟩ : Fin N) = k := Fin.ext (Nat.add_sub_cancel k.1 1)
      rwa [heq] at hmem
    · have hk_eq : k.1 + 1 = N := by omega
      simp only [w, Fin.val_succ, dite_eq_right hlt]
      have h1 : knot k.succ = (1 : unitInterval) := by
        apply Subtype.ext
        change ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) = 1
        rw [hk_eq, div_self hN_real.ne']
      have hmem := hα_in_BC k 1 (by
        change (k.1 : ℝ) / (N : ℝ) ≤ 1
        rw [div_le_one hN_real]
        exact_mod_cast k.2.le) (by rw [h1])
      exact hmem
  -- Step 4: Inductively construct `C¹` chart arcs `γSeg k` in `BC k` from `w k` to `w (k+1)`
  -- avoiding `S`, all waypoints `Set.range w`, and all previous arc segments `γSeg j` (`j < k`)!
  have hbuild_segs :
      ∀ (m : ℕ) (hm : m ≤ N),
        ∃ seg : ∀ k : Fin m, ℝ → Euc 4,
          ∀ k : Fin m,
            let kf : Fin N := ⟨k.1, lt_of_lt_of_le k.2 hm⟩
            ContDiff ℝ 1 (seg k) ∧
            (eC kf).symm (seg k 0) = w kf.castSucc ∧
            (eC kf).symm (seg k 1) = w kf.succ ∧
            seg k '' Icc 0 1 ⊆ Metric.ball (cC kf) (ρC kf) ∧
            Set.InjOn (seg k) (Icc 0 1) ∧
            Disjoint ((eC kf).symm '' (seg k '' Ioo 0 1)) (S ∪ Set.range w) ∧
            ∀ j : Fin m, j.1 < k.1 →
              let jf : Fin N := ⟨j.1, lt_of_lt_of_le j.2 hm⟩
              Disjoint ((eC kf).symm '' (seg k '' Ioo 0 1))
                ((eC jf).symm '' (seg j '' Icc 0 1)) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
    | succ m ih =>
      obtain ⟨segPrev, hsegPrev⟩ := ih (Nat.le_of_succ_le hm)
      let kf : Fin N := ⟨m, hm⟩
      let Sprev : Set M :=
        (S ∪ Set.range w) ∪
          ⋃ j : Fin m, (eC ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩).symm ''
            (segPrev j '' Icc 0 1)
      have hSprev_trace : IsSmooth2DTrace Sprev := by
        refine (hS.union (isSmooth2DTrace_finite (Set.finite_range w))).union ?_
        have hEq : (⋃ j : Fin m,
            (eC ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩).symm ''
              (segPrev j '' Icc 0 1)) =
            ⋃ j ∈ (Finset.univ : Finset (Fin m)),
              (eC ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩).symm ''
                (segPrev j '' Icc 0 1) := by
          ext x; simp
        rw [hEq]
        refine isSmooth2DTrace_biUnion_finset Finset.univ fun j _ => ?_
        have hj := hsegPrev j
        exact isSmooth2DTrace_chart_curve (heC_atlas _) hj.1
          (hj.2.2.2.1.trans (Metric.ball_subset_closedBall.trans (hclC_sub _)))
      let Kk : Set M := (eC kf).symm '' Metric.closedBall (cC kf) (ρC kf)
      have hKk_cpt : IsCompact Kk := isCompact_chart_closedBall_img (eC kf) (hclC_sub kf)
      have hKk_src : Kk ⊆ (eC kf).source := by
        rintro _ ⟨z, hz, rfl⟩
        exact (eC kf).map_target (hclC_sub kf hz)
      obtain ⟨ms, us, fs, hfs, hcov_k⟩ := hSprev_trace (eC kf) (heC_atlas kf) Kk hKk_cpt hKk_src
      obtain ⟨a, ha_ball, ha_eq⟩ := hw_left kf
      obtain ⟨b, hb_ball, hb_eq⟩ := hw_right kf
      have hab_ne : a ≠ b := fun heq => by
        have hw_eq : w kf.castSucc = w kf.succ := by rw [← ha_eq, ← hb_eq, heq]
        have hfin := hw_inj hw_eq
        have : kf.1 = kf.1 + 1 := congrArg Fin.val hfin
        omega
      obtain ⟨γnew, hγnew_c1, hγnew0, hγnew1, hγnew_ball, hγnew_inj, _, hγnew_disj⟩ :=
        exists_embedded_arc_in_ball_avoiding_4d ha_ball hb_ball hab_ne hfs
      have hγnew_disjM : Disjoint ((eC kf).symm '' (γnew '' Ioo 0 1)) Sprev := by
        rw [Set.disjoint_left]
        rintro x ⟨z, ⟨t, ht, rfl⟩, rfl⟩ hxS
        have hz_ball : γnew t ∈ Metric.ball (cC kf) (ρC kf) :=
          hγnew_ball ⟨t, Ioo_subset_Icc_self ht, rfl⟩
        have hxK : (eC kf).symm (γnew t) ∈ Kk :=
          ⟨γnew t, Metric.ball_subset_closedBall hz_ball, rfl⟩
        have hmem_e : γnew t ∈ (eC kf) '' (Sprev ∩ Kk) :=
          ⟨(eC kf).symm (γnew t), ⟨hxS, hxK⟩,
            (eC kf).right_inv (hclC_sub kf (Metric.ball_subset_closedBall hz_ball))⟩
        obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp (hcov_k hmem_e)
        exact Set.disjoint_left.mp (hγnew_disj idx) ⟨t, ht, rfl⟩ hidx
      let seg : ∀ k : Fin (m + 1), ℝ → Euc 4 := fun k =>
        if h : k.1 < m then segPrev ⟨k.1, h⟩ else γnew
      refine ⟨seg, fun k => ?_⟩
      by_cases hk : k.1 < m
      · have hseg_eq : seg k = segPrev ⟨k.1, hk⟩ := by simp [seg, dite_eq_left hk]
        have hp := hsegPrev ⟨k.1, hk⟩
        refine ⟨hseg_eq ▸ hp.1, hseg_eq ▸ hp.2.1, hseg_eq ▸ hp.2.2.1,
          hseg_eq ▸ hp.2.2.2.1, hseg_eq ▸ hp.2.2.2.2.1, hseg_eq ▸ hp.2.2.2.2.2.1, ?_⟩
        intro j hjk
        have hj : j.1 < m := lt_trans hjk hk
        have hsegj_eq : seg j = segPrev ⟨j.1, hj⟩ := by simp [seg, dite_eq_left hj]
        simpa [hseg_eq, hsegj_eq] using hp.2.2.2.2.2.2 ⟨j.1, hj⟩ hjk
      · have hkm : k.1 = m := by omega
        have hkf_eq : (⟨k.1, lt_of_lt_of_le k.2 hm⟩ : Fin N) = kf := Fin.ext hkm
        have hseg_eq : seg k = γnew := by simp [seg, dite_eq_right hk]
        rw [hseg_eq, hkf_eq]
        refine ⟨hγnew_c1, by rw [hγnew0, ha_eq], by rw [hγnew1, hb_eq],
          hγnew_ball, hγnew_inj, hγnew_disjM.mono_right Set.subset_union_left, ?_⟩
        intro j hjk
        have hj : j.1 < m := by omega
        have hsegj_eq : seg j = segPrev ⟨j.1, hj⟩ := by simp [seg, dite_eq_left hj]
        rw [hsegj_eq]
        exact hγnew_disjM.mono_right
          ((Set.subset_iUnion (fun i : Fin m =>
            (eC ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩).symm ''
              (segPrev i '' Icc 0 1)) ⟨j.1, hj⟩).trans Set.subset_union_right)
  obtain ⟨seg, hseg⟩ := hbuild_segs N le_rfl
  -- Step 5: Piecewise glue `seg 0, ..., seg (N-1)` into a continuous map `γ : C(unitInterval, M)`.
  let segM : Fin N → ℝ → M := fun k s => (eC k).symm (seg k s)
  have hsegM_cont : ∀ k : Fin N, ContinuousOn (segM k) (Icc 0 1) := fun k =>
    ((eC k).continuousOn_symm.mono
      ((hseg k).2.2.2.1.trans (Metric.ball_subset_closedBall.trans (hclC_sub k)))).comp
      (hseg k).1.continuous.continuousOn (fun _ hs => ⟨_, hs, rfl⟩)
  have hsegM_0 : ∀ k : Fin N, segM k 0 = w k.castSucc := fun k => (hseg k).2.1
  have hsegM_1 : ∀ k : Fin N, segM k 1 = w k.succ := fun k => (hseg k).2.2.1
  have hsegM_inj : ∀ k : Fin N, Set.InjOn (segM k) (Icc 0 1) := by
    intro k s₁ hs₁ s₂ hs₂ heq
    have h1 : seg k s₁ ∈ (eC k).target :=
      hclC_sub k (Metric.ball_subset_closedBall ((hseg k).2.2.2.1 ⟨s₁, hs₁, rfl⟩))
    have h2 : seg k s₂ ∈ (eC k).target :=
      hclC_sub k (Metric.ball_subset_closedBall ((hseg k).2.2.2.1 ⟨s₂, hs₂, rfl⟩))
    have hseg_eq : seg k s₁ = seg k s₂ := by
      have := congrArg (eC k) heq
      simpa [segM, (eC k).right_inv h1, (eC k).right_inv h2] using this
    exact (hseg k).2.2.2.2.1 hs₁ hs₂ hseg_eq
  -- Piece index `k(t) = min (Nat.floor (N * t)) (N - 1)`.
  let idxOf : unitInterval → Fin N := fun t =>
    ⟨min (Nat.floor ((N : ℝ) * (t : ℝ))) (N - 1), by omega⟩
  let γfun : unitInterval → M := fun t =>
    let k := idxOf t
    segM k ((N : ℝ) * (t : ℝ) - (k.1 : ℝ))
  -- Exact formula on every closed subinterval `I_k = {t | k/N ≤ t ≤ (k+1)/N}`.
  let subI : Fin N → Set unitInterval := fun k =>
    {t : unitInterval | (knot k.castSucc : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (knot k.succ : ℝ)}
  have hγfun_on : ∀ (k : Fin N) (t : unitInterval), t ∈ subI k →
      γfun t = segM k ((N : ℝ) * (t : ℝ) - (k.1 : ℝ)) := by
    intro k t ht
    have ht_lo : (k.1 : ℝ) ≤ (N : ℝ) * (t : ℝ) := by
      have h1 : (k.1 : ℝ) / (N : ℝ) ≤ (t : ℝ) := ht.1
      rwa [div_le_iff₀ hN_real, mul_comm] at h1
    have ht_hi : (N : ℝ) * (t : ℝ) ≤ (k.1 : ℝ) + 1 := by
      have h2 : (t : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) := ht.2
      rw [le_div_iff₀ hN_real, mul_comm] at h2
      push_cast at h2
      exact h2
    by_cases hlt : (N : ℝ) * (t : ℝ) < (k.1 : ℝ) + 1
    · have hfl : Nat.floor ((N : ℝ) * (t : ℝ)) = k.1 := by
        rw [Nat.floor_eq_iff (by positivity [t.2.1])]
        exact ⟨ht_lo, hlt⟩
      have hidx : idxOf t = k := by
        apply Fin.ext
        change min (Nat.floor ((N : ℝ) * (t : ℝ))) (N - 1) = k.1
        rw [hfl]
        omega
      simp only [γfun, hidx]
    · have heq : (N : ℝ) * (t : ℝ) = (k.1 : ℝ) + 1 := le_antisymm ht_hi (not_lt.mp hlt)
      have hfl : Nat.floor ((N : ℝ) * (t : ℝ)) = k.1 + 1 := by
        rw [heq]
        have heq_nat : (k.1 : ℝ) + 1 = ((k.1 + 1 : ℕ) : ℝ) := by push_cast; rfl
        rw [heq_nat, Nat.floor_natCast]
      by_cases hlast : k.1 + 1 < N
      · have hidx : idxOf t = ⟨k.1 + 1, hlast⟩ := by
          apply Fin.ext
          change min (Nat.floor ((N : ℝ) * (t : ℝ))) (N - 1) = k.1 + 1
          rw [hfl]
          omega
        simp only [γfun, hidx]
        have h0 : (N : ℝ) * (t : ℝ) - ((k.1 + 1 : ℕ) : ℝ) = 0 := by
          push_cast; linarith
        have h1 : (N : ℝ) * (t : ℝ) - (k.1 : ℝ) = 1 := by linarith
        rw [h0, h1, hsegM_0, hsegM_1]
        congr 1
      · have hidx : idxOf t = k := by
          apply Fin.ext
          change min (Nat.floor ((N : ℝ) * (t : ℝ))) (N - 1) = k.1
          rw [hfl]
          omega
        simp only [γfun, hidx]
  have hsubI_closed : ∀ k : Fin N, IsClosed (subI k) := fun k =>
    (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)
  have hsubI_cov : ∀ t : unitInterval, ∃ k : Fin N, t ∈ subI k := by
    intro t
    let k := idxOf t
    refine ⟨k, ?_, ?_⟩
    · change (k.1 : ℝ) / (N : ℝ) ≤ (t : ℝ)
      rw [div_le_iff₀ hN_real, mul_comm]
      have h1 : (k.1 : ℝ) ≤ (Nat.floor ((N : ℝ) * (t : ℝ)) : ℝ) := by
        exact_mod_cast Nat.min_le_left _ _
      exact h1.trans (Nat.floor_le (by positivity [t.2.1]))
    · change (t : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)
      rw [le_div_iff₀ hN_real, mul_comm]
      by_cases hfl_lt : Nat.floor ((N : ℝ) * (t : ℝ)) ≤ N - 1
      · have hk_eq : k.1 = Nat.floor ((N : ℝ) * (t : ℝ)) := Nat.min_eq_left hfl_lt
        rw [hk_eq]
        push_cast
        exact (Nat.lt_floor_add_one _).le
      · have hk_eq : k.1 = N - 1 := Nat.min_eq_right (le_of_not_ge hfl_lt)
        have hkp1 : k.1 + 1 = N := by omega
        rw [hkp1]
        nlinarith [t.2.2]
  have hγfun_cont : Continuous γfun := by
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre : γfun ⁻¹' C = ⋃ k : Fin N, (subI k ∩ γfun ⁻¹' C) := by
      ext t
      constructor
      · intro ht
        obtain ⟨k, hk⟩ := hsubI_cov t
        exact Set.mem_iUnion.mpr ⟨k, hk, ht⟩
      · intro ht
        obtain ⟨k, _, htC⟩ := Set.mem_iUnion.mp ht
        exact htC
    rw [hpre]
    refine isClosed_iUnion_of_finite fun k => ?_
    let g_k : unitInterval → M := fun t => segM k ((N : ℝ) * (t : ℝ) - (k.1 : ℝ))
    have hg_cont : ContinuousOn g_k (subI k) := by
      refine (hsegM_cont k).comp
        ((continuous_const.mul continuous_subtype_val).sub continuous_const).continuousOn ?_
      intro t ht
      constructor
      · have h1 : (k.1 : ℝ) / (N : ℝ) ≤ (t : ℝ) := ht.1
        rw [div_le_iff₀ hN_real, mul_comm] at h1
        linarith
      · have h2 : (t : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) := ht.2
        rw [le_div_iff₀ hN_real, mul_comm] at h2
        push_cast at h2
        linarith
    have heq_set : subI k ∩ γfun ⁻¹' C = subI k ∩ g_k ⁻¹' C := by
      ext t
      constructor
      · rintro ⟨htk, htC⟩
        refine ⟨htk, ?_⟩
        change segM k ((N : ℝ) * (t : ℝ) - (k.1 : ℝ)) ∈ C
        rw [← hγfun_on k t htk]
        exact htC
      · rintro ⟨htk, htC⟩
        refine ⟨htk, ?_⟩
        change γfun t ∈ C
        rw [hγfun_on k t htk]
        exact htC
    rw [heq_set]
    exact hg_cont.preimage_isClosed_of_isClosed (hsubI_closed k) hC
  let γ : C(unitInterval, M) := ⟨γfun, hγfun_cont⟩
  have hγ_0 : γ 0 = α 0 := by
    have h0_mem : (0 : unitInterval) ∈ subI ⟨0, hN_pos⟩ := by
      constructor
      · simp [knot]
      · change (0 : ℝ) ≤ ((0 + 1 : ℕ) : ℝ) / (N : ℝ); positivity
    change γfun 0 = α 0
    rw [hγfun_on ⟨0, hN_pos⟩ 0 h0_mem]
    simpa [hsegM_0] using hw_0
  have hγ_1 : γ 1 = α 1 := by
    let klast : Fin N := ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩
    have h1_mem : (1 : unitInterval) ∈ subI klast := by
      constructor
      · change ((N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1
        rw [div_le_one hN_real]
        exact_mod_cast Nat.sub_le N 1
      · change (1 : ℝ) ≤ ((N - 1 + 1 : ℕ) : ℝ) / (N : ℝ)
        rw [Nat.sub_add_cancel hN_pos, div_self hN_real.ne']
    change γfun 1 = α 1
    rw [hγfun_on klast 1 h1_mem]
    have hs1 : (N : ℝ) * ((1 : unitInterval) : ℝ) - (klast.1 : ℝ) = 1 := by
      change (N : ℝ) * (1 : ℝ) - ((N - 1 : ℕ) : ℝ) = 1
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN_pos]; simp
      linarith
    rw [hs1, hsegM_1]
    have hlast_eq : klast.succ = ⟨N, Nat.lt_succ_self N⟩ := by
      apply Fin.ext; simp [klast, hNm1]
    rw [hlast_eq]
    exact hw_last
  -- Global injectivity of `γ` on `unitInterval`.
  have hγ_inj : Function.Injective γ := by
    intro t₁ t₂ heq
    obtain ⟨k₁, hk₁⟩ := hsubI_cov t₁
    obtain ⟨k₂, hk₂⟩ := hsubI_cov t₂
    set s₁ : ℝ := (N : ℝ) * (t₁ : ℝ) - (k₁.1 : ℝ)
    set s₂ : ℝ := (N : ℝ) * (t₂ : ℝ) - (k₂.1 : ℝ)
    have hs₁_Icc : s₁ ∈ Icc (0 : ℝ) 1 := by
      have hlo : (k₁.1 : ℝ) / (N : ℝ) ≤ (t₁ : ℝ) := hk₁.1
      have hhi : (t₁ : ℝ) ≤ ((k₁.1 + 1 : ℕ) : ℝ) / (N : ℝ) := hk₁.2
      rw [div_le_iff₀ hN_real, mul_comm] at hlo
      rw [le_div_iff₀ hN_real, mul_comm] at hhi
      push_cast at hhi
      exact ⟨by linarith, by linarith⟩
    have hs₂_Icc : s₂ ∈ Icc (0 : ℝ) 1 := by
      have hlo : (k₂.1 : ℝ) / (N : ℝ) ≤ (t₂ : ℝ) := hk₂.1
      have hhi : (t₂ : ℝ) ≤ ((k₂.1 + 1 : ℕ) : ℝ) / (N : ℝ) := hk₂.2
      rw [div_le_iff₀ hN_real, mul_comm] at hlo
      rw [le_div_iff₀ hN_real, mul_comm] at hhi
      push_cast at hhi
      exact ⟨by linarith, by linarith⟩
    have hseg_eq : segM k₁ s₁ = segM k₂ s₂ := by
      have h1 := hγfun_on k₁ t₁ hk₁
      have h2 := hγfun_on k₂ t₂ hk₂
      exact h1.symm.trans (heq.trans h2)
    -- Helper: if `k < k'`, then `segM k' s' = segM k s` is impossible when `s' ∈ Ioo 0 1`,
    -- and when `s' ∈ {0, 1}` it forces `s ∈ {0, 1}` and equal knot values!
    have hneq_case : ∀ {ka kb : Fin N} {sa sb : ℝ},
        ka.1 < kb.1 → sa ∈ Icc (0 : ℝ) 1 → sb ∈ Icc (0 : ℝ) 1 →
        segM ka sa = segM kb sb →
        ((sa = 0 ∧ kb.castSucc = ka.castSucc) ∨ (sa = 1 ∧ kb.castSucc = ka.succ) ∨
         (sa = 0 ∧ kb.succ = ka.castSucc) ∨ (sa = 1 ∧ kb.succ = ka.succ)) ∧
        (sb = 0 ∨ sb = 1) := by
      intro ka kb sa sb hlt hsa hsb hEq
      have hsb_end : sb = 0 ∨ sb = 1 := by
        by_contra hnot
        push Not at hnot
        have hsb_oo : sb ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hsb.1 (Ne.symm hnot.1), lt_of_le_of_ne hsb.2 hnot.2⟩
        have hdisj := (hseg kb).2.2.2.2.2.2 ka hlt
        exact Set.disjoint_left.mp hdisj ⟨seg kb sb, ⟨sb, hsb_oo, rfl⟩, rfl⟩
          ⟨seg ka sa, ⟨sa, hsa, rfl⟩, hEq⟩
      have hsa_end : sa = 0 ∨ sa = 1 := by
        by_contra hnot
        push Not at hnot
        have hsa_oo : sa ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hsa.1 (Ne.symm hnot.1), lt_of_le_of_ne hsa.2 hnot.2⟩
        have hdisjW := (hseg ka).2.2.2.2.2.1.mono_right Set.subset_union_right
        have hmemW : segM kb sb ∈ Set.range w := by
          rcases hsb_end with rfl | rfl
          · rw [hsegM_0]; exact ⟨kb.castSucc, rfl⟩
          · rw [hsegM_1]; exact ⟨kb.succ, rfl⟩
        have hmem_ka : segM ka sa ∈ Set.range w := hEq.symm ▸ hmemW
        exact Set.disjoint_left.mp hdisjW ⟨seg ka sa, ⟨sa, hsa_oo, rfl⟩, rfl⟩ hmem_ka
      refine ⟨?_, hsb_end⟩
      rcases hsa_end with rfl | rfl <;> rcases hsb_end with rfl | rfl
      · rw [hsegM_0, hsegM_0] at hEq
        exact Or.inl ⟨rfl, (hw_inj hEq).symm⟩
      · rw [hsegM_0, hsegM_1] at hEq
        exact Or.inr (Or.inr (Or.inl ⟨rfl, (hw_inj hEq).symm⟩))
      · rw [hsegM_1, hsegM_0] at hEq
        exact Or.inr (Or.inl ⟨rfl, (hw_inj hEq).symm⟩)
      · rw [hsegM_1, hsegM_1] at hEq
        exact Or.inr (Or.inr (Or.inr ⟨rfl, (hw_inj hEq).symm⟩))
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | heqk | hgt
    · obtain ⟨hcases, hsb⟩ := hneq_case hlt hs₁_Icc hs₂_Icc hseg_eq
      rcases hsb with hs₂0 | hs₂1
      · rcases hcases with ⟨_, hfin⟩ | ⟨hs₁1, hfin⟩ | ⟨_, hfin⟩ | ⟨_, hfin⟩
        · have : k₂.1 = k₁.1 := congrArg (Fin.val : Fin (N + 1) → ℕ) hfin; omega
        · have hidx_eq : k₂.1 = k₁.1 + 1 := congrArg (Fin.val : Fin (N + 1) → ℕ) hfin
          apply Subtype.ext
          have ht1 : (N : ℝ) * (t₁ : ℝ) = (k₁.1 : ℝ) + 1 := by linarith
          have ht2 : (N : ℝ) * (t₂ : ℝ) = (k₂.1 : ℝ) := by linarith
          have hcast : (k₂.1 : ℝ) = (k₁.1 : ℝ) + 1 := by exact_mod_cast hidx_eq
          nlinarith
        · have : k₂.1 + 1 = k₁.1 := congrArg (Fin.val : Fin (N + 1) → ℕ) hfin; omega
        · have : k₂.1 + 1 = k₁.1 + 1 := congrArg (Fin.val : Fin (N + 1) → ℕ) hfin; omega
      · rw [hs₂1, hsegM_1] at hseg_eq
        rcases (show s₁ = 0 ∨ s₁ = 1 by
          by_contra hnot; push Not at hnot
          have h1oo : s₁ ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hs₁_Icc.1 (Ne.symm hnot.1), lt_of_le_of_ne hs₁_Icc.2 hnot.2⟩
          have hmem_k1 : segM k₁ s₁ ∈ Set.range w := ⟨k₂.succ, hseg_eq.symm⟩
          exact Set.disjoint_left.mp ((hseg k₁).2.2.2.2.2.1.mono_right Set.subset_union_right)
            ⟨seg k₁ s₁, ⟨s₁, h1oo, rfl⟩, rfl⟩ hmem_k1) with hs₁0 | hs₁1
        · rw [hs₁0, hsegM_0] at hseg_eq
          have : k₁.1 = k₂.1 + 1 := congrArg (Fin.val : Fin (N + 1) → ℕ) (hw_inj hseg_eq); omega
        · rw [hs₁1, hsegM_1] at hseg_eq
          have : k₁.1 + 1 = k₂.1 + 1 := congrArg (Fin.val : Fin (N + 1) → ℕ) (hw_inj hseg_eq); omega
    · have hk_eq : k₁ = k₂ := Fin.ext heqk
      subst hk_eq
      have hs_eq : s₁ = s₂ := hsegM_inj k₁ hs₁_Icc hs₂_Icc hseg_eq
      apply Subtype.ext
      nlinarith
    · obtain ⟨hcases, hsb⟩ := hneq_case hgt hs₂_Icc hs₁_Icc hseg_eq.symm
      rcases hsb with hs₁0 | hs₁1
      · rcases hcases with ⟨_, hfin⟩ | ⟨hs₂1, hfin⟩ | ⟨_, hfin⟩ | ⟨_, hfin⟩
        · have : k₁.1 = k₂.1 := congrArg (Fin.val : Fin (N + 1) → ℕ) hfin; omega
        · have hidx_eq : k₁.1 = k₂.1 + 1 := congrArg (Fin.val : Fin (N + 1) → ℕ) hfin
          apply Subtype.ext
          have ht2 : (N : ℝ) * (t₂ : ℝ) = (k₂.1 : ℝ) + 1 := by linarith
          have ht1 : (N : ℝ) * (t₁ : ℝ) = (k₁.1 : ℝ) := by linarith
          have hcast : (k₁.1 : ℝ) = (k₂.1 : ℝ) + 1 := by exact_mod_cast hidx_eq
          nlinarith
        · have : k₁.1 + 1 = k₂.1 := congrArg (Fin.val : Fin (N + 1) → ℕ) hfin; omega
        · have : k₁.1 + 1 = k₂.1 + 1 := congrArg (Fin.val : Fin (N + 1) → ℕ) hfin; omega
      · rw [hs₁1, hsegM_1] at hseg_eq
        rcases (show s₂ = 0 ∨ s₂ = 1 by
          by_contra hnot; push Not at hnot
          have h2oo : s₂ ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hs₂_Icc.1 (Ne.symm hnot.1), lt_of_le_of_ne hs₂_Icc.2 hnot.2⟩
          have hmem_k2 : segM k₂ s₂ ∈ Set.range w := ⟨k₁.succ, hseg_eq⟩
          exact Set.disjoint_left.mp ((hseg k₂).2.2.2.2.2.1.mono_right Set.subset_union_right)
            ⟨seg k₂ s₂, ⟨s₂, h2oo, rfl⟩, rfl⟩ hmem_k2) with hs₂0 | hs₂1
        · rw [hs₂0, hsegM_0] at hseg_eq
          have : k₁.1 + 1 = k₂.1 := congrArg (Fin.val : Fin (N + 1) → ℕ) (hw_inj hseg_eq); omega
        · rw [hs₂1, hsegM_1] at hseg_eq
          have : k₁.1 + 1 = k₂.1 + 1 := congrArg (Fin.val : Fin (N + 1) → ℕ) (hw_inj hseg_eq); omega
  have hγ_emb : Topology.IsEmbedding γ :=
    (γ.continuous.isClosedEmbedding hγ_inj).isEmbedding
  -- Every point `γ t` stays in `BC k ⊆ W` and is `< ε` from `α (knot k.castSucc)`.
  have hγ_in_BC : ∀ t : unitInterval, ∃ k : Fin N, γ t ∈ BC k ∧ α (knot k.castSucc) ∈ BC k := by
    intro t
    obtain ⟨k, hk⟩ := hsubI_cov t
    refine ⟨k, ?_, ?_⟩
    · change γfun t ∈ BC k
      rw [hγfun_on k t hk]
      have hs_Icc : (N : ℝ) * (t : ℝ) - (k.1 : ℝ) ∈ Icc (0 : ℝ) 1 := by
        have hlo : (k.1 : ℝ) / (N : ℝ) ≤ (t : ℝ) := hk.1
        have hhi : (t : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) := hk.2
        rw [div_le_iff₀ hN_real, mul_comm] at hlo
        rw [le_div_iff₀ hN_real, mul_comm] at hhi
        push_cast at hhi
        exact ⟨by linarith, by linarith⟩
      exact ⟨seg k ((N : ℝ) * (t : ℝ) - (k.1 : ℝ)),
        (hseg k).2.2.2.1 ⟨_, hs_Icc, rfl⟩, rfl⟩
    · exact hα_in_BC k (knot k.castSucc) le_rfl (by
        change (k.1 : ℝ) / (N : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k.1) hN_real.le)
  -- Disjointness of `γ '' Ioo 0 1` from `S`.
  have hγ_disjS : Disjoint (γ '' Set.Ioo (0 : unitInterval) 1) S := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hmemS
    obtain ⟨k, hk⟩ := hsubI_cov t
    set s : ℝ := (N : ℝ) * (t : ℝ) - (k.1 : ℝ)
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    have hs_Icc : s ∈ Icc (0 : ℝ) 1 := by
      have hlo : (k.1 : ℝ) / (N : ℝ) ≤ (t : ℝ) := hk.1
      have hhi : (t : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) := hk.2
      rw [div_le_iff₀ hN_real, mul_comm] at hlo
      rw [le_div_iff₀ hN_real, mul_comm] at hhi
      push_cast at hhi
      exact ⟨by linarith, by linarith⟩
    have hγt : γ t = segM k s := hγfun_on k t hk
    rw [hγt] at hmemS
    by_cases hs0 : s = 0
    · rw [hs0, hsegM_0] at hmemS
      have hk0 : 0 < k.1 := by
        by_contra hle
        have hkz : k.1 = 0 := by omega
        have : (N : ℝ) * (t : ℝ) = 0 := by linarith [show (k.1 : ℝ) = 0 by exact_mod_cast hkz]
        nlinarith
      exact hw_notS k.castSucc hk0 k.2 hmemS
    · by_cases hs1 : s = 1
      · rw [hs1, hsegM_1] at hmemS
        have hkN : k.1 + 1 < N := by
          by_contra hge
          have hkeq : k.1 + 1 = N := by omega
          have hcast : (k.1 : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hkeq
          have : (N : ℝ) * (t : ℝ) = (N : ℝ) := by linarith
          nlinarith
        exact hw_notS k.succ (Nat.succ_pos k.1) hkN hmemS
      · have hs_oo : s ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hs_Icc.1 (Ne.symm hs0), lt_of_le_of_ne hs_Icc.2 hs1⟩
        exact Set.disjoint_left.mp ((hseg k).2.2.2.2.2.1.mono_right Set.subset_union_left)
          ⟨seg k s, ⟨s, hs_oo, rfl⟩, rfl⟩ hmemS
  refine ⟨γ, hγ_emb, hγ_0, hγ_1, ?_, hγ_disjS, ?_⟩
  · intro t
    obtain ⟨k, hγk, _⟩ := hγ_in_BC t
    exact hBC_subW k hγk
  · intro t
    obtain ⟨k, hγk, hαk⟩ := hγ_in_BC t
    exact ⟨knot k.castSucc,
      by rw [dist_comm]; exact hBC_diam k (α (knot k.castSucc)) hαk (γ t) hγk,
      by rw [dist_comm]; exact hBC_diam k (γ t) hγk (α (knot k.castSucc)) hαk⟩

end GlobalEmbeddedArcs4D

/-! ### Part 4: Whitney Loops and `(δ, 1)`-Controlled Whitney Discs -/

section ControlledWhitneyDiscs

/-- Splice two continuous paths `α₁, α₂ : C(unitInterval, M)` with common endpoints
`α₁ 0 = α₂ 0` and `α₁ 1 = α₂ 1` into a single continuous loop `BoundaryS1 → M` sending
`(1, 0) ↦ α₁ 0` and `(-1, 0) ↦ α₁ 1` with exact range `Set.range α₁ ∪ Set.range α₂`. -/
def whitneyLoop {M : Type*} [TopologicalSpace M]
    (α₁ α₂ : C(unitInterval, M))
    (h0 : α₁ 0 = α₂ 0) (h1 : α₁ 1 = α₂ 1) : C(BoundaryS1, M) := by
  let param : BoundaryS1 → unitInterval := fun z =>
    ⟨(1 - z.1 0) / 2, by
      have hz : ‖z.1‖ = 1 := norm_eq_one_of_boundaryS1 z
      have hcoord : |z.1 0| ≤ 1 := by
        calc |z.1 0| = ‖z.1 0‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖z.1‖ := PiLp.norm_apply_le z.1 0
          _ = 1 := hz
      have hle : z.1 0 ≤ 1 := (abs_le.mp hcoord).2
      have hge : -1 ≤ z.1 0 := (abs_le.mp hcoord).1
      constructor <;> linarith⟩
  have hparam_cont : Continuous param :=
    ((continuous_const.sub ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      continuous_subtype_val)).div_const 2).subtype_mk _
  let g₁ : BoundaryS1 → M := fun z => α₁ (param z)
  let g₂ : BoundaryS1 → M := fun z => α₂ (param z)
  refine ⟨fun z => if (0 : ℝ) ≤ z.1 1 then g₁ z else g₂ z, ?_⟩
  refine Continuous.if_le (α₁.continuous.comp hparam_cont) (α₂.continuous.comp hparam_cont)
    continuous_const ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val) ?_
  intro z hz
  have hnorm_sq : (z.1 0) ^ 2 + (z.1 1) ^ 2 = 1 := by
    have h1 : ‖z.1‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 z]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
  have hz0_sq : (z.1 0) ^ 2 = 1 := by
    have hz1 : z.1 1 = 0 := hz.symm
    rw [hz1] at hnorm_sq
    linarith
  rcases sq_eq_one_iff.mp hz0_sq with hpos | hneg
  · have hp0 : param z = 0 := by apply Subtype.ext; change (1 - z.1 0) / 2 = 0; rw [hpos]; norm_num
    simp [g₁, g₂, hp0, h0]
  · have hp1 : param z = 1 := by apply Subtype.ext; change (1 - z.1 0) / 2 = 1; rw [hneg]; norm_num
    simp [g₁, g₂, hp1, h1]

private def eastS1 : BoundaryS1 :=
  ⟨WithLp.toLp 2 ![1, 0], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![1, 0] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : Euc 2)]⟩

private def westS1 : BoundaryS1 :=
  ⟨WithLp.toLp 2 ![-1, 0], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![-1, 0] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-1, 0] : Euc 2)]⟩

lemma whitneyLoop_east {M : Type*} [TopologicalSpace M]
    (α₁ α₂ : C(unitInterval, M)) (h0 : α₁ 0 = α₂ 0) (h1 : α₁ 1 = α₂ 1) :
    whitneyLoop α₁ α₂ h0 h1 eastS1 = α₁ 0 := by
  have hy : (0 : ℝ) ≤ eastS1.1 1 := le_rfl
  change (if (0 : ℝ) ≤ eastS1.1 1 then _ else _) = α₁ 0
  rw [ite_eq_left hy]
  dsimp only
  congr 1
  apply Subtype.ext
  change (1 - (1 : ℝ)) / 2 = 0
  norm_num

lemma whitneyLoop_west {M : Type*} [TopologicalSpace M]
    (α₁ α₂ : C(unitInterval, M)) (h0 : α₁ 0 = α₂ 0) (h1 : α₁ 1 = α₂ 1) :
    whitneyLoop α₁ α₂ h0 h1 westS1 = α₁ 1 := by
  have hy : (0 : ℝ) ≤ westS1.1 1 := le_rfl
  change (if (0 : ℝ) ≤ westS1.1 1 then _ else _) = α₁ 1
  rw [ite_eq_left hy]
  dsimp only
  congr 1
  apply Subtype.ext
  change (1 - (-1 : ℝ)) / 2 = 1
  norm_num

lemma range_whitneyLoop_subset {M : Type*} [TopologicalSpace M]
    (α₁ α₂ : C(unitInterval, M)) (h0 : α₁ 0 = α₂ 0) (h1 : α₁ 1 = α₂ 1) :
    Set.range (whitneyLoop α₁ α₂ h0 h1) ⊆ Set.range α₁ ∪ Set.range α₂ := by
  rintro _ ⟨z, rfl⟩
  change (if (0 : ℝ) ≤ z.1 1 then _ else _) ∈ Set.range α₁ ∪ Set.range α₂
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

/-- **Controlled Whitney Disc Filling from `(δ, 1)`-Connectedness**:
Given two continuous paths `α₁, α₂ : [0, 1] → M` sharing endpoints `x, y` whose union has
`r`-control diameter `< δ`, if `IsDeltaOneConnected r δ`, then there exists a continuous
Whitney disc `F : C(ClosedD2, M)` extending `whitneyLoop α₁ α₂` on `BoundaryS1` (so
`F (boundaryS1ToD2 eastS1) = x` and `F (boundaryS1ToD2 westS1) = y`) with
`HasControlDiameter r δ (Set.range F)`. -/
theorem exists_controlled_whitney_disc_of_arcs
    {M : Type*} [TopologicalSpace M]
    {r : M → HalfLine} {δ : ControlRadius}
    (hconn : IsDeltaOneConnected r δ)
    (α₁ α₂ : C(unitInterval, M)) (h0 : α₁ 0 = α₂ 0) (h1 : α₁ 1 = α₂ 1)
    (hsmall : HasControlDiameter r δ (Set.range α₁ ∪ Set.range α₂)) :
    ∃ F : C(ClosedD2, M),
      (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = whitneyLoop α₁ α₂ h0 h1 z) ∧
      (∃ a : BoundaryS1, F (boundaryS1ToD2 a) = α₁ 0) ∧
      (∃ b : BoundaryS1, F (boundaryS1ToD2 b) = α₁ 1) ∧
      HasControlDiameter r δ (Set.range F) := by
  have hloop_small : HasControlDiameter r δ (Set.range (whitneyLoop α₁ α₂ h0 h1)) :=
    hsmall.mono (range_whitneyLoop_subset α₁ α₂ h0 h1)
  obtain ⟨F, hFbdy, hFsmall⟩ := hconn (whitneyLoop α₁ α₂ h0 h1) hloop_small
  exact ⟨F, hFbdy,
    ⟨eastS1, by rw [hFbdy, whitneyLoop_east]⟩,
    ⟨westS1, by rw [hFbdy, whitneyLoop_west]⟩,
    hFsmall⟩

/-- **Controlled Whitney Pairing in `M \ K`**:
When `(M \ K)` is `(δ, 1)`-connected under `r ∘ Subtype.val`, ANY two `δ`-controlled paths
`α₁, α₂ : [0, 1] → M \ K` joining `x` and `y` yield an explicit
`ControlledWhitneyPairing r δ K x y` avoiding the obstacle `K`! -/
theorem exists_controlled_whitney_pairing_of_arcs
    {M : Type*} [TopologicalSpace M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M}
    (hconn : IsDeltaOneConnected (fun p : (Kᶜ : Set M) => r p.1) δ)
    (α₁ α₂ : C(unitInterval, M)) (h0 : α₁ 0 = α₂ 0) (h1 : α₁ 1 = α₂ 1)
    (hα₁K : Disjoint (Set.range α₁) K) (hα₂K : Disjoint (Set.range α₂) K)
    (hsmall : HasControlDiameter r δ (Set.range α₁ ∪ Set.range α₂)) :
    Nonempty (ControlledWhitneyPairing r δ K (α₁ 0) (α₁ 1)) := by
  let β₁ : C(unitInterval, (Kᶜ : Set M)) :=
    ⟨fun t => ⟨α₁ t, Set.disjoint_left.mp hα₁K ⟨t, rfl⟩⟩, α₁.continuous.subtype_mk _⟩
  let β₂ : C(unitInterval, (Kᶜ : Set M)) :=
    ⟨fun t => ⟨α₂ t, Set.disjoint_left.mp hα₂K ⟨t, rfl⟩⟩, α₂.continuous.subtype_mk _⟩
  have hβ0 : β₁ 0 = β₂ 0 := Subtype.ext h0
  have hβ1 : β₁ 1 = β₂ 1 := Subtype.ext h1
  have hβ_small : HasControlDiameter (fun p : (Kᶜ : Set M) => r p.1) δ
      (Set.range β₁ ∪ Set.range β₂) := by
    rintro p hp q hq
    have hpM : p.1 ∈ Set.range α₁ ∪ Set.range α₂ := by
      rcases hp with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact Or.inl ⟨t, rfl⟩
      · exact Or.inr ⟨t, rfl⟩
    have hqM : q.1 ∈ Set.range α₁ ∪ Set.range α₂ := by
      rcases hq with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact Or.inl ⟨t, rfl⟩
      · exact Or.inr ⟨t, rfl⟩
    exact hsmall p.1 hpM q.1 hqM
  obtain ⟨Fsub, _, ⟨a, ha⟩, ⟨b, hb⟩, hFsmall⟩ :=
    exists_controlled_whitney_disc_of_arcs hconn β₁ β₂ hβ0 hβ1 hβ_small
  let F : C(ClosedD2, M) := ⟨fun z => (Fsub z).1, continuous_subtype_val.comp Fsub.continuous⟩
  refine ⟨{
    disc := F
    hits_first := ⟨a, congrArg Subtype.val ha⟩
    hits_second := ⟨b, congrArg Subtype.val hb⟩
    disjoint_obstacle := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, rfl⟩ hzK
      exact (Fsub z).2 hzK
    small := by
      rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
      exact hFsmall (Fsub z₁) ⟨z₁, rfl⟩ (Fsub z₂) ⟨z₂, rfl⟩
  }⟩

end ControlledWhitneyDiscs

end Poincare4DModern.DiffTop
