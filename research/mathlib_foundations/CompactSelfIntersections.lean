module

public import FiniteRegularFiber
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Compact sets of distinct coincident source pairs

Uniform local injectivity excludes accumulation at the diagonal. Consequently,
distinct coincident source pairs form a compact set when the source is compact.
An injective strict derivative supplies local injectivity. The compact source
set need not be convex. Injectivity of the derivative of the difference map at
coincident pairs then implies finiteness of the pair set.
-/

public section

open Set Metric Filter Topology

/-- Local injectivity on a compact metric source gives a uniform separation
radius for distinct coincident source points. -/
theorem IsCompact.exists_pos_self_separation_of_locally_injOn
    {X Y : Type*} [MetricSpace X] {s : Set X} (hs : IsCompact s) {f : X → Y}
    (hloc : ∀ x ∈ s, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn f (U ∩ s)) :
    ∃ r > 0, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x = f y → r ≤ dist x y := by
  classical
  choose U hU hxU hinj using fun x : s ↦ hloc x x.property
  obtain ⟨r, hr, hcover⟩ := lebesgue_number_lemma_of_metric hs hU
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  refine ⟨r, hr, ?_⟩
  intro x hx y hy hne heq
  by_contra hnot
  obtain ⟨i, hi⟩ := hcover x hx
  have hxball : x ∈ ball x r := mem_ball_self hr
  have hyball : y ∈ ball x r := by
    rw [mem_ball, dist_comm]
    exact lt_of_not_ge hnot
  exact hne (hinj i ⟨hi hxball, hx⟩ ⟨hi hyball, hy⟩ heq)

/-- Distinct coincident source pairs form a compact set if they are uniformly
separated. Continuity is required only on the original compact set. -/
theorem IsCompact.isCompact_selfPairs_of_separated
    {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [T2Space Y]
    {s : Set X} (hs : IsCompact s) {f : X → Y} (hf : ContinuousOn f s)
    {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x = f y → r ≤ dist x y) :
    IsCompact {p : X × X | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2} := by
  have hfst : ContinuousOn (fun p : X × X ↦ f p.1) (s ×ˢ s) :=
    hf.comp continuousOn_fst (fun _ hp ↦ hp.1)
  have hsnd : ContinuousOn (fun p : X × X ↦ f p.2) (s ×ˢ s) :=
    hf.comp continuousOn_snd (fun _ hp ↦ hp.2)
  have hc : IsCompact {p : X × X | p ∈ s ×ˢ s ∧ f p.1 = f p.2} :=
    (hs.prod hs).of_isClosed_subset ((hs.prod hs).isClosed.isClosed_eq hfst hsnd)
      (fun _ hp ↦ hp.1)
  have heq : {p : X × X | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2} =
      {p : X × X | p ∈ s ×ˢ s ∧ f p.1 = f p.2} ∩ {p | r ≤ dist p.1 p.2} := by
    ext p
    constructor
    · rintro ⟨hx, hy, hne, he⟩
      exact ⟨⟨⟨hx, hy⟩, he⟩, hsep p.1 hx p.2 hy hne he⟩
    · rintro ⟨⟨⟨hx, hy⟩, he⟩, hd⟩
      refine ⟨hx, hy, ?_, he⟩
      intro hxy
      change r ≤ dist p.1 p.2 at hd
      rw [hxy, dist_self] at hd
      exact hr.not_ge hd
  rw [heq]
  exact hc.inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))

/-- For a continuous locally injective map on a compact metric source, all
distinct coincident source pairs form a compact set. -/
theorem IsCompact.isCompact_selfPairs_of_locally_injOn
    {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [T2Space Y]
    {s : Set X} (hs : IsCompact s) {f : X → Y} (hf : ContinuousOn f s)
    (hloc : ∀ x ∈ s, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn f (U ∩ s)) :
    IsCompact {p : X × X | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2} := by
  obtain ⟨r, hr, hsep⟩ := hs.exists_pos_self_separation_of_locally_injOn hloc
  exact hs.isCompact_selfPairs_of_separated hf hr hsep

/-- A `C¹` immersion on a compact set has a compact set of distinct
coincident source pairs. The target may be infinite-dimensional. -/
theorem IsCompact.isCompact_selfPairs_of_fderiv_injective
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsCompact s)
    {f : E → F} (hf : ContDiff ℝ 1 f)
    (hinj : ∀ x ∈ s, Function.Injective (fderiv ℝ f x)) :
    IsCompact {p : E × E | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2} := by
  apply hs.isCompact_selfPairs_of_locally_injOn hf.continuous.continuousOn
  intro x hx
  have hstrict : HasStrictFDerivAt f (fderiv ℝ f x) x :=
    hf.contDiffAt.hasStrictFDerivAt one_ne_zero
  obtain ⟨U, hxU, hUinj⟩ := hstrict.exists_injOn_of_injective (hinj x hx)
  obtain ⟨V, hVU, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp hxU
  exact ⟨V, hVopen, hxV, hUinj.mono (inter_subset_left.trans hVU)⟩

/-- An immersion has finitely many distinct coincident source pairs on a compact
set if the derivative of the difference map is injective at every such pair.
No convexity of the source set or finite-dimensionality of the target is needed. -/
theorem IsCompact.finite_selfPairs_of_injective_fderiv_difference
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsCompact s) {f : E → F} (hf : ContDiff ℝ 1 f)
    (hinj : ∀ x ∈ s, Function.Injective (fderiv ℝ f x))
    (hpair : ∀ p : E × E, p.1 ∈ s → p.2 ∈ s → p.1 ≠ p.2 → f p.1 = f p.2 →
      Function.Injective (fderiv ℝ (fun q : E × E ↦ f q.1 - f q.2) p)) :
    {p : E × E | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}.Finite := by
  let D : E × E → F := fun p ↦ f p.1 - f p.2
  have hD : ContDiff ℝ 1 D := (hf.comp contDiff_fst).sub (hf.comp contDiff_snd)
  have hc := hs.isCompact_selfPairs_of_fderiv_injective hf hinj
  have hfin := hc.finite_fiber_of_hasFDerivAt (𝕜 := ℝ) hD.continuous.continuousOn
    (0 : F) (fun p hp _ ↦ ⟨fderiv ℝ D p,
      (hD.differentiable one_ne_zero p).hasFDerivAt,
      hpair p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2⟩)
  apply hfin.subset
  intro p hp
  exact ⟨hp, sub_eq_zero.mpr hp.2.2.2⟩

/-- A finite exceptional source set contains every non-unique fibre of an
immersion whose distinct coincidence pairs have injective difference derivative. -/
theorem IsCompact.exists_finite_exceptionalSet_of_injective_fderiv_difference
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsCompact s) {f : E → F} (hf : ContDiff ℝ 1 f)
    (hinj : ∀ x ∈ s, Function.Injective (fderiv ℝ f x))
    (hpair : ∀ p : E × E, p.1 ∈ s → p.2 ∈ s → p.1 ≠ p.2 → f p.1 = f p.2 →
      Function.Injective (fderiv ℝ (fun q : E × E ↦ f q.1 - f q.2) p)) :
    ∃ t : Set E, t.Finite ∧ t ⊆ s ∧ ∀ x ∈ s \ t, ∀ y ∈ s, f y = f x → y = x := by
  let P := {p : E × E | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}
  have hP : P.Finite := hs.finite_selfPairs_of_injective_fderiv_difference hf hinj hpair
  refine ⟨Prod.fst '' P, hP.image Prod.fst, ?_, ?_⟩
  · rintro x ⟨p, hp, rfl⟩
    exact hp.1
  · intro x hx y hy heq
    by_contra hne
    exact hx.2 ⟨(x, y), ⟨hx.1, hy, Ne.symm hne, heq.symm⟩, rfl⟩
