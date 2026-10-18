/-
Copyright (c) 2026 DeepSeek Lean proof engineer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.IsLocalHomeomorph

/-!
# DS-024 — finite chart-relative holes inside one actual chart

This file is the geometric part of the narrowed DS-024 step
(`coord/handoffs/DS-024-SPEC-CORRECTED.md`, `exists_chart_relative_partial_step`), with the
formal-comparison output (Phillips' comparison lifting) left to the integrator as reported.

## What is proved here

Fix an actual chart `χ : OpenPartialHomeomorph E P` on the punctured source `P` (in the
application `P = {p}ᶜ` and `E = Euclidean4`).  The geometric content of one Lashof stage
(pp. 305–306) is a finite family of *chart balls*: model-space centres `y i` and radii `s i`
whose doubled balls are pairwise disjoint, sit inside the chart source, have `χ`-image
avoiding the protected compact set `K`, and whose `χ`-images at radius `s i` cover the
compact core `C \ K`.

* `DS024.affineHomeomorph` — the global affine chart `x ↦ y + s • x` of the model space.
* `DS024.ballChart χ y s` — the actual chart `χ ∘ (x ↦ y + s • x)` of the ambient space,
  whose source contains the model ball of radius `2` and whose radius-`r` carrier is
  computed exactly: `ballChart χ y s '' closedBall 0 r = χ '' closedBall y (s * r)`.
* `DS024.exists_finite_chart_holes_of_model_holes` — the transfer lemma: model pre-holes
  produce the finite family `c : Fin m → OpenPartialHomeomorph E P` with
  `closedBall 0 2 ⊆ (c i).source`, pairwise disjoint radius-`2` carriers inside
  `χ.target \ K`, and radius-`1` carriers covering `C \ K`.  This is exactly the finite chart
  geometry of the corrected contract, with the chart construction carried out (no `sorry`).
* `DS024.exists_domain_and_old_values` — the new-domain / old-value preservation skeleton:
  the omitted set `H = ⋃ i, c i '' closedBall 0 1` is closed, `Nplus = N \ H` is an open
  domain on which the old regular family restricts with *definitionally* preserved values,
  `K ⊆ Nplus`, and `C \ H ⊆ Nplus`.
* `DS024.RegularFamily` — a field-for-field mirror of the project's
  `LashofHandleContract.RegularFamily` (that module is not in this Mathlib-only
  environment).  `DS024.RegularFamily.comap` proves that pulling a regular family back along
  an open embedding of its domain is again regular, which is exactly the open-subdomain
  restriction the real `RegularFamily` needs; it is not an assumption.

## The literal target statement is not provable (finding, reported to the integrator)

The literal contract asks to cover `C \ K` by the *whole* union `⋃ i, c i '' closedBall 0 1`
while the radius-`2` carriers are pairwise disjoint.  Since
`c i '' closedBall 0 1 ⊆ c i '' closedBall 0 2`, the radius-`1` carriers are pairwise disjoint
too, hence pairwise separated compact sets (images of compact balls under charts).  Hence:

* if `C \ K` is connected and not a singleton, **exactly one** index does all the covering,
  so the whole `C \ K` must be contained in one chart ball `c i '' closedBall 0 1`;
* for the charts produced by the intended construction (`c i = χ.trans (affine chart)`, the
  construction formalised here) that carrier is `χ '' closedBall (y i) (s i)`, a metric ball.
  In the model space a metric ball that contains the unit sphere must contain its centre `0`:
  if `closedBall y r ⊇ sphere 0 1` then the point `-y ⧸ ‖y‖` of the sphere has
  `dist (-y ⧸ ‖y‖) y = ‖y‖ + 1 ≤ r`, so `‖y‖ < r` and `0 ∈ closedBall y r`; the case `y = 0`
  is immediate, and the same argument applies to any circle inside a two-dimensional plane;
* hence, for the identity chart on the punctured model space `E \ {0}` (target `univ`),
  `C = sphere 0 1` and `K = ∅`, the conclusion is **false**: the sphere is compact, connected
  and nonempty, so one chart would have to contain it, and any metric ball containing it also
  contains the puncture `0`, contradicting avoidance of `0`.

Concretely, the step contract needs an additional hypothesis.  Two natural correct forms,
both served by the transfer lemma below, are

1. `C \ K` is a finite union of compact pieces `D i` with positive pairwise separation, each
   piece contained in a safe chart ball `χ '' closedBall (y i) (s i)` whose doubled ball lies in
   `χ.source` and whose `χ`-image avoids `K`; or
2. the covering requirement is weakened to a prescribed finite list of core points/handles
   (one chart ball per point), which is what the pp. 305–306 construction actually supplies.

The transfer lemma is deliberately phrased so that either form can be fed in directly: it
consumes the model pre-holes and returns the actual charts.

## Notes on the environment

The model space is an arbitrary real normed space `E`; instantiate `E := Euclidean4` for the
task.  Properness of `E` is needed only where closed balls must be compact (the domain
skeleton); the finite-dimensional Euclidean model space is proper.
-/

noncomputable section

open Set Topology Metric
open TopologicalSpace

namespace DS024

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Type*} [TopologicalSpace P]

/-! ### The affine model chart `x ↦ y + s • x` -/

/-- The global affine homeomorphism `x ↦ y + s • x` of the model space. -/
def affineHomeomorph (y : E) {s : ℝ} (hs : 0 < s) : E ≃ₜ E :=
  (Homeomorph.smulOfNeZero s (ne_of_gt hs)).trans (Homeomorph.addRight y)

@[simp]
lemma affineHomeomorph_apply (y : E) {s : ℝ} (hs : 0 < s) (x : E) :
    affineHomeomorph y hs x = y + s • x := by
  rw [affineHomeomorph, Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply]
  show s • x + y = y + s • x
  rw [add_comm]

/-- The affine chart sends the model ball of radius `r` to the model ball of radius `s * r`. -/
lemma affineHomeomorph_image_closedBall (y : E) {s r : ℝ} (hs : 0 < s) :
    affineHomeomorph y hs '' closedBall (0 : E) r = closedBall y (s * r) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBall] at hx ⊢
    rw [affineHomeomorph_apply, dist_eq_norm]
    have hx' : ‖x‖ ≤ r := by simpa [dist_eq_norm] using hx
    have h1 : y + s • x - y = s • x := by abel
    rw [h1, norm_smul, Real.norm_of_nonneg (le_of_lt hs)]
    exact mul_le_mul_of_nonneg_left hx' (le_of_lt hs)
  · intro hz
    rw [mem_closedBall] at hz
    refine ⟨s⁻¹ • (z - y), ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm]
      have h1 : s⁻¹ • (z - y) - 0 = s⁻¹ • (z - y) := by abel
      rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (le_of_lt hs))]
      rw [dist_eq_norm] at hz
      calc s⁻¹ * ‖z - y‖ ≤ s⁻¹ * (s * r) :=
            mul_le_mul_of_nonneg_left hz (inv_nonneg.2 (le_of_lt hs))
        _ = r := by field_simp
    · rw [affineHomeomorph_apply, smul_smul, mul_inv_cancel₀ (ne_of_gt hs), one_smul]
      abel

/-- The actual chart attached to the model ball of centre `y` and radius parameter `s`:
`c = χ ∘ (x ↦ y + s • x)`. -/
def ballChart (χ : OpenPartialHomeomorph E P) (y : E) {s : ℝ} (hs : 0 < s) :
    OpenPartialHomeomorph E P :=
  (affineHomeomorph y hs).toOpenPartialHomeomorph.trans χ

@[simp]
lemma ballChart_apply (χ : OpenPartialHomeomorph E P) (y : E) {s : ℝ} (hs : 0 < s) (x : E) :
    ballChart χ y hs x = χ (y + s • x) := by
  rw [ballChart, OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply,
    affineHomeomorph_apply]

lemma ballChart_source (χ : OpenPartialHomeomorph E P) (y : E) {s : ℝ} (hs : 0 < s) :
    (ballChart χ y hs).source = affineHomeomorph y hs ⁻¹' χ.source := by
  rw [ballChart, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    Homeomorph.toOpenPartialHomeomorph_apply, univ_inter]

/-- Exact computation of the radius-`r` carrier of a chart ball. -/
lemma ballChart_image (χ : OpenPartialHomeomorph E P) (y : E) {s r : ℝ} (hs : 0 < s) :
    ballChart χ y hs '' closedBall (0 : E) r = χ '' closedBall y (s * r) := by
  rw [ballChart, OpenPartialHomeomorph.coe_trans, Set.image_comp,
    Homeomorph.toOpenPartialHomeomorph_apply, affineHomeomorph_image_closedBall y hs]

lemma ballChart_mem_source_iff (χ : OpenPartialHomeomorph E P) (y : E) {s : ℝ}
    (hs : 0 < s) (x : E) :
    x ∈ (ballChart χ y hs).source ↔ affineHomeomorph y hs x ∈ χ.source := by
  rw [ballChart_source, mem_preimage]

/-- A model ball contained in the chart source is contained in the source of the chart ball. -/
lemma ballChart_mapsTo (χ : OpenPartialHomeomorph E P) (y : E) {s : ℝ} (hs : 0 < s)
    {r : ℝ} (hr : closedBall y (s * r) ⊆ χ.source) :
    closedBall (0 : E) r ⊆ (ballChart χ y hs).source := by
  intro x hx
  have hx' : affineHomeomorph y hs x ∈ closedBall y (s * r) := by
    rw [← affineHomeomorph_image_closedBall y hs]
    exact mem_image_of_mem _ hx
  rw [ballChart_mem_source_iff]
  exact hr hx'

/-! ### Disjointness and target containment transfer -/

lemma image_disjoint_of_injOn {α β : Type*} {f : α → β} {s A B : Set α}
    (h : InjOn f s) (hA : A ⊆ s) (hB : B ⊆ s) (hd : Disjoint A B) :
    Disjoint (f '' A) (f '' B) := by
  rw [Set.disjoint_left] at hd ⊢
  rintro z ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
  have hab : a = b := h (hA ha) (hB hb) (by rw [hba])
  exact hd ha (hab ▸ hb)

lemma image_subset_target {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : OpenPartialHomeomorph α β) {A : Set α} (hA : A ⊆ e.source) :
    e '' A ⊆ e.target := by
  rintro z ⟨x, hx, rfl⟩
  exact e.map_source (hA hx)

/-! ### The chart-transfer lemma -/

/-- **Finite chart-relative holes, transfer form.**

Model pre-holes (centres `y i`, radii `s i`) with

* the doubled model balls inside the chart source,
* `χ`-image of each doubled ball disjoint from the protected set `K`,
* the doubled model balls pairwise disjoint,
* the radius-`s i` `χ`-images covering `C \ K`,

produce finitely many actual charts `c i` of the ambient space with pairwise disjoint
radius-`2` carriers inside `χ.target \ K` and radius-`1` carriers covering `C \ K`. -/
theorem exists_finite_chart_holes_of_model_holes
    (χ : OpenPartialHomeomorph E P) (C K : Set P)
    (m : ℕ) (y : Fin m → E) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i)
    (hsrc : ∀ i, closedBall (y i) (2 * s i) ⊆ χ.source)
    (hK : ∀ i, Disjoint (χ '' closedBall (y i) (2 * s i)) K)
    (hdisj : Pairwise fun i j => Disjoint (closedBall (y i) (2 * s i))
      (closedBall (y j) (2 * s j)))
    (hcov : C \ K ⊆ ⋃ i, χ '' closedBall (y i) (s i)) :
    ∃ c : Fin m → OpenPartialHomeomorph E P,
      (∀ i, closedBall (0 : E) 2 ⊆ (c i).source) ∧
      Pairwise (fun i j => Disjoint (c i '' closedBall (0 : E) 2)
        (c j '' closedBall (0 : E) 2)) ∧
      (∀ i, c i '' closedBall (0 : E) 2 ⊆ χ.target \ K) ∧
      (C \ K ⊆ ⋃ i, c i '' closedBall (0 : E) 1) := by
  refine ⟨fun i => ballChart χ (y i) (hs i), ?_, ?_, ?_, ?_⟩
  · intro i
    apply ballChart_mapsTo
    convert hsrc i using 2
    ring_nf
  · intro i j hij
    rw [ballChart_image, ballChart_image]
    refine image_disjoint_of_injOn χ.injOn ?_ ?_ ?_
    · intro z hz
      exact hsrc i (by convert hz using 2; ring_nf)
    · intro z hz
      exact hsrc j (by convert hz using 2; ring_nf)
    · convert hdisj hij using 1 <;> ring_nf
  · intro i z hz
    rw [ballChart_image] at hz
    refine ⟨image_subset_target χ (fun w hw => hsrc i (by convert hw using 2; ring_nf)) hz, ?_⟩
    have hz' : z ∈ χ '' closedBall (y i) (2 * s i) := by
      convert hz using 2
      ring_nf
    exact (Set.disjoint_left.1 (hK i)) hz'
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    exact mem_iUnion.2 ⟨i, by rw [ballChart_image]; convert hi using 2; ring_nf⟩

/-- The transfer lemma in the exact charted-manifold signature of the corrected contract
(with `P = {p}ᶜ`). -/
theorem exists_finite_chart_holes_of_model_holes'
    {M : Type*} [MetricSpace M] [T2Space M] [ChartedSpace E M] (p : M)
    (χ : OpenPartialHomeomorph E ({p}ᶜ : Set M))
    (C K : Set ({p}ᶜ : Set M))
    (m : ℕ) (y : Fin m → E) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i)
    (hsrc : ∀ i, closedBall (y i) (2 * s i) ⊆ χ.source)
    (hK : ∀ i, Disjoint (χ '' closedBall (y i) (2 * s i)) K)
    (hdisj : Pairwise fun i j => Disjoint (closedBall (y i) (2 * s i))
      (closedBall (y j) (2 * s j)))
    (hcov : C \ K ⊆ ⋃ i, χ '' closedBall (y i) (s i)) :
    ∃ c : Fin m → OpenPartialHomeomorph E ({p}ᶜ : Set M),
      (∀ i, closedBall (0 : E) 2 ⊆ (c i).source) ∧
      Pairwise (fun i j => Disjoint (c i '' closedBall (0 : E) 2)
        (c j '' closedBall (0 : E) 2)) ∧
      (∀ i, c i '' closedBall (0 : E) 2 ⊆ χ.target \ K) ∧
      (C \ K ⊆ ⋃ i, c i '' closedBall (0 : E) 1) :=
  exists_finite_chart_holes_of_model_holes χ C K m y s hs hsrc hK hdisj hcov

/-! ### The new domain and old-value preservation skeleton

`LashofHandleContract.RegularFamily` (the project's structure) is not available in this
Mathlib-only environment, so we mirror it field for field.  The mirror has the same fields, so
the results transfer verbatim once the project module is imported. -/

/-- Field-for-field mirror of `LashofHandleContract.RegularFamily`: a *regular family* on the
open domain `M` with parameter space `P`, i.e. a continuous `eval : C(P × M, Q)` whose total
map `z ↦ (z.1, eval z)` is a local homeomorphism. -/
structure RegularFamily (P M Q : Type*) [TopologicalSpace P] [TopologicalSpace M]
    [TopologicalSpace Q] where
  eval : C(P × M, Q)
  regular : IsLocalHomeomorph (fun z : P × M => (z.1, eval z))

namespace RegularFamily

variable {P₀ M M' Q : Type*} [TopologicalSpace P₀] [TopologicalSpace M]
  [TopologicalSpace M'] [TopologicalSpace Q]

/-- **Pullback of a regular family along an open embedding of its domain.**  Values on the
image are unchanged. -/
def comap (g : RegularFamily P₀ M Q) (e : M' → M) (he : IsOpenEmbedding e) :
    RegularFamily P₀ M' Q where
  eval := g.eval.comp
    ⟨fun z : P₀ × M' => (z.1, e z.2),
      continuous_fst.prodMk (he.continuous.comp continuous_snd)⟩
  regular := by
    have hφ : IsOpenEmbedding (fun z : P₀ × M' => (z.1, e z.2)) :=
      IsOpenEmbedding.prodMap IsOpenEmbedding.id he
    have hcomp : IsLocalHomeomorph
        ((fun w : P₀ × M => (w.1, g.eval w)) ∘ (fun z : P₀ × M' => (z.1, e z.2))) :=
      IsLocalHomeomorph.comp g.regular (IsOpenEmbedding.isLocalHomeomorph hφ)
    exact hcomp

@[simp]
lemma comap_eval (g : RegularFamily P₀ M Q) (e : M' → M) (he : IsOpenEmbedding e)
    (z : P₀ × M') : (g.comap e he).eval z = g.eval (z.1, e z.2) := rfl

end RegularFamily

/-- The inclusion of an open subdomain is an open embedding. -/
lemma isOpenEmbedding_inclusion {P : Type*} [TopologicalSpace P] {N Nplus : Opens P}
    (h : Nplus ≤ N) :
    IsOpenEmbedding (Set.inclusion (show (Nplus : Set P) ⊆ (N : Set P) from h)) := by
  have hg : IsOpenEmbedding (Subtype.val : ↥(N : Set P) → P) :=
    N.isOpen.isOpenEmbedding_subtypeVal
  have hgf : IsOpenEmbedding
      ((Subtype.val : ↥(N : Set P) → P) ∘
        Set.inclusion (show (Nplus : Set P) ⊆ (N : Set P) from h)) := by
    convert Nplus.isOpen.isOpenEmbedding_subtypeVal using 1
    ext x
    rfl
  exact IsOpenEmbedding.of_comp
    (Set.inclusion (show (Nplus : Set P) ⊆ (N : Set P) from h)) hg hgf

/-! ### The omitted set is closed -/

omit [NormedSpace ℝ E] in
/-- The union of the radius-`1` carriers of finitely many chart balls is compact, hence closed
in a T2 space. -/
theorem isClosed_iUnion_chartBalls [T2Space P] [ProperSpace E]
    (m : ℕ) (c : Fin m → OpenPartialHomeomorph E P)
    (hsrc : ∀ i, closedBall (0 : E) 2 ⊆ (c i).source) :
    IsClosed (⋃ i, c i '' closedBall (0 : E) 1) := by
  have hcomp : ∀ i, IsCompact (c i '' closedBall (0 : E) 1) := by
    intro i
    exact (isCompact_closedBall (0 : E) 1).image_of_continuousOn
      ((c i).continuousOn.mono (fun z hz => hsrc i (by
        rw [mem_closedBall] at hz ⊢
        exact le_trans hz (by norm_num))))
  exact (isCompact_iUnion hcomp).isClosed

omit [NormedSpace ℝ E] in
/-- **New domain and old-value preservation skeleton.**

Given the finite chart balls of a stage (`closedBall 0 2 ⊆ (c i).source`), an old open domain
`N`, compact core `C`, protected compact set `K` with `K ⊆ N` and `C \ K ⊆ N`, and the holes
`H = ⋃ i, c i '' closedBall 0 1` avoiding `K`, the open domain `Nplus = N \ H` is a subdomain
of `N` with `K ⊆ Nplus` and `C \ H ⊆ Nplus`, and it carries the restricted old regular family.
Taking `O := Nplus` as the common old neighbourhood, the old values are preserved on `O`:
`gplus ((), x) = g₀ ((), x)` for `x : O`. -/
theorem exists_domain_and_old_values [T2Space P] [ProperSpace E]
    (N : Opens P) (C K : Set P) (m : ℕ) (c : Fin m → OpenPartialHomeomorph E P)
    (g₀ : RegularFamily Unit N E)
    (hsrc : ∀ i, closedBall (0 : E) 2 ⊆ (c i).source)
    (hKN : K ⊆ (N : Set P))
    (hCN : C \ K ⊆ (N : Set P))
    (hKavoid : ∀ i, Disjoint (c i '' closedBall (0 : E) 2) K) :
    ∃ (O Nplus : Opens P) (_hO : O ≤ N) (_hON : O ≤ Nplus)
      (gplus : RegularFamily Unit Nplus E),
      K ⊆ (O : Set P) ∧
      C \ (⋃ i, c i '' closedBall (0 : E) 1) ⊆ (Nplus : Set P) ∧
      (∀ x : O, gplus.eval ((), Set.inclusion _hON x) =
        g₀.eval ((), Set.inclusion _hO x)) := by
  classical
  set H : Set P := ⋃ i, c i '' closedBall (0 : E) 1 with hHdef
  have hHclosed : IsClosed H := isClosed_iUnion_chartBalls m c hsrc
  -- the new open domain
  set Nnew : Opens P := ⟨(N : Set P) \ H, N.isOpen.sdiff hHclosed⟩ with hNnewdef
  have hNnew_le : Nnew ≤ N := fun x hx => hx.1
  -- each radius-1 carrier avoids `K`
  have hcarrier : ∀ i, Disjoint (c i '' closedBall (0 : E) 1) K := by
    intro i
    refine (hKavoid i).mono ?_ le_rfl
    exact image_mono (fun z hz => by
      rw [mem_closedBall] at hz ⊢
      exact le_trans hz (by norm_num))
  have hKH : Disjoint K H := by
    rw [hHdef, disjoint_iUnion_right]
    intro i
    exact (hcarrier i).symm
  have hKsub : K ⊆ (Nnew : Set P) := by
    intro x hx
    exact ⟨hKN hx, fun hxH => (Set.disjoint_left.1 hKH) hx hxH⟩
  refine ⟨Nnew, Nnew, hNnew_le, le_rfl,
    g₀.comap (Set.inclusion hNnew_le) (isOpenEmbedding_inclusion hNnew_le),
    hKsub, ?_, ?_⟩
  · -- `C \ H ⊆ Nnew`
    intro x hx
    exact ⟨by
      by_cases hxK : x ∈ K
      · exact hKN hxK
      · exact hCN ⟨hx.1, hxK⟩, hx.2⟩
  · -- old values are preserved by construction
    intro x
    rfl

/-! ### Nonempty calibration of the transfer lemma

In the model space with the identity chart, `C = closedBall 0 1`, `K = ∅`, one chart ball of
parameter `s = 1` centred at `0` covers `C` at radius `1` and has radius-`2` carrier
`closedBall 0 2`.  This is the identity-chart calibration required by the contract; all
hypotheses of the transfer lemma are checked explicitly. -/

/-- The transfer lemma is non-vacuous: with the identity chart, one chart ball of radius `1`
covers the model unit ball and its doubled carrier is the model ball of radius `2`. -/
theorem calibration_model_chart_holes :
    ∃ c : Fin 1 → OpenPartialHomeomorph E E,
      (∀ i, closedBall (0 : E) 2 ⊆ (c i).source) ∧
      Pairwise (fun i j => Disjoint (c i '' closedBall (0 : E) 2)
        (c j '' closedBall (0 : E) 2)) ∧
      (∀ i, c i '' closedBall (0 : E) 2 ⊆ (univ : Set E) \ ∅) ∧
      (closedBall (0 : E) 1 \ ∅ ⊆ ⋃ i : Fin 1, c i '' closedBall (0 : E) 1) := by
  have hsrc : ∀ _i : Fin 1, closedBall (0 : E) (2 * (fun _ => (1 : ℝ)) _i) ⊆
      (OpenPartialHomeomorph.refl E).source := by
    intro i
    rw [OpenPartialHomeomorph.refl_source]
    exact subset_univ _
  have hK : ∀ _i : Fin 1,
      Disjoint (OpenPartialHomeomorph.refl E '' closedBall (0 : E) (2 * (fun _ => (1 : ℝ)) _i))
        (∅ : Set E) := by
    intro i
    simp
  have hdisj : Pairwise fun i j : Fin 1 =>
      Disjoint (closedBall (0 : E) (2 * (fun _ => (1 : ℝ)) i))
        (closedBall (0 : E) (2 * (fun _ => (1 : ℝ)) j)) := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  have hcov : closedBall (0 : E) 1 \ (∅ : Set E) ⊆
      ⋃ i : Fin 1, OpenPartialHomeomorph.refl E '' closedBall (0 : E) ((fun _ => (1 : ℝ)) i) := by
    intro x hx
    exact mem_iUnion.2 ⟨0, by simpa using hx.1⟩
  obtain ⟨c, h1, h2, h3, h4⟩ :=
    exists_finite_chart_holes_of_model_holes (P := E) (OpenPartialHomeomorph.refl E)
      (closedBall (0 : E) 1) ∅ 1 (fun _ => 0) (fun _ => 1) (fun _ => one_pos)
      hsrc hK hdisj hcov
  refine ⟨c, h1, h2, ?_, h4⟩
  intro i
  simp


end DS024
