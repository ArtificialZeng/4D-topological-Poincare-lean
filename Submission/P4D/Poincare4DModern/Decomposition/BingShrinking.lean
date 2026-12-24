import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Decomposition.USC
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Compact

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Decomposition

/-!
# The Bing Shrinking Criterion

This module formalizes Chapter 4 of Behrens–Kalmár–Kim–Powell–Ray (2021), *The Disc Embedding
Theorem* (Theorem 4.1 via Edwards's Baire Category Theorem proof in `C(X, Y)`, Theorem 4.18,
Remark 4.19) and Proposition 2.6 of Meier–Orson–Ray (2023) on compositions of maps approximable by
homeomorphisms.
-/

/-- A continuous map `f : C(X, Y)` between metric spaces is *approximable by homeomorphisms rel `A`*
if for every `ε > 0`, there is a homeomorphism `h : X ≃ₜ Y` agreeing with `f` on `A` and uniformly
within `ε` of `f`. -/
def ApproximableByHomeomorphsRel {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : C(X, Y)) (A : Set X) : Prop :=
  ∀ ε > 0, ∃ h : X ≃ₜ Y, (∀ x ∈ A, h x = f x) ∧ ∀ x, dist (h x) (f x) < ε

/-- A continuous map `f : C(X, Y)` between metric spaces is *shrinkable rel `A`* if for every
`ε > 0`, there is a self-homeomorphism `h : X ≃ₜ X` fixing `A` pointwise, moving images under `f`
by less than `ε`, and shrinking every point-preimage `f ⁻¹' {y}` to diameter `< ε`. -/
def IsShrinkableRel {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : C(X, Y)) (A : Set X) : Prop :=
  ∀ ε > 0, ∃ h : X ≃ₜ X,
    (∀ x ∈ A, h x = x) ∧
    (∀ x, dist (f x) (f (h x)) < ε) ∧
    (∀ y : Y, Metric.diam (h '' (f ⁻¹' {y})) < ε)

/-- MOR Proposition 2.6: a composition of maps approximable by homeomorphisms is approximable by
homeomorphisms. -/
theorem ApproximableByHomeomorphsRel.comp
    {X Y Z : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    [MetricSpace Z] [CompactSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} {A : Set X}
    (hf : ApproximableByHomeomorphsRel f A)
    (hg : ApproximableByHomeomorphsRel g (f '' A)) :
    ApproximableByHomeomorphsRel (g.comp f) A := by
  intro ε hε
  obtain ⟨h₂, hh₂A, hh₂dist⟩ := hg (ε / 2) (half_pos hε)
  have hh₂_uc : UniformContinuous h₂ :=
    CompactSpace.uniformContinuous_of_continuous h₂.continuous
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hh₂_uc (ε / 2) (half_pos hε)
  obtain ⟨h₁, hh₁A, hh₁dist⟩ := hf δ hδ
  refine ⟨h₁.trans h₂, ?_, ?_⟩
  · intro x hxA
    change h₂ (h₁ x) = g (f x)
    rw [hh₁A x hxA, hh₂A (f x) ⟨x, hxA, rfl⟩]
  · intro x
    change dist (h₂ (h₁ x)) (g (f x)) < ε
    calc
      dist (h₂ (h₁ x)) (g (f x))
        ≤ dist (h₂ (h₁ x)) (h₂ (f x)) + dist (h₂ (f x)) (g (f x)) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hδ_uc (hh₁dist x)) (hh₂dist (f x))
      _ = ε := add_halves ε

/-- BKKPR Remark 4.19: for compact `X, Y`, being approximable by homeomorphisms is independent of
the choice of compatible metric on the codomain `Y`. -/
theorem ApproximableByHomeomorphsRel.change_metric_codomain
    {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [tY : TopologicalSpace Y] [CompactSpace Y]
    (m₁ m₂ : MetricSpace Y)
    (hm₁ : m₁.toUniformSpace.toTopologicalSpace = tY)
    (hm₂ : m₂.toUniformSpace.toTopologicalSpace = tY)
    (f : C(X, Y)) (A : Set X) :
    @ApproximableByHomeomorphsRel X Y _ (m₁.replaceTopology hm₁.symm) f A ↔
    @ApproximableByHomeomorphsRel X Y _ (m₂.replaceTopology hm₂.symm) f A := by
  have helper : ∀ (ma mb : MetricSpace Y)
      (hma : ma.toUniformSpace.toTopologicalSpace = tY)
      (hmb : mb.toUniformSpace.toTopologicalSpace = tY),
      @ApproximableByHomeomorphsRel X Y _ (ma.replaceTopology hma.symm) f A →
      @ApproximableByHomeomorphsRel X Y _ (mb.replaceTopology hmb.symm) f A := by
    intro ma mb hma hmb h ε hε
    let ma' := ma.replaceTopology hma.symm
    let mb' := mb.replaceTopology hmb.symm
    have hid : @UniformContinuous Y Y ma'.toUniformSpace mb'.toUniformSpace id :=
      @CompactSpace.uniformContinuous_of_continuous Y Y ma'.toUniformSpace mb'.toUniformSpace
        inferInstance id continuous_id
    obtain ⟨δ, hδ, hδ_uc⟩ :=
      (@Metric.uniformContinuous_iff Y Y ma'.toPseudoMetricSpace mb'.toPseudoMetricSpace id).mp
        hid ε hε
    obtain ⟨φ, hφA, hφdist⟩ := h δ hδ
    exact ⟨φ, hφA, fun x => hδ_uc (hφdist x)⟩
  exact ⟨helper m₁ m₂ hm₁ hm₂, helper m₂ m₁ hm₂ hm₁⟩

/-- Easy direction of the Bing Shrinking Criterion (BKKPR Theorem 4.1, `⇒`): every map approximable
by homeomorphisms rel `A` is shrinkable rel `A`. -/
theorem isShrinkableRel_of_approximableByHomeomorphsRel
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {f : C(X, Y)} {A : Set X}
    (happrox : ApproximableByHomeomorphsRel f A) :
    IsShrinkableRel f A := by
  intro ε hε
  obtain ⟨h₁, hh₁A, hh₁dist⟩ := happrox (ε / 2) (half_pos hε)
  have hh₁symm_uc : UniformContinuous h₁.symm :=
    CompactSpace.uniformContinuous_of_continuous h₁.symm.continuous
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hh₁symm_uc (ε / 2) (half_pos hε)
  let η : ℝ := min (ε / 2) (δ / 2)
  have hη : 0 < η := lt_min (half_pos hε) (half_pos hδ)
  obtain ⟨h₂, hh₂A, hh₂dist⟩ := happrox η hη
  refine ⟨h₂.trans h₁.symm, ?_, ?_, ?_⟩
  · intro x hxA
    change h₁.symm (h₂ x) = x
    rw [hh₂A x hxA, ← hh₁A x hxA, h₁.symm_apply_apply]
  · intro x
    change dist (f x) (f (h₁.symm (h₂ x))) < ε
    have h₁_apply : h₁ (h₁.symm (h₂ x)) = h₂ x := h₁.apply_symm_apply (h₂ x)
    have hstep1 : dist (f x) (h₂ x) < ε / 2 := by
      rw [dist_comm]
      exact lt_of_lt_of_le (hh₂dist x) (min_le_left _ _)
    have hstep2 : dist (h₂ x) (f (h₁.symm (h₂ x))) < ε / 2 := by
      simpa [h₁_apply] using hh₁dist (h₁.symm (h₂ x))
    calc
      dist (f x) (f (h₁.symm (h₂ x)))
        ≤ dist (f x) (h₂ x) + dist (h₂ x) (f (h₁.symm (h₂ x))) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hstep1 hstep2
      _ = ε := add_halves ε
  · intro y
    have hdiam_le : Metric.diam ((h₂.trans h₁.symm) '' (f ⁻¹' {y})) ≤ ε / 2 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      have hfx₁ : f x₁ = y := hx₁
      have hfx₂ : f x₂ = y := hx₂
      have hdist_h₂ : dist (h₂ x₁) (h₂ x₂) < δ := by
        have h1 : dist (h₂ x₁) (f x₁) < δ / 2 := lt_of_lt_of_le (hh₂dist x₁) (min_le_right _ _)
        have h2 : dist (f x₂) (h₂ x₂) < δ / 2 := by
          rw [dist_comm]
          exact lt_of_lt_of_le (hh₂dist x₂) (min_le_right _ _)
        calc
          dist (h₂ x₁) (h₂ x₂)
            ≤ dist (h₂ x₁) (f x₁) + dist (f x₁) (h₂ x₂) := dist_triangle _ _ _
          _ = dist (h₂ x₁) (f x₁) + dist (f x₂) (h₂ x₂) := by rw [hfx₁, hfx₂]
          _ < δ / 2 + δ / 2 := add_lt_add h1 h2
          _ = δ := add_halves δ
      exact le_of_lt (hδ_uc hdist_h₂)
    exact lt_of_le_of_lt hdiam_le (half_lt_self hε)

private lemma isCompact_diam_lt_iff {X : Type*} [PseudoMetricSpace X]
    {s : Set X} (hs : IsCompact s) {r : ℝ} (hr : 0 < r) :
    Metric.diam s < r ↔ ∀ x ∈ s, ∀ y ∈ s, dist x y < r := by
  constructor
  · intro h x hx y hy
    exact lt_of_le_of_lt (Metric.dist_le_diam_of_mem hs.isBounded hx hy) h
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa [Metric.diam_empty] using hr
    · obtain ⟨p, hp, hmax⟩ := (hs.prod hs).exists_isMaxOn (hne.prod hne) continuous_dist.continuousOn
      have hle : Metric.diam s ≤ dist p.1 p.2 :=
        Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy =>
          hmax (show (x, y) ∈ s ×ˢ s from ⟨hx, hy⟩)
      exact lt_of_le_of_lt hle (h p.1 hp.1 p.2 hp.2)

/-- Hard direction of the Bing Shrinking Criterion (BKKPR Theorem 4.1, `⇐`, via Edwards's Baire
Category Theorem proof in `C(X, Y)`): every surjective shrinkable map rel `A` between compact
metric spaces is approximable by homeomorphisms rel `A`. -/
theorem ApproximableByHomeomorphsRel.of_isShrinkableRel
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {f : C(X, Y)} (hf : Function.Surjective f) {A : Set X}
    (hshrink : IsShrinkableRel f A) :
    ApproximableByHomeomorphsRel f A := by
  let S : Set C(X, Y) :=
    {g : C(X, Y) | ∃ h : X ≃ₜ X, (∀ x ∈ A, h x = x) ∧ ∀ x, g x = f (h x)}
  let M : Set C(X, Y) := closure S
  have hf_mem_S : f ∈ S := ⟨Homeomorph.refl X, fun _ _ => rfl, fun _ => rfl⟩
  have hf_mem_M : f ∈ M := subset_closure hf_mem_S
  -- Every map in `M` agrees with `f` on `A`.
  have hM_rel : ∀ g ∈ M, ∀ x ∈ A, g x = f x := by
    intro g hg x hxA
    have heval : Continuous (fun k : C(X, Y) => k x) := by
      rw [Metric.continuous_iff]
      intro k ε hε
      exact ⟨ε, hε, fun k' hk' => lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) hk'⟩
    have hclosed : IsClosed {k : C(X, Y) | k x = f x} :=
      isClosed_singleton.preimage heval
    have hsub : S ⊆ {k : C(X, Y) | k x = f x} := by
      rintro k ⟨h, hhA, hk⟩
      show k x = f x
      rw [hk x, hhA x hxA]
    exact closure_minimal hsub hclosed hg
  -- Every map in `M` is surjective (range is compact hence closed, and meets every ball).
  have hM_surj : ∀ g ∈ M, Function.Surjective g := by
    intro g hg y
    have hrange_closed : IsClosed (Set.range g) := (isCompact_range g.continuous).isClosed
    suffices hy : y ∈ closure (Set.range g) by
      rwa [hrange_closed.closure_eq] at hy
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨g₀, hg₀S, hg_dist⟩ := Metric.mem_closure_iff.mp hg δ hδ
    rcases hg₀S with ⟨h, -, hg₀_eq⟩
    obtain ⟨x₀, hx₀⟩ := hf y
    let x : X := h.symm x₀
    refine ⟨g x, ⟨x, rfl⟩, ?_⟩
    have hg₀x : g₀ x = y := by
      rw [hg₀_eq x, h.apply_symm_apply x₀, hx₀]
    rw [← hg₀x, dist_comm]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) hg_dist
  -- Open sets `V r` in `C(X, Y)` of maps whose point-preimages all have diameter `< r`.
  let V : ℝ → Set C(X, Y) := fun r => {g : C(X, Y) | ∀ y : Y, Metric.diam (g ⁻¹' {y}) < r}
  have hV_open : ∀ r : ℝ, 0 < r → IsOpen (V r) := by
    intro r hr
    rw [Metric.isOpen_iff]
    intro g hg
    let K : Set (X × X) := {p : X × X | r ≤ dist p.1 p.2}
    have hK_compact : IsCompact K := (isClosed_Ici.preimage continuous_dist).isCompact
    rcases K.eq_empty_or_nonempty with hKempty | hKne
    · refine ⟨1, one_pos, fun g' _ y => ?_⟩
      have hfib : IsCompact (g' ⁻¹' {y}) := (isClosed_singleton.preimage g'.continuous).isCompact
      rw [isCompact_diam_lt_iff hfib hr]
      intro x₁ _ x₂ _
      by_contra hge
      push Not at hge
      have hmem : (x₁, x₂) ∈ K := hge
      rw [hKempty] at hmem
      exact hmem
    · let φ : X × X → ℝ := fun p => dist (g p.1) (g p.2)
      have hφ_cont : Continuous φ :=
        (g.continuous.comp continuous_fst).dist (g.continuous.comp continuous_snd)
      obtain ⟨p₀, hp₀K, hmin⟩ := hK_compact.exists_isMinOn hKne hφ_cont.continuousOn
      have hφ_pos : 0 < φ p₀ := by
        change 0 < dist (g p₀.1) (g p₀.2)
        rw [dist_pos]
        intro heq
        have hfib : IsCompact (g ⁻¹' {g p₀.1}) :=
          (isClosed_singleton.preimage g.continuous).isCompact
        have hdist_lt : dist p₀.1 p₀.2 < r :=
          (isCompact_diam_lt_iff hfib hr).mp (hg (g p₀.1)) p₀.1 rfl p₀.2 heq.symm
        exact not_lt_of_ge hp₀K hdist_lt
      refine ⟨φ p₀ / 2, half_pos hφ_pos, fun g' hg' y => ?_⟩
      have hdist_g'g : dist g' g < φ p₀ / 2 := Metric.mem_ball.mp hg'
      have hfib : IsCompact (g' ⁻¹' {y}) := (isClosed_singleton.preimage g'.continuous).isCompact
      rw [isCompact_diam_lt_iff hfib hr]
      intro x₁ hx₁ x₂ hx₂
      by_contra hge
      push Not at hge
      have hle : φ p₀ ≤ dist (g x₁) (g x₂) := hmin (show (x₁, x₂) ∈ K from hge)
      have h1 : dist (g x₁) (g' x₁) < φ p₀ / 2 := by
        rw [dist_comm]
        exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x₁) hdist_g'g
      have h2 : dist (g' x₂) (g x₂) < φ p₀ / 2 :=
        lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x₂) hdist_g'g
      have hy : g' x₁ = g' x₂ := hx₁.trans hx₂.symm
      have htri : dist (g x₁) (g x₂) < φ p₀ := by
        calc
          dist (g x₁) (g x₂)
            ≤ dist (g x₁) (g' x₁) + dist (g' x₁) (g x₂) := dist_triangle _ _ _
          _ = dist (g x₁) (g' x₁) + dist (g' x₂) (g x₂) := by rw [hy]
          _ < φ p₀ / 2 + φ p₀ / 2 := add_lt_add h1 h2
          _ = φ p₀ := add_halves _
      linarith
  -- Restricted sets `U n ⊆ M` for diameter `< 1 / (n + 1)`.
  let U : ℕ → Set M := fun n => ((↑) : M → C(X, Y)) ⁻¹' V (1 / ((n : ℝ) + 1))
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n =>
    (hV_open _ (by positivity)).preimage continuous_subtype_val
  -- Each `U n` is dense in `M` by composing elements of `S` with shrinking homeomorphisms.
  have hU_dense : ∀ n : ℕ, Dense (U n) := by
    intro n g
    rw [Metric.mem_closure_iff]
    intro ε hε
    let r : ℝ := 1 / ((n : ℝ) + 1)
    have hr : 0 < r := by positivity
    obtain ⟨g₀, hg₀S, hg_g₀⟩ := Metric.mem_closure_iff.mp g.2 (ε / 2) (half_pos hε)
    rcases hg₀S with ⟨h₀, hh₀A, hg₀_eq⟩
    have hh₀symm_uc : UniformContinuous h₀.symm :=
      CompactSpace.uniformContinuous_of_continuous h₀.symm.continuous
    obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuous_iff.mp hh₀symm_uc (r / 2) (half_pos hr)
    let δ : ℝ := min (ε / 2) δ₁
    have hδ : 0 < δ := lt_min (half_pos hε) hδ₁
    obtain ⟨h, hhA, hh_track, hh_diam⟩ := hshrink δ hδ
    let k : X ≃ₜ X := h₀.trans h.symm
    let g' : C(X, Y) := f.comp ⟨k, k.continuous⟩
    have hg'_mem_S : g' ∈ S := by
      refine ⟨k, ?_, fun _ => rfl⟩
      intro x hxA
      change h.symm (h₀ x) = x
      rw [hh₀A x hxA]
      exact (h.symm_apply_eq).mpr (hhA x hxA).symm
    have hg'_mem_M : g' ∈ M := subset_closure hg'_mem_S
    have hg'_in_V : g' ∈ V r := by
      intro y
      have hdiam_le : Metric.diam (g' ⁻¹' {y}) ≤ r / 2 := by
        refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
        intro x₁ hx₁ x₂ hx₂
        have hx₁' : h₀ x₁ ∈ h '' (f ⁻¹' {y}) :=
          ⟨h.symm (h₀ x₁), hx₁, h.apply_symm_apply (h₀ x₁)⟩
        have hx₂' : h₀ x₂ ∈ h '' (f ⁻¹' {y}) :=
          ⟨h.symm (h₀ x₂), hx₂, h.apply_symm_apply (h₀ x₂)⟩
        have hbd : Bornology.IsBounded (h '' (f ⁻¹' {y})) :=
          ((isClosed_singleton.preimage f.continuous).isCompact.image h.continuous).isBounded
        have hdist_h₀ : dist (h₀ x₁) (h₀ x₂) < δ₁ := by
          have hle := Metric.dist_le_diam_of_mem hbd hx₁' hx₂'
          exact lt_of_le_of_lt hle (lt_of_lt_of_le (hh_diam y) (min_le_right _ _))
        have hdist_x := hδ₁_uc hdist_h₀
        simpa [Homeomorph.symm_apply_apply] using le_of_lt hdist_x
      exact lt_of_le_of_lt hdiam_le (half_lt_self hr)
    have hg'_g₀ : dist g₀ g' < ε / 2 := by
      rw [ContinuousMap.dist_lt_iff (half_pos hε)]
      intro x
      let z : X := h.symm (h₀ x)
      have hz : h z = h₀ x := h.apply_symm_apply (h₀ x)
      have hg'x : g' x = f z := rfl
      rw [hg₀_eq x, hg'x, ← hz, dist_comm]
      exact lt_of_lt_of_le (hh_track z) (min_le_left _ _)
    refine ⟨⟨g', hg'_mem_M⟩, hg'_in_V, ?_⟩
    show dist g.1 g' < ε
    calc
      dist g.1 g' ≤ dist g.1 g₀ + dist g₀ g' := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hg_g₀ hg'_g₀
      _ = ε := add_halves ε
  -- Apply the Baire Category Theorem in the complete metric space `M`.
  have : CompleteSpace M := isClosed_closure.completeSpace_coe
  have hdense_inter : Dense (⋂ n : ℕ, U n) :=
    dense_iInter_of_isOpen_nat hU_open hU_dense
  -- Produce a homeomorphism in `⋂ n, U n` within `ε` of `f`.
  intro ε hε
  obtain ⟨g, hg_inter, hg_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense_inter ⟨f, hf_mem_M⟩) ε hε
  have hg_inj : Function.Injective g.1 := by
    intro x₁ x₂ hx
    by_contra hne
    have hpos : 0 < dist x₁ x₂ := dist_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hmem : g ∈ U n := Set.mem_iInter.mp hg_inter n
    have hfib : IsCompact (g.1 ⁻¹' {g.1 x₁}) :=
      (isClosed_singleton.preimage g.1.continuous).isCompact
    have hlt : dist x₁ x₂ < 1 / ((n : ℝ) + 1) :=
      (isCompact_diam_lt_iff hfib (by positivity)).mp (hmem (g.1 x₁)) x₁ rfl x₂ hx.symm
    linarith
  have hg_surj : Function.Surjective g.1 := hM_surj g.1 g.2
  let e : X ≃ Y := Equiv.ofBijective g.1 ⟨hg_inj, hg_surj⟩
  let h : X ≃ₜ Y := g.1.continuous.homeoOfEquivCompactToT2 (f := e)
  refine ⟨h, ?_, ?_⟩
  · intro x hxA
    exact hM_rel g.1 g.2 x hxA
  · intro x
    change dist (g.1 x) (f x) < ε
    rw [dist_comm]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) hg_dist

/-- BKKPR Theorem 4.1 (Bing Shrinking Criterion rel `A`): a surjective continuous map between
compact metric spaces is approximable by homeomorphisms rel `A` iff it is shrinkable rel `A`. -/
theorem bing_shrinking_criterion
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    (f : C(X, Y)) (hf : Function.Surjective f) (A : Set X) :
    ApproximableByHomeomorphsRel f A ↔ IsShrinkableRel f A :=
  ⟨isShrinkableRel_of_approximableByHomeomorphsRel,
    ApproximableByHomeomorphsRel.of_isShrinkableRel hf⟩

/-- BKKPR Theorem 4.18 (Bing Shrinking Criterion for USC decompositions): for a compact metric
space `X`, a USC decomposition `D`, any metric on `X / D` inducing the quotient topology, and any
`A ⊆ X`, the projection `D.proj` is approximable by homeomorphisms rel `A` iff `D` can be shrunk
arbitrarily small while fixing `A` and moving quotient images by less than `ε`. -/
theorem bing_shrinking_decomposition
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (D : Decomposition X) (_hD : D.IsUSC)
    (m : MetricSpace D.QuotSpace)
    (hm : m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace D.QuotSpace))
    (A : Set X) :
    @ApproximableByHomeomorphsRel X D.QuotSpace _ (m.replaceTopology hm.symm)
        ⟨D.proj, D.proj_continuous⟩ A ↔
      ∀ ε > 0, ∃ h : X ≃ₜ X,
        (∀ x ∈ A, h x = x) ∧
        (∀ x, @dist D.QuotSpace m.toDist (D.proj x) (D.proj (h x)) < ε) ∧
        (∀ Δ ∈ D.elements, Metric.diam (h '' Δ) < ε) := by
  let m' : MetricSpace D.QuotSpace := m.replaceTopology hm.symm
  have : CompactSpace D.QuotSpace := D.compactSpace_quotSpace
  have hcrit :=
    @bing_shrinking_criterion X D.QuotSpace _ _ m' this ⟨D.proj, D.proj_continuous⟩
      D.proj_surjective A
  rw [hcrit]
  constructor
  · intro hshrink ε hε
    obtain ⟨h, hhA, hhtrack, hhdiam⟩ := hshrink ε hε
    refine ⟨h, hhA, hhtrack, fun Δ hΔ => ?_⟩
    rcases Δ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simpa [Metric.diam_empty] using hε
    · have hfib : D.proj ⁻¹' {D.proj x} = Δ := D.preimage_proj_singleton_of_mem hΔ hx
      simpa [hfib] using hhdiam (D.proj x)
  · intro hshrink ε hε
    obtain ⟨h, hhA, hhtrack, hhdiam⟩ := hshrink ε hε
    refine ⟨h, hhA, hhtrack, fun y => ?_⟩
    rcases D.preimage_proj_singleton_eq_or_singleton y with ⟨Δ, hΔ, hfib⟩ | ⟨x, hfib⟩
    · simpa [hfib] using hhdiam Δ hΔ
    · simpa [hfib, Set.image_singleton, Metric.diam_singleton] using hε

end Poincare4DModern.Decomposition
