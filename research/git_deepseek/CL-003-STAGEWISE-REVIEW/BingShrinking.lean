import Poincare4D.FiniteShrinking
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The Bing shrinking criterion (Freedman 1982, Theorem 7.1), compact form

Freedman, *The topology of four-dimensional manifolds*, §7, printed pp. 413–415. For a continuous
surjection `f : X → Y` of compact metric spaces, the following are equivalent:

* `f` is approximable by homeomorphisms (ABH): for every `ε > 0` there is a homeomorphism
  `h : X ≃ₜ Y` with `dist (f x) (h x) < ε` for all `x`. This is the canonical
  `Poincare4D.NearHomeomorphism f` (`FiniteShrinking.lean`), the form used by §9 and by the
  §6 assembly (`PairRecognition`).
* the decomposition `D(f)` into point inverses is *shrinkable*: for every `ε > 0` there is a
  self-homeomorphism `k : X ≃ₜ X` which makes every fibre `ε`-small and moves `f` by less than `ε`.

Freedman's proof (p. 415) is reproduced: `(⇒)` takes `k = h⁻¹ ∘ h'` for two successively closer
approximating homeomorphisms; `(⇐)` is a Baire category argument in the complete metric space of
continuous maps `X → Y`: inside the closure `E` of `{f ∘ k}` the maps whose fibres all have diameter
`< 1/(n+1)` form open dense subsets, and a point of their intersection is a continuous bijection,
hence a homeomorphism, within `ε` of `f`.

This is batch 1 of CL-003 (constant `ε`, compact spaces). The proper/majorant form of Theorem 7.1
for locally compact spaces (Freedman Definition (1)) is a later batch and is not needed for the
compactified §6 route.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function BoundedContinuousFunction

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]

/-- Freedman p. 414: the decomposition `D(f)` is shrinkable (compact, constant-`ε` form): every
point inverse of `f` can be made `ε`-small by a self-homeomorphism of `X` that moves `f` by less
than `ε`. -/
def Shrinkable (f : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : X ≃ₜ X,
    (∀ x x', f x = f x' → dist (k x) (k x') < ε) ∧ ∀ x, dist (f x) (f (k x)) < ε

/-! ### The easy direction: approximable by homeomorphisms implies shrinkable -/

omit [CompactSpace X] in
theorem shrinkable_of_nearHomeomorphism (f : X → Y) (hf : NearHomeomorphism f) : Shrinkable f := by
  intro ε hε
  obtain ⟨h, hh⟩ := hf (ε / 4) (by positivity)
  -- uniform continuity of `h.symm`
  obtain ⟨δ, hδ, hδuc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous h.symm.continuous) (ε / 2) (by positivity)
  set η := min (δ / 2) (ε / 4) with hη
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ δ / 2 := min_le_left _ _
  have hη2 : η ≤ ε / 4 := min_le_right _ _
  obtain ⟨h', hh'⟩ := hf η hηpos
  refine ⟨h'.trans h.symm, ?_, ?_⟩
  · intro x x' hxx'
    have h1 : dist (h' x) (h' x') < δ := by
      calc dist (h' x) (h' x') ≤ dist (h' x) (f x) + dist (f x') (h' x') := by
            rw [hxx']; exact dist_triangle _ _ _
        _ < η + η := add_lt_add (by rw [dist_comm]; exact hh' x) (hh' x')
        _ ≤ δ := by linarith
    have := hδuc h1
    simp only [Homeomorph.trans_apply]
    linarith
  · intro x
    have hk : h ((h'.trans h.symm) x) = h' x := by simp
    calc dist (f x) (f ((h'.trans h.symm) x))
        ≤ dist (f x) (h' x) + dist (h' x) (f ((h'.trans h.symm) x)) := dist_triangle _ _ _
      _ = dist (f x) (h' x) + dist (f ((h'.trans h.symm) x)) (h ((h'.trans h.symm) x)) := by
          rw [← hk, dist_comm (h ((h'.trans h.symm) x))]
      _ < η + ε / 4 := add_lt_add (hh' x) (hh _)
      _ < ε := by linarith

/-! ### The Baire category direction: shrinkable implies approximable by homeomorphisms -/

section Baire

variable (f : X → Y) (hf : Continuous f)

/-- `f ∘ k` as a bounded continuous function, for a self-homeomorphism `k`. -/
def comp (k : X ≃ₜ X) : X →ᵇ Y :=
  mkOfCompact ⟨f ∘ k, hf.comp k.continuous⟩

omit [CompactSpace Y] in
@[simp] theorem comp_apply (k : X ≃ₜ X) (x : X) : comp f hf k x = f (k x) := rfl

/-- `f` itself as a bounded continuous function. -/
def base : X →ᵇ Y := mkOfCompact ⟨f, hf⟩

omit [CompactSpace Y] in
@[simp] theorem base_apply (x : X) : base f hf x = f x := rfl

variable (X Y) in
/-- The maps `X → Y` all of whose fibres have diameter `< 1/(n+1)`: points at distance at least
`1/(n+1)` are never identified. -/
def smallFibres (n : ℕ) : Set (X →ᵇ Y) :=
  {g | ∀ x x' : X, 1 / ((n : ℝ) + 1) ≤ dist x x' → g x ≠ g x'}

variable (X) in
/-- Pairs of points of `X` at distance at least `1/(n+1)`; a compact set. -/
def farPairs (n : ℕ) : Set (X × X) := {p | 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2}

omit [CompactSpace Y] in
theorem isCompact_farPairs (n : ℕ) : IsCompact (farPairs X n) :=
  (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact

omit [CompactSpace Y] in
/-- Lemma for Theorem 7.1: having all fibres `1/(n+1)`-small is an open condition. -/
theorem isOpen_smallFibres (n : ℕ) : IsOpen (smallFibres X Y n) := by
  rw [Metric.isOpen_iff]
  intro g hg
  by_cases hne : (farPairs X n).Nonempty
  · -- minimum of the separation over the compact set of far pairs
    have hcont : ContinuousOn (fun p : X × X => dist (g p.1) (g p.2)) (farPairs X n) :=
      ((g.continuous.comp continuous_fst).dist (g.continuous.comp continuous_snd)).continuousOn
    obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_farPairs (X := X) n).exists_isMinOn hne hcont
    have hm : 0 < dist (g p₀.1) (g p₀.2) := dist_pos.2 (hg p₀.1 p₀.2 hp₀)
    refine ⟨dist (g p₀.1) (g p₀.2) / 2, by positivity, ?_⟩
    intro g' hg' x x' hxx'
    have hpair : (x, x') ∈ farPairs X n := hxx'
    have hle : dist (g p₀.1) (g p₀.2) ≤ dist (g x) (g x') := (isMinOn_iff.1 hmin) _ hpair
    have h1 : dist (g x) (g' x) < dist (g p₀.1) (g p₀.2) / 2 :=
      lt_of_le_of_lt (by rw [dist_comm]; exact dist_coe_le_dist x) (mem_ball.1 hg')
    have h2 : dist (g' x') (g x') < dist (g p₀.1) (g p₀.2) / 2 :=
      lt_of_le_of_lt (dist_coe_le_dist x') (mem_ball.1 hg')
    intro heq
    have htri : dist (g x) (g x') ≤ dist (g x) (g' x) + dist (g' x) (g' x') + dist (g' x') (g x') :=
      dist_triangle4 _ _ _ _
    have h0 : dist (g' x) (g' x') = 0 := by rw [heq, dist_self]
    linarith
  · refine ⟨1, one_pos, ?_⟩
    intro g' _ x x' hxx'
    exact absurd ⟨(x, x'), hxx'⟩ hne

omit [CompactSpace X] [CompactSpace Y] in
/-- A continuous map with all fibres small for every `n` is injective. -/
theorem injective_of_mem_smallFibres (g : X →ᵇ Y) (hg : ∀ n, g ∈ smallFibres X Y n) :
    Injective g := by
  intro x x' hxx'
  by_contra hne
  have hpos : 0 < dist x x' := dist_pos.2 hne
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / dist x x')
  have h1 : 1 / ((n : ℝ) + 1) < dist x x' :=
    (one_div_lt hpos (by positivity)).1 (hn.trans (lt_add_one _))
  exact hg n x x' h1.le hxx'

omit [CompactSpace Y] in
/-- A uniform limit of surjections between compact metric spaces is surjective. -/
theorem surjective_of_mem_closure (S : Set (X →ᵇ Y)) (hS : ∀ s ∈ S, Surjective s)
    (g : X →ᵇ Y) (hg : g ∈ closure S) : Surjective g := by
  intro y
  by_contra hy
  have hclosed : IsClosed (range g) := (isCompact_range g.continuous).isClosed
  rcases isEmpty_or_nonempty X with hX | hX
  · -- `S` is nonempty since `g` lies in its closure; a surjection from an empty space has empty target
    obtain ⟨s, hs⟩ := (Metric.mem_closure_iff.1 hg 1 one_pos)
    obtain ⟨x, -⟩ := hS s hs.1 y
    exact (hX.false x).elim
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl y hy
    obtain ⟨s, hsS, hsg⟩ := Metric.mem_closure_iff.1 hg δ hδ
    obtain ⟨x, hx⟩ := hS s hsS y
    have hgx : g x ∈ ball y δ := by
      rw [mem_ball]
      calc dist (g x) y = dist (g x) (s x) := by rw [hx]
        _ ≤ dist g s := dist_coe_le_dist x
        _ < δ := hsg
    exact hball hgx (mem_range_self x)

include hf in
/-- **Theorem 7.1, Baire direction.** A shrinkable continuous surjection between compact metric
spaces is approximable by homeomorphisms. -/
theorem nearHomeomorphism_of_shrinkable (hsurj : Surjective f) (hsh : Shrinkable f) :
    NearHomeomorphism f := by
  intro ε hε
  classical
  -- the generating set and its closure
  set S : Set (X →ᵇ Y) := {g | ∃ k : X ≃ₜ X, g = comp f hf k ∧ dist g (base f hf) < ε / 2} with hSdef
  set E : Set (X →ᵇ Y) := closure S with hEdef
  have hFS : base f hf ∈ S := ⟨Homeomorph.refl X, by
    ext x; simp [comp_apply, base_apply], by rw [dist_self]; positivity⟩
  have hFE : base f hf ∈ E := subset_closure hFS
  have hEball : E ⊆ closedBall (base f hf) (ε / 2) :=
    closure_minimal (fun g hg => mem_closedBall.2 (le_of_lt (hg.choose_spec.2))) isClosed_closedBall
  have hEclosed : IsClosed E := isClosed_closure
  have : IsClosed E := hEclosed
  have : Nonempty E := ⟨⟨_, hFE⟩⟩
  -- the small-fibre sets, pulled back to the subspace `E`
  let U : ℕ → Set E := fun n => Subtype.val ⁻¹' smallFibres X Y n
  have hUopen : ∀ n, IsOpen (U n) := fun n => (isOpen_smallFibres n).preimage continuous_subtype_val
  have hUdense : ∀ n, Dense (U n) := by
    intro n
    rw [Metric.dense_iff]
    rintro ⟨g, hgE⟩ r hr
    -- approximate `g` by a generator `comp f hf k` with slack inside the `ε/2`-ball
    obtain ⟨s, hsS, hsg⟩ := Metric.mem_closure_iff.1 hgE (r / 2) (by positivity)
    obtain ⟨k, rfl, hsF⟩ := hsS
    set τ := ε / 2 - dist (comp f hf k) (base f hf) with hτ
    have hτpos : 0 < τ := by rw [hτ]; linarith
    -- uniform continuity of `k.symm` at scale `1/(n+1)`
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨θ₁, hθ₁, hθ₁uc⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous k.symm.continuous) _ hn
    set θ := min (min (r / 2) τ) θ₁ with hθ
    have hθpos : 0 < θ := lt_min (lt_min (by positivity) hτpos) hθ₁
    have hθr : θ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hθτ : θ ≤ τ := (min_le_left _ _).trans (min_le_right _ _)
    have hθθ₁ : θ ≤ θ₁ := min_le_right _ _
    obtain ⟨k₀, hk₀fib, hk₀move⟩ := hsh θ hθpos
    -- the shrunken generator `f ∘ k₀⁻¹ ∘ k`
    let k' : X ≃ₜ X := k.trans k₀.symm
    have hclose : dist (comp f hf k') (comp f hf k) < θ := by
      rw [dist_lt_iff_of_compact hθpos]
      intro x
      have := hk₀move (k₀.symm (k x))
      rw [Homeomorph.apply_symm_apply] at this
      show dist (f (k₀.symm (k x))) (f (k x)) < θ
      exact this
    have hk'S : comp f hf k' ∈ S := by
      refine ⟨k', rfl, ?_⟩
      calc dist (comp f hf k') (base f hf)
          ≤ dist (comp f hf k') (comp f hf k) + dist (comp f hf k) (base f hf) := dist_triangle _ _ _
        _ < θ + dist (comp f hf k) (base f hf) := by linarith
        _ ≤ ε / 2 := by rw [hτ] at hθτ; linarith
    have hk'small : comp f hf k' ∈ smallFibres X Y n := by
      intro x x' hxx' heq
      change f (k₀.symm (k x)) = f (k₀.symm (k x')) at heq
      have hfib := hk₀fib _ _ heq
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at hfib
      have hlt : dist (k x) (k x') < θ₁ := lt_of_lt_of_le hfib hθθ₁
      have := hθ₁uc hlt
      simp only [Homeomorph.symm_apply_apply] at this
      linarith
    refine ⟨⟨comp f hf k', subset_closure hk'S⟩, ?_, hk'small⟩
    rw [mem_ball, Subtype.dist_eq]
    calc dist (comp f hf k') g ≤ dist (comp f hf k') (comp f hf k) + dist (comp f hf k) g :=
          dist_triangle _ _ _
      _ < θ + r / 2 := by rw [dist_comm (comp f hf k) g]; exact add_lt_add hclose hsg
      _ ≤ r := by linarith
  -- Baire category on the complete subspace `E`
  have hdense : Dense (⋂ n, U n) := dense_iInter_of_isOpen_nat hUopen hUdense
  obtain ⟨⟨g, hgE⟩, hg⟩ := hdense.nonempty
  have hgsmall : ∀ n, g ∈ smallFibres X Y n := fun n => (mem_iInter.1 hg n)
  have hinj : Injective g := injective_of_mem_smallFibres g hgsmall
  have hgsurj : Surjective g := by
    refine surjective_of_mem_closure S ?_ g hgE
    rintro s ⟨k, rfl, -⟩ y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨k.symm x, by simp [comp_apply, hx]⟩
  let e : X ≃ₜ Y := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hgsurj⟩)
    g.continuous
  refine ⟨e, fun x => ?_⟩
  have hdist : dist g (base f hf) ≤ ε / 2 := mem_closedBall.1 (hEball hgE)
  have h1 : dist (g x) (base f hf x) ≤ dist g (base f hf) := dist_coe_le_dist x
  rw [base_apply] at h1
  have : dist (g x) (f x) ≤ ε / 2 := le_trans h1 hdist
  show dist (f x) (g x) < ε
  rw [dist_comm]
  linarith

end Baire

/-- **Freedman 1982, Theorem 7.1 (Bing shrinking criterion), compact form.** A continuous
surjection between compact metric spaces is approximable by homeomorphisms if and only if its
decomposition into point inverses is shrinkable. -/
theorem nearHomeomorphism_iff_shrinkable (f : X → Y) (hf : Continuous f) (hsurj : Surjective f) :
    NearHomeomorphism f ↔ Shrinkable f :=
  ⟨shrinkable_of_nearHomeomorphism f, nearHomeomorphism_of_shrinkable f hf hsurj⟩

omit [CompactSpace X] in
/-- Nonvacuity witness: the identity of a compact metric space is shrinkable (take `k = id`), hence
the criterion applies to a genuine instance. -/
theorem shrinkable_id : Shrinkable (id : X → X) := fun ε hε =>
  ⟨Homeomorph.refl X, fun x x' h => by
      have hxx : x = x' := h
      subst hxx
      simpa using hε,
    fun x => by simpa using hε⟩

end Poincare4D.BingShrinking

end
