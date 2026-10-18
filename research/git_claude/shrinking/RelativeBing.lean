import BingShrinking

/-!
# The relative Bing shrinking criterion and Fact 7.2

Freedman 1982, §7. The Addendum to Theorem 7.1 (p. 425) and Corollary 7.1 (p. 421) express the
*relative* use of the Bing shrinking criterion: when the shrinking homeomorphisms can be chosen to be
the identity on a closed set `A` (so `f` is injective on `A`), the approximating homeomorphisms can be
chosen to agree with `f` on `A`. This is the form used in §8 (Lemma 8.1, p. 427: "shrinking
homeomorphisms … can be chosen to be the identity on `d` and near `∂d`", giving approximations that
"agree with `α₁` on `d`"). We prove it in the compact constant-`ε` setting by the same Baire category
argument as `BingShrinking.nearHomeomorphism_of_shrinkable`, inside the closed subspace of maps
agreeing with `f` on `A`.

Fact 7.2 (p. 422): if `p : X → Y`, `q : X → Z` are approximable by homeomorphisms and `q = r ∘ p`
with `r` continuous, then `r` is approximable by homeomorphisms. (Fact 7.1, composition, is the
canonical `NearHomeomorphism.comp`.)
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function BoundedContinuousFunction

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]

/-- Relative shrinkability: the shrinking homeomorphisms are the identity on `A`. -/
def ShrinkableRel (f : X → Y) (A : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : X ≃ₜ X, (∀ x ∈ A, k x = x) ∧
    (∀ x x', f x = f x' → dist (k x) (k x') < ε) ∧ ∀ x, dist (f x) (f (k x)) < ε

/-- Uniform approximation by homeomorphisms agreeing with `f` on `A`. -/
def NearHomeomorphismRel (f : X → Y) (A : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ e : X ≃ₜ Y, (∀ x, dist (f x) (e x) < ε) ∧ ∀ x ∈ A, e x = f x

omit [CompactSpace X] [CompactSpace Y] in
theorem ShrinkableRel.shrinkable {f : X → Y} {A : Set X} (h : ShrinkableRel f A) : Shrinkable f :=
  fun ε hε => let ⟨k, _, h1, h2⟩ := h ε hε; ⟨k, h1, h2⟩

omit [CompactSpace X] [CompactSpace Y] in
theorem NearHomeomorphismRel.nearHomeomorphism {f : X → Y} {A : Set X}
    (h : NearHomeomorphismRel f A) : NearHomeomorphism f :=
  fun ε hε => let ⟨e, h1, _⟩ := h ε hε; ⟨e, h1⟩

/-! ### The easy direction -/

omit [CompactSpace X] in
theorem shrinkableRel_of_nearHomeomorphismRel (f : X → Y) {A : Set X}
    (hf : NearHomeomorphismRel f A) : ShrinkableRel f A := by
  intro ε hε
  obtain ⟨h, hh, hhA⟩ := hf (ε / 4) (by positivity)
  obtain ⟨δ, hδ, hδuc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous h.symm.continuous) (ε / 2) (by positivity)
  set η := min (δ / 2) (ε / 4) with hη
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ δ / 2 := min_le_left _ _
  have hη2 : η ≤ ε / 4 := min_le_right _ _
  obtain ⟨h', hh', hh'A⟩ := hf η hηpos
  refine ⟨h'.trans h.symm, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Homeomorph.trans_apply]
    rw [hh'A x hx, ← hhA x hx, Homeomorph.symm_apply_apply]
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

/-! ### The Baire category direction, relative version -/

section Baire

variable (f : X → Y) (hf : Continuous f)

omit [CompactSpace X] [CompactSpace Y] in
/-- Evaluation at a point is `1`-Lipschitz on bounded continuous functions. -/
theorem continuous_evalPoint (x : X) : Continuous fun g : X →ᵇ Y => g x :=
  (LipschitzWith.of_dist_le_mul fun g h => by rw [NNReal.coe_one, one_mul]; exact dist_coe_le_dist x).continuous

omit [CompactSpace X] [CompactSpace Y] in
/-- Agreement with `f` on `A` is a closed condition. -/
theorem isClosed_agree (A : Set X) : IsClosed {g : X →ᵇ Y | ∀ x ∈ A, g x = f x} := by
  have : {g : X →ᵇ Y | ∀ x ∈ A, g x = f x} = ⋂ x ∈ A, {g : X →ᵇ Y | g x = f x} := by
    ext g; simp
  rw [this]
  exact isClosed_biInter fun x _ => isClosed_eq (continuous_evalPoint x) continuous_const

include hf in
/-- **Relative Bing shrinking criterion (Freedman, Theorem 7.1 Addendum / Corollary 7.1, compact
form).** If the shrinking homeomorphisms can be taken to be the identity on `A`, the approximating
homeomorphisms can be taken to agree with `f` on `A`. -/
theorem nearHomeomorphismRel_of_shrinkableRel {A : Set X} (hsurj : Surjective f)
    (hsh : ShrinkableRel f A) : NearHomeomorphismRel f A := by
  intro ε hε
  classical
  set S : Set (X →ᵇ Y) :=
    {g | ∃ k : X ≃ₜ X, (∀ x ∈ A, k x = x) ∧ g = comp f hf k ∧ dist g (base f hf) < ε / 2} with hSdef
  set E : Set (X →ᵇ Y) := closure S with hEdef
  have hFS : base f hf ∈ S := ⟨Homeomorph.refl X, fun _ _ => rfl, by
    ext x; simp [comp_apply, base_apply], by rw [dist_self]; positivity⟩
  have hFE : base f hf ∈ E := subset_closure hFS
  have hEball : E ⊆ closedBall (base f hf) (ε / 2) :=
    closure_minimal (fun g hg => mem_closedBall.2 (le_of_lt hg.choose_spec.2.2)) isClosed_closedBall
  have hEagree : E ⊆ {g : X →ᵇ Y | ∀ x ∈ A, g x = f x} := by
    refine closure_minimal ?_ (isClosed_agree f A)
    rintro g ⟨k, hkA, rfl, -⟩ x hx
    simp [comp_apply, hkA x hx]
  have hEclosed : IsClosed E := isClosed_closure
  have : IsClosed E := hEclosed
  have : Nonempty E := ⟨⟨_, hFE⟩⟩
  let U : ℕ → Set E := fun n => Subtype.val ⁻¹' smallFibres X Y n
  have hUopen : ∀ n, IsOpen (U n) := fun n => (isOpen_smallFibres n).preimage continuous_subtype_val
  have hUdense : ∀ n, Dense (U n) := by
    intro n
    rw [Metric.dense_iff]
    rintro ⟨g, hgE⟩ r hr
    obtain ⟨s, hsS, hsg⟩ := Metric.mem_closure_iff.1 hgE (r / 2) (by positivity)
    obtain ⟨k, hkA, rfl, hsF⟩ := hsS
    set τ := ε / 2 - dist (comp f hf k) (base f hf) with hτ
    have hτpos : 0 < τ := by rw [hτ]; linarith
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨θ₁, hθ₁, hθ₁uc⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous k.symm.continuous) _ hn
    set θ := min (min (r / 2) τ) θ₁ with hθ
    have hθpos : 0 < θ := lt_min (lt_min (by positivity) hτpos) hθ₁
    have hθr : θ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hθτ : θ ≤ τ := (min_le_left _ _).trans (min_le_right _ _)
    have hθθ₁ : θ ≤ θ₁ := min_le_right _ _
    obtain ⟨k₀, hk₀A, hk₀fib, hk₀move⟩ := hsh θ hθpos
    let k' : X ≃ₜ X := k.trans k₀.symm
    have hk'A : ∀ x ∈ A, k' x = x := by
      intro x hx
      show k₀.symm (k x) = x
      rw [hkA x hx]
      exact k₀.symm_apply_eq.2 (hk₀A x hx).symm
    have hclose : dist (comp f hf k') (comp f hf k) < θ := by
      rw [dist_lt_iff_of_compact hθpos]
      intro x
      have := hk₀move (k₀.symm (k x))
      rw [Homeomorph.apply_symm_apply] at this
      show dist (f (k₀.symm (k x))) (f (k x)) < θ
      exact this
    have hk'S : comp f hf k' ∈ S := by
      refine ⟨k', hk'A, rfl, ?_⟩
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
  have hdense : Dense (⋂ n, U n) := dense_iInter_of_isOpen_nat hUopen hUdense
  obtain ⟨⟨g, hgE⟩, hg⟩ := hdense.nonempty
  have hgsmall : ∀ n, g ∈ smallFibres X Y n := fun n => (mem_iInter.1 hg n)
  have hinj : Injective g := injective_of_mem_smallFibres g hgsmall
  have hgsurj : Surjective g := by
    refine surjective_of_mem_closure S ?_ g hgE
    rintro s ⟨k, -, rfl, -⟩ y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨k.symm x, by simp [comp_apply, hx]⟩
  let e : X ≃ₜ Y := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hgsurj⟩)
    g.continuous
  refine ⟨e, fun x => ?_, fun x hx => hEagree hgE x hx⟩
  have hdist : dist g (base f hf) ≤ ε / 2 := mem_closedBall.1 (hEball hgE)
  have h1 : dist (g x) (base f hf x) ≤ dist g (base f hf) := dist_coe_le_dist x
  rw [base_apply] at h1
  have : dist (g x) (f x) ≤ ε / 2 := le_trans h1 hdist
  show dist (f x) (g x) < ε
  rw [dist_comm]
  linarith

end Baire

/-- **Relative Bing shrinking criterion, compact form, both directions.** -/
theorem nearHomeomorphismRel_iff_shrinkableRel (f : X → Y) (hf : Continuous f) (hsurj : Surjective f)
    (A : Set X) : NearHomeomorphismRel f A ↔ ShrinkableRel f A :=
  ⟨shrinkableRel_of_nearHomeomorphismRel f, nearHomeomorphismRel_of_shrinkableRel f hf hsurj⟩

/-! ### Fact 7.2 -/

omit [CompactSpace X] in
/-- **Freedman, Fact 7.2 (p. 422), compact form.** If `p : X → Y` and `q = r ∘ p : X → Z` are
approximable by homeomorphisms and `r` is continuous, then `r` is approximable by homeomorphisms. -/
theorem nearHomeomorphism_of_comp_eq {Z : Type*} [MetricSpace Z] {p : X → Y} {q : X → Z} {r : Y → Z}
    (hr : Continuous r) (hq : q = r ∘ p) (hp : NearHomeomorphism p) (hqn : NearHomeomorphism q) :
    NearHomeomorphism r := by
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hr) (ε / 2) (by positivity)
  obtain ⟨p', hp'⟩ := hp δ hδ
  obtain ⟨q', hq'⟩ := hqn (ε / 2) (by positivity)
  refine ⟨p'.symm.trans q', fun y => ?_⟩
  simp only [Homeomorph.trans_apply]
  have hy : p' (p'.symm y) = y := p'.apply_symm_apply y
  calc dist (r y) (q' (p'.symm y))
      ≤ dist (r y) (r (p (p'.symm y))) + dist (r (p (p'.symm y))) (q' (p'.symm y)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add ?_ ?_
        · apply hδ'
          have := hp' (p'.symm y)
          rw [hy] at this
          rw [dist_comm]
          exact this
        · have := hq' (p'.symm y)
          rw [hq] at this
          exact this
    _ = ε := by ring

end Poincare4D.BingShrinking

end
