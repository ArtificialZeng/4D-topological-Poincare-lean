import Theorem81Assembly
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The decomposition relation of a null family (first step of the second quotient, proposal `bca09740`)

For a family `E : ι → Set X` of subsets of a metric space, `nullRel E x y` means that `x = y` or that `x` and `y` lie
in a common member.

* `isClosed_nullRel`: if the members are closed and the family is null (`NullFamily`, Theorem81Assembly.lean), the
  relation is closed in `X × X`. This is the upper semicontinuity of the decomposition. Proof by sequences: a limit
  pair at distance `δ > 0` is eventually approached by pairs in members of diameter at least `δ / 2`. Nullity leaves
  finitely many such members, so by pigeonhole one member contains infinitely many of the pairs, and it is closed.
* `nullSetoid`: for pairwise disjoint members, the relation is an equivalence relation.

This is generic and is the input of the quotient-topology route to the second quotient `α₂` (Hausdorff, second
countable, metrizable). It is not DS-041's nullity transport. Not claimed: the quotient itself, its metrization,
the fibre law of `α₂`, Theorem 8.1.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Filter

variable {X : Type*} [MetricSpace X] {ι : Type*}

/-- The decomposition relation of a family of sets: equal, or in a common member. -/
def nullRel (E : ι → Set X) (x y : X) : Prop := x = y ∨ ∃ i, x ∈ E i ∧ y ∈ E i

/-- **Upper semicontinuity: the decomposition relation of a null family of closed sets is closed.** -/
theorem isClosed_nullRel {E : ι → Set X} (hc : ∀ i, IsClosed (E i)) (hnull : NullFamily E) :
    IsClosed {p : X × X | nullRel E p.1 p.2} := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hp
  show p.1 = p.2 ∨ ∃ i, p.1 ∈ E i ∧ p.2 ∈ E i
  by_cases hxy : p.1 = p.2
  · exact Or.inl hxy
  right
  have hδ : 0 < dist p.1 p.2 := dist_pos.2 hxy
  have hev : ∀ᶠ n in atTop, dist p.1 p.2 / 2 < dist (u n).1 (u n).2 := by
    have h1 : Tendsto (fun n => dist (u n).1 (u n).2) atTop (𝓝 (dist p.1 p.2)) :=
      ((continuous_fst.dist continuous_snd).tendsto p).comp hlim
    exact h1.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  set F : Set ι := {i | ∃ x ∈ E i, ∃ x' ∈ E i, dist p.1 p.2 / 2 ≤ dist x x'} with hF
  have hmem : ∀ n ≥ N, ∃ i, (u n).1 ∈ E i ∧ (u n).2 ∈ E i ∧ i ∈ F := by
    intro n hn
    have hd := hN n hn
    rcases hu n with h | ⟨i, h1, h2⟩
    · rw [h, dist_self] at hd
      linarith
    · exact ⟨i, h1, h2, _, h1, _, h2, hd.le⟩
  have : Nonempty ι := ⟨(hmem N le_rfl).choose⟩
  choose! idx hidx1 hidx2 hidx3 using hmem
  have hfin : F.Finite := hnull (dist p.1 p.2 / 2) (by positivity)
  obtain ⟨i, -, hi⟩ : ∃ i ∈ F, ∃ᶠ n in atTop, idx n = i := by
    by_contra hcon
    simp only [not_exists, not_and, Filter.not_frequently] at hcon
    have h1 : ∀ᶠ n in atTop, ∀ i ∈ F, idx n ≠ i := (Filter.eventually_all_finite hfin).2 hcon
    have h2 : ∀ᶠ n in atTop, idx n ∈ F := eventually_atTop.2 ⟨N, fun n hn => hidx3 n hn⟩
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    exact hn1 _ hn2 rfl
  have hfreq : ∃ᶠ n in atTop, idx n = i ∧ N ≤ n := hi.and_eventually (eventually_ge_atTop N)
  refine ⟨i, (hc i).mem_of_frequently_of_tendsto ?_ ((continuous_fst.tendsto p).comp hlim),
    (hc i).mem_of_frequently_of_tendsto ?_ ((continuous_snd.tendsto p).comp hlim)⟩
  · exact hfreq.mono fun n ⟨h1, h2⟩ => h1 ▸ hidx1 n h2
  · exact hfreq.mono fun n ⟨h1, h2⟩ => h1 ▸ hidx2 n h2

/-- For pairwise disjoint members, the decomposition relation is an equivalence relation. -/
def nullSetoid (E : ι → Set X) (hd : Pairwise fun i j => Disjoint (E i) (E j)) : Setoid X where
  r := nullRel E
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | ⟨i, hx, hy⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, hy, hx⟩
    · rintro x y z (rfl | ⟨i, hx, hy⟩) (rfl | ⟨j, hy', hz⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨j, hy', hz⟩
      · exact Or.inr ⟨i, hx, hy⟩
      · by_cases hij : i = j
        · subst hij
          exact Or.inr ⟨i, hx, hz⟩
        · exact absurd hy' (Set.disjoint_left.1 (hd hij) hy)

/-! ### The decomposition space of a null family in a compact metric space -/

section Quotient

universe u

variable {Z : Type u} [MetricSpace Z] [CompactSpace Z] {κ : Type*} {E : κ → Set Z}

omit [MetricSpace Z] [CompactSpace Z] in
theorem preimage_image_mk_nullSetoid (hd : Pairwise fun i j => Disjoint (E i) (E j)) (F : Set Z) :
    Quotient.mk (nullSetoid E hd) ⁻¹' (Quotient.mk (nullSetoid E hd) '' F) =
      Prod.fst '' {p : Z × Z | nullRel E p.1 p.2 ∧ p.2 ∈ F} := by
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨(x, y), ⟨(nullSetoid E hd).iseqv.symm (Quotient.exact hyx), hy⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨hab, hb⟩, rfl⟩
    exact ⟨b, hb, Quotient.sound ((nullSetoid E hd).iseqv.symm hab)⟩

variable (hc : ∀ i, IsClosed (E i)) (hd : Pairwise fun i j => Disjoint (E i) (E j)) (hnull : NullFamily E)

include hc hnull

/-- **The quotient map of a null decomposition of a compact metric space is closed.** -/
theorem isClosedMap_mk_nullSetoid : IsClosedMap (Quotient.mk (nullSetoid E hd)) := by
  intro F hF
  apply (isQuotientMap_quotient_mk' (s := nullSetoid E hd)).isClosed_preimage.1
  show IsClosed (Quotient.mk (nullSetoid E hd) ⁻¹' (Quotient.mk (nullSetoid E hd) '' F))
  rw [preimage_image_mk_nullSetoid hd]
  exact isClosedMap_fst_of_compactSpace _ ((isClosed_nullRel hc hnull).inter (hF.preimage continuous_snd))

omit [CompactSpace Z] in
theorem isClosed_class (x : Z) : IsClosed {y | nullRel E y x} :=
  (isClosed_nullRel hc hnull).preimage (continuous_id.prodMk continuous_const)

/-- The complement of the image of the complement of a set: open, and it contains every class inside the set. -/
theorem isOpen_compl_image_compl {U : Set Z} (hU : IsOpen U) :
    IsOpen (Quotient.mk (nullSetoid E hd) '' Uᶜ)ᶜ :=
  (isClosedMap_mk_nullSetoid hc hd hnull _ hU.isClosed_compl).isOpen_compl

omit hc hnull [MetricSpace Z] [CompactSpace Z] in
theorem mk_mem_compl_image_compl {U : Set Z} {x : Z} (hxU : {y | nullRel E y x} ⊆ U) :
    Quotient.mk (nullSetoid E hd) x ∈ (Quotient.mk (nullSetoid E hd) '' Uᶜ)ᶜ := by
  rintro ⟨z, hz, hzx⟩
  exact hz (hxU (Quotient.exact hzx))

omit hc hnull [MetricSpace Z] [CompactSpace Z] in
theorem mem_of_mk_mem_compl_image_compl {U : Set Z} {z : Z}
    (h : Quotient.mk (nullSetoid E hd) z ∈ (Quotient.mk (nullSetoid E hd) '' Uᶜ)ᶜ) : z ∈ U := by
  by_contra hz
  exact h ⟨z, hz, rfl⟩

/-- **The decomposition space is Hausdorff.** -/
theorem t2Space_quotient_nullSetoid : T2Space (Quotient (nullSetoid E hd)) := by
  refine ⟨fun q₁ q₂ hne => ?_⟩
  obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
  have hdisj : Disjoint {y | nullRel E y x₁} {y | nullRel E y x₂} := by
    refine Set.disjoint_left.2 fun y h1 h2 => hne ?_
    exact Quotient.sound ((nullSetoid E hd).iseqv.trans ((nullSetoid E hd).iseqv.symm h1) h2)
  obtain ⟨U₁, U₂, hU₁, hU₂, hKU₁, hKU₂, hU⟩ :=
    normal_separation (isClosed_class hc hnull x₁) (isClosed_class hc hnull x₂) hdisj
  refine ⟨_, _, isOpen_compl_image_compl hc hd hnull hU₁, isOpen_compl_image_compl hc hd hnull hU₂,
    mk_mem_compl_image_compl hd hKU₁, mk_mem_compl_image_compl hd hKU₂, ?_⟩
  refine Set.disjoint_left.2 fun q h1 h2 => ?_
  obtain ⟨z, rfl⟩ := Quotient.exists_rep q
  exact Set.disjoint_left.1 hU (mem_of_mk_mem_compl_image_compl hd h1) (mem_of_mk_mem_compl_image_compl hd h2)

/-- **The decomposition space is second countable.** -/
theorem secondCountable_quotient_nullSetoid : SecondCountableTopology (Quotient (nullSetoid E hd)) := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis Z
  let W : Set (Set Z) → Set (Quotient (nullSetoid E hd)) := fun F =>
    (Quotient.mk (nullSetoid E hd) '' (⋃₀ F)ᶜ)ᶜ
  have hcount : (W '' {F | F.Finite ∧ F ⊆ b}).Countable := (Set.countable_ofPred_finite_subset hbc).image W
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).secondCountableTopology hcount
  · rintro _ ⟨F, hF, rfl⟩
    exact isOpen_compl_image_compl hc hd hnull (isOpen_sUnion fun u hu => hb.isOpen (hF.2 hu))
  · intro q O hq hO
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hKc : IsCompact {y | nullRel E y x} := (isClosed_class hc hnull x).isCompact
    have hOpre : IsOpen (Quotient.mk (nullSetoid E hd) ⁻¹' O) := hO.preimage continuous_quotient_mk'
    have hKO : {y | nullRel E y x} ⊆ Quotient.mk (nullSetoid E hd) ⁻¹' O := fun y hy => by
      show Quotient.mk (nullSetoid E hd) y ∈ O
      rw [Quotient.sound hy]
      exact hq
    set C : Set (Set Z) := {u | u ∈ b ∧ u ⊆ Quotient.mk (nullSetoid E hd) ⁻¹' O} with hC
    have hcover : {y | nullRel E y x} ⊆ ⋃ u ∈ C, u := fun y hy => by
      obtain ⟨u, hub, hyu, huO⟩ := hb.exists_subset_of_mem_open (hKO hy) hOpre
      exact mem_iUnion₂.2 ⟨u, ⟨hub, huO⟩, hyu⟩
    obtain ⟨F, hFC, hFfin, hKF⟩ := hKc.elim_finite_subcover_image (fun u hu => hb.isOpen hu.1) hcover
    refine ⟨W F, ⟨F, ⟨hFfin, fun u hu => (hFC hu).1⟩, rfl⟩, mk_mem_compl_image_compl hd ?_, ?_⟩
    · intro y hy
      obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 (hKF hy)
      exact ⟨u, hu, hyu⟩
    · intro q' hq'
      obtain ⟨z, rfl⟩ := Quotient.exists_rep q'
      obtain ⟨u, hu, hzu⟩ := mem_of_mk_mem_compl_image_compl hd hq'
      exact (hFC hu).2 hzu

include hd in
/-- **The decomposition space of a null family of disjoint closed sets in a compact metric space is a metric space:**
an actual metric space `Y` and continuous surjection `α : Z → Y` whose fibres are exactly the decomposition
relation. -/
theorem exists_nullQuotient : ∃ (Y : Type u) (_ : MetricSpace Y) (α : Z → Y), Continuous α ∧ Function.Surjective α ∧
    ∀ x y, α x = α y ↔ nullRel E x y := by
  have h2 : T2Space (Quotient (nullSetoid E hd)) := t2Space_quotient_nullSetoid hc hd hnull
  have hsc : SecondCountableTopology (Quotient (nullSetoid E hd)) := secondCountable_quotient_nullSetoid hc hd hnull
  have h3 : T3Space (Quotient (nullSetoid E hd)) := inferInstance
  have hm : TopologicalSpace.MetrizableSpace (Quotient (nullSetoid E hd)) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  refine ⟨Quotient (nullSetoid E hd), TopologicalSpace.metrizableSpaceMetric _, Quotient.mk (nullSetoid E hd),
    continuous_quotient_mk', fun q => Quotient.exists_rep q, fun x y => ⟨?_, ?_⟩⟩
  · exact @Quotient.exact _ (nullSetoid E hd) x y
  · exact @Quotient.sound _ (nullSetoid E hd) x y

end Quotient

end Poincare4D.BingShrinking

#print axioms Poincare4D.BingShrinking.isClosed_nullRel
#print axioms Poincare4D.BingShrinking.isClosedMap_mk_nullSetoid
#print axioms Poincare4D.BingShrinking.t2Space_quotient_nullSetoid
#print axioms Poincare4D.BingShrinking.secondCountable_quotient_nullSetoid
#print axioms Poincare4D.BingShrinking.exists_nullQuotient
