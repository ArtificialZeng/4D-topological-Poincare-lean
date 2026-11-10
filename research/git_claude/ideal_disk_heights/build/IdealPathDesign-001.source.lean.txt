import IdealPathDesignTarget
import IdealPathTrace

/-!
# Ideal design P2: path designs (proof)

`idealPathDesign_holds : idealPathDesignTarget`.

* Lists: `split_common` (a common head `p` of two lists that first differ after `a` is a head of `a`),
  `exists_first_diff` (two different lists of one length first differ somewhere), `step_eq`.
* `IsPathDesign.eq_of_prefix`: by (anti), a path over a word is never a proper prefix of another path over it.
* `IsPathDesign.ancestor`: reverse induction on the word with (ext); uniqueness because two prefixes of one list
  are comparable.
* `IsPathDesign.isRelDesign_relBelow`: (ext) of the relative design uses the ancestor and comparability; (anti)
  uses `split_common`.
* `uniformDesign`: finite by induction on the length (a union over the ports of images under `cons`); (ext) by `take`/`drop`; (anti) by
  `exists_first_diff` and `step_eq`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric
open Poincare4D.BingShrinking.Whitehead (stageT)

/-! ### Lists -/

/-- A common head `p` of two lists that first differ after the head `a` is a head of `a`. -/
theorem split_common {α : Type} : ∀ (p : List α) {a x y u v : List α} {b c : α},
    p ++ x = a ++ b :: u → p ++ y = a ++ c :: v → b ≠ c →
    ∃ a' : List α, a = p ++ a' ∧ x = a' ++ b :: u ∧ y = a' ++ c :: v
  | [], a, _, _, _, _, _, _, h1, h2, _ => ⟨a, rfl, h1, h2⟩
  | h :: p, [], x, y, u, v, b, c, h1, h2, hbc => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1 h2
    exact absurd (h1.1.symm.trans h2.1) hbc
  | h :: p, h' :: a, x, y, u, v, b, c, h1, h2, hbc => by
    simp only [List.cons_append, List.cons.injEq] at h1 h2
    obtain ⟨a', rfl, hx, hy⟩ := split_common p h1.2 h2.2 hbc
    exact ⟨a', by rw [h1.1, List.cons_append], hx, hy⟩

/-- Two different lists of one length first differ somewhere. -/
theorem exists_first_diff {α : Type} : ∀ (l l' : List α), l.length = l'.length → l ≠ l' →
    ∃ (q : List α) (a b : α) (t t' : List α), l = q ++ a :: t ∧ l' = q ++ b :: t' ∧ a ≠ b
  | [], [], _, h => absurd rfl h
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: l, b :: l', hlen, hne => by
    by_cases hab : a = b
    · subst hab
      have hlen' : l.length = l'.length := by simpa using hlen
      obtain ⟨q, x, y, t, t', h1, h2, hxy⟩ := exists_first_diff l l' hlen' (fun e => hne (by rw [e]))
      exact ⟨a :: q, x, y, t, t', congrArg (List.cons a) h1, congrArg (List.cons a) h2, hxy⟩
    · exact ⟨[], a, b, l, l', rfl, rfl, hab⟩

theorem step_eq {st st' : Step} (hn : st.n = st'.n) (hk : (st.k : ℕ) = (st'.k : ℕ)) (hs : st.s = st'.s) :
    st = st' := by
  obtain ⟨n, k, s⟩ := st
  obtain ⟨n', k', s'⟩ := st'
  have hn' : n = n' := hn
  subst hn'
  have hs' : s = s' := hs
  subst hs'
  have hk' : k = k' := Fin.ext hk
  rw [hk']

/-! ### Path designs -/

section

variable {P : List Bool → Set (List Step)}

theorem IsPathDesign.eq_of_prefix (hP : IsPathDesign P) {e : List Bool} {p p' : List Step} (hp : p ∈ P e)
    (hp' : p' ∈ P e) (h : p <+: p') : p = p' := by
  by_contra hne
  obtain ⟨q, st, st', t, t', e1, e2, -, hk⟩ := hP.anti e p hp p' hp' hne
  obtain ⟨x, hx⟩ := h
  rw [e1, e2, List.append_assoc] at hx
  have h2 := List.append_cancel_left hx
  rw [List.cons_append, List.cons.injEq] at h2
  obtain ⟨rfl, -⟩ := h2
  exact hk rfl

theorem IsPathDesign.disjoint_tubes (hP : IsPathDesign P) {e : List Bool} {p p' : List Step} (hp : p ∈ P e)
    (hp' : p' ∈ P e) (hne : p ≠ p') : Disjoint (pathMap p '' stageT) (pathMap p' '' stageT) := by
  obtain ⟨q, st, st', t, t', rfl, rfl, hn, hk⟩ := hP.anti e p hp p' hp' hne
  exact pathMap_siblings q t t' hn hk

/-- **The ancestor over a shorter word.** -/
theorem IsPathDesign.ancestor (hP : IsPathDesign P) (e : List Bool) : ∀ (w : List Bool), ∀ p' ∈ P (e ++ w),
    ∃ p ∈ P e, ∃ r : List Step, p' = p ++ r ∧ (w ≠ [] → r ≠ []) ∧ ∀ q ∈ P e, q <+: p' → q = p := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro p' hp'
    rw [List.append_nil] at hp'
    exact ⟨p', hp', [], (List.append_nil _).symm, fun h => absurd rfl h,
      fun q hq hqp => hP.eq_of_prefix hq hp' hqp⟩
  | append_singleton w d ih =>
    intro p' hp'
    rw [← List.append_assoc] at hp'
    obtain ⟨q', hq', r', hr', rfl⟩ := hP.ext (e ++ w) d p' hp'
    obtain ⟨p, hp, r₀, rfl, -, -⟩ := ih q' hq'
    refine ⟨p, hp, r₀ ++ r', List.append_assoc _ _ _, fun _ h => hr' (List.append_eq_nil_iff.1 h).2,
      fun q hq hqp => ?_⟩
    have hpp : p <+: p ++ r₀ ++ r' := (List.prefix_append p r₀).trans (List.prefix_append _ r')
    rcases List.prefix_or_prefix_of_prefix hqp hpp with h | h
    · exact hP.eq_of_prefix hq hp h
    · exact (hP.eq_of_prefix hp hq h).symm

theorem IsPathDesign.strict_nest (hP : IsPathDesign P) (e w : List Bool) (hw : w ≠ []) {p' : List Step}
    (hp' : p' ∈ P (e ++ w)) : ∃ p ∈ P e, pathMap p' '' stageT ⊆ pathMap p '' (univ ×ˢ ball (0 : ℂ) 2) := by
  obtain ⟨p, hp, r, rfl, hr, -⟩ := hP.ancestor e w p' hp'
  refine ⟨p, hp, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨pathMap r x, ⟨mem_univ _, mem_ball_zero_iff.2 (pathMap_norm_lt (hr hw) hx)⟩, ?_⟩
  rw [pathMap_append, Function.comp_apply]

/-- **The relative design below a tube.** -/
theorem IsPathDesign.isRelDesign_relBelow (hP : IsPathDesign P) {e : List Bool} {p : List Step}
    (hp : p ∈ P e) : IsRelDesign (relBelow P e p) where
  nil := by
    ext r
    show p ++ r ∈ P (e ++ []) ↔ r ∈ ({[]} : Set (List Step))
    rw [List.append_nil, mem_singleton_iff]
    constructor
    · intro h
      exact List.self_eq_append_right.1 (hP.eq_of_prefix hp h (List.prefix_append p r))
    · rintro rfl
      rw [List.append_nil]
      exact hp
  finite := fun w => (hP.finite (e ++ w)).preimage (List.append_right_injective p).injOn
  ext := by
    intro w d r hr
    have hr' : p ++ r ∈ P (e ++ w ++ [d]) := by
      have h : p ++ r ∈ P (e ++ (w ++ [d])) := hr
      rwa [← List.append_assoc] at h
    obtain ⟨q', hq', r', hr'ne, heq⟩ := hP.ext (e ++ w) d _ hr'
    obtain ⟨p₀, hp₀, r₀, rfl, -, -⟩ := hP.ancestor e w q' hq'
    have hpp : p = p₀ := by
      have h1 : p <+: p₀ ++ r₀ ++ r' := by
        rw [← heq]
        exact List.prefix_append p r
      have h2 : p₀ <+: p₀ ++ r₀ ++ r' := (List.prefix_append p₀ r₀).trans (List.prefix_append _ r')
      rcases List.prefix_or_prefix_of_prefix h1 h2 with h | h
      · exact hP.eq_of_prefix hp hp₀ h
      · exact (hP.eq_of_prefix hp₀ hp h).symm
    subst hpp
    refine ⟨r₀, hq', r', hr'ne, ?_⟩
    rw [List.append_assoc] at heq
    exact List.append_cancel_left heq
  anti := by
    intro w r hr r' hr' hne
    have hne' : p ++ r ≠ p ++ r' := fun h => hne (List.append_cancel_left h)
    obtain ⟨a, st, st', t, t', e1, e2, hn, hk⟩ := hP.anti (e ++ w) _ hr _ hr' hne'
    have hst : st ≠ st' := fun h => hk (by rw [h])
    obtain ⟨a', -, hx, hy⟩ := split_common p e1 e2 hst
    exact ⟨a', st, st', t, t', hx, hy, hn, hk⟩

end

/-! ### The uniform design -/

theorem uniform_finite (n₀ : ℕ) (s₀ : Bool) : ∀ N : ℕ,
    {l : List Step | l.length = N ∧ ∀ st ∈ l, st.n = n₀ ∧ st.s = s₀}.Finite
  | 0 => (finite_singleton ([] : List Step)).subset fun l hl => by
      rw [mem_singleton_iff]
      exact List.length_eq_zero_iff.1 hl.1
  | N + 1 => (finite_iUnion fun k : Fin n₀ =>
      (uniform_finite n₀ s₀ N).image (List.cons (⟨n₀, k, s₀⟩ : Step))).subset fun l hl => by
      obtain ⟨hlen, hall⟩ := hl
      cases l with
      | nil => simp at hlen
      | cons st l =>
        obtain ⟨hn, hs⟩ := hall st (List.mem_cons.2 (Or.inl rfl))
        obtain ⟨n, k, s⟩ := st
        have hn' : n = n₀ := hn
        have hs' : s = s₀ := hs
        subst hn'
        subst hs'
        exact mem_iUnion.2 ⟨k, l, ⟨by simpa using hlen,
          fun st' hst' => hall st' (List.mem_cons.2 (Or.inr hst'))⟩, rfl⟩

theorem isPathDesign_uniform (n₀ : ℕ) (s₀ : Bool) {m : ℕ} (hm : 0 < m) :
    IsPathDesign (uniformDesign n₀ s₀ m) where
  finite := fun e => uniform_finite n₀ s₀ _
  ext := by
    rintro e d p ⟨hlen, hall⟩
    have hlen' : p.length = m * (e.length + 1) + m := by
      rw [hlen, List.length_append, List.length_singleton]
      ring
    refine ⟨p.take (m * (e.length + 1)), ⟨?_, fun st hst => hall st (List.mem_of_mem_take hst)⟩,
      p.drop (m * (e.length + 1)), ?_, (List.take_append_drop _ p).symm⟩
    · rw [List.length_take, hlen']
      omega
    · intro h
      have h2 := congrArg List.length h
      rw [List.length_drop, hlen', List.length_nil] at h2
      omega
  anti := by
    rintro e p ⟨hlen, hall⟩ p' ⟨hlen', hall'⟩ hne
    obtain ⟨q, st, st', t, t', rfl, rfl, hst⟩ := exists_first_diff p p' (hlen.trans hlen'.symm) hne
    have h1 := hall st (by simp)
    have h2 := hall' st' (by simp)
    exact ⟨q, st, st', t, t', rfl, rfl, h1.1.trans h2.1.symm,
      fun hk => hst (step_eq (h1.1.trans h2.1.symm) hk (h1.2.trans h2.2.symm))⟩

theorem uniform_nonempty (n₀ : ℕ) (s₀ : Bool) (m : ℕ) (hn : 0 < n₀) (e : List Bool) :
    (uniformDesign n₀ s₀ m e).Nonempty :=
  ⟨List.replicate (m * (e.length + 1)) ⟨n₀, ⟨0, hn⟩, s₀⟩, by simp, fun st hst => by
    rw [List.eq_of_mem_replicate hst]
    exact ⟨rfl, rfl⟩⟩

/-- **Path designs** (frozen `idealPathDesignTarget`). -/
theorem idealPathDesign_holds : idealPathDesignTarget :=
  ⟨fun _ hP => ⟨fun _ _ hp _ hp' hne => hP.disjoint_tubes hp hp' hne,
      fun _ _ hp _ hp' h => hP.eq_of_prefix hp hp' h,
      fun e w p' hp' => hP.ancestor e w p' hp',
      fun e w hw _ hp' => hP.strict_nest e w hw hp',
      fun _ _ hp => hP.isRelDesign_relBelow hp⟩,
    fun n₀ s₀ _ hm => isPathDesign_uniform n₀ s₀ hm,
    fun n₀ s₀ m hn e => uniform_nonempty n₀ s₀ m hn e⟩

end Poincare4D.IdealDesign
