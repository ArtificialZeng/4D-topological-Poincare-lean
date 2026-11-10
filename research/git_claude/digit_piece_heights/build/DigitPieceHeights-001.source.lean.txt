import DigitPieceHeightsTarget
import PieceTreeHeights

/-!
# Ideal design P4a: Cantor-valued heights when the next pieces depend on the values (proof)

`digitPieceHeights_holds : digitPieceHeightsTarget`. The structure is that of `PieceTreeHeights`; the state now
carries the finite set of realized labels.

* **The step** (`exists_step`). The next labels are `next S s b`. Every one has its parent in `s`. Values come from an
  injective sequence of exit levels near the parent's value, taken at a code that is injective on the next labels.
  The relevel runs on the nonempty next pieces inside the parent interiors. Two next pieces are disjoint: same
  parent, by `sub_disjoint` (they are children for the same digit); different parents, because the parents are.
* **Sides.** A value and every `y` within `4 ε` of it avoid the closed gap of the label's word, which is an interval.
  So they lie on the same side of it.
* **Exactness.** A child at a point whose limit height is on the digit's side has the digit of the parent's value,
  so it is one of the next labels.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.DigitPieceHeights

open Set Metric Filter Topology
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint leftEndpoint_lt_rightEndpoint)
open Poincare4D.BingShrinking.Whitehead (exists_relevel_finset exists_uniform_limit)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels exists_exitLevels_near)
open Poincare4D.PieceTreeHeights (exists_sep common_margin)

/-! ### Sides of a gap -/

theorem left_mem_closedGap (w : List Bool) : leftEndpoint w ∈ closedGap w :=
  ⟨le_rfl, (leftEndpoint_lt_rightEndpoint w).le⟩

theorem right_mem_closedGap (w : List Bool) : rightEndpoint w ∈ closedGap w :=
  ⟨(leftEndpoint_lt_rightEndpoint w).le, le_rfl⟩

/-- A value and a point within the margin lie on the same side of the gap. -/
theorem onSide_of_margin {w : List Bool} {a t δ : ℝ} (ht : |t - a| < δ)
    (hm : ∀ y : ℝ, |y - a| < δ → y ∉ closedGap w) : OnSide w (side w a) t := by
  have hlr := leftEndpoint_lt_rightEndpoint w
  have hδ : 0 < δ := lt_of_le_of_lt (abs_nonneg _) ht
  have ha : a ∉ closedGap w := hm a (by rw [sub_self, abs_zero]; exact hδ)
  have htg : t ∉ closedGap w := hm t ht
  obtain ⟨t1, t2⟩ := abs_lt.1 ht
  unfold OnSide side
  by_cases hs : rightEndpoint w < a
  · simp only [decide_eq_true hs, ↓reduceIte]
    by_contra hcon
    have h1 : t ≤ rightEndpoint w := not_lt.1 hcon
    have h2 : t < leftEndpoint w := by
      by_contra h
      exact htg ⟨not_lt.1 h, h1⟩
    exact hm (rightEndpoint w) (by rw [abs_lt]; constructor <;> linarith) (right_mem_closedGap w)
  · rw [decide_eq_false hs]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : a ≤ rightEndpoint w := not_lt.1 hs
    have h1 : a < leftEndpoint w := by
      by_contra h
      exact ha ⟨not_lt.1 h, h0⟩
    by_contra hcon
    have h2 : leftEndpoint w ≤ t := not_lt.1 hcon
    exact hm (leftEndpoint w) (by rw [abs_lt]; constructor <;> linarith) (left_mem_closedGap w)

theorem onSide_unique {w : List Bool} {d d' : Bool} {t : ℝ} (h : OnSide w d t) (h' : OnSide w d' t) : d = d' := by
  have hlr := leftEndpoint_lt_rightEndpoint w
  unfold OnSide at h h'
  cases d <;> cases d' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h h' <;> first | rfl | (exfalso; linarith)

section

variable {X : Type} [MetricSpace X] {Lab : Type} [DecidableEq Lab] {S : DigitPieceSystem X Lab}

theorem mem_next {s : Finset Lab} {b : Lab → ℝ} {ℓ' : Lab} (h : ℓ' ∈ next S s b) :
    S.par ℓ' ∈ s ∧ ℓ' ∈ S.sub (S.par ℓ') (side (S.word (S.par ℓ')) (b (S.par ℓ'))) := by
  obtain ⟨ℓ, hℓ, hsub⟩ := Finset.mem_biUnion.1 h
  have hp := S.sub_par ℓ _ ℓ' hsub
  rw [hp]
  exact ⟨hℓ, hsub⟩

/-- The transition relation of one step. -/
def StepRel (S : DigitPieceSystem X Lab) (s : Finset Lab) (θ : X → ℝ) (b : Lab → ℝ) (ε : ℝ)
    (θ' : X → ℝ) (b' : Lab → ℝ) (ε' : ℝ) : Prop :=
  StageInv S (next S s b) θ' b' ε' ∧ ε' ≤ ε / 2 ∧
  (∀ ℓ' ∈ next S s b, |b' ℓ' - b (S.par ℓ')| < ε) ∧
  (∀ p, (∀ ℓ ∈ s, p ∉ interior (S.K ℓ)) → θ' p = θ p) ∧
  (∀ p, |θ' p - θ p| ≤ ε)

/-- **The step.** -/
theorem exists_step (s : Finset Lab) (θ : X → ℝ) (b : Lab → ℝ) (ε : ℝ) (hinv : StageInv S s θ b ε) :
    ∃ q : (X → ℝ) × (Lab → ℝ) × ℝ, StepRel S s θ b ε q.1 q.2.1 q.2.2 := by
  classical
  obtain ⟨hθc, hθb, hbex, hε, hsep, -, hdisj⟩ := hinv
  set s' := next S s b with hs'
  -- values
  have hy : ∀ ℓ : Lab, ∃ y : ℕ → ℝ, ℓ ∈ s →
      Function.Injective y ∧ ∀ n, y n ∈ cantorExitLevels ∧ |y n - b ℓ| < ε := by
    intro ℓ
    by_cases hℓ : ℓ ∈ s
    · obtain ⟨y, hyinj, hyp⟩ := exists_exitLevels_near (hbex ℓ hℓ).1.1 hε (∅ : Finset ℝ)
      exact ⟨y, fun _ => ⟨hyinj, fun n => ⟨(hyp n).1, (hyp n).2.1⟩⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hℓ⟩
  choose y hyspec using hy
  let code : Lab → ℕ := fun ℓ' => if h : ℓ' ∈ s' then ((s'.equivFin ⟨ℓ', h⟩ : Fin _) : ℕ) else 0
  have hcode : ∀ ℓ' ∈ s', ∀ ℓ'' ∈ s', code ℓ' = code ℓ'' → ℓ' = ℓ'' := by
    intro ℓ' h' ℓ'' h'' hc
    simp only [code, h', h'', ↓reduceDIte] at hc
    have := s'.equivFin.injective (Fin.ext hc)
    exact congrArg Subtype.val this
  let b' : Lab → ℝ := fun ℓ' => y (S.par ℓ') (code ℓ')
  have hpar : ∀ ℓ' ∈ s', S.par ℓ' ∈ s := fun ℓ' h => (mem_next h).1
  have hb'near : ∀ ℓ' ∈ s', |b' ℓ' - b (S.par ℓ')| < ε := fun ℓ' h => ((hyspec _ (hpar ℓ' h)).2 _).2
  have hb'ex : ∀ ℓ' ∈ s', b' ℓ' ∈ cantorExitLevels := fun ℓ' h => ((hyspec _ (hpar ℓ' h)).2 _).1
  have hb'inj : ∀ ℓ' ∈ s', ∀ ℓ'' ∈ s', b' ℓ' = b' ℓ'' → ℓ' = ℓ'' := by
    intro ℓ' h' ℓ'' h'' heq
    by_cases hp : S.par ℓ' = S.par ℓ''
    · have h1 : y (S.par ℓ') (code ℓ') = y (S.par ℓ') (code ℓ'') := by
        have : b' ℓ'' = y (S.par ℓ') (code ℓ'') := by simp only [b', hp]
        rw [← this]; exact heq
      exact hcode ℓ' h' ℓ'' h'' ((hyspec _ (hpar ℓ' h')).1 h1)
    · exfalso
      have sp := hsep _ (hpar ℓ' h') _ (hpar ℓ'' h'') hp
      have n1 := abs_lt.1 (hb'near ℓ' h')
      have n2 := abs_lt.1 (hb'near ℓ'' h'')
      have : b' ℓ' = b' ℓ'' := heq
      rcases abs_cases (b (S.par ℓ') - b (S.par ℓ'')) with ⟨hab, -⟩ | ⟨hab, -⟩ <;> rw [hab] at sp <;> linarith
  -- the next pieces
  have hnest : ∀ ℓ' ∈ s', S.K ℓ' ⊆ interior (S.K (S.par ℓ')) := fun ℓ' h =>
    S.sub_nest _ _ ℓ' (mem_next h).2
  have hdisj' : ∀ ℓ' ∈ s', ∀ ℓ'' ∈ s', ℓ' ≠ ℓ'' → Disjoint (S.K ℓ') (S.K ℓ'') := by
    intro ℓ' h' ℓ'' h'' hne
    by_cases hp : S.par ℓ' = S.par ℓ''
    · have m1 := (mem_next h').2
      have m2 := (mem_next h'').2
      rw [← hp] at m2
      exact S.sub_disjoint _ _ ℓ' m1 ℓ'' m2 hne
    · exact (hdisj _ (hpar ℓ' h') _ (hpar ℓ'' h'') hp).mono ((hnest ℓ' h').trans interior_subset)
        ((hnest ℓ'' h'').trans interior_subset)
  -- the relevel
  let t : Finset Lab := s'.filter (fun ℓ' => (S.K ℓ').Nonempty)
  have ht : ∀ ℓ' ∈ t, ℓ' ∈ s' := fun ℓ' h => (Finset.mem_filter.1 h).1
  have hc : ∀ ℓ' ∈ t, ∀ x ∈ interior (S.K (S.par ℓ')), θ x = b (S.par ℓ') :=
    fun ℓ' h x hx => hθb _ (hpar ℓ' (ht ℓ' h)) x (interior_subset hx)
  obtain ⟨r, hr, hrU, θ', hθ'c, hθ'K, hθ'out, hθ'M⟩ :=
    exists_relevel_finset (θ := θ) hθc t (K := S.K)
      (U := fun ℓ' => interior (S.K (S.par ℓ'))) (c := fun ℓ' => b (S.par ℓ')) (v := b')
      (fun ℓ' _ => S.isCompact ℓ') (fun ℓ' h => (Finset.mem_filter.1 h).2) (fun _ _ => isOpen_interior)
      (fun ℓ' h => hnest ℓ' (ht ℓ' h)) hc
      (fun ℓ' h ℓ'' h'' hne => hdisj' ℓ' (ht ℓ' h) ℓ'' (ht ℓ'' h'') hne) hε.le
      (fun ℓ' h => (hb'near ℓ' (ht ℓ' h)).le)
  -- the new scale
  obtain ⟨σ, hσ, hσsep⟩ := exists_sep (ι := ↥s') (f := fun x => b' x.1)
    (fun x x' h => Subtype.ext (hb'inj x.1 x.2 x'.1 x'.2 h))
  let M : ℕ := s'.sup (fun ℓ' => (S.word ℓ').length) + 1
  obtain ⟨ρ, hρ, hρgap⟩ := common_margin (ι := ↥s') (a := fun x => b' x.1) (fun x => hb'ex x.1 x.2) M
  let ε' := min (ε / 2) (min (σ / 8) (ρ / 4))
  have hε'pos : 0 < ε' := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε'1 : ε' ≤ ε / 2 := min_le_left _ _
  have hε'2 : ε' ≤ σ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'3 : ε' ≤ ρ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨(θ', b', ε'), ⟨hθ'c, ?_, hb'ex, hε'pos, ?_, ?_, hdisj'⟩, hε'1, hb'near, ?_, hθ'M⟩
  · intro ℓ' h p hp
    exact hθ'K ℓ' (Finset.mem_filter.2 ⟨h, ⟨p, hp⟩⟩) p hp
  · intro ℓ' h ℓ'' h'' hne
    have := hσsep ⟨ℓ', h⟩ ⟨ℓ'', h''⟩ (fun e => hne (congrArg Subtype.val e))
    linarith
  · intro ℓ' h y' hy' v hv
    refine hρgap ⟨ℓ', h⟩ y' (by linarith) v ?_
    have : (S.word ℓ').length ≤ s'.sup (fun ℓ' => (S.word ℓ').length) :=
      Finset.le_sup (f := fun ℓ' => (S.word ℓ').length) h
    show v.length < s'.sup (fun ℓ' => (S.word ℓ').length) + 1
    omega
  · intro p hp
    refine hθ'out p fun ℓ' h hpi => ?_
    exact hp (S.par ℓ') (hpar ℓ' (ht ℓ' h)) (hrU ℓ' h hpi)

/-! ### The sequence -/

/-- A stage: realized labels, a height, values and scale with the invariant. -/
structure State (S : DigitPieceSystem X Lab) where
  s : Finset Lab
  θ : X → ℝ
  b : Lab → ℝ
  ε : ℝ
  inv : StageInv S s θ b ε

/-- The ONE chosen step from a stage. -/
def stepQ (st : State S) : (X → ℝ) × (Lab → ℝ) × ℝ :=
  Classical.choose (exists_step st.s st.θ st.b st.ε st.inv)

theorem stepQ_spec (st : State S) :
    StepRel S st.s st.θ st.b st.ε (stepQ st).1 (stepQ st).2.1 (stepQ st).2.2 :=
  Classical.choose_spec (exists_step st.s st.θ st.b st.ε st.inv)

/-- The next stage, from the SAME chosen step. -/
def nextState (st : State S) : State S :=
  ⟨next S st.s st.b, (stepQ st).1, (stepQ st).2.1, (stepQ st).2.2, (stepQ_spec st).1⟩

/-- The stages. -/
def seqState (s0 : State S) (j : ℕ) : State S :=
  Nat.rec (motive := fun _ => State S) s0 (fun _ st => nextState st) j

theorem seq_succ (s0 : State S) (j : ℕ) : seqState s0 (j + 1) = nextState (seqState s0 j) := rfl

theorem seq_s (s0 : State S) (j : ℕ) :
    (seqState s0 (j + 1)).s = next S (seqState s0 j).s (seqState s0 j).b := rfl

theorem seq_step (s0 : State S) (j : ℕ) :
    StepRel S (seqState s0 j).s (seqState s0 j).θ (seqState s0 j).b (seqState s0 j).ε
      (seqState s0 (j + 1)).θ (seqState s0 (j + 1)).b (seqState s0 (j + 1)).ε :=
  stepQ_spec (seqState s0 j)

/-! ### The budget and the limit -/

theorem seq_eps_pos (s0 : State S) (j : ℕ) : 0 < (seqState s0 j).ε := (seqState s0 j).inv.2.2.2.1

theorem seq_eps_geom (s0 : State S) (j : ℕ) :
    ∀ n : ℕ, (seqState s0 (n + j)).ε ≤ (seqState s0 j).ε * (1 / 2) ^ n := by
  intro n
  induction n with
  | zero => rw [Nat.zero_add, pow_zero, mul_one]
  | succ n ih =>
    have h := (seq_step s0 (n + j)).2.1
    have e1 : n + 1 + j = n + j + 1 := by ring
    rw [e1, pow_succ]
    calc (seqState s0 (n + j + 1)).ε ≤ (seqState s0 (n + j)).ε / 2 := h
      _ ≤ (seqState s0 j).ε * (1 / 2) ^ n / 2 := by linarith
      _ = (seqState s0 j).ε * ((1 / 2) ^ n * (1 / 2)) := by ring

theorem seq_summable (s0 : State S) : Summable fun j => (seqState s0 j).ε := by
  refine Summable.of_nonneg_of_le (fun j => (seq_eps_pos s0 j).le) (fun j => ?_)
    (summable_geometric_two.mul_left (seqState s0 0).ε)
  have := seq_eps_geom s0 0 j
  simpa using this

theorem seq_tail (s0 : State S) (j : ℕ) : ∑' n : ℕ, (seqState s0 (n + j)).ε ≤ 2 * (seqState s0 j).ε := by
  have hs : Summable fun n => (seqState s0 (n + j)).ε := (summable_nat_add_iff j).2 (seq_summable s0)
  calc ∑' n : ℕ, (seqState s0 (n + j)).ε ≤ ∑' n : ℕ, (seqState s0 j).ε * (1 / 2) ^ n :=
        hs.tsum_le_tsum (seq_eps_geom s0 j) (summable_geometric_two.mul_left _)
    _ = (seqState s0 j).ε * 2 := by rw [tsum_mul_left, tsum_geometric_two]
    _ = 2 * (seqState s0 j).ε := by ring

/-- Every realized piece lies in a piece of the first stage. -/
theorem exists_root (s0 : State S) : ∀ (j : ℕ), ∀ ℓ ∈ (seqState s0 j).s, ∃ ℓ₀ ∈ s0.s, S.K ℓ ⊆ S.K ℓ₀
  | 0, ℓ, h => ⟨ℓ, h, subset_rfl⟩
  | j + 1, ℓ, h => by
    rw [seq_s] at h
    obtain ⟨hp, hsub⟩ := mem_next h
    obtain ⟨ℓ₀, h₀, hK⟩ := exists_root s0 j _ hp
    exact ⟨ℓ₀, h₀, ((S.sub_nest _ _ ℓ hsub).trans interior_subset).trans hK⟩

theorem seq_fixed_off_roots (s0 : State S) {p : X} (hp : ∀ ℓ ∈ s0.s, p ∉ interior (S.K ℓ)) :
    ∀ j, (seqState s0 j).θ p = s0.θ p := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih]
    refine (seq_step s0 j).2.2.2.1 p fun ℓ hℓ hi => ?_
    obtain ⟨ℓ₀, h₀, hK⟩ := exists_root s0 j ℓ hℓ
    exact hp ℓ₀ h₀ (interior_mono hK hi)

end

/-- **Cantor-valued heights on a digit-dependent piece system** (frozen `digitPieceHeightsTarget`). -/
theorem digitPieceHeights_holds : digitPieceHeightsTarget := by
  intro X _ Lab _ S s₀ θ₀ b₀ ε₀ h0
  let s0 : State S := ⟨s₀, θ₀, b₀, ε₀, h0⟩
  let θ : ℕ → X → ℝ := fun j => (seqState s0 j).θ
  let ε : ℕ → ℝ := fun j => (seqState s0 j).ε
  have hθc : ∀ j, Continuous (θ j) := fun j => (seqState s0 j).inv.1
  have hsum : Summable ε := seq_summable s0
  have hstep : ∀ q x, |θ (q + 1) x - θ q x| ≤ ε q := fun q x => (seq_step s0 q).2.2.2.2 x
  obtain ⟨θInf, hcont, hbound⟩ := exists_uniform_limit θ hθc ε hsum hstep
  have htail : ∀ j, ∑' n : ℕ, ε (n + j) ≤ 2 * ε j := seq_tail s0
  have hbound' : ∀ (j : ℕ) (p : X), |θInf p - θ j p| ≤ 2 * ε j := fun j p => (hbound j p).trans (htail j)
  have hpos : ∀ j, 0 < ε j := seq_eps_pos s0
  have hunif : TendstoUniformly θ θInf atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [(tendsto_sum_nat_add ε).eventually (gt_mem_nhds hδ)] with q hq x
    rw [Real.dist_eq]
    exact (hbound q x).trans_lt hq
  have hpiece : ∀ j, ∀ ℓ ∈ (seqState s0 j).s, ∀ p ∈ S.K ℓ, |θInf p - (seqState s0 j).b ℓ| ≤ 2 * ε j := by
    intro j ℓ hℓ p hp
    have hc : θ j p = (seqState s0 j).b ℓ := (seqState s0 j).inv.2.1 ℓ hℓ p hp
    have h1 := hbound' j p
    rwa [hc] at h1
  have hside : ∀ j, ∀ ℓ ∈ (seqState s0 j).s, ∀ p ∈ S.K ℓ,
      OnSide (S.word ℓ) (side (S.word ℓ) ((seqState s0 j).b ℓ)) (θInf p) := by
    intro j ℓ hℓ p hp
    have h1 := hpiece j ℓ hℓ p hp
    exact onSide_of_margin (δ := 4 * ε j) (by linarith [hpos j])
      (fun y hy => (seqState s0 j).inv.2.2.2.2.2.1 ℓ hℓ y hy (S.word ℓ) le_rfl)
  have hsepInf : ∀ j, ∀ ℓ ∈ (seqState s0 j).s, ∀ ℓ' ∈ (seqState s0 j).s, ℓ ≠ ℓ' →
      ∀ p ∈ S.K ℓ, ∀ p' ∈ S.K ℓ', 4 * ε j ≤ |θInf p - θInf p'| := by
    intro j ℓ hℓ ℓ' hℓ' hne p hp p' hp'
    have hs : 8 * ε j ≤ |(seqState s0 j).b ℓ - (seqState s0 j).b ℓ'| :=
      (seqState s0 j).inv.2.2.2.2.1 ℓ hℓ ℓ' hℓ' hne
    have n1 := abs_le.1 (hpiece j ℓ hℓ p hp)
    have n2 := abs_le.1 (hpiece j ℓ' hℓ' p' hp')
    rcases abs_cases ((seqState s0 j).b ℓ - (seqState s0 j).b ℓ') with ⟨hab, -⟩ | ⟨hab, -⟩ <;> rw [hab] at hs
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  refine ⟨fun j => (seqState s0 j).s, θ, fun j => (seqState s0 j).b, ε, θInf, rfl, rfl, rfl, rfl,
    fun j => seq_s s0 j, fun j => (seqState s0 j).inv, fun j => (seq_step s0 j).2.1,
    fun j ℓ hℓ => (seq_step s0 j).2.2.1 ℓ (by rw [← seq_s]; exact hℓ), fun j => (seq_step s0 j).2.2.2.1,
    hstep, hcont, hunif, hbound', ?_, ?_, hsepInf, ?_, ?_⟩
  · intro p hp
    have hfix := seq_fixed_off_roots s0 hp
    by_contra hne
    have hd : 0 < |θInf p - θ₀ p| := abs_pos.2 (sub_ne_zero.2 hne)
    have hε0 : 0 < ε 0 := hpos 0
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hd (by linarith : (0 : ℝ) < 2 * ε 0))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := hbound' n p
    have h2 : θ n p = θ₀ p := hfix n
    rw [h2] at h1
    have h3 : ε n ≤ ε 0 * (1 / 2) ^ n := by simpa using seq_eps_geom s0 0 n
    have h4 : 2 * ε 0 * (1 / 2) ^ n < |θInf p - θ₀ p| := by
      rw [lt_div_iff₀ (by linarith)] at hn
      linarith
    linarith
  · intro j ℓ hℓ p hp
    have h1 := hpiece j ℓ hℓ p hp
    refine ⟨h1, fun v hv => ?_, hside j ℓ hℓ p hp⟩
    exact (seqState s0 j).inv.2.2.2.2.2.1 ℓ hℓ (θInf p) (by linarith [hpos j]) v hv
  · intro j ℓ hℓ d ℓ' hsub p hp hon
    have hpℓ : p ∈ S.K ℓ := interior_subset (S.sub_nest ℓ d ℓ' hsub hp)
    have hd : d = side (S.word ℓ) ((seqState s0 j).b ℓ) := onSide_unique hon (hside j ℓ hℓ p hpℓ)
    show ℓ' ∈ (seqState s0 (j + 1)).s
    rw [seq_s]
    exact Finset.mem_biUnion.2 ⟨ℓ, hℓ, hd ▸ hsub⟩
  · intro Γ hΓ p hp p' hp' heq
    by_contra hne
    obtain ⟨j, ℓ, hℓ, ℓ', hℓ', hll, hpi, hpi'⟩ := hΓ p hp p' hp' hne
    have := hsepInf j ℓ hℓ ℓ' hℓ' hll p hpi p' hpi'
    rw [heq, sub_self, abs_zero] at this
    linarith [hpos j]

end Poincare4D.DigitPieceHeights
