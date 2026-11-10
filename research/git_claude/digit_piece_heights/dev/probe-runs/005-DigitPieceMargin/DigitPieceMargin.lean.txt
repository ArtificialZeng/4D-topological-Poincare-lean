import DigitPieceMarginTarget
import DigitPieceHeights

/-!
# Ideal design P4a′: Cantor-valued heights with a deeper gap margin (proof)

`digitPieceMargin_holds : digitPieceMarginTarget`. The construction is that of `DigitPieceHeights`; the only change
in the step is the depth handed to `common_margin`: `sup |word| + m + 1` instead of `sup |word| + 1`.

* **The step** (`exists_stepM`): next labels `next S s b`, values from an injective sequence of exit levels near the
  parent's value, the relevel on the nonempty next pieces, and the new scale
  `min (ε/2) (separation/8) (gap-free radius/4)` with the gap-free radius for word length `≤ sup |word| + m`.
* **Sides.** For every gap `v` of word length `≤ |word ℓ| + m` the value and every `y` within `4 ε` of it avoid the
  closed gap, an interval, so they lie on the same side (`onSide_of_margin`).
* **Every stage is a first stage** (`seqM_add`): the sequence from stage `j` is the sequence started at stage `j`.
  So the limit equals `θ j` off the interiors of the pieces of `s j`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.DigitPieceHeights

open Set Metric Filter Topology
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint leftEndpoint_lt_rightEndpoint)
open Poincare4D.BingShrinking.Whitehead (exists_relevel_finset exists_uniform_limit)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels exists_exitLevels_near)
open Poincare4D.PieceTreeHeights (exists_sep common_margin)

section

variable {X : Type} [MetricSpace X] {Lab : Type} [DecidableEq Lab] {S : DigitPieceSystem X Lab} {m : ℕ}

/-- The transition relation of one step, margin depth `m`. -/
def StepRelM (m : ℕ) (S : DigitPieceSystem X Lab) (s : Finset Lab) (θ : X → ℝ) (b : Lab → ℝ) (ε : ℝ)
    (θ' : X → ℝ) (b' : Lab → ℝ) (ε' : ℝ) : Prop :=
  StageInvM m S (next S s b) θ' b' ε' ∧ ε' ≤ ε / 2 ∧
  (∀ ℓ' ∈ next S s b, |b' ℓ' - b (S.par ℓ')| < ε) ∧
  (∀ p, (∀ ℓ ∈ s, p ∉ interior (S.K ℓ)) → θ' p = θ p) ∧
  (∀ p, |θ' p - θ p| ≤ ε)

/-- **The step.** -/
theorem exists_stepM (s : Finset Lab) (θ : X → ℝ) (b : Lab → ℝ) (ε : ℝ) (hinv : StageInvM m S s θ b ε) :
    ∃ q : (X → ℝ) × (Lab → ℝ) × ℝ, StepRelM m S s θ b ε q.1 q.2.1 q.2.2 := by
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
  let M : ℕ := s'.sup (fun ℓ' => (S.word ℓ').length) + m + 1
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
    show v.length < s'.sup (fun ℓ' => (S.word ℓ').length) + m + 1
    omega
  · intro p hp
    refine hθ'out p fun ℓ' h hpi => ?_
    exact hp (S.par ℓ') (hpar ℓ' (ht ℓ' h)) (hrU ℓ' h hpi)

/-! ### The sequence -/

/-- A stage: realized labels, a height, values and scale with the invariant. -/
structure StateM (m : ℕ) (S : DigitPieceSystem X Lab) where
  s : Finset Lab
  θ : X → ℝ
  b : Lab → ℝ
  ε : ℝ
  inv : StageInvM m S s θ b ε

/-- The ONE chosen step from a stage. -/
def stepQM (st : StateM m S) : (X → ℝ) × (Lab → ℝ) × ℝ :=
  Classical.choose (exists_stepM st.s st.θ st.b st.ε st.inv)

theorem stepQM_spec (st : StateM m S) :
    StepRelM m S st.s st.θ st.b st.ε (stepQM st).1 (stepQM st).2.1 (stepQM st).2.2 :=
  Classical.choose_spec (exists_stepM st.s st.θ st.b st.ε st.inv)

/-- The next stage, from the SAME chosen step. -/
def nextStateM (st : StateM m S) : StateM m S :=
  ⟨next S st.s st.b, (stepQM st).1, (stepQM st).2.1, (stepQM st).2.2, (stepQM_spec st).1⟩

/-- The stages. -/
def seqM (s0 : StateM m S) (j : ℕ) : StateM m S :=
  Nat.rec (motive := fun _ => StateM m S) s0 (fun _ st => nextStateM st) j

theorem seqM_succ (s0 : StateM m S) (j : ℕ) : seqM s0 (j + 1) = nextStateM (seqM s0 j) := rfl

theorem seqM_s (s0 : StateM m S) (j : ℕ) : (seqM s0 (j + 1)).s = next S (seqM s0 j).s (seqM s0 j).b := rfl

theorem seqM_step (s0 : StateM m S) (j : ℕ) :
    StepRelM m S (seqM s0 j).s (seqM s0 j).θ (seqM s0 j).b (seqM s0 j).ε
      (seqM s0 (j + 1)).θ (seqM s0 (j + 1)).b (seqM s0 (j + 1)).ε :=
  stepQM_spec (seqM s0 j)

/-- The sequence from stage `j` is the sequence started at stage `j`. -/
theorem seqM_add (s0 : StateM m S) (j : ℕ) : ∀ n : ℕ, seqM s0 (j + n) = seqM (seqM s0 j) n
  | 0 => rfl
  | n + 1 => by
    have e : j + (n + 1) = (j + n) + 1 := by ring
    rw [e, seqM_succ, seqM_succ, seqM_add s0 j n]

/-! ### The budget and the limit -/

theorem seqM_eps_pos (s0 : StateM m S) (j : ℕ) : 0 < (seqM s0 j).ε := (seqM s0 j).inv.2.2.2.1

theorem seqM_eps_geom (s0 : StateM m S) (j : ℕ) :
    ∀ n : ℕ, (seqM s0 (n + j)).ε ≤ (seqM s0 j).ε * (1 / 2) ^ n := by
  intro n
  induction n with
  | zero => rw [Nat.zero_add, pow_zero, mul_one]
  | succ n ih =>
    have h := (seqM_step s0 (n + j)).2.1
    have e1 : n + 1 + j = n + j + 1 := by ring
    rw [e1, pow_succ]
    calc (seqM s0 (n + j + 1)).ε ≤ (seqM s0 (n + j)).ε / 2 := h
      _ ≤ (seqM s0 j).ε * (1 / 2) ^ n / 2 := by linarith
      _ = (seqM s0 j).ε * ((1 / 2) ^ n * (1 / 2)) := by ring

theorem seqM_summable (s0 : StateM m S) : Summable fun j => (seqM s0 j).ε := by
  refine Summable.of_nonneg_of_le (fun j => (seqM_eps_pos s0 j).le) (fun j => ?_)
    (summable_geometric_two.mul_left (seqM s0 0).ε)
  have := seqM_eps_geom s0 0 j
  simpa using this

theorem seqM_tail (s0 : StateM m S) (j : ℕ) : ∑' n : ℕ, (seqM s0 (n + j)).ε ≤ 2 * (seqM s0 j).ε := by
  have hs : Summable fun n => (seqM s0 (n + j)).ε := (summable_nat_add_iff j).2 (seqM_summable s0)
  calc ∑' n : ℕ, (seqM s0 (n + j)).ε ≤ ∑' n : ℕ, (seqM s0 j).ε * (1 / 2) ^ n :=
        hs.tsum_le_tsum (seqM_eps_geom s0 j) (summable_geometric_two.mul_left _)
    _ = (seqM s0 j).ε * 2 := by rw [tsum_mul_left, tsum_geometric_two]
    _ = 2 * (seqM s0 j).ε := by ring

/-- Every realized piece lies in a piece of the first stage. -/
theorem existsM_root (s0 : StateM m S) : ∀ (j : ℕ), ∀ ℓ ∈ (seqM s0 j).s, ∃ ℓ₀ ∈ s0.s, S.K ℓ ⊆ S.K ℓ₀
  | 0, ℓ, h => ⟨ℓ, h, subset_rfl⟩
  | j + 1, ℓ, h => by
    rw [seqM_s] at h
    obtain ⟨hp, hsub⟩ := mem_next h
    obtain ⟨ℓ₀, h₀, hK⟩ := existsM_root s0 j _ hp
    exact ⟨ℓ₀, h₀, ((S.sub_nest _ _ ℓ hsub).trans interior_subset).trans hK⟩

theorem seqM_fixed_off_roots (s0 : StateM m S) {p : X} (hp : ∀ ℓ ∈ s0.s, p ∉ interior (S.K ℓ)) :
    ∀ j, (seqM s0 j).θ p = s0.θ p := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih]
    refine (seqM_step s0 j).2.2.2.1 p fun ℓ hℓ hi => ?_
    obtain ⟨ℓ₀, h₀, hK⟩ := existsM_root s0 j ℓ hℓ
    exact hp ℓ₀ h₀ (interior_mono hK hi)

/-- Off the interiors of the pieces of stage `j`, every later height equals `θ j`. -/
theorem seqM_fixed_off (s0 : StateM m S) (j : ℕ) {p : X} (hp : ∀ ℓ ∈ (seqM s0 j).s, p ∉ interior (S.K ℓ))
    (n : ℕ) : (seqM s0 (j + n)).θ p = (seqM s0 j).θ p := by
  rw [seqM_add]
  exact seqM_fixed_off_roots (seqM s0 j) hp n

end

/-- **Cantor-valued heights on a digit-dependent piece system, margin depth `m`** (frozen
`digitPieceMarginTarget`). -/
theorem digitPieceMargin_holds : digitPieceMarginTarget := by
  intro m X _ Lab _ S s₀ θ₀ b₀ ε₀ h0
  let s0 : StateM m S := ⟨s₀, θ₀, b₀, ε₀, h0⟩
  let θ : ℕ → X → ℝ := fun j => (seqM s0 j).θ
  let ε : ℕ → ℝ := fun j => (seqM s0 j).ε
  have hθc : ∀ j, Continuous (θ j) := fun j => (seqM s0 j).inv.1
  have hsum : Summable ε := seqM_summable s0
  have hstep : ∀ q x, |θ (q + 1) x - θ q x| ≤ ε q := fun q x => (seqM_step s0 q).2.2.2.2 x
  obtain ⟨θInf, hcont, hbound⟩ := exists_uniform_limit θ hθc ε hsum hstep
  have htail : ∀ j, ∑' n : ℕ, ε (n + j) ≤ 2 * ε j := seqM_tail s0
  have hbound' : ∀ (j : ℕ) (p : X), |θInf p - θ j p| ≤ 2 * ε j := fun j p => (hbound j p).trans (htail j)
  have hpos : ∀ j, 0 < ε j := seqM_eps_pos s0
  have hunif : TendstoUniformly θ θInf atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [(tendsto_sum_nat_add ε).eventually (gt_mem_nhds hδ)] with q hq x
    rw [Real.dist_eq]
    exact (hbound q x).trans_lt hq
  have hpiece : ∀ j, ∀ ℓ ∈ (seqM s0 j).s, ∀ p ∈ S.K ℓ, |θInf p - (seqM s0 j).b ℓ| ≤ 2 * ε j := by
    intro j ℓ hℓ p hp
    have hc : θ j p = (seqM s0 j).b ℓ := (seqM s0 j).inv.2.1 ℓ hℓ p hp
    have h1 := hbound' j p
    rwa [hc] at h1
  have hside : ∀ j, ∀ ℓ ∈ (seqM s0 j).s, ∀ p ∈ S.K ℓ, ∀ v : List Bool, v.length ≤ (S.word ℓ).length + m →
      OnSide v (side v ((seqM s0 j).b ℓ)) (θInf p) := by
    intro j ℓ hℓ p hp v hv
    have h1 := hpiece j ℓ hℓ p hp
    exact onSide_of_margin (δ := 4 * ε j) (by linarith [hpos j])
      (fun y hy => (seqM s0 j).inv.2.2.2.2.2.1 ℓ hℓ y hy v hv)
  have hsepInf : ∀ j, ∀ ℓ ∈ (seqM s0 j).s, ∀ ℓ' ∈ (seqM s0 j).s, ℓ ≠ ℓ' →
      ∀ p ∈ S.K ℓ, ∀ p' ∈ S.K ℓ', 4 * ε j ≤ |θInf p - θInf p'| := by
    intro j ℓ hℓ ℓ' hℓ' hne p hp p' hp'
    have hs : 8 * ε j ≤ |(seqM s0 j).b ℓ - (seqM s0 j).b ℓ'| :=
      (seqM s0 j).inv.2.2.2.2.1 ℓ hℓ ℓ' hℓ' hne
    have n1 := abs_le.1 (hpiece j ℓ hℓ p hp)
    have n2 := abs_le.1 (hpiece j ℓ' hℓ' p' hp')
    rcases abs_cases ((seqM s0 j).b ℓ - (seqM s0 j).b ℓ') with ⟨hab, -⟩ | ⟨hab, -⟩ <;> rw [hab] at hs
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  refine ⟨fun j => (seqM s0 j).s, θ, fun j => (seqM s0 j).b, ε, θInf, rfl, rfl, rfl, rfl,
    fun j => seqM_s s0 j, fun j => (seqM s0 j).inv, fun j => (seqM_step s0 j).2.1,
    fun j ℓ hℓ => (seqM_step s0 j).2.2.1 ℓ (by rw [← seqM_s]; exact hℓ), fun j => (seqM_step s0 j).2.2.2.1,
    hstep, hcont, hunif, hbound', ?_, ?_, hsepInf, ?_, ?_⟩
  · intro j p hp
    have hfix : ∀ n, θ (j + n) p = θ j p := fun n => seqM_fixed_off s0 j hp n
    by_contra hne
    have hd : 0 < |θInf p - θ j p| := abs_pos.2 (sub_ne_zero.2 hne)
    have hεj : 0 < ε j := hpos j
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hd (by linarith : (0 : ℝ) < 2 * ε j))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := hbound' (j + n) p
    rw [hfix n] at h1
    have h3 : ε (j + n) ≤ ε j * (1 / 2) ^ n := by
      have := seqM_eps_geom s0 j n
      rwa [Nat.add_comm n j] at this
    have h4 : 2 * ε j * (1 / 2) ^ n < |θInf p - θ j p| := by
      rw [lt_div_iff₀ (by linarith)] at hn
      linarith
    linarith
  · intro j ℓ hℓ p hp
    have h1 := hpiece j ℓ hℓ p hp
    refine ⟨h1, fun v hv => ⟨?_, hside j ℓ hℓ p hp v hv⟩⟩
    exact (seqM s0 j).inv.2.2.2.2.2.1 ℓ hℓ (θInf p) (by linarith [hpos j]) v hv
  · intro j ℓ hℓ d ℓ' hsub p hp hon
    have hpℓ : p ∈ S.K ℓ := interior_subset (S.sub_nest ℓ d ℓ' hsub hp)
    have hd : d = side (S.word ℓ) ((seqM s0 j).b ℓ) :=
      onSide_unique hon (hside j ℓ hℓ p hpℓ (S.word ℓ) (Nat.le_add_right _ _))
    show ℓ' ∈ (seqM s0 (j + 1)).s
    rw [seqM_s]
    exact Finset.mem_biUnion.2 ⟨ℓ, hℓ, hd ▸ hsub⟩
  · intro Γ hΓ p hp p' hp' heq
    by_contra hne
    obtain ⟨j, ℓ, hℓ, ℓ', hℓ', hll, hpi, hpi'⟩ := hΓ p hp p' hp' hne
    have := hsepInf j ℓ hℓ ℓ' hℓ' hll p hpi p' hpi'
    rw [heq, sub_self, abs_zero] at this
    linarith [hpos j]

end Poincare4D.DigitPieceHeights
