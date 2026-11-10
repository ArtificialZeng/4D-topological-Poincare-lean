import PieceTreeHeightsTarget

/-!
# Lead plan I4a: Cantor-valued heights on an abstract tree of pieces (proof)

`pieceTreeHeights_holds : pieceTreeHeightsTarget`. The proof is the accepted one for the original descendant pieces
(`TypeIIRelevelStep`, `TypeIIRelevelLimitSequence`, `TypeIIRelevelLimitAnalysis`), with the pieces abstract.

* **The step** (`exists_step`). For each parent, `exists_exitLevels_near` gives an injective sequence of Cantor exit
  levels within `ε` of its value. A child takes it at its code in the finite index type. Same parent: distinct by
  code. Different parents: distinct by the old `8 ε` separation. `exists_relevel_finset` runs on the nonempty child
  pieces inside the parent interiors. The new scale is `min (ε / 2) (min (σ / 8) (ρ / 4))`, with `σ` the finite
  separation and `ρ` the common gap margin.
* **The sequence.** ONE chosen step per stage, by dependent `Nat.rec`.
* **The limit.** Half-scale budget, `exists_uniform_limit`, tails `≤ 2 ε j`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.PieceTreeHeights

open Set Metric Filter Topology
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead (exists_relevel_finset exists_uniform_limit)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels exists_exitLevels_near
  exists_ball_avoiding_gaps)

/-- A positive finite separation for an injective real family on a finite type. -/
theorem exists_sep {ι : Type} [Fintype ι] {f : ι → ℝ} (hf : Function.Injective f) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ i i', i ≠ i' → σ ≤ |f i - f i'| := by
  classical
  let S : Finset (ι × ι) := (Finset.univ ×ˢ Finset.univ).filter (fun q => q.1 ≠ q.2)
  by_cases hS : S.Nonempty
  · refine ⟨(S.image (fun q => |f q.1 - f q.2|)).min' (hS.image _), ?_, fun i i' hii => ?_⟩
    · rw [Finset.lt_min'_iff]
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      exact abs_pos.2 (sub_ne_zero.2 (hf.ne (Finset.mem_filter.1 hq).2))
    · have hmem : (i, i') ∈ S :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hii⟩
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun q => |f q.1 - f q.2|) hmem)
  · refine ⟨1, one_pos, fun i i' hii => absurd ⟨(i, i'),
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hii⟩⟩ hS⟩

/-- A common gap margin for finitely many exit levels. -/
theorem common_margin {ι : Type} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, a i ∈ cantorExitLevels) (m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : ι) (y : ℝ), |y - a i| < δ → ∀ v : List Bool, v.length < m → y ∉ closedGap v := by
  classical
  choose δf hδpos hδ using fun i => exists_ball_avoiding_gaps (ha i) m
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · refine ⟨(Finset.univ.image δf).min' (hne.image _), ?_, fun i y hy v hv => hδ i y (lt_of_lt_of_le hy ?_) v hv⟩
    · rw [Finset.lt_min'_iff]
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact hδpos j
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem δf (Finset.mem_univ i))
  · exact ⟨1, one_pos, fun i => absurd ⟨i, Finset.mem_univ i⟩ hne⟩

section

variable {X : Type} [MetricSpace X] {ι : ℕ → Type} [∀ j, Fintype (ι j)] {par : ∀ j, ι (j + 1) → ι j}
  {K : ∀ j, ι j → Set X} {k : ℕ}

/-- The transition relation of one step. -/
def StepRel (par : ∀ j, ι (j + 1) → ι j) (K : ∀ j, ι j → Set X) (k j : ℕ) (θ : X → ℝ) (b : ι j → ℝ) (ε : ℝ)
    (θ' : X → ℝ) (b' : ι (j + 1) → ℝ) (ε' : ℝ) : Prop :=
  StageInv K k (j + 1) θ' b' ε' ∧ ε' ≤ ε / 2 ∧
  (∀ i : ι (j + 1), |b' i - b (par j i)| < ε) ∧
  (∀ p, (∀ i : ι j, p ∉ interior (K j i)) → θ' p = θ p) ∧
  (∀ p, |θ' p - θ p| ≤ ε)

/-- **The step.** -/
theorem exists_step (hT : IsPieceTree par K) (j : ℕ) (θ : X → ℝ) (b : ι j → ℝ) (ε : ℝ)
    (hinv : StageInv K k j θ b ε) :
    ∃ q : (X → ℝ) × (ι (j + 1) → ℝ) × ℝ, StepRel par K k j θ b ε q.1 q.2.1 q.2.2 := by
  classical
  obtain ⟨hθc, hθb, hbex, hε, hsep, -⟩ := hinv
  -- new values
  choose y hyinj hy using fun p : ι j => exists_exitLevels_near (hbex p).1.1 hε (∅ : Finset ℝ)
  let code : ι (j + 1) → ℕ := fun i => ((Fintype.equivFin (ι (j + 1)) i : Fin _) : ℕ)
  have hcode : Function.Injective code := fun i i' h =>
    (Fintype.equivFin (ι (j + 1))).injective (Fin.ext h)
  let b' : ι (j + 1) → ℝ := fun i => y (par j i) (code i)
  have hb'near : ∀ i, |b' i - b (par j i)| < ε := fun i => (hy _ _).2.1
  have hb'ex : ∀ i, b' i ∈ cantorExitLevels := fun i => (hy _ _).1
  have hb'inj : Function.Injective b' := by
    intro i i' heq
    by_cases hp : par j i = par j i'
    · have h1 : y (par j i) (code i) = y (par j i) (code i') := by
        have : b' i' = y (par j i) (code i') := by simp only [b', hp]
        rw [← this]; exact heq
      exact hcode (hyinj (par j i) h1)
    · exfalso
      have s := hsep _ _ hp
      have n1 := abs_lt.1 (hb'near i)
      have n2 := abs_lt.1 (hb'near i')
      have : b' i = b' i' := heq
      rcases abs_cases (b (par j i) - b (par j i')) with ⟨hab, -⟩ | ⟨hab, -⟩ <;> rw [hab] at s <;> linarith
  -- the relevel
  let s : Finset (ι (j + 1)) := Finset.univ.filter (fun i => (K (j + 1) i).Nonempty)
  have hc : ∀ i ∈ s, ∀ x ∈ interior (K j (par j i)), θ x = b (par j i) :=
    fun i _ x hx => hθb _ x (interior_subset hx)
  obtain ⟨r, hr, hrU, θ', hθ'c, hθ'K, hθ'out, hθ'M⟩ :=
    exists_relevel_finset (θ := θ) hθc s (K := K (j + 1))
      (U := fun i => interior (K j (par j i))) (c := fun i => b (par j i)) (v := b')
      (fun i _ => hT.isCompact (j + 1) i) (fun i hi => (Finset.mem_filter.1 hi).2) (fun _ _ => isOpen_interior)
      (fun i _ => hT.nest j i) hc
      (fun i _ i' _ hii => hT.disjoint (j + 1) i i' hii) hε.le (fun i _ => (hb'near i).le)
  -- new scale
  obtain ⟨σ, hσ, hσsep⟩ := exists_sep hb'inj
  obtain ⟨ρ, hρ, hρgap⟩ := common_margin hb'ex (k + (j + 1))
  let ε' := min (ε / 2) (min (σ / 8) (ρ / 4))
  have hε'pos : 0 < ε' := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε'1 : ε' ≤ ε / 2 := min_le_left _ _
  have hε'2 : ε' ≤ σ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'3 : ε' ≤ ρ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨(θ', b', ε'), ⟨hθ'c, ?_, hb'ex, hε'pos, ?_, ?_⟩, hε'1, hb'near, ?_, hθ'M⟩
  · intro i p hp
    exact hθ'K i (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨p, hp⟩⟩) p hp
  · intro i i' hii
    have := hσsep i i' hii
    linarith
  · intro i y' hy' v hv
    exact hρgap i y' (by linarith) v hv
  · intro p hp
    refine hθ'out p fun i hi hpi => ?_
    exact hp (par j i) (hrU i hi hpi)

/-! ### The sequence -/

/-- A stage: a height, values and scale with the invariant. -/
structure State (K : ∀ j, ι j → Set X) (k j : ℕ) where
  θ : X → ℝ
  b : ι j → ℝ
  ε : ℝ
  inv : StageInv K k j θ b ε

/-- The ONE chosen step from a stage. -/
def stepQ (hT : IsPieceTree par K) {j : ℕ} (s : State K k j) : (X → ℝ) × (ι (j + 1) → ℝ) × ℝ :=
  Classical.choose (exists_step hT j s.θ s.b s.ε s.inv)

theorem stepQ_spec (hT : IsPieceTree par K) {j : ℕ} (s : State K k j) :
    StepRel par K k j s.θ s.b s.ε (stepQ hT s).1 (stepQ hT s).2.1 (stepQ hT s).2.2 :=
  Classical.choose_spec (exists_step hT j s.θ s.b s.ε s.inv)

/-- The next stage, from the SAME chosen step. -/
def next (hT : IsPieceTree par K) {j : ℕ} (s : State K k j) : State K k (j + 1) :=
  ⟨(stepQ hT s).1, (stepQ hT s).2.1, (stepQ hT s).2.2, (stepQ_spec hT s).1⟩

/-- The stages, by dependent recursion. -/
def seqState (hT : IsPieceTree par K) (s0 : State K k 0) (j : ℕ) : State K k j :=
  Nat.rec (motive := fun j => State K k j) s0 (fun _ s => next hT s) j

theorem seq_step (hT : IsPieceTree par K) (s0 : State K k 0) (j : ℕ) :
    StepRel par K k j (seqState hT s0 j).θ (seqState hT s0 j).b (seqState hT s0 j).ε
      (seqState hT s0 (j + 1)).θ (seqState hT s0 (j + 1)).b (seqState hT s0 (j + 1)).ε :=
  stepQ_spec hT (seqState hT s0 j)

/-! ### The budget and the limit -/

theorem seq_eps_pos (hT : IsPieceTree par K) (s0 : State K k 0) (j : ℕ) : 0 < (seqState hT s0 j).ε :=
  (seqState hT s0 j).inv.2.2.2.1

theorem seq_eps_geom (hT : IsPieceTree par K) (s0 : State K k 0) (j : ℕ) :
    ∀ n : ℕ, (seqState hT s0 (n + j)).ε ≤ (seqState hT s0 j).ε * (1 / 2) ^ n := by
  intro n
  induction n with
  | zero => rw [Nat.zero_add, pow_zero, mul_one]
  | succ n ih =>
    have h := (seq_step hT s0 (n + j)).2.1
    have e1 : n + 1 + j = n + j + 1 := by ring
    rw [e1, pow_succ]
    calc (seqState hT s0 (n + j + 1)).ε ≤ (seqState hT s0 (n + j)).ε / 2 := h
      _ ≤ (seqState hT s0 j).ε * (1 / 2) ^ n / 2 := by linarith
      _ = (seqState hT s0 j).ε * ((1 / 2) ^ n * (1 / 2)) := by ring

theorem seq_summable (hT : IsPieceTree par K) (s0 : State K k 0) : Summable fun j => (seqState hT s0 j).ε := by
  refine Summable.of_nonneg_of_le (fun j => (seq_eps_pos hT s0 j).le) (fun j => ?_)
    (summable_geometric_two.mul_left (seqState hT s0 0).ε)
  have := seq_eps_geom hT s0 0 j
  simpa using this

theorem seq_tail (hT : IsPieceTree par K) (s0 : State K k 0) (j : ℕ) :
    ∑' n : ℕ, (seqState hT s0 (n + j)).ε ≤ 2 * (seqState hT s0 j).ε := by
  have hs : Summable fun n => (seqState hT s0 (n + j)).ε := (summable_nat_add_iff j).2 (seq_summable hT s0)
  calc ∑' n : ℕ, (seqState hT s0 (n + j)).ε ≤ ∑' n : ℕ, (seqState hT s0 j).ε * (1 / 2) ^ n :=
        hs.tsum_le_tsum (seq_eps_geom hT s0 j) (summable_geometric_two.mul_left _)
    _ = (seqState hT s0 j).ε * 2 := by rw [tsum_mul_left, tsum_geometric_two]
    _ = 2 * (seqState hT s0 j).ε := by ring

omit [∀ j, Fintype (ι j)] in
/-- Every piece lies in a depth-zero piece. -/
theorem exists_root (hT : IsPieceTree par K) : ∀ (j : ℕ) (i : ι j), ∃ i₀ : ι 0, K j i ⊆ K 0 i₀
  | 0, i => ⟨i, subset_rfl⟩
  | j + 1, i => by
    obtain ⟨i₀, h⟩ := exists_root hT j (par j i)
    exact ⟨i₀, ((hT.nest j i).trans interior_subset).trans h⟩

theorem seq_fixed_off_roots (hT : IsPieceTree par K) (s0 : State K k 0) {p : X}
    (hp : ∀ i : ι 0, p ∉ interior (K 0 i)) : ∀ j, (seqState hT s0 j).θ p = s0.θ p := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih]
    refine (seq_step hT s0 j).2.2.2.1 p fun i hi => ?_
    obtain ⟨i₀, h⟩ := exists_root hT j i
    exact hp i₀ (interior_mono h hi)

end

/-- **Cantor-valued heights on an abstract tree of pieces** (frozen `pieceTreeHeightsTarget`). -/
theorem pieceTreeHeights_holds : pieceTreeHeightsTarget := by
  intro X _ ι _ par K k hT θ₀ b₀ ε₀ h0
  let s0 : State K k 0 := ⟨θ₀, b₀, ε₀, h0⟩
  let θ : ℕ → X → ℝ := fun j => (seqState hT s0 j).θ
  let ε : ℕ → ℝ := fun j => (seqState hT s0 j).ε
  have hθc : ∀ j, Continuous (θ j) := fun j => (seqState hT s0 j).inv.1
  have hsum : Summable ε := seq_summable hT s0
  have hstep : ∀ q x, |θ (q + 1) x - θ q x| ≤ ε q := fun q x => (seq_step hT s0 q).2.2.2.2 x
  obtain ⟨θInf, hcont, hbound⟩ := exists_uniform_limit θ hθc ε hsum hstep
  have htail : ∀ j, ∑' n : ℕ, ε (n + j) ≤ 2 * ε j := seq_tail hT s0
  have hbound' : ∀ (j : ℕ) (p : X), |θInf p - θ j p| ≤ 2 * ε j := fun j p => (hbound j p).trans (htail j)
  have hpos : ∀ j, 0 < ε j := seq_eps_pos hT s0
  have hunif : TendstoUniformly θ θInf atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [(tendsto_sum_nat_add ε).eventually (gt_mem_nhds hδ)] with q hq x
    rw [Real.dist_eq]
    exact (hbound q x).trans_lt hq
  have hpiece : ∀ j (i : ι j), ∀ p ∈ K j i, |θInf p - (seqState hT s0 j).b i| ≤ 2 * ε j := by
    intro j i p hp
    have hc : θ j p = (seqState hT s0 j).b i := (seqState hT s0 j).inv.2.1 i p hp
    have h1 := hbound' j p
    rwa [hc] at h1
  have hsepInf : ∀ j (i i' : ι j), i ≠ i' → ∀ p ∈ K j i, ∀ p' ∈ K j i', 4 * ε j ≤ |θInf p - θInf p'| := by
    intro j i i' hii p hp p' hp'
    have s := (seqState hT s0 j).inv.2.2.2.2.1 i i' hii
    have n1 := abs_le.1 (hpiece j i p hp)
    have n2 := abs_le.1 (hpiece j i' p' hp')
    have hs : 8 * ε j ≤ |(seqState hT s0 j).b i - (seqState hT s0 j).b i'| := s
    rcases abs_cases ((seqState hT s0 j).b i - (seqState hT s0 j).b i') with ⟨hab, -⟩ | ⟨hab, -⟩ <;>
      rw [hab] at hs
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  refine ⟨θ, fun j => (seqState hT s0 j).b, ε, θInf, rfl, rfl, rfl, fun j => (seqState hT s0 j).inv,
    fun j => (seq_step hT s0 j).2.1, fun j => (seq_step hT s0 j).2.2.1, fun j => (seq_step hT s0 j).2.2.2.1,
    hstep, hcont, hunif, hbound', ?_, ?_, hsepInf, ?_⟩
  · intro p hp
    have hfix := seq_fixed_off_roots hT s0 hp
    by_contra hne
    have hd : 0 < |θInf p - θ₀ p| := abs_pos.2 (sub_ne_zero.2 hne)
    have hε0 : 0 < ε 0 := hpos 0
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hd (by linarith : (0 : ℝ) < 2 * ε 0))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := hbound' n p
    have h2 : θ n p = θ₀ p := hfix n
    rw [h2] at h1
    have h3 : ε n ≤ ε 0 * (1 / 2) ^ n := by simpa using seq_eps_geom hT s0 0 n
    have h4 : 2 * ε 0 * (1 / 2) ^ n < |θInf p - θ₀ p| := by
      rw [lt_div_iff₀ (by linarith)] at hn
      linarith
    linarith
  · intro j i p hp
    refine ⟨hpiece j i p hp, fun v hv => ?_⟩
    have h1 := hpiece j i p hp
    exact (seqState hT s0 j).inv.2.2.2.2.2 i (θInf p) (by linarith [hpos j]) v hv
  · intro Γ hΓ p hp p' hp' heq
    by_contra hne
    obtain ⟨j, i, i', hii, hpi, hpi'⟩ := hΓ p hp p' hp' hne
    have := hsepInf j i i' hii p hpi p' hpi'
    rw [heq, sub_self, abs_zero] at this
    linarith [hpos j]

end Poincare4D.PieceTreeHeights
