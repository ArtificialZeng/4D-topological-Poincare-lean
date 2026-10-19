import WhiteheadRotatedRelevel

/-!
# The finite tagged height sub-induction (CL-TAGGED-HEIGHT-SUBINDUCTION)

Freedman 1982, pp. 407–409, properties (3)/(4): a FINITE family of disks, indexed by tags `t : I`, all spanning the
same original capsule over the same gap `v`, with ONE common exit width `W` and one height `θ t` per tag. The pieces
are the actual rotated stage pieces `paramPiece` under the original hatch maps (`WhiteheadRotatedRelevel`, frozen at
`8cf2cb04`).

**The depth-zero boundary constraint.** At depth zero every tag carries the same base height
`θ₀ = L + boxHeight W`, whose hatch levels are the two shared original exits `L ∓ W` (`hatchLevel`). Different tags'
complete depth-zero hatch pieces therefore have EQUAL constants, so a globally tag-separated invariant at `q = 0` would
be false, and none is imposed. The tags are separated from depth ONE on:
* `exists_tagged_depth_one`: ONE common finite choice for all tags. The tagged child `(t, (h, [b]))` gets
  `y_h (code (t, b))`, where `y_h` is a single injective sequence of actual exit levels near the hatch level and
  `code : I × Bool → ℕ` is injective. Each tag's height is then re-leveled inside the open hatches.
* The result satisfies the GLOBAL tagged invariant `TaggedInv k 1`: distinct tagged depth-one pieces, of the same tag
  or not, have `8ε`-separated actual exit values.
* `exists_tagged_base`: the base for the original gap `v`, with the exits, the clasp margin, the exits' gap-free margin
  (`j = 0` closed-gap avoidance), the open-box margin, the perturbation budget, and the depth-one tagged stage.

**Checkpoint 2.**
* `exists_tagged_step`: one step for all tags at once. Each tagged child gets a new actual exit level near its
  TAGGED parent's value, and the global separation is restored by a finite minimum over `I × pieces`.
* `taggedSeq`: the stage sequence, which starts at depth one; there are geometric step sizes and per-tag uniform
  limits.
* **`exists_tagged_subinduction I v ε κ`**: ONE `W` with the original exits, and heights `θ t`.
  - EVERY `θ t` has all the per-disk conclusions of `exists_rotated_subinduction`.
  - The single map `(t, p) ↦ θ t p` is injective on the tagged limit set: distinct tags get distinct limit heights
    already at depth one, and within one tag the pieces shrink.

Not claimed: that physical ambient disks are pairwise disjoint because their tags (or limit heights) are; the outer
induction; radial segregation; signed/ramified transfer; product-radial box identification; Casson standardness;
DET; the Poincaré theorem.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology

section TaggedStages

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- The shared original level of the hatch of tag `h`: hatch A (`false`) has `L - W`, hatch B (`true`) has `L + W`. -/
def hatchLevel (L W : ℝ) (h : Bool) : ℝ := if h then L + W else L - W

theorem word_eq_singleton_of_length_one {w : List Bool} (hw : w.length = 1) : w = [w.headD false] := by
  rcases w with _ | ⟨b, _ | ⟨c, w⟩⟩
  · simp at hw
  · rfl
  · simp at hw

theorem parentIdx_pair {h : Bool} {w : List Bool} (hw : w.length = 1) : parentIdx (h, w) = (h, []) := by
  rw [word_eq_singleton_of_length_one hw]; rfl

/-- The depth-zero pieces are the two original hatched disks. -/
theorem paramPiece_nil (h : Bool) : paramPiece (h, []) = if h then spanHatchHigh 2 else spanHatchLow 2 := by
  have : pieceSet (hatchAngle h) [] = closedBall (0 : ℂ) 2 := by simp [pieceSet, pieceCenter]
  cases h
  · show hatchHomeoA '' pieceSet (hatchAngle false) [] = _; rw [this]; rfl
  · show hatchHomeoB '' pieceSet (hatchAngle true) [] = _; rw [this]; rfl

/-- The base height `L + boxHeight W` is the shared hatch level on each depth-zero piece. -/
theorem boxBase_const (L : ℝ) {W : ℝ} (h : Bool) : ∀ p ∈ paramPiece (h, []), L + boxHeight W p = hatchLevel L W h := by
  intro p hp
  rw [paramPiece_nil] at hp
  cases h
  · simp only [Bool.false_eq_true, ↓reduceIte] at hp
    show L + boxHeight W p = L - W
    rw [boxHeight_of_hatchLow W le_rfl hp]; ring
  · simp only [↓reduceIte] at hp
    show L + boxHeight W p = L + W
    rw [boxHeight_of_hatchHigh W le_rfl hp]

theorem abs_hatchLevel_sub {L W : ℝ} (hW : 0 ≤ W) {h h' : Bool} (hh : h ≠ h') :
    |hatchLevel L W h - hatchLevel L W h'| = 2 * W := by
  cases h <;> cases h'
  · exact absurd rfl hh
  · show |L - W - (L + W)| = 2 * W
    rw [show L - W - (L + W) = -(2 * W) by ring, abs_neg, abs_of_nonneg (by linarith)]
  · show |L + W - (L - W)| = 2 * W
    rw [show L + W - (L - W) = 2 * W by ring, abs_of_nonneg (by linarith)]
  · exact absurd rfl hh

/-- A tagged stage: one height per tag, the values of the tagged pieces `(t, (h, w))`, and the next step size. -/
structure TaggedStage (I : Type*) where
  θ : I → ℝ × ℝ → ℝ
  val : I × (Bool × List Bool) → ℝ
  ε : ℝ

variable {I : Type*}

/-- The GLOBAL tagged invariant at depth `q` (base gap of depth `k`). Every tagged piece of depth `q` carries a
constant actual exit level. Distinct tagged pieces, of the same tag or of different tags, have `8ε`-separated values,
and each value has a gap-free ball through depth `k + q + 1`. It is used only for `q ≥ 1`: at `q = 0` all tags share
the hatch levels `L ∓ W`, so it would be false there. -/
def TaggedInv (k q : ℕ) (D : TaggedStage I) : Prop :=
  (∀ t, Continuous (D.θ t)) ∧
  (∀ t (i : Bool × List Bool), i.2.length = q → ∀ p ∈ paramPiece i, D.θ t p = D.val (t, i)) ∧
  (∀ t (i : Bool × List Bool), i.2.length = q → D.val (t, i) ∈ cantorExitLevels) ∧
  0 < D.ε ∧
  (∀ a b : I × (Bool × List Bool), a.2.2.length = q → b.2.2.length = q → a ≠ b → 8 * D.ε ≤ |D.val a - D.val b|) ∧
  (∀ t (i : Bool × List Bool), i.2.length = q → ∀ y, |y - D.val (t, i)| < 4 * D.ε → ∀ e : List Bool,
    e.length ≤ k + q + 1 → y ∉ closedGap e)

/-- The relation between consecutive tagged stages: every tag moves by at most the step size, the step size at least
halves, and nothing moves off the interiors of the depth-`q` pieces. -/
def TaggedStep (q : ℕ) (D D' : TaggedStage I) : Prop :=
  (∀ t p, |D'.θ t p - D.θ t p| ≤ D.ε) ∧ D'.ε ≤ D.ε / 2 ∧
  (∀ t p, (∀ i : Bool × List Bool, i.2.length = q → p ∉ interior (paramPiece i)) → D'.θ t p = D.θ t p)

/-- **The common depth-one initialization** (checkpoint 1). Start from a base height that is constant equal to the
shared hatch level on each original hatch. ONE finite choice of actual exit levels for all tags at once makes every
tagged depth-one piece carry its own value, and each tag's height is re-leveled only inside the open hatches. The
result satisfies the global tagged invariant at depth one. -/
theorem exists_tagged_depth_one (I : Type*) [Finite I] (k : ℕ) {θ₀ : ℝ × ℝ → ℝ} (hθ₀ : Continuous θ₀)
    {L W ε₀ : ℝ} (hconst : ∀ h : Bool, ∀ p ∈ paramPiece (h, []), θ₀ p = hatchLevel L W h)
    (hexit : ∀ h : Bool, hatchLevel L W h ∈ cantorExitLevels) (hε₀ : 0 < ε₀) (hW : 4 * ε₀ ≤ W) :
    ∃ D : TaggedStage I, TaggedInv k 1 D ∧ (∀ t p, |D.θ t p - θ₀ p| ≤ ε₀) ∧ D.ε ≤ ε₀ / 2 ∧
      (∀ t p, (∀ h : Bool, p ∉ interior (paramPiece (h, []))) → D.θ t p = θ₀ p) ∧
      (∀ t (i : Bool × List Bool), i.2.length = 1 → |D.val (t, i) - hatchLevel L W i.1| < ε₀) := by
  classical
  -- ONE injective sequence of actual exit levels near each shared hatch level
  have hy : ∀ h : Bool, ∃ y : ℕ → ℝ, Function.Injective y ∧
      ∀ n, y n ∈ cantorExitLevels ∧ |y n - hatchLevel L W h| < ε₀ := by
    intro h
    obtain ⟨y, hyinj, hyp⟩ := exists_exitLevels_near (hexit h).1.1 hε₀ ∅
    exact ⟨y, hyinj, fun n => ⟨(hyp n).1, (hyp n).2.1⟩⟩
  choose y hyinj hyp using hy
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat (I × Bool)
  set newVal : I × (Bool × List Bool) → ℝ := fun a => y a.2.1 (code (a.1, a.2.2.headD false)) with hnewdef
  have hnew : ∀ a : I × (Bool × List Bool), newVal a ∈ cantorExitLevels ∧ |newVal a - hatchLevel L W a.2.1| < ε₀ :=
    fun a => hyp a.2.1 _
  -- all tagged depth-one values are distinct
  have hne : ∀ a b : I × (Bool × List Bool), a.2.2.length = 1 → b.2.2.length = 1 → a ≠ b →
      newVal a ≠ newVal b := by
    rintro ⟨t, h, w⟩ ⟨t', h', w'⟩ ha hb hab heq
    have ha' : w.length = 1 := ha
    have hb' : w'.length = 1 := hb
    by_cases hh : h = h'
    · subst hh
      have heq' : y h (code (t, w.headD false)) = y h (code (t', w'.headD false)) := heq
      have hc := hcode (hyinj h heq')
      have h1 : t = t' := congrArg Prod.fst hc
      have h2 : w.headD false = w'.headD false := congrArg Prod.snd hc
      exact hab (by rw [word_eq_singleton_of_length_one ha', word_eq_singleton_of_length_one hb', h1, h2])
    · have e1 : |newVal (t, h, w) - hatchLevel L W h| < ε₀ := (hnew (t, h, w)).2
      have e2 : |newVal (t', h', w') - hatchLevel L W h'| < ε₀ := (hnew (t', h', w')).2
      rw [heq] at e1
      have hlev := abs_hatchLevel_sub (L := L) (by linarith : (0 : ℝ) ≤ W) hh
      have : |hatchLevel L W h - hatchLevel L W h'| < 2 * ε₀ := by
        calc |hatchLevel L W h - hatchLevel L W h'| ≤
              |newVal (t', h', w') - hatchLevel L W h| + |newVal (t', h', w') - hatchLevel L W h'| := by
              rw [abs_sub_comm (newVal (t', h', w')) (hatchLevel L W h)]; exact abs_sub_le _ _ _
          _ < ε₀ + ε₀ := add_lt_add e1 e2
          _ = 2 * ε₀ := by ring
      linarith
  -- each tag's height is re-leveled on the depth-one pieces, inside the open hatches
  have hrel : ∀ t : I, ∃ r, 0 < r ∧
      (∀ i ∈ depthFinset 1, thickening r (paramPiece i) ⊆ interior (paramPiece (parentIdx i))) ∧
      ∃ θ' : ℝ × ℝ → ℝ, Continuous θ' ∧ (∀ i ∈ depthFinset 1, ∀ x ∈ paramPiece i, θ' x = newVal (t, i)) ∧
        (∀ x, (∀ i ∈ depthFinset 1, x ∉ thickening r (paramPiece i)) → θ' x = θ₀ x) ∧
        (∀ x, |θ' x - θ₀ x| ≤ ε₀) := by
    intro t
    refine exists_relevel_finset hθ₀ (depthFinset 1) (K := paramPiece)
      (U := fun i => interior (paramPiece (parentIdx i))) (c := fun i => hatchLevel L W i.1)
      (v := fun i => newVal (t, i)) (fun i _ => isCompact_paramPiece i) (fun i _ => paramPiece_nonempty i)
      (fun i _ => isOpen_interior) (fun i hi => paramPiece_subset_interior_parent (q := 0) (mem_depthFinset.1 hi))
      ?_ (fun i hi j hj hij => paramPiece_disjoint (by rw [mem_depthFinset.1 hi, mem_depthFinset.1 hj]) hij)
      hε₀.le (fun i _ => (hnew (t, i)).2.le)
    rintro ⟨h, w⟩ hi x hx
    have hw : w.length = 1 := mem_depthFinset.1 hi
    have hx' : x ∈ interior (paramPiece (h, [])) := by rw [← parentIdx_pair hw]; exact hx
    exact hconst h x (interior_subset hx')
  choose r hr hrU θ' hθ'c hθ'K hθ'off hθ'M using hrel
  have hoff : ∀ t p, (∀ h : Bool, p ∉ interior (paramPiece (h, []))) → θ' t p = θ₀ p := by
    intro t p hp
    refine hθ'off t p fun i hi hpi => ?_
    have hU := hrU t i hi hpi
    obtain ⟨h, w⟩ := i
    have hw : w.length = 1 := mem_depthFinset.1 hi
    rw [parentIdx_pair hw] at hU
    exact hp h hU
  -- the gap-free radii of the new values (depth `≤ k + 2`)
  have hρ : ∀ a : I × depthFinset 1, ∃ δ : ℝ, 0 < δ ∧
      ∀ z, |z - newVal (a.1, a.2)| < δ → ∀ e : List Bool, e.length < k + 3 → z ∉ closedGap e := fun a =>
    exists_ball_avoiding_gaps (hnew (a.1, a.2)).1 (k + 3)
  choose ρf hρpos hρf using hρ
  obtain ⟨ρ, hρ0, hρle⟩ := exists_pos_le_of_finite ρf hρpos
  -- the minimal separation of the new values, over all tags
  set sepf : (I × depthFinset 1) × (I × depthFinset 1) → ℝ := fun pq =>
    if ((pq.1.1, (pq.1.2 : Bool × List Bool)) : I × (Bool × List Bool)) = (pq.2.1, (pq.2.2 : Bool × List Bool))
    then 1 else |newVal (pq.1.1, pq.1.2) - newVal (pq.2.1, pq.2.2)| with hsepf
  have hsepf_pos : ∀ pq, 0 < sepf pq := by
    intro pq
    simp only [hsepf]
    split_ifs with h
    · exact one_pos
    · exact abs_pos.2 (sub_ne_zero.2 (hne (pq.1.1, pq.1.2) (pq.2.1, pq.2.2) (mem_depthFinset.1 pq.1.2.2)
        (mem_depthFinset.1 pq.2.2.2) h))
  obtain ⟨σ, hσ0, hσle⟩ := exists_pos_le_of_finite sepf hsepf_pos
  set ε₁ := min (ε₀ / 2) (min (σ / 8) (ρ / 4)) with hε₁def
  have hε₁0 : 0 < ε₁ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε₁1 : ε₁ ≤ ε₀ / 2 := min_le_left _ _
  have hε₁2 : ε₁ ≤ σ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁3 : ε₁ ≤ ρ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨θ', newVal, ε₁⟩, ⟨hθ'c, fun t i hi p hp => hθ'K t i (mem_depthFinset.2 hi) p hp,
    fun t i _ => (hnew (t, i)).1, hε₁0, ?_, ?_⟩, fun t p => hθ'M t p, hε₁1, hoff, fun t i _ => (hnew (t, i)).2⟩
  · rintro ⟨t, i⟩ ⟨t', j⟩ hi hj hij
    have := hσle (⟨t, ⟨i, mem_depthFinset.2 hi⟩⟩, ⟨t', ⟨j, mem_depthFinset.2 hj⟩⟩)
    simp only [hsepf, hij, ↓reduceIte] at this
    show 8 * ε₁ ≤ |newVal (t, i) - newVal (t', j)|
    linarith
  · intro t i hi z hz e he
    have hz' : |z - newVal (t, i)| < 4 * ε₁ := hz
    exact hρf ⟨t, ⟨i, mem_depthFinset.2 hi⟩⟩ z
      (by have := hρle ⟨t, ⟨i, mem_depthFinset.2 hi⟩⟩; show |z - newVal (t, i)| < _; linarith) e (by omega)

/-- **The tagged base for the original gap `v`** (checkpoint 1). The exits, all positive uniform margins, and the
common depth-one tagged stage for ONE width `W`:
* `W` and the two actual exit levels `gapCentre v ∓ W`, exactly as in `exists_rotated_subinduction`;
* the clasp margin `4ε₀ < boxHeight W (r + 2π, 0) - boxHeight W (r, 0)` on `[-1/8, 1/8]`;
* the exits' gap-free margin: within `2ε₀` of a hatch level there is no closed gap of depth `≤ |v| + 1` (this
  gives `j = 0` closed-gap avoidance);
* the open-box margin `2ε₀ < W - gapHalfWidth v` and the budget `2ε₀ ≤ κ`;
* the tagged stage `D` with `TaggedInv |v| 1 D`, within `ε₀` of the base height `gapCentre v + boxHeight W`, equal to
  it off the hatch interiors (boundary fixation), with step size `≤ ε₀ / 2`. -/
theorem exists_tagged_base (I : Type*) [Finite I] (v : List Bool) (ε κ : ℝ) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ W ε₀ : ℝ, ∃ D : TaggedStage I,
      gapHalfWidth v < W ∧ W < gapHalfWidth v + ε ∧
      gapCentre v - W ∈ cantorExitLevels ∧ gapCentre v + W ∈ cantorExitLevels ∧
      0 < ε₀ ∧ 2 * ε₀ ≤ κ ∧ 2 * ε₀ < W - gapHalfWidth v ∧
      (∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), 4 * ε₀ < boxHeight W (r + 2 * π, 0) - boxHeight W (r, 0)) ∧
      (∀ h : Bool, ∀ y, |y - hatchLevel (gapCentre v) W h| ≤ 2 * ε₀ →
        ∀ e : List Bool, e.length ≤ v.length + 1 → y ∉ closedGap e) ∧
      TaggedInv v.length 1 D ∧
      (∀ t p, |D.θ t p - (gapCentre v + boxHeight W p)| ≤ ε₀) ∧ D.ε ≤ ε₀ / 2 ∧
      (∀ t p, p ∉ interior (spanHatchLow 2) → p ∉ interior (spanHatchHigh 2) →
        D.θ t p = gapCentre v + boxHeight W p) ∧
      (∀ t (i : Bool × List Bool), i.2.length = 1 → |D.val (t, i) - hatchLevel (gapCentre v) W i.1| < ε₀) := by
  have hπ := pi_gt'
  -- the exits
  obtain ⟨η, hη, hηε, -, hl, hr⟩ := exists_symmetric_cantor_exits v ε hε
  set L := gapCentre v with hLdef
  set w := gapHalfWidth v with hwdef
  set W := w + η with hWdef
  have hw0 : 0 < w := gapHalfWidth_pos v
  have hW0 : 0 < W := by linarith
  have hLlo : L - W = leftEndpoint v - η := by rw [hLdef, hWdef, ← gapCentre_sub]; ring
  have hLhi : L + W = rightEndpoint v + η := by rw [hLdef, hWdef, ← gapCentre_add]; ring
  rw [← hLlo] at hl
  rw [← hLhi] at hr
  set k := v.length with hkdef
  -- gap-free radii of the two shared exits (depth `≤ k + 1`)
  obtain ⟨δA, hδA, hδAf⟩ := exists_ball_avoiding_gaps hl (k + 2)
  obtain ⟨δB, hδB, hδBf⟩ := exists_ball_avoiding_gaps hr (k + 2)
  -- the clasp margin of the base height
  set f : ℝ → ℝ := fun r => boxHeight W (r + 2 * π, 0) - boxHeight W (r, 0) with hfdef
  have hfc : Continuous f := ((continuous_boxHeight W).comp ((continuous_id.add continuous_const).prodMk
    continuous_const)).sub ((continuous_boxHeight W).comp (continuous_id.prodMk continuous_const))
  obtain ⟨r₀, hr₀, hmin⟩ := (isCompact_Icc (a := (-(1 / 8) : ℝ)) (b := 1 / 8)).exists_isMinOn
    ⟨0, by norm_num, by norm_num⟩ hfc.continuousOn
  set g := f r₀ with hgdef
  have hg : 0 < g := by
    have := boxHeight_clasp_lt hW0 hr₀
    simp only [hgdef, hfdef]; linarith
  -- the initial step size
  set ε₀ := min (W / 4) (min (δA / 4) (min (δB / 4) (min (g / 8) (min (η / 4) (κ / 2))))) with hε₀def
  have hε₀ : 0 < ε₀ := by
    simp only [hε₀def]
    refine lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
      (lt_min (by linarith) (by linarith)))))
  have hε₀W : ε₀ ≤ W / 4 := min_le_left _ _
  have hε₀A : ε₀ ≤ δA / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀B : ε₀ ≤ δB / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀g : ε₀ ≤ g / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₀η : ε₀ ≤ η / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hε₀κ : ε₀ ≤ κ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  -- the shared exits as hatch levels
  have hexit : ∀ h : Bool, hatchLevel L W h ∈ cantorExitLevels := by
    intro h
    cases h
    · exact hl
    · exact hr
  have hθ₀c : Continuous fun p : ℝ × ℝ => L + boxHeight W p := continuous_const.add (continuous_boxHeight W)
  obtain ⟨D, hD, hDθ, hDε, hDoff, hDval⟩ := exists_tagged_depth_one I k hθ₀c
    (fun h p hp => boxBase_const L h p hp) hexit hε₀ (by linarith)
  refine ⟨W, ε₀, D, by linarith, by linarith, hl, hr, hε₀, by linarith, by linarith, ?_, ?_, hD, hDθ, hDε, ?_,
    hDval⟩
  · -- the clasp margin
    intro r hr'
    have hfr : g ≤ f r := hmin hr'
    have hfr' : f r = boxHeight W (r + 2 * π, 0) - boxHeight W (r, 0) := rfl
    linarith
  · -- the exits' gap-free margin
    intro h y hy e he
    cases h
    · have hy' : |y - (L - W)| ≤ 2 * ε₀ := hy
      exact hδAf y (by linarith) e (by omega)
    · have hy' : |y - (L + W)| ≤ 2 * ε₀ := hy
      exact hδBf y (by linarith) e (by omega)
  · -- boundary fixation: nothing moves off the two hatch interiors
    intro t p hpA hpB
    refine hDoff t p fun h hp => ?_
    rw [paramPiece_nil] at hp
    cases h
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp
      exact hpA hp
    · simp only [↓reduceIte] at hp
      exact hpB hp

end TaggedStages

section TaggedSequence

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- Two distinct indices of the same positive depth with the same parent have different last letters. -/
theorem lastBit_ne_of_parent_eq {i j : Bool × List Bool} {q : ℕ} (hi : i.2.length = q + 1)
    (hj : j.2.length = q + 1) (hp : parentIdx i = parentIdx j) (hij : i ≠ j) :
    (if i.2.getLast? = some true then 1 else 0 : ℕ) ≠ (if j.2.getLast? = some true then 1 else 0) := by
  obtain ⟨h, w⟩ := i
  obtain ⟨h', w'⟩ := j
  simp only [parentIdx, Prod.mk.injEq] at hp
  obtain ⟨rfl, hd⟩ := hp
  have hw : w ≠ [] := by intro e; subst e; simp at hi
  have hw' : w' ≠ [] := by intro e; subst e; simp at hj
  have hl : w.getLast hw ≠ w'.getLast hw' := by
    intro hl
    apply hij
    rw [← List.dropLast_append_getLast hw, ← List.dropLast_append_getLast hw', hd, hl]
  simp only [List.getLast?_eq_some_getLast hw, List.getLast?_eq_some_getLast hw', Option.some.injEq]
  cases hb : w.getLast hw <;> cases hb' : w'.getLast hw' <;> simp_all

/-- **The tagged sub-induction step** (Freedman p. 408, all tags at once, depth `q ≥ 1` in use). Every tagged
depth-`(q+1)` piece is re-leveled to a new actual exit level near its TAGGED parent's value, each tag inside its own
parent pieces; the global separation is restored by a finite minimum over `I × pieces`. -/
theorem exists_tagged_step {I : Type*} [Finite I] (k q : ℕ) (D : TaggedStage I) (hD : TaggedInv k q D) :
    ∃ D' : TaggedStage I, TaggedInv k (q + 1) D' ∧ TaggedStep q D D' := by
  classical
  obtain ⟨hcont, hconst, hexit, hε, hsep, -⟩ := hD
  -- injective sequences of actual exit levels near every tagged parent value
  have hy : ∀ a : I × (Bool × List Bool), ∃ y : ℕ → ℝ, a.2.2.length = q →
      Function.Injective y ∧ ∀ n, y n ∈ cantorExitLevels ∧ |y n - D.val a| < D.ε := by
    rintro ⟨t, i⟩
    by_cases hi : i.2.length = q
    · obtain ⟨y, hyinj, hyp⟩ := exists_exitLevels_near (hexit t i hi).1.1 hε ∅
      exact ⟨y, fun _ => ⟨hyinj, fun n => ⟨(hyp n).1, (hyp n).2.1⟩⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
  choose y hyspec using hy
  set newVal : I × (Bool × List Bool) → ℝ :=
    fun a => y (a.1, parentIdx a.2) (if a.2.2.getLast? = some true then 1 else 0) with hnewdef
  have hnew : ∀ a : I × (Bool × List Bool), a.2.2.length = q + 1 →
      newVal a ∈ cantorExitLevels ∧ |newVal a - D.val (a.1, parentIdx a.2)| < D.ε := fun a ha =>
    (hyspec (a.1, parentIdx a.2) (parentIdx_length ha)).2 _
  -- distinct tagged children get distinct values
  have hne : ∀ a b : I × (Bool × List Bool), a.2.2.length = q + 1 → b.2.2.length = q + 1 → a ≠ b →
      newVal a ≠ newVal b := by
    rintro ⟨t, i⟩ ⟨t', j⟩ hi hj hij heq
    have hi' : i.2.length = q + 1 := hi
    have hj' : j.2.length = q + 1 := hj
    by_cases hp : ((t, parentIdx i) : I × (Bool × List Bool)) = (t', parentIdx j)
    · -- siblings: the same tag, the same parent, different last letters
      have ht : t = t' := congrArg Prod.fst hp
      have hpij : parentIdx i = parentIdx j := congrArg Prod.snd hp
      subst ht
      have hij' : i ≠ j := fun e => hij (by rw [e])
      apply lastBit_ne_of_parent_eq hi' hj' hpij hij'
      apply (hyspec (t, parentIdx i) (parentIdx_length hi')).1
      have heq' : y (t, parentIdx i) (if i.2.getLast? = some true then 1 else 0) =
          y (t, parentIdx j) (if j.2.getLast? = some true then 1 else 0) := heq
      rw [hpij] at heq' ⊢
      exact heq'
    · -- different tagged parents are `8ε`-separated
      have h1 : |newVal (t, i) - D.val (t, parentIdx i)| < D.ε := (hnew (t, i) hi).2
      have h2 : |newVal (t', j) - D.val (t', parentIdx j)| < D.ε := (hnew (t', j) hj).2
      have h3 := hsep (t, parentIdx i) (t', parentIdx j) (parentIdx_length hi') (parentIdx_length hj') hp
      rw [heq] at h1
      have : |D.val (t, parentIdx i) - D.val (t', parentIdx j)| < 2 * D.ε := by
        calc |D.val (t, parentIdx i) - D.val (t', parentIdx j)| ≤
              |newVal (t', j) - D.val (t, parentIdx i)| + |newVal (t', j) - D.val (t', parentIdx j)| := by
              rw [abs_sub_comm (newVal (t', j)) (D.val (t, parentIdx i))]; exact abs_sub_le _ _ _
          _ < D.ε + D.ε := add_lt_add h1 h2
          _ = 2 * D.ε := by ring
      linarith
  -- each tag is re-leveled on its depth-`(q+1)` pieces, inside its parent pieces
  have hrel : ∀ t : I, ∃ r, 0 < r ∧
      (∀ i ∈ depthFinset (q + 1), thickening r (paramPiece i) ⊆ interior (paramPiece (parentIdx i))) ∧
      ∃ θ' : ℝ × ℝ → ℝ, Continuous θ' ∧ (∀ i ∈ depthFinset (q + 1), ∀ x ∈ paramPiece i, θ' x = newVal (t, i)) ∧
        (∀ x, (∀ i ∈ depthFinset (q + 1), x ∉ thickening r (paramPiece i)) → θ' x = D.θ t x) ∧
        (∀ x, |θ' x - D.θ t x| ≤ D.ε) := fun t =>
    exists_relevel_finset (hcont t) (depthFinset (q + 1)) (K := paramPiece)
      (U := fun i => interior (paramPiece (parentIdx i))) (c := fun i => D.val (t, parentIdx i))
      (v := fun i => newVal (t, i)) (fun i _ => isCompact_paramPiece i) (fun i _ => paramPiece_nonempty i)
      (fun i _ => isOpen_interior) (fun i hi => paramPiece_subset_interior_parent (mem_depthFinset.1 hi))
      (fun i hi x hx => hconst t _ (parentIdx_length (mem_depthFinset.1 hi)) x (interior_subset hx))
      (fun i hi j hj hij => paramPiece_disjoint (by rw [mem_depthFinset.1 hi, mem_depthFinset.1 hj]) hij)
      hε.le (fun i hi => (hnew (t, i) (mem_depthFinset.1 hi)).2.le)
  choose r hr hrU θ' hθ'c hθ'K hθ'off hθ'M using hrel
  -- the gap-free radii of the new values (depth `≤ k + q + 2`)
  have hρ : ∀ a : I × depthFinset (q + 1), ∃ δ : ℝ, 0 < δ ∧
      ∀ z, |z - newVal (a.1, a.2)| < δ → ∀ e : List Bool, e.length < k + q + 3 → z ∉ closedGap e := fun a =>
    exists_ball_avoiding_gaps (hnew (a.1, a.2) (mem_depthFinset.1 a.2.2)).1 (k + q + 3)
  choose ρf hρpos hρf using hρ
  obtain ⟨ρ, hρ0, hρle⟩ := exists_pos_le_of_finite ρf hρpos
  -- the minimal separation of the new values, over all tags
  set sepf : (I × depthFinset (q + 1)) × (I × depthFinset (q + 1)) → ℝ := fun pq =>
    if ((pq.1.1, (pq.1.2 : Bool × List Bool)) : I × (Bool × List Bool)) = (pq.2.1, (pq.2.2 : Bool × List Bool))
    then 1 else |newVal (pq.1.1, pq.1.2) - newVal (pq.2.1, pq.2.2)| with hsepf
  have hsepf_pos : ∀ pq, 0 < sepf pq := by
    intro pq
    simp only [hsepf]
    split_ifs with h
    · exact one_pos
    · exact abs_pos.2 (sub_ne_zero.2 (hne (pq.1.1, pq.1.2) (pq.2.1, pq.2.2) (mem_depthFinset.1 pq.1.2.2)
        (mem_depthFinset.1 pq.2.2.2) h))
  obtain ⟨σ, hσ0, hσle⟩ := exists_pos_le_of_finite sepf hsepf_pos
  set ε' := min (D.ε / 2) (min (σ / 8) (ρ / 4)) with hε'def
  have hε'0 : 0 < ε' := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε'1 : ε' ≤ D.ε / 2 := min_le_left _ _
  have hε'2 : ε' ≤ σ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'3 : ε' ≤ ρ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨θ', newVal, ε'⟩, ⟨hθ'c, fun t i hi p hp => hθ'K t i (mem_depthFinset.2 hi) p hp,
    fun t i hi => (hnew (t, i) hi).1, hε'0, ?_, ?_⟩, ⟨fun t p => hθ'M t p, hε'1, ?_⟩⟩
  · rintro ⟨t, i⟩ ⟨t', j⟩ hi hj hij
    have := hσle (⟨t, ⟨i, mem_depthFinset.2 hi⟩⟩, ⟨t', ⟨j, mem_depthFinset.2 hj⟩⟩)
    simp only [hsepf, hij, ↓reduceIte] at this
    show 8 * ε' ≤ |newVal (t, i) - newVal (t', j)|
    linarith
  · intro t i hi z hz e he
    have hz' : |z - newVal (t, i)| < 4 * ε' := hz
    exact hρf ⟨t, ⟨i, mem_depthFinset.2 hi⟩⟩ z
      (by have := hρle ⟨t, ⟨i, mem_depthFinset.2 hi⟩⟩; show |z - newVal (t, i)| < _; linarith) e (by omega)
  · intro t p hp
    exact hθ'off t p fun i hi hpi => hp (parentIdx i) (parentIdx_length (mem_depthFinset.1 hi)) (hrU t i hi hpi)

/-! ### Geometric step sizes -/

theorem le_div_pow_of_halving {e : ℕ → ℝ} (h : ∀ n, e (n + 1) ≤ e n / 2) (n j : ℕ) : e (n + j) ≤ e n / 2 ^ j := by
  induction j with
  | zero => simp only [Nat.add_zero, pow_zero, div_one, le_refl]
  | succ j ih =>
    calc e (n + (j + 1)) ≤ e (n + j) / 2 := h (n + j)
      _ ≤ e n / 2 ^ j / 2 := by linarith
      _ = e n / 2 ^ (j + 1) := by rw [pow_succ]; ring

theorem summable_of_halving {e : ℕ → ℝ} (hpos : ∀ n, 0 < e n) (h : ∀ n, e (n + 1) ≤ e n / 2) : Summable e := by
  refine Summable.of_nonneg_of_le (fun n => (hpos n).le) (fun n => ?_) ((summable_geometric_two).mul_left (e 0))
  have := le_div_pow_of_halving h 0 n
  rw [Nat.zero_add] at this
  calc e n ≤ e 0 / 2 ^ n := this
    _ = e 0 * (1 / 2) ^ n := by rw [one_div_pow]; ring

theorem tsum_tail_le_of_halving {e : ℕ → ℝ} (hpos : ∀ n, 0 < e n) (h : ∀ n, e (n + 1) ≤ e n / 2) (n : ℕ) :
    ∑' j, e (j + n) ≤ 2 * e n := by
  have hs : Summable fun j => e n * (1 / 2 : ℝ) ^ j := (summable_geometric_two).mul_left _
  have hle : ∀ j, e (j + n) ≤ e n * (1 / 2 : ℝ) ^ j := fun j => by
    have := le_div_pow_of_halving h n j
    rw [Nat.add_comm n j] at this
    calc e (j + n) ≤ e n / 2 ^ j := this
      _ = e n * (1 / 2) ^ j := by rw [one_div_pow]; ring
  calc ∑' j, e (j + n) ≤ ∑' j, e n * (1 / 2 : ℝ) ^ j :=
        Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun j => (hpos _).le) hle hs) hs
    _ = 2 * e n := by rw [tsum_mul_left, tsum_geometric_two]; ring

/-- A difference dominated by geometrically decaying bounds vanishes. -/
theorem eq_of_abs_sub_le_halving {a b c : ℝ} {e : ℕ → ℝ} (he : ∀ n, e n ≤ c / 2 ^ n)
    (h : ∀ n, |a - b| ≤ 2 * e n) : a = b := by
  by_contra hne
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hpos (by positivity : (0 : ℝ) < 2 * |c| + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hu : 0 < (1 / 2 : ℝ) ^ n := by positivity
  have hq : (1 / 2 : ℝ) ^ n * (2 * |c| + 1) < |a - b| := by rwa [lt_div_iff₀ (by positivity)] at hn
  have h2 : e n ≤ c * (1 / 2 : ℝ) ^ n := (he n).trans_eq (by rw [one_div_pow]; ring)
  have h4 : c * (1 / 2 : ℝ) ^ n ≤ |c| * (1 / 2) ^ n := mul_le_mul_of_nonneg_right (le_abs_self c) hu.le
  have h1 := h n
  nlinarith

/-! ### The tagged stage sequence -/

/-- The tagged stages from depth one on, by recursion (each step chosen by `exists_tagged_step`). The sequence
STARTS at depth one: no tagged invariant is ever asserted at depth zero. -/
noncomputable def taggedSeq {I : Type*} [Finite I] (k : ℕ) (D₁ : TaggedStage I) (h₁ : TaggedInv k 1 D₁) :
    (n : ℕ) → {D : TaggedStage I // TaggedInv k (n + 1) D}
  | 0 => ⟨D₁, h₁⟩
  | n + 1 => ⟨Classical.choose (exists_tagged_step k (n + 1) (taggedSeq k D₁ h₁ n).1 (taggedSeq k D₁ h₁ n).2),
      (Classical.choose_spec (exists_tagged_step k (n + 1) (taggedSeq k D₁ h₁ n).1 (taggedSeq k D₁ h₁ n).2)).1⟩

theorem taggedSeq_succ {I : Type*} [Finite I] {k : ℕ} {D₁ : TaggedStage I} {h₁ : TaggedInv k 1 D₁} (n : ℕ) :
    (taggedSeq k D₁ h₁ (n + 1)).1 =
      Classical.choose (exists_tagged_step k (n + 1) (taggedSeq k D₁ h₁ n).1 (taggedSeq k D₁ h₁ n).2) := rfl

theorem taggedSeq_step {I : Type*} [Finite I] {k : ℕ} {D₁ : TaggedStage I} {h₁ : TaggedInv k 1 D₁} (n : ℕ) :
    TaggedStep (n + 1) (taggedSeq k D₁ h₁ n).1 (taggedSeq k D₁ h₁ (n + 1)).1 := by
  rw [taggedSeq_succ]
  exact (Classical.choose_spec (exists_tagged_step k (n + 1) (taggedSeq k D₁ h₁ n).1 (taggedSeq k D₁ h₁ n).2)).2

end TaggedSequence

/-! ### The assembled finite tagged sub-induction -/

section TaggedAssembly

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- **The finite tagged height sub-induction on the original spanning disk** (Freedman 1982, pp. 407–409,
properties (3)/(4), for a finite family of disks over one gap). For any finite index type `I`, a gap `v` of depth
`k = |v|`, an exit tolerance `ε > 0` and a perturbation budget `κ > 0`, there are ONE width `W` (with both exits
`gapCentre v ∓ W` actual Cantor exit levels, `gapHalfWidth v < W < gapHalfWidth v + ε`) and one height `θ t` per tag
with:
* for EVERY tag, every conclusion of `exists_rotated_subinduction` (depth convention `≤ k + j + 1` at `j + 1`, which
  implies `≤ k + j`): continuity, `|θ t - (L + boxHeight W)| ≤ κ`, equality off both original hatch interiors, the
  level `L` on the original truncated boundary, full clasp separation, an embedded lift, a flat 2-cell, all-depth
  closed-gap avoidance, the open box, and limit injectivity;
* **joint limit injectivity**: `(t, p) ↦ θ t p` is injective on the tagged limit set, so distinct tagged disks get
  distinct limit heights.
All tags share the original depth-zero hatch boundary levels `L ∓ W`; they are separated from depth one on.
Not claimed: that the physical ambient disks are pairwise disjoint (disjoint tags give disjoint limit HEIGHT sets
only), the outer induction, radial segregation, the signed/ramified transfer, the product-radial box identification,
Casson standardness. -/
theorem exists_tagged_subinduction (I : Type*) [Finite I] (v : List Bool) (ε κ : ℝ) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ W : ℝ, ∃ θ : I → ℝ × ℝ → ℝ,
      gapHalfWidth v < W ∧ W < gapHalfWidth v + ε ∧
      gapCentre v - W ∈ cantorExitLevels ∧ gapCentre v + W ∈ cantorExitLevels ∧
      (∀ t : I,
        Continuous (θ t) ∧
        (∀ p, |θ t p - (gapCentre v + boxHeight W p)| ≤ κ) ∧
        (∀ p, p ∉ interior (spanHatchLow 2) → p ∉ interior (spanHatchHigh 2) →
          θ t p = gapCentre v + boxHeight W p) ∧
        (∀ p ∈ truncEdge 2, θ t p = gapCentre v) ∧
        (∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), θ t (r, 0) ≠ θ t (r + 2 * π, 0)) ∧
        InjOn (heightLift (θ t)) spanDomain ∧
        IsFlatTwoCell (heightLift (θ t) '' truncDisk 2) ∧
        (∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ j : ℕ, spanMap (hatchHomeo h z) ∈ rotStage (j + 1) →
          ∀ e : List Bool, e.length ≤ v.length + j + 1 → θ t (hatchHomeo h z) ∉ closedGap e) ∧
        Disjoint (heightLift (θ t) '' truncDisk 2) (spanOpenBox 2 (gapCentre v) (gapHalfWidth v)) ∧
        InjOn (θ t) {p | ∃ h : Bool, ∃ z : ℂ, ‖z‖ ≤ 2 ∧ p = hatchHomeo h z ∧ ∀ j : ℕ, spanMap p ∈ rotStage (j + 1)}) ∧
      InjOn (fun x : I × (ℝ × ℝ) => θ x.1 x.2)
        {x : I × (ℝ × ℝ) | ∃ h : Bool, ∃ z : ℂ, ‖z‖ ≤ 2 ∧ x.2 = hatchHomeo h z ∧
          ∀ j : ℕ, spanMap x.2 ∈ rotStage (j + 1)} := by
  have hπ := pi_gt'
  obtain ⟨W, ε₀, D₁, hW1, hW2, hl, hr, hε₀, hε₀κ, hε₀η, hclasp, hgap0, h₁, hD₁θ, hD₁ε, hD₁off, -⟩ :=
    exists_tagged_base I v ε κ hε hκ
  set L := gapCentre v with hLdef
  set w := gapHalfWidth v with hwdef
  set k := v.length with hkdef
  set θ₀ : ℝ × ℝ → ℝ := fun p => L + boxHeight W p with hθ₀def
  set S := taggedSeq k D₁ h₁ with hSdef
  have hstep : ∀ n, TaggedStep (n + 1) (S n).1 (S (n + 1)).1 := fun n =>
    taggedSeq_step (k := k) (D₁ := D₁) (h₁ := h₁) n
  have hεpos : ∀ n, 0 < (S n).1.ε := fun n => (S n).2.2.2.2.1
  have hεhalf : ∀ n, (S (n + 1)).1.ε ≤ (S n).1.ε / 2 := fun n => (hstep n).2.1
  have hεle : ∀ n, (S n).1.ε ≤ D₁.ε / 2 ^ n := fun n => by
    have := le_div_pow_of_halving (e := fun n => (S n).1.ε) hεhalf 0 n
    rw [Nat.zero_add] at this
    exact this
  -- the per-tag uniform limits
  have hlim : ∀ t : I, ∃ θl : ℝ × ℝ → ℝ, Continuous θl ∧ ∀ n x, |θl x - (S n).1.θ t x| ≤ 2 * (S n).1.ε := by
    intro t
    obtain ⟨θl, hc, hb⟩ := exists_uniform_limit (fun n => (S n).1.θ t) (fun n => (S n).2.1 t)
      (fun n => (S n).1.ε) (summable_of_halving (e := fun n => (S n).1.ε) hεpos hεhalf) (fun n x => (hstep n).1 t x)
    exact ⟨θl, hc, fun n x => (hb n x).trans (tsum_tail_le_of_halving (e := fun n => (S n).1.ε) hεpos hεhalf n)⟩
  choose θl hθlc hθlb using hlim
  -- the total perturbation
  have hθlθ₀ : ∀ t p, |θl t p - θ₀ p| ≤ 2 * ε₀ := by
    intro t p
    have h1 : |θl t p - D₁.θ t p| ≤ 2 * D₁.ε := hθlb t 0 p
    have h2 : |D₁.θ t p - θ₀ p| ≤ ε₀ := hD₁θ t p
    calc |θl t p - θ₀ p| ≤ |θl t p - D₁.θ t p| + |D₁.θ t p - θ₀ p| := abs_sub_le _ _ _
      _ ≤ 2 * D₁.ε + ε₀ := add_le_add h1 h2
      _ ≤ 2 * ε₀ := by linarith
  -- every stage agrees with the base height off the two hatch interiors, hence so does the limit
  have hoff : ∀ t p, p ∉ interior (spanHatchLow 2) → p ∉ interior (spanHatchHigh 2) →
      ∀ n, (S n).1.θ t p = θ₀ p := by
    intro t p hpA hpB n
    induction n with
    | zero => exact hD₁off t p hpA hpB
    | succ n ih =>
      rw [(hstep n).2.2 t p fun i _ hpi => ?_, ih]
      have hsub := interior_mono (paramPiece_subset_hatch i) hpi
      cases hh : i.1 <;> rw [hh] at hsub
      · exact hpA hsub
      · exact hpB hsub
  have hlim_off : ∀ t p, p ∉ interior (spanHatchLow 2) → p ∉ interior (spanHatchHigh 2) → θl t p = θ₀ p :=
    fun t p hpA hpB => eq_of_abs_sub_le_halving (e := fun n => (S n).1.ε) hεle fun n => by
      have := hθlb t n p
      rw [hoff t p hpA hpB n] at this
      exact this
  -- clasp separation
  have hsep : ∀ t, ∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), θl t (r, 0) ≠ θl t (r + 2 * π, 0) := by
    intro t r hr heq
    have hc := hclasp r hr
    have e1 : |θl t (r, 0) - (L + boxHeight W (r, 0))| ≤ 2 * ε₀ := hθlθ₀ t (r, 0)
    have e2 : |θl t (r + 2 * π, 0) - (L + boxHeight W (r + 2 * π, 0))| ≤ 2 * ε₀ := hθlθ₀ t (r + 2 * π, 0)
    have e1' := abs_le.1 e1
    have e2' := abs_le.1 e2
    linarith [e1'.1, e1'.2, e2'.1, e2'.2]
  -- the hatch points in a stage lie in a piece of that depth
  have hstage : ∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ j : ℕ, spanMap (hatchHomeo h z) ∈ rotStage (j + 1) →
      ∃ w' : List Bool, w'.length = j ∧ hatchHomeo h z ∈ paramPiece (h, w') :=
    fun h z hz j hj => (mem_rotStage_iff_paramPiece h hz j).1 hj
  -- all-depth closed-gap avoidance, for every tag
  have hgap : ∀ t (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ j : ℕ, spanMap (hatchHomeo h z) ∈ rotStage (j + 1) →
      ∀ e : List Bool, e.length ≤ k + j + 1 → θl t (hatchHomeo h z) ∉ closedGap e := by
    intro t h z hz j hj e he
    obtain ⟨w', hw', hpw⟩ := hstage h z hz j hj
    cases j with
    | zero =>
      -- depth zero: the shared original exit level and its gap-free margin
      have hw0 : w' = [] := List.length_eq_zero_iff.1 hw'
      subst hw0
      have hθ₀v : θ₀ (hatchHomeo h z) = hatchLevel L W h := boxBase_const L (W := W) h _ hpw
      have hb := hθlθ₀ t (hatchHomeo h z)
      rw [hθ₀v] at hb
      exact hgap0 h _ hb e (by omega)
    | succ n =>
      -- depth `n + 1 ≥ 1`: the tagged stage value and its gap-free ball
      obtain ⟨-, hconst, -, -, -, hgapn⟩ := (S n).2
      have hval := hconst t (h, w') hw' _ hpw
      have hb := hθlb t n (hatchHomeo h z)
      rw [hval] at hb
      exact hgapn t (h, w') hw' _ (by linarith [hεpos n]) e (by omega)
  -- the open box
  have hbox : ∀ t, Disjoint (heightLift (θl t) '' truncDisk 2) (spanOpenBox 2 L w) := by
    intro t
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨hpt, hlev⟩
    have hpT : spanMap p ∈ spanClosedTube 2 := by
      obtain ⟨y, ⟨-, hy⟩, hyx⟩ := hpt
      exact ⟨y, ⟨mem_univ _, ball_subset_closedBall hy⟩, hyx⟩
    have hmem : p ∈ truncDisk 2 ∩ spanMap ⁻¹' spanClosedTube 2 := ⟨hp, hpT⟩
    rw [truncDisk_inter_preimage (by norm_num) le_rfl] at hmem
    have hlev' : θl t p ∈ Ioo (L - w) (L + w) := hlev
    rcases hmem with (hE | hA) | hB
    · exact spanMap_truncEdge_not_mem_openTube hE hpt
    · have e1 : |θl t p - (L + boxHeight W p)| ≤ 2 * ε₀ := hθlθ₀ t p
      rw [boxHeight_of_hatchLow W le_rfl hA] at e1
      have e1' := abs_le.1 e1
      have := hlev'.1
      linarith [e1'.1, e1'.2]
    · have e1 : |θl t p - (L + boxHeight W p)| ≤ 2 * ε₀ := hθlθ₀ t p
      rw [boxHeight_of_hatchHigh W le_rfl hB] at e1
      have e1' := abs_le.1 e1
      have := hlev'.2
      linarith [e1'.1, e1'.2]
  -- joint injectivity on the tagged limit set
  have hjoint : InjOn (fun x : I × (ℝ × ℝ) => θl x.1 x.2)
      {x : I × (ℝ × ℝ) | ∃ h : Bool, ∃ z : ℂ, ‖z‖ ≤ 2 ∧ x.2 = hatchHomeo h z ∧
        ∀ j : ℕ, spanMap x.2 ∈ rotStage (j + 1)} := by
    rintro ⟨t, p⟩ ⟨h, z, hz, hpz, hall⟩ ⟨t', p'⟩ ⟨h', z', hz', hpz', hall'⟩ heq
    obtain rfl : p = hatchHomeo h z := hpz
    obtain rfl : p' = hatchHomeo h' z' := hpz'
    have heq' : θl t (hatchHomeo h z) = θl t' (hatchHomeo h' z') := heq
    by_contra hne
    -- a depth `n + 1 ≥ 1` at which the two tagged points lie in distinct tagged pieces
    have hn : ∃ n : ℕ, ∃ w₁ w₂ : List Bool, w₁.length = n + 1 ∧ w₂.length = n + 1 ∧
        hatchHomeo h z ∈ paramPiece (h, w₁) ∧ hatchHomeo h' z' ∈ paramPiece (h', w₂) ∧
        ((t, (h, w₁)) : I × (Bool × List Bool)) ≠ (t', (h', w₂)) := by
      by_cases ht : t = t'
      · -- one tag: two distinct points are separated by the shrinking pieces
        subst ht
        have hpp : hatchHomeo h z ≠ hatchHomeo h' z' := fun e => hne (by rw [e])
        have hd : 0 < dist (hatchHomeo h z) (hatchHomeo h' z') := dist_pos.2 hpp
        obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 16 * dist (hatchHomeo h z) (hatchHomeo h' z'))
          (by unfold wtr; norm_num : wtr < 1)
        obtain ⟨w₁, hw₁, hp₁⟩ := hstage h z hz (q + 1) (hall (q + 1))
        obtain ⟨w₂, hw₂, hp₂⟩ := hstage h' z' hz' (q + 1) (hall' (q + 1))
        refine ⟨q, w₁, w₂, hw₁, hw₂, hp₁, hp₂, fun e => ?_⟩
        have e' : ((h, w₁) : Bool × List Bool) = (h', w₂) := congrArg Prod.snd e
        rw [← e'] at hp₂
        have hdm := Metric.dist_le_diam_of_mem (isCompact_paramPiece (h, w₁)).isBounded hp₁ hp₂
        have hdiam := diam_paramPiece_le (h, w₁)
        simp only [hw₁] at hdiam
        have hpow : wtr ^ (q + 1) ≤ wtr ^ q := by
          rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg wtr_pos'.le q) (by unfold wtr; norm_num)
        linarith
      · -- two tags: already separated at depth one
        obtain ⟨w₁, hw₁, hp₁⟩ := hstage h z hz 1 (hall 1)
        obtain ⟨w₂, hw₂, hp₂⟩ := hstage h' z' hz' 1 (hall' 1)
        exact ⟨0, w₁, w₂, hw₁, hw₂, hp₁, hp₂, fun e => ht (congrArg Prod.fst e)⟩
    obtain ⟨n, w₁, w₂, hw₁, hw₂, hp₁, hp₂, hij⟩ := hn
    obtain ⟨-, hc1, -, -, hsep1, -⟩ := (S n).2
    have hv : 8 * (S n).1.ε ≤ |(S n).1.val (t, (h, w₁)) - (S n).1.val (t', (h', w₂))| :=
      hsep1 (t, (h, w₁)) (t', (h', w₂)) hw₁ hw₂ hij
    have hsep' : 3 * (2 * (S n).1.ε) ≤ |(S n).1.θ t (hatchHomeo h z) - (S n).1.θ t' (hatchHomeo h' z')| := by
      rw [hc1 t (h, w₁) hw₁ _ hp₁, hc1 t' (h', w₂) hw₂ _ hp₂]; linarith [hεpos n]
    exact limit_ne_of_separated (θl := fun x : I × (ℝ × ℝ) => θl x.1 x.2)
      (θq := fun x : I × (ℝ × ℝ) => (S n).1.θ x.1 x.2) (p := (t, hatchHomeo h z)) (p' := (t', hatchHomeo h' z'))
      (hθlb t n (hatchHomeo h z)) (hθlb t' n (hatchHomeo h' z')) hsep' (by linarith [hεpos n]) heq'
  -- per-disk limit injectivity, from the joint one
  have hper : ∀ t, InjOn (θl t)
      {p | ∃ h : Bool, ∃ z : ℂ, ‖z‖ ≤ 2 ∧ p = hatchHomeo h z ∧ ∀ j : ℕ, spanMap p ∈ rotStage (j + 1)} := by
    rintro t p ⟨h, z, hz, hpz, hall⟩ p' ⟨h', z', hz', hpz', hall'⟩ heq
    have := @hjoint (t, p) ⟨h, z, hz, hpz, hall⟩ (t, p') ⟨h', z', hz', hpz', hall'⟩ heq
    exact congrArg Prod.snd this
  refine ⟨W, θl, hW1, hW2, hl, hr, fun t => ⟨hθlc t, fun p => (hθlθ₀ t p).trans hε₀κ, hlim_off t, ?_, hsep t,
    (injOn_heightLift_iff (θl t)).2 (hsep t),
    isFlatTwoCell_heightLift_truncDisk (by norm_num) le_rfl (hθlc t) (hsep t), hgap t, hbox t, hper t⟩, hjoint⟩
  -- the original boundary longitude keeps level `L` for every tag
  intro p hp
  have hnot : ∀ (S' : Set (ℝ × ℝ)), S' ⊆ truncInner 2 → p ∉ interior S' := fun S' hS' hpi =>
    Set.disjoint_left.1 (disjoint_truncInner_truncEdge 2) (hS' (interior_subset hpi)) hp
  rw [hlim_off t p (hnot _ (spanHatchLow_subset_truncInner le_rfl)) (hnot _ (spanHatchHigh_subset_truncInner le_rfl))]
  show L + boxHeight W p = L
  rw [boxHeight_of_truncEdge W (by norm_num) le_rfl hp, add_zero]

end TaggedAssembly

end Poincare4D.BingShrinking.Whitehead
