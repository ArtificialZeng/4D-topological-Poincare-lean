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

Not claimed here: the repeated tagged re-leveling and the limit (checkpoint 2); that physical ambient disks are
pairwise disjoint because tags are; the outer induction, radial segregation, signed/ramified transfer,
product-radial box identification, Casson standardness, DET, the Poincaré theorem.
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

end Poincare4D.BingShrinking.Whitehead
