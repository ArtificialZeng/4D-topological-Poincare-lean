import WhiteheadTaggedRelevel

/-!
# The all-gap tagged height family with per-depth joint injection

Freedman 1982, pp. 408–409, main induction. At depth `k + 1` the limit height `θ_{k+1} = ⋃_j θ^j_{k+1}` must be
injective on the limit set of ALL depth-`(k+1)` disks. Each disk `d^j_{k+1}` sits at one `(k+1)`-st middle third, so
`j` runs over pairs (gap of depth `k`, ramification tag). `exists_tagged_subinduction` (frozen at `5c819b3b`) treats one
gap with a finite set of tags; this file assembles ALL gaps at once:

* `SubinductionDisk v κ W θ`: the per-disk conclusions of the sub-induction, bundled.
* `sameDepth_gap_separated`: distinct closed gaps of equal depth `d` are at distance `≥ 2·(1/3)^(d+1)` (a
  quantitative form of DS045 `endpoints_separated`).
* `SubinductionDisk.mem_window`: every height of a gap-`v` disk lies within `ε + κ` of the closed gap `v`.
* **`exists_gap_family`**: for finite tag types `I v` and per-gap tolerances with `ε v + κ v < (1/3)^(|v|+1)`, ONE
  width `W v` and heights `θ v t` for every gap `v`. Every gap carries all conclusions of `exists_tagged_subinduction`,
  and for each depth `d` the map `(⟨v, t⟩, p) ↦ θ v t p` is injective on the tagged limit set over all gaps of
  depth `d`.

Not claimed: disjointness of disks of DIFFERENT depths (Freedman's segregation, which needs the spatial placement of
the model capsule into the components `b^j_k`); physical disjointness of disks of one depth (the tagged lifts of one
gap coincide off the hatch interiors in the model capsule); the product-radial `X_n`, the Casson pair, standardness,
DET, the Poincaré theorem.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology

section GapFamily

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- The limit set: hatch points lying in every rotated stage. -/
def hatchLimitSet : Set (ℝ × ℝ) :=
  {p | ∃ h : Bool, ∃ z : ℂ, ‖z‖ ≤ 2 ∧ p = hatchHomeo h z ∧ ∀ j : ℕ, spanMap p ∈ rotStage (j + 1)}

/-- The per-disk conclusions of the height sub-induction for one height `θ` over the gap `v`, with width `W` and
budget `κ`, exactly as in `exists_rotated_subinduction` and `exists_tagged_subinduction` (gap depth `≤ |v| + j + 1` at
rotated stage `j + 1`). -/
def SubinductionDisk (v : List Bool) (κ W : ℝ) (θ : ℝ × ℝ → ℝ) : Prop :=
  Continuous θ ∧
  (∀ p, |θ p - (gapCentre v + boxHeight W p)| ≤ κ) ∧
  (∀ p, p ∉ interior (spanHatchLow 2) → p ∉ interior (spanHatchHigh 2) → θ p = gapCentre v + boxHeight W p) ∧
  (∀ p ∈ truncEdge 2, θ p = gapCentre v) ∧
  (∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), θ (r, 0) ≠ θ (r + 2 * π, 0)) ∧
  InjOn (heightLift θ) spanDomain ∧
  IsFlatTwoCell (heightLift θ '' truncDisk 2) ∧
  (∀ (h : Bool) (z : ℂ), ‖z‖ ≤ 2 → ∀ j : ℕ, spanMap (hatchHomeo h z) ∈ rotStage (j + 1) →
    ∀ e : List Bool, e.length ≤ v.length + j + 1 → θ (hatchHomeo h z) ∉ closedGap e) ∧
  Disjoint (heightLift θ '' truncDisk 2) (spanOpenBox 2 (gapCentre v) (gapHalfWidth v)) ∧
  InjOn θ hatchLimitSet

/-- `exists_tagged_subinduction`, repackaged with `SubinductionDisk` and `hatchLimitSet`. -/
theorem exists_tagged_family (I : Type*) [Finite I] (v : List Bool) (ε κ : ℝ) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ W : ℝ, ∃ θ : I → ℝ × ℝ → ℝ,
      gapHalfWidth v < W ∧ W < gapHalfWidth v + ε ∧
      gapCentre v - W ∈ cantorExitLevels ∧ gapCentre v + W ∈ cantorExitLevels ∧
      (∀ t, SubinductionDisk v κ W (θ t)) ∧
      InjOn (fun x : I × (ℝ × ℝ) => θ x.1 x.2) {x | x.2 ∈ hatchLimitSet} := by
  obtain ⟨W, θ, h1, h2, h3, h4, hdisk, hjoint⟩ := exists_tagged_subinduction I v ε κ hε hκ
  exact ⟨W, θ, h1, h2, h3, h4, hdisk, hjoint⟩

/-- **The height window**: a sub-induction disk over the gap `v` (width `W < gapHalfWidth v + ε`, budget `κ`) has all
its heights within `ε + κ` of the closed gap `v`. -/
theorem SubinductionDisk.mem_window {v : List Bool} {κ W ε : ℝ} {θ : ℝ × ℝ → ℝ} (hd : SubinductionDisk v κ W θ)
    (hW0 : 0 ≤ W) (hWε : W < gapHalfWidth v + ε) (p : ℝ × ℝ) :
    θ p ∈ Ioo (leftEndpoint v - ε - κ) (rightEndpoint v + ε + κ) := by
  have h1 := abs_le.1 (hd.2.1 p)
  have h2 := abs_le.1 (abs_boxHeight_le hW0 p)
  have hl := gapCentre_sub v
  have hr := gapCentre_add v
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### Quantitative separation of the gaps of one depth -/

theorem rightEndpoint_le_one_sub (w : List Bool) : rightEndpoint w ≤ 1 - (1 / 3 : ℝ) ^ (w.length + 1) := by
  have h := wordShift_le w
  have hp : (0 : ℝ) < 3 ^ w.length := by positivity
  have hpow : (1 / 3 : ℝ) ^ (w.length + 1) = 1 / (3 * 3 ^ w.length) := by
    rw [one_div_pow, pow_succ, mul_comm]
  rw [rightEndpoint, wordMap_eq, hpow, div_le_iff₀ hp]
  have key : (1 - 1 / (3 * 3 ^ w.length) : ℝ) * 3 ^ w.length = 3 ^ w.length - 1 / 3 := by
    field_simp
  rw [key]
  linarith

theorem pow_le_leftEndpoint (w : List Bool) : (1 / 3 : ℝ) ^ (w.length + 1) ≤ leftEndpoint w := by
  have h := wordShift_nonneg w
  have hp : (0 : ℝ) < 3 ^ w.length := by positivity
  have hpow : (1 / 3 : ℝ) ^ (w.length + 1) = (1 / 3) / 3 ^ w.length := by
    rw [pow_succ, one_div_pow]; ring
  rw [leftEndpoint, wordMap_eq, hpow]
  calc (1 / 3 : ℝ) / 3 ^ w.length ≤ (wordShift w + 1 / 3) / 3 ^ w.length := by gcongr; linarith

/-- **Distinct gaps of the same depth `d` are at distance `≥ 2·(1/3)^(d+1)`.** -/
theorem sameDepth_gap_separated : ∀ (v v' : List Bool), v.length = v'.length → v ≠ v' →
    rightEndpoint v + 2 * (1 / 3 : ℝ) ^ (v.length + 1) ≤ leftEndpoint v' ∨
      rightEndpoint v' + 2 * (1 / 3 : ℝ) ^ (v.length + 1) ≤ leftEndpoint v
  | [], [], _, h => absurd rfl h
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | false :: w, false :: w', hl, h => by
    have hl' : w.length = w'.length := by simpa using hl
    have hw : w ≠ w' := fun e => h (by rw [e])
    rcases sameDepth_gap_separated w w' hl' hw with hlt | hlt
    · left
      rw [rightEndpoint_false, leftEndpoint_false, List.length_cons, pow_succ]
      linarith
    · right
      rw [rightEndpoint_false, leftEndpoint_false, List.length_cons, pow_succ]
      linarith
  | true :: w, true :: w', hl, h => by
    have hl' : w.length = w'.length := by simpa using hl
    have hw : w ≠ w' := fun e => h (by rw [e])
    rcases sameDepth_gap_separated w w' hl' hw with hlt | hlt
    · left
      rw [rightEndpoint_true, leftEndpoint_true, List.length_cons, pow_succ]
      linarith
    · right
      rw [rightEndpoint_true, leftEndpoint_true, List.length_cons, pow_succ]
      linarith
  | false :: w, true :: w', hl, _ => by
    left
    have hr := rightEndpoint_le_one_sub w
    have hl0 := zero_lt_leftEndpoint w'
    have hP : (1 / 3 : ℝ) ^ (w.length + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [rightEndpoint_false, leftEndpoint_true, List.length_cons, pow_succ]
    linarith
  | true :: w, false :: w', hl, _ => by
    right
    have hl' : w.length = w'.length := by simpa using hl
    have hr := rightEndpoint_le_one_sub w'
    rw [← hl'] at hr
    have hl0 := zero_lt_leftEndpoint w
    have hP : (1 / 3 : ℝ) ^ (w.length + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [rightEndpoint_false, leftEndpoint_true, List.length_cons, pow_succ]
    linarith

/-- The windows of distinct gaps of the same depth are disjoint once `ε + κ < (1/3)^(d+1)` for both. -/
theorem window_disjoint_of_sameDepth {v v' : List Bool} (hlen : v.length = v'.length) (hne : v ≠ v')
    {a a' : ℝ} (ha : a < (1 / 3 : ℝ) ^ (v.length + 1)) (ha' : a' < (1 / 3 : ℝ) ^ (v'.length + 1)) :
    Disjoint (Ioo (leftEndpoint v - a) (rightEndpoint v + a)) (Ioo (leftEndpoint v' - a') (rightEndpoint v' + a')) := by
  rw [Set.disjoint_left]
  intro y hy hy'
  rw [← hlen] at ha'
  rcases sameDepth_gap_separated v v' hlen hne with hs | hs
  · linarith [hy.2, hy'.1]
  · linarith [hy.1, hy'.2]

/-! ### The family over all gaps -/

/-- **The all-gap tagged height family** (Freedman p. 408–409, the depth-wise joint injection of the main induction).
For finite tag types `I v` and positive per-gap tolerances with `ε v + κ v < (1/3)^(|v|+1)` there are, for EVERY gap
`v`, a width `W v` and heights `θ v t` such that:
* each gap carries every conclusion of `exists_tagged_subinduction` (one `W v`, the two actual exits, every tag a
  `SubinductionDisk`, joint injectivity over the tags of that gap);
* every height of gap `v` lies within `ε v + κ v` of the closed gap `v`;
* for each depth `d`, `(⟨v, t⟩, p) ↦ θ v t p` is injective on the tagged limit set over ALL gaps of depth `d`.
Disks of different depths and the physical placement are not treated here. -/
theorem exists_gap_family (I : List Bool → Type*) [∀ v, Finite (I v)] (ε κ : List Bool → ℝ)
    (hε : ∀ v, 0 < ε v) (hκ : ∀ v, 0 < κ v) (hsmall : ∀ v, ε v + κ v < (1 / 3 : ℝ) ^ (v.length + 1)) :
    ∃ W : List Bool → ℝ, ∃ θ : (v : List Bool) → I v → ℝ × ℝ → ℝ,
      (∀ v, gapHalfWidth v < W v ∧ W v < gapHalfWidth v + ε v ∧
        gapCentre v - W v ∈ cantorExitLevels ∧ gapCentre v + W v ∈ cantorExitLevels ∧
        (∀ t, SubinductionDisk v (κ v) (W v) (θ v t)) ∧
        InjOn (fun x : I v × (ℝ × ℝ) => θ v x.1 x.2) {x | x.2 ∈ hatchLimitSet}) ∧
      (∀ v t p, θ v t p ∈ Ioo (leftEndpoint v - ε v - κ v) (rightEndpoint v + ε v + κ v)) ∧
      (∀ d : ℕ, InjOn (fun x : (Σ v, I v) × (ℝ × ℝ) => θ x.1.1 x.1.2 x.2)
        {x | x.1.1.length = d ∧ x.2 ∈ hatchLimitSet}) := by
  have hfam : ∀ v, ∃ W : ℝ, ∃ θ : I v → ℝ × ℝ → ℝ,
      gapHalfWidth v < W ∧ W < gapHalfWidth v + ε v ∧
      gapCentre v - W ∈ cantorExitLevels ∧ gapCentre v + W ∈ cantorExitLevels ∧
      (∀ t, SubinductionDisk v (κ v) W (θ t)) ∧
      InjOn (fun x : I v × (ℝ × ℝ) => θ x.1 x.2) {x | x.2 ∈ hatchLimitSet} :=
    fun v => exists_tagged_family (I v) v (ε v) (κ v) (hε v) (hκ v)
  choose W θ hW1 hW2 hl hr hdisk hjoint using hfam
  have hwin : ∀ v t p, θ v t p ∈ Ioo (leftEndpoint v - ε v - κ v) (rightEndpoint v + ε v + κ v) := fun v t p =>
    (hdisk v t).mem_window (by linarith [gapHalfWidth_pos v, hW1 v]) (hW2 v) p
  refine ⟨W, θ, fun v => ⟨hW1 v, hW2 v, hl v, hr v, hdisk v, hjoint v⟩, hwin, ?_⟩
  intro d
  rintro ⟨⟨v, t⟩, p⟩ ⟨hv, hp⟩ ⟨⟨v', t'⟩, p'⟩ ⟨hv', hp'⟩ heq
  have heq' : θ v t p = θ v' t' p' := heq
  by_cases hvv : v = v'
  · -- one gap: the tagged joint injection of that gap
    subst hvv
    have hpair := @hjoint v (t, p) hp (t', p') hp' heq'
    have ht : t = t' := congrArg Prod.fst hpair
    have hpp : p = p' := congrArg Prod.snd hpair
    subst ht
    subst hpp
    rfl
  · -- two gaps of the same depth: disjoint windows
    exfalso
    have hlen : v.length = v'.length := hv.trans hv'.symm
    have hdisj := window_disjoint_of_sameDepth hlen hvv
      (by linarith [hsmall v, hε v, hκ v] : ε v + κ v < (1 / 3 : ℝ) ^ (v.length + 1))
      (by linarith [hsmall v', hε v', hκ v'] : ε v' + κ v' < (1 / 3 : ℝ) ^ (v'.length + 1))
    have w1 := hwin v t p
    have w2 := hwin v' t' p'
    rw [heq'] at w1
    have w1' : θ v' t' p' ∈ Ioo (leftEndpoint v - (ε v + κ v)) (rightEndpoint v + (ε v + κ v)) :=
      ⟨by linarith [w1.1], by linarith [w1.2]⟩
    have w2' : θ v' t' p' ∈ Ioo (leftEndpoint v' - (ε v' + κ v')) (rightEndpoint v' + (ε v' + κ v')) :=
      ⟨by linarith [w2.1], by linarith [w2.2]⟩
    exact Set.disjoint_left.1 hdisj w1' w2'

end GapFamily

end Poincare4D.BingShrinking.Whitehead
