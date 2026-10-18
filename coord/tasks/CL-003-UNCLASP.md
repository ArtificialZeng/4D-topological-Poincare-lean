# CL-003-UNCLASP — Unclasping the standard Whitehead loop: Addendum B on the model

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-003-MOVETOOLS** (submitted `8209e5ba`), **CL-003-BOXSHRINK-2** (Codex PASS `d3968eaa`) and **CL-003-TWISTS** (MERGED). Fifth task of the standard Whitehead model programme (`research/git_claude/docs/D7-GEOMETRIC-INPUTS.md`, section "Unclasping plan"); the geometric core of my D7 lane.
- Dependencies: `CL-003-MOVETOOLS` (`MoveTools`: `boxShrinkIter`, `exists_boxShrinkIter_le_half`, `boxShrinkIter_apply_of_notMem_box`, `boxShrinkIter_mem_solidTorus`), `CL-003-BOXSHRINK-2` (`BoxShrink`: `boxNorm`, `boxShrink`, `continuous_boxNorm`, `norm_angle_eq_abs_toReal`, `continuousAt_toReal`), `CL-003-TWISTS` (`WhiteheadModel`: `fibreTwist`, `twistAngle`, `norm_rotate`, `circleShear`, `solidTorus`). Mathlib: `IsCompact.exists_cthickening_subset_open`, `closedBall_subset_cthickening`, `AddCircle.norm_coe_eq_abs_iff`, `Real.Angle.toReal_coe_eq_self_iff`, `Real.Angle.coe_two_pi`, `Complex.exp_ofReal_mul_I_re`, `Complex.abs_re_le_norm`, `Real.cos_pi_div_two`.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-UNCLASP/`, `coord/tasks/CL-003-UNCLASP.md` (+ `coord/handoffs/CL-003-UNCLASP-*.md`, outside the candidate diff).
- Source: Freedman 1982, Theorem 7.4 (p. 423, proof: "a composition `h = T ∘ L`, a 'lift' followed by a 'twist'. The lift shears in the fourth coordinate to exchange 'self-clasping' … with 'clasping' of `T_{i+1} × r₀` with `T_{i+1} × r₁`. The twist places each `T_{i+1}` in a fixed rod … and is tapered continuously … to the identity near `∂T_i`", Diagram 7.4); Addendum B (pp. 423–424: 4-dimensional solid tori, "`T_{i+1} ⊂ interior T_i` are now null isotopic … so `T_{i+1}` may be shrunk small inside `T_i`. Now the BSC (Theorem 7.1) applies"); Addendum D (p. 424, the §6 decomposition: "each `S¹ × D³` being null homotopic in its containing `S¹ × D³`. The discussion of Addendum B applies"); p. 422 (Wh: nested solid tori, "each inclusion null homotopic, but not null isotopic").

## Exact Lean content (namespace `Poincare4D.BingShrinking.Whitehead`, file `Unclasp.lean`)

```lean
-- PL cutoffs
def cut (r s t : ℝ) : ℝ := max 0 (min 1 ((s - |t|) / (s - r)))      -- 1 for |t| ≤ r, 0 for |t| ≥ s
def rcut (r s t : ℝ) : ℝ := 1 - cut r s t
theorem continuous_comp_toReal_sub (hf : Continuous f) (c : Real.Angle) (hδ : δ < π) (h0 : ∀ t, δ ≤ |t| → f t = 0) :
    Continuous fun θ : Real.Angle => f (θ - c).toReal

-- parameters (radians): aPar = π/4, θ₁r = -π/8, θ₂r = -3π/16, bPar = π/4, ρmax = 3π/32, θ₀r = 57π/64; c₁ : ℂ := -1/4

-- the moves
def cutY (y₁ : ℝ) : ℝ := cut (1/8) (1/4) y₁
def cutΘ (θ : Real.Angle) : ℝ := cut (π/64) (π/32) (θ - θ₂r).toReal
def twistA (q : Real.Angle × ℝ) : ℝ := π / 2 * cutΘ q.1 * cutY q.2
def twistB (r : ℝ) : ℝ := cut (3/4) (7/8) r
def unclaspTwist : Ambient ≃ₜ Ambient := fibreTwist twistA continuous_twistA twistB continuous_twistB   -- the lift
def shearρ (y : ℝ × ℂ) : ℝ := ρmax * cutY y.1 * rcut (1/16) (3/16) ‖y.2 - c₁‖ * twistB ‖y.2‖
def unclaspShear : Ambient ≃ₜ Ambient := circleShear shearρ continuous_shearρ                          -- the twist
def θ₀ : Real.Angle := θ₀r;  def R₁ : ℝ := 127 * π / 128;  def R₂ : ℝ := 7 / 8
def unclaspShrink (k : ℕ) : Ambient ≃ₜ Ambient := boxShrinkIter θ₀ R₁_pos R₁_lt_pi R₂_pos (l := 1/2) … k
def unclaspMove (k : ℕ) : Ambient ≃ₜ Ambient := (unclaspTwist.trans unclaspShear).trans (unclaspShrink k)

-- the standard clasped loop (fibre coordinates (y₁, y₂, y₃); all pieces axis-parallel, y₃ = 0)
def pt (t y₁ y₂ y₃ : ℝ) : Ambient := ((t : Real.Angle), y₁, (y₂ : ℂ) + (y₃ : ℂ) * Complex.I)
def strandP := (fun t => pt t (1/2) (-1/4) 0) '' Icc bPar (2π - aPar);   strandQ (y₁ = -1/2)
def hook1LegP/Q := (fun t => pt t (±1/2) (-1/4) 0) '' Icc (-aPar) θ₁r;   hook1Bar := (fun s => pt θ₁r s (-1/4) 0) '' Icc (-1/2) (1/2)
def hook2LegU/D := (fun t => pt t 0 (±1/2) 0) '' Icc θ₂r bPar;           hook2Bar := (fun s => pt θ₂r 0 s 0) '' Icc (-1/2) (1/2)
def connP1 := (fun s => pt bPar (1/2) s 0) '' Icc (-1/4) (1/2);   connP2 := (fun s => pt bPar s (1/2) 0) '' Icc 0 (1/2)
def connQ1 := (fun s => pt bPar (-1/2) s 0) '' Icc (-1/2) (-1/4); connQ2 := (fun s => pt bPar s (-1/2) 0) '' Icc (-1/2) 0
def whiteheadLoop : Set Ambient := strandP ∪ strandQ ∪ hook1LegP ∪ hook1LegQ ∪ hook1Bar ∪ hook2LegU ∪ hook2LegD ∪ hook2Bar ∪ connP1 ∪ connP2 ∪ connQ1 ∪ connQ2
theorem isCompact_whiteheadLoop : IsCompact whiteheadLoop
theorem whiteheadLoop_subset : whiteheadLoop ⊆ solidTorus (1 / 2)

-- the moved loop misses the arc (θ₁, θ₂ + ρmax)
def Good (q : Ambient) : Prop := (∃ u : ℝ, |u| ≤ 63 * π / 64 ∧ q.1 = ((u + θ₀r : ℝ) : Real.Angle)) ∧ ‖q.2‖ ≤ 1 / 2
theorem whiteheadLoop_good (hp : p ∈ whiteheadLoop) : Good (unclaspShear (unclaspTwist p))
theorem boxNorm_le_of_good (hq : Good q) : boxNorm θ₀ R₁ R₂ q ≤ 126 / 127

-- main theorems
theorem exists_unclaspMove_le_quarter : ∃ k : ℕ, ∀ p ∈ whiteheadLoop, boxNorm θ₀ R₁ R₂ (unclaspMove k p) ≤ 1 / 4
theorem unclaspMove_apply_of_notMem (k) (hp : p ∉ solidTorus (7 / 8)) : unclaspMove k p = p
theorem unclaspMove_mem_solidTorus (k) (hp : p ∈ solidTorus r) : unclaspMove k p ∈ solidTorus r
def whiteheadTube (r : ℝ) : Set Ambient := ⋃ x ∈ whiteheadLoop, closedBall x r
theorem whiteheadLoop_subset_tube (hr : 0 ≤ r) : whiteheadLoop ⊆ whiteheadTube r
theorem whiteheadTube_subset_solidTorus (hr : r ≤ 1 / 2) : whiteheadTube r ⊆ solidTorus 1
theorem exists_unclasp_tube :
    ∃ (k : ℕ) (r₀ : ℝ), 0 < r₀ ∧ whiteheadTube r₀ ⊆ solidTorus 1 ∧
      ∀ p ∈ whiteheadTube r₀, boxNorm θ₀ R₁ R₂ (unclaspMove k p) ≤ 1 / 2
```

## Faithfulness notes

- **The loop is the Whitehead curve.** `whiteheadLoop` is a closed rectilinear curve in `solidTorus (1/2) ⊂ T(0) = solidTorus 1 = S¹ × D³`: strands `P` (positive direction) and `Q` (negative direction) at fibre positions `(±1/2, -1/4)`, so the winding number is `0` (null-homotopic); hook 1 (in the plane `y₂ = -1/4`) and hook 2 (in the plane `y₁ = 0`) are clasped: the crossbar of hook 2, `{θ₂} × {0} × [-1/2, 1/2] × {0}`, meets the rectangle `[-π/4, θ₁] × [-1/2, 1/2] × {-1/4} × {0}` spanned by hook 1 exactly once, at `(θ₂, 0, -1/4, 0)` (`θ₂ ∈ (-π/4, θ₁)`), and the two hooks are at sup-distance `π/16` in `θ`. This is the configuration of Freedman's Diagram 7.4 / p. 422 ("null homotopic, but not null isotopic" in dimension 3).
- **The lift** (`unclaspTwist`) is a `fibreTwist` rotating the fibre plane `(y₂, y₃)` by `π/2` on `{‖θ - θ₂‖ ≤ π/64, |y₁| ≤ 1/8, ‖w‖ ≤ 3/4}`, tapered to `0` on `{‖θ - θ₂‖ ≥ π/32} ∪ {|y₁| ≥ 1/4} ∪ {‖w‖ ≥ 7/8}`. It moves the crossbar of hook 2 from the `y₂`-axis to the `y₃`-axis (`hook2Bar_good`: the rotated crossbar has real part `0`, so it is at distance `≥ 1/4` from the fibre point `c₁ = (-1/4, 0)` of hook 1) — the fourth coordinate is used exactly as Freedman describes ("shears in the fourth coordinate"; here realised by a compactly supported rotation with explicit inverse rather than a translation). Everything else is fixed (`cutY = 0` on `|y₁| = 1/2`; `cutΘ = 0` at `θ₁` and at `π/4`).
- **The twist** (`unclaspShear`) is a `circleShear` by `shearρ ∈ [0, ρmax]`, equal to `ρmax = 3π/32` on the fibre neighbourhood of the moved hook 2 and `0` at `c₁` (hook 1's crossbar) and for `|y₁| ≥ 1/4` (strands, hook 1's legs). Hook 2 lands in `θ ∈ [θ₂ + ρmax, π/4 + ρmax]`, the connectors in `[π/4, π/4 + ρmax]`; `θ₂ + ρmax = θ₁ + π/32 > θ₁`, so the moved loop misses the open arc `(θ₁, θ₂ + ρmax)` of length `π/32` (`whiteheadLoop_good`: every moved point is `θ₀ + u` with `|u| ≤ 63π/64`, `θ₀` the antipode of the centre of that arc).
- **The shrink**: in the box `{‖θ - θ₀‖ < 127π/128, ‖y‖ < 7/8} ⊆ solidTorus 1` every moved point has box norm `≤ max(126/127, 4/7) = 126/127 < 1`; `exists_boxShrinkIter_le_half` (CL-003-MOVETOOLS) gives `k` with `boxShrinkIter k` carrying all of them into the half-box, and one more shrink into `{boxNorm ≤ 1/4}`.
- **Support and solid tori**: each factor is the identity outside `solidTorus (7/8)` (`cutY = 0` or `twistB = 0` there; the box has fibre radius `7/8`) and preserves every `solidTorus r`; hence `unclaspMove k` is "tapered to the identity near `∂T_i`" and keeps `T(0)` connected-component-wise fixed.
- **The tube** (`exists_unclasp_tube`): the loop is compact and its image lies in the open set `{boxNorm < 1/2}`; by `IsCompact.exists_cthickening_subset_open` some closed `r₀`-tube is carried into the half-box, and for `r₀ ≤ 1/2` the tube lies in `solidTorus 1`. This is the only non-constructive step (choice of `r₀`); no general position, isotopy extension or tubular neighbourhood theorem is used.
- **What is not claimed.** The tube is not shown to be homeomorphic to `S¹ × D³`, and the self-similar sequence `T(i)` is not built here (next task, with partial box charts). The clasp is documented, not formalised as a linking statement (not needed for the shrinking).

## Nonvacuity and consumers

- `whiteheadLoop` is nonempty (e.g. `pt (π/4) (1/2) (-1/4) 0`), compact, inside `solidTorus (1/2)`; `unclaspMove 0 = unclaspTwist.trans unclaspShear` already unclasps. Consumer: `shrinksInside_of_boxCharts_of_move` (CL-003-BOXCHART) with the identity chart `BoxChart` (`θ₀`, `R₁`, `R₂`), `g := unclaspMove k`, for any defining sequence whose stage-`(i+1)` components are such tubes inside the stage-`i` solid tori (the model sequence, and the §6 tori of Addendum D once a chart identification is available — D6 request to Codex).

## Completion criteria

`tools/lean_check.py --task CL-003-UNCLASP research/git_claude/shrinking/WhiteheadModel.lean research/git_claude/shrinking/BoxShrink.lean research/git_claude/shrinking/MoveTools.lean research/git_claude/shrinking/Unclasp.lean`; all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`, zero diagnostics; Codex review; handoff.
