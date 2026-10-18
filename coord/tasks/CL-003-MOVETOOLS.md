# CL-003-MOVETOOLS — Tools for the unclasping moves: fibre shear and iterated box shrink

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-003-BOXSHRINK-2** (submitted `d3968eaa`, Codex review running) and **CL-003-TWISTS** (MERGED). Fourth task of the standard Whitehead model programme (`research/git_claude/docs/D7-GEOMETRIC-INPUTS.md`, section "Unclasping plan").
- Dependencies: `CL-003-BOXSHRINK-2` (`BoxShrink`: `boxShrink`, `profile`, `profile_of_le_half/mid/one_lt`, `profile_le_self`, `boxNorm_boxShrink`, `boxShrink_apply_of_one_le`, `norm_snd_boxShrink_le`), `CL-003-TWISTS` (`WhiteheadModel`: `Ambient`, `solidTorus`). Mathlib: `pow_unbounded_of_one_lt`, `Function.iterate_succ_apply'`, `Complex.norm_real`, `Complex.norm_I`, `Prod.norm_def`.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-MOVETOOLS/`, `coord/tasks/CL-003-MOVETOOLS.md` (+ `coord/handoffs/CL-003-MOVETOOLS-*.md`, outside the candidate diff).
- Source: Freedman 1982, proof of Theorem 7.4 (p. 423): the shrinking homeomorphism is "a composition `h = T ∘ L`, a 'lift' followed by a 'twist'. The lift shears in the fourth coordinate … The twist … is tapered continuously … to the identity near `∂T_i`"; the radial contraction inside a chart is the standard last step of Bing shrinking (not a numbered statement).

## Exact Lean content (namespace `Poincare4D.BingShrinking.Whitehead`, file `MoveTools.lean`)

```lean
/-- `(θ, y₁, w) ↦ (θ, y₁, w + i · φ (θ, y₁, Re w))` -/
def fibreShear (φ : Real.Angle × ℝ × ℝ → ℝ) (hφ : Continuous φ) : Ambient ≃ₜ Ambient
theorem fibreShear_apply (p) : fibreShear φ hφ p = (p.1, p.2.1, p.2.2 + (φ (p.1, p.2.1, p.2.2.re) : ℂ) * Complex.I)
theorem fibreShear_fst, fibreShear_snd_fst, fibreShear_re (unchanged coordinates)
theorem fibreShear_im (p) : (fibreShear φ hφ p).2.2.im = p.2.2.im + φ (p.1, p.2.1, p.2.2.re)
theorem fibreShear_apply_of_eq_zero (h : φ (p.1, p.2.1, p.2.2.re) = 0) : fibreShear φ hφ p = p
theorem norm_snd_fibreShear_le (p) : ‖(fibreShear φ hφ p).2‖ ≤ ‖p.2‖ + |φ (p.1, p.2.1, p.2.2.re)|
theorem fibreShear_mem_solidTorus (h : ‖p.2‖ + |φ (p.1, p.2.1, p.2.2.re)| ≤ r) : fibreShear φ hφ p ∈ solidTorus r

-- profile iteration (l : ℝ)
theorem profile_nonneg (hl : 0 ≤ l) (hr : 0 ≤ r) : 0 ≤ profile l r
theorem one_sub_profile (h : 1 / 2 < r) (h1 : r ≤ 1) : 1 - profile l r = (2 - l) * (1 - r)
theorem iterate_profile_nonneg, iterate_profile_antitone, iterate_profile_le_one
theorem one_sub_iterate_profile (hl : 0 ≤ l) (hl1 : l ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) (k)
    (hk : ∀ j < k, 1 / 2 < (profile l)^[j] r) : 1 - (profile l)^[k] r = (2 - l) ^ k * (1 - r)
theorem exists_iterate_profile_le_half (hl : 0 < l) (hl1 : l < 1) (hr₀ : r₀ < 1) :
    ∃ k : ℕ, ∀ r, 0 ≤ r → r ≤ r₀ → (profile l)^[k] r ≤ 1 / 2

-- iterated box shrink (θ₀ : Real.Angle) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁π : R₁ < π) (hR₂ : 0 < R₂) {l} (hl : 0 < l) (hl1 : l ≤ 1)
def boxShrinkIter (k : ℕ) : Ambient ≃ₜ Ambient      -- Nat.rec, `trans` with `boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1`
theorem boxShrinkIter_zero, boxShrinkIter_succ_apply
theorem boxNorm_boxShrinkIter (k) (p) : boxNorm θ₀ R₁ R₂ (boxShrinkIter … k p) = (profile l)^[k] (boxNorm θ₀ R₁ R₂ p)
theorem boxShrinkIter_apply_of_one_le (k) (h : 1 ≤ boxNorm θ₀ R₁ R₂ p) : boxShrinkIter … k p = p
theorem boxShrinkIter_apply_of_notMem_box (k) (h : ¬ (‖p.1 - θ₀‖ < R₁ ∧ ‖p.2‖ < R₂)) : boxShrinkIter … k p = p
theorem norm_snd_boxShrinkIter_le, boxShrinkIter_mem_solidTorus
theorem exists_boxShrinkIter_le_half (hl1 : l < 1) (hr₀ : r₀ < 1) :
    ∃ k : ℕ, ∀ p, boxNorm θ₀ R₁ R₂ p ≤ r₀ → boxNorm θ₀ R₁ R₂ (boxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1.le k p) ≤ 1 / 2
```

## Faithfulness notes

- `fibreShear φ` is Freedman's "shear in the fourth coordinate" on the model: a translation of `y₃ = Im w` by a continuous function of `(θ, y₁, y₂)`; inverse = translation by `-φ`; identity where `φ = 0`; the fibre norm grows by at most `|φ|`. (In the unclasping of the standard loop, CL-003-UNCLASP, the lift is realised instead by a `fibreTwist` rotating the fibre plane by `π/2` near the crossbar of hook 2, which is compactly supported; `fibreShear` is kept as the general tool.)
- `boxShrinkIter k` is the `k`-fold box shrink. On `[1/2, 1]` the profile satisfies `1 − profile l r = (2 − l)(1 − r)`, so while the iterates stay above `1/2` the distance to the boundary grows like `(2 − l)^k`; since `(2 − l)^k → ∞` for `l < 1`, some iterate drops to `≤ 1/2`, and the iterates never increase (`profile_le_self`). Hence `exists_boxShrinkIter_le_half`: a single `k`, depending only on `r₀ < 1`, carries every point of box norm `≤ r₀` into the inner half-box. This is how a set lying anywhere strictly inside the box (not necessarily in the half-box) is brought into the half-box of the chart, the input of `BoxChart.exists_shrink` / `shrinksInside_of_boxCharts_of_move` (CL-003-BOXCHART).

## Nonvacuity and consumers

- `fibreShear 0 = id`; `boxShrinkIter 0 = refl`, `boxShrinkIter 1 = boxShrink`. Consumer: `CL-003-UNCLASP` (`Unclasp.lean`: the unclasping move of the standard clasped loop is lift ∘ twist ∘ `boxShrinkIter k`).

## Completion criteria

`tools/lean_check.py --task CL-003-MOVETOOLS research/git_claude/shrinking/WhiteheadModel.lean research/git_claude/shrinking/BoxShrink.lean research/git_claude/shrinking/MoveTools.lean`; all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`, zero diagnostics; Codex review; handoff.
