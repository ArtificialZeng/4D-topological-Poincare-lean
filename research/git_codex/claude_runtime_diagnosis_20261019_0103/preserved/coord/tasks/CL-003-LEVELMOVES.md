# CL-003-LEVELMOVES — Theorem 7.4: the moves of the level model (lift, twist, level box shrink)

- Owner: Claude (Desktop session, `agent/claude`). Second task of the Step 3 programme (Theorem 7.4, Andrews–Rubin;
  design `research/git_claude/docs/D7-GEOMETRIC-INPUTS.md`, section "Theorem 7.4 programme"). Children of
  **CL-003-TWISTS** (`circleShear`), **CL-003-BOXSHRINK-2** (`boxShrink`, `boxMap`, `scale`, `profile`,
  `dist_center_le`), **CL-003-MOVETOOLS** (`boxShrinkIter`, `exists_boxShrinkIter_le_half`), **CL-003-UNCLASP**
  (`cut`), **CL-003-STDSTAGES** (import root), all MERGED. Independent of CL-003-LEVELCRIT (consumed together by the
  instance task CL-003-LEVELUNCLASP).
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-LEVELMOVES/`,
  `coord/tasks/CL-003-LEVELMOVES.md` (+ `coord/handoffs/CL-003-LEVELMOVES-*.md`, outside the candidate diff).
- Source: Freedman 1982 p. 423 (proof of Theorem 7.4, Diagram 7.4): the shrinking homeomorphism "will have support in
  `T_i × ℝ` and consist of a composition `h = T ∘ L`, a 'lift' followed by a 'twist'. The lift shears in the fourth
  coordinate …. The twist places each `T_{i+1}` in a fixed rod `D² × θ × ℝ` and is tapered continuously (but not
  uniformly continuously) to the identity near `∂T_i`."

## Exact Lean content (namespace `Poincare4D.BingShrinking.Whitehead`, file `LevelMoves.lean`)

```lean
def taper (y : ℝ) : ℝ := cut (3 / 4) (7 / 8) y
def tap (a y : ℝ) : ℝ := y + a * taper y
def tapInv (a z : ℝ) : ℝ :=
  z - a * max 0 (min 1 (min ((7 / 8 - z) / (1 / 8 - a)) ((7 / 8 + z) / (1 / 8 + a))))
theorem tapInv_tap {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 16) (y : ℝ) : tapInv a (tap a y) = y
theorem tap_tapInv {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 16) (z : ℝ) : tap a (tapInv a z) = z
theorem abs_tap_sub_le {a : ℝ} (ha : 0 ≤ a) (y : ℝ) : |tap a y - y| ≤ a
theorem tap_le_seven_eighths {a y : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 16) (h : y ≤ 7 / 8) : tap a y ≤ 7 / 8

structure LevelBump where
  b : Real.Angle × ℂ → ℝ
  continuous : Continuous b
  nonneg : ∀ q, 0 ≤ b q
  le_one : ∀ q, b q ≤ 1
  vanish : ∀ q : Real.Angle × ℂ, 7 / 8 ≤ ‖q.2‖ → b q = 0

def levelLift (B : LevelBump) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1 / 16) : Ambient ≃ₜ Ambient
  -- (θ, y₁, w) ↦ (θ, tap (s · b (θ, w)) y₁, w)
theorem levelLift_apply (p : Ambient) : levelLift B s hs hs' p = (p.1, (tap (s * B.b (p.1, p.2.2)) p.2.1, p.2.2))
theorem abs_levelLift_sub_le (p : Ambient) : |(levelLift B s hs hs' p).2.1 - p.2.1| ≤ s
theorem levelLift_apply_of_eq_zero {p : Ambient} (h : B.b (p.1, p.2.2) = 0) : levelLift B s hs hs' p = p
theorem levelLift_apply_of_notMem {p : Ambient} (hp : p ∉ solidTorus (7 / 8)) : levelLift B s hs hs' p = p
theorem levelLift_mem_solidTorus {r : ℝ} (hr : 7 / 8 ≤ r) {p : Ambient} (hp : p ∈ solidTorus r) :
    levelLift B s hs hs' p ∈ solidTorus r

def dehnAngle (m : ℝ) (y : ℝ × ℂ) : ℝ := m * (y.1 * taper y.1) * taper ‖y.2‖
def dehnShear (m : ℝ) : Ambient ≃ₜ Ambient := circleShear (dehnAngle m) (continuous_dehnAngle m)
theorem dehnShear_apply_of_le {m : ℝ} {p : Ambient} (h1 : |p.2.1| ≤ 3 / 4) (h2 : ‖p.2.2‖ ≤ 3 / 4) :
    dehnShear m p = (p.1 + ((m * p.2.1 : ℝ) : Real.Angle), p.2)
theorem dehnShear_apply_of_notMem {m : ℝ} {p : Ambient} (hp : p ∉ solidTorus (7 / 8)) : dehnShear m p = p
theorem dehnShear_snd (m : ℝ) (p : Ambient) : (dehnShear m p).2 = p.2

def levelBoxNorm (R₁ R₂ : ℝ) (p : Ambient) : ℝ := max (‖p.1 - θ₀‖ / R₁) (‖p.2.2‖ / R₂)
def atZero (p : Ambient) : Ambient := (p.1, ((0 : ℝ), p.2.2))
def levelBoxShrink : Ambient ≃ₜ Ambient          -- boxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 on (θ, w), level untouched
theorem levelBoxShrink_level (p : Ambient) : (levelBoxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p).2.1 = p.2.1
theorem levelBoxNorm_levelBoxShrink (p : Ambient) :
    levelBoxNorm θ₀ R₁ R₂ (levelBoxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p) = profile l (levelBoxNorm θ₀ R₁ R₂ p)
theorem levelBoxShrink_apply_of_one_le {p : Ambient} (h : 1 ≤ levelBoxNorm θ₀ R₁ R₂ p) :
    levelBoxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p = p
theorem levelBoxShrink_mem_solidTorus {r : ℝ} {p : Ambient} (hp : p ∈ solidTorus r) :
    levelBoxShrink θ₀ hR₁ hR₁π hR₂ hl hl1 p ∈ solidTorus r
def levelBoxShrinkIter (k : ℕ) : Ambient ≃ₜ Ambient
theorem levelBoxShrinkIter_level (k : ℕ) (p : Ambient) : (levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p).2.1 = p.2.1
theorem levelBoxShrinkIter_apply_of_one_le (k : ℕ) {p : Ambient} (h : 1 ≤ levelBoxNorm θ₀ R₁ R₂ p) :
    levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p = p
theorem levelBoxShrinkIter_mem_solidTorus (k : ℕ) {r : ℝ} {p : Ambient} (hp : p ∈ solidTorus r) :
    levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p ∈ solidTorus r
theorem exists_levelBoxShrinkIter_small (hl1' : l < 1) {r₀ : ℝ} (hr₀ : r₀ < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ k : ℕ, ∀ p : Ambient, levelBoxNorm θ₀ R₁ R₂ p ≤ r₀ →
      dist ((levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p).1,
        (levelBoxShrinkIter θ₀ hR₁ hR₁π hR₂ hl hl1 k p).2.2) (θ₀, (0 : ℂ)) < ρ
```

## Faithfulness notes

- The lift is a shear in the level ("fourth") coordinate by `s · b (θ, w)`; the taper for `|y₁| ≥ 7/8` (absent in
  Freedman's noncompact `T_i × ℝ`) is what makes it supported in the compact model torus, with an explicit
  piecewise-linear inverse (`tapInv`); the tolerance `s ≤ 1/16` keeps the sheared line strictly increasing.
- The twist is a circle shear whose angle `m · y₁` is linear in the level (tapered near the boundary of the torus):
  this is the "tapered continuously (but not uniformly continuously)" dependence — the relative rotation of two
  points at heights differing by `s` is `m s` whatever the level. A homeomorphism commuting with level translations
  could not shrink level sets (it would induce a homeomorphism of the 3-dimensional level), so this level dependence
  is essential and is the only non-equivariant ingredient.
- The level box shrink is `boxShrink` conjugated through the zero-level slice (`atZero`); the fibre of `boxMap` is
  scaled by a scalar, so the slice is preserved and every lemma of `BoxShrink`/`MoveTools` transfers.
- Not claimed: the loop, the choice of bump, angle and box, and the unclasping itself (CL-003-LEVELMODEL /
  LEVELUNCLASP); anything about the §6 design.

## Nonvacuity and consumers

- `levelLift` with the zero bump and `dehnShear 0` are the identity; `levelBoxShrink` with `l = 1` is the identity on
  the box norm (`profile 1 r = r`). The consumer is the `LevelMoveData` instance for the standard level loop
  (`nearHomeomorphism_of_levelWhiteheadStages`, CL-003-LEVELCRIT).

## Completion criteria

`tools/lean_check.py --task CL-003-LEVELMOVES` over the import closure; all owned declarations on
`propext`/`Classical.choice`/`Quot.sound`, no `sorry`, zero diagnostics; Codex review; handoff.
