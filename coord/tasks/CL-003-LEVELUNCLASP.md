# CL-003-LEVELUNCLASP — Theorem 7.4: the level unclasping of the standard level-clasped loop

- Owner: Claude (Desktop session, `agent/claude`). Third task of the Step 3 programme (Theorem 7.4, Andrews–Rubin;
  design `research/git_claude/docs/D7-GEOMETRIC-INPUTS.md`, "Theorem 7.4 programme"). It supplies the
  `LevelMoveData` instance required by CL-003-LEVELCRIT for the standard level-clasped loop, so that Theorem 7.4's
  chart criterion holds with only chart hypotheses.
- Dependencies: **CL-003-LEVELCRIT** (`LevelStages`: `levelSet`, `levelProj`, `LevelMoveData`,
  `nearHomeomorphism_of_levelWhiteheadStages`; SUBMITTED), **CL-003-LEVELMOVES** (`LevelMoves`: `taper`, `tap`,
  `LevelBump`, `levelLift`, `dehnShear`; SUBMITTED), **CL-003-CONTRACT** (`ScaleJoint`, `FibreContraction`; MERGED),
  **CL-003-UNCLASP** (`norm_angle_coe`, `cut`; MERGED), **CL-003-BOXSHRINK-2** (`profile`, `scale`, `lift`;
  MERGED), **CL-003-MOVETOOLS**, **CL-003-STDSTAGES**, **CL-003-TWISTS** (MERGED).
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-LEVELUNCLASP/`,
  `coord/tasks/CL-003-LEVELUNCLASP.md` (+ `coord/handoffs/CL-003-LEVELUNCLASP-*.md`, outside the candidate diff).
- Source: Freedman 1982, proof of Theorem 7.4 (p. 423, Diagram 7.4): "a composition `h = T ∘ L`, a 'lift' followed
  by a 'twist.' The lift shears in the fourth coordinate to exchange 'self-clasping' of each `T_{i+1} × r` with
  'clasping' of `T_{i+1} × r₀` with `T_{i+1} × r₁`. The twist places each `T_{i+1}` in a fixed rod `D² × θ × ℝ` and
  is tapered continuously (but not uniformly continuously) to the identity near `∂T_i`"; Addendum A (p. 423).

## Exact Lean content (namespace `Poincare4D.BingShrinking.Whitehead`)

```lean
-- ThetaContraction.lean: contraction of the circle coordinate only, fibre (y₁, w) unchanged
def tMap (p : Ambient) : Ambient := (θ₀ + ((tFactor θ₀ R₁ ℓ p * lift θ₀ p : ℝ) : Real.Angle), p.2)
  -- tFactor θ₀ R₁ ℓ p = scale (ℓ p.2) (‖p.1 - θ₀‖ / R₁)
def thetaContraction (hR₁ : 0 < R₁) (hR₁π : R₁ < π) (hℓ : Continuous ℓ) (hl₀ : 0 < l₀)
    (hℓ0 : ∀ y, l₀ ≤ ℓ y) (hℓ1 : ∀ y, ℓ y ≤ 1) : Ambient ≃ₜ Ambient          -- toFun = tMap θ₀ R₁ ℓ
def thetaContractionIter (k : ℕ) : Ambient ≃ₜ Ambient
theorem lift_thetaContractionIter_of_le_half {l : ℝ} {p : Ambient} (hlp : ℓ p.2 = l)
    (hp : tNorm θ₀ R₁ p ≤ 1 / 2) (k : ℕ) :
    lift θ₀ (thetaContractionIter θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 k p) = l ^ k * lift θ₀ p ∧
      tNorm θ₀ R₁ (thetaContractionIter θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 k p) = l ^ k * tNorm θ₀ R₁ p
theorem tNorm_le_of_thetaContractionIter {l c : ℝ} {p : Ambient} (hlp : ℓ p.2 = l) (hc0 : 0 ≤ c)
    (hc : c ≤ 1 / 2) (k : ℕ) (h : tNorm θ₀ R₁ (thetaContractionIter θ₀ ℓ hR₁ hR₁π hℓ hl₀ hℓ0 hℓ1 k p) ≤ l ^ k * c) :
    tNorm θ₀ R₁ p ≤ c

-- LevelLoop.lean: the standard level-clasped Whitehead loop in Real.Angle × ℂ and its tube
def levelLoop : Set (Real.Angle × ℂ)      -- strands w = ±1/4 for |θ| ∈ [3/8, π]; hook A (w = ±1/4, θ ∈ [-3/8, 1/8],
                                          -- crossbar θ = 1/8 real); hook B (w = ±i/4, θ ∈ [-1/8, 3/8], crossbar
                                          -- θ = -1/8 imaginary); connectors at θ = 3/8
def levelTube (r : ℝ) : Set (Real.Angle × ℂ) := ⋃ x ∈ levelLoop, closedBall x r
def bHook (u : ℝ) (w : ℂ) : ℝ := min (1 - sigR u) (max (sigL u) (clamp01 (1 / 2 + fH u w * (32 / 3))))
theorem bHook_mem_of_mem_levelTube {q : Real.Angle × ℂ} (hq : q ∈ levelTube (1 / 64)) (hq1 : ‖q.1‖ ≤ 3 / 8) :
    bHook q.1.toReal q.2 = 0 ∨ bHook q.1.toReal q.2 = 1

-- LevelUnclasp.lean: the move W^j ∘ T ∘ L ∘ C^k and the instances
def bComp (σ : ℝ) (θ : Real.Angle) (w : ℂ) : ℝ :=
  if ‖θ‖ ≤ σ * (3 / 8) then bHook (θ.toReal / σ) w
  else ((θ - (π : Real.Angle)).toReal + π - σ * (3 / 8)) / (2 * π - σ * (3 / 4))
def compBump (hσ : 0 < σ) (hσ1 : σ ≤ 1) : LevelBump
def levelMove (k j : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 16) : Ambient ≃ₜ Ambient :=
  ((levelC k).trans (levelLiftK k hs hs')).trans ((twistK k s).trans (fibreIter (l := 1 / 2) _ _ j))
theorem exists_levelMove {s : ℝ} (hs : 0 < s) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ h : Ambient ≃ₜ Ambient, (∀ p, p ∉ solidTorus 1 → h p = p) ∧ (∀ p ∈ solidTorus 1, h p ∈ solidTorus 1) ∧
      (∀ p, |(h p).2.1 - p.2.1| ≤ s) ∧
      ∀ t : ℝ, |t| ≤ 1 / 2 → ∀ p ∈ levelSet (levelTube (1 / 64)) t, ∀ p' ∈ levelSet (levelTube (1 / 64)) t,
        dist (levelProj (h p)) (levelProj (h p')) < ρ
def standardLevelMoveData : LevelMoveData      -- tube := levelTube
def fixedLevelMoveData : LevelMoveData         -- tube _ := levelTube (1 / 64)
theorem nearHomeomorphism_of_standardLevelStages {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] {f : X → Y} (hf : Continuous f) (hsurj : Surjective f) {n : ℕ → ℕ}
    (φ : ∀ k, Fin (n k) → OpenPartialHomeomorph Ambient X) (hsrc : ∀ k m, solidTorus 1 ⊆ (φ k m).source)
    (hdisj : ∀ k, Pairwise fun m m' => Disjoint (φ k m '' solidTorus 1) (φ k m' '' solidTorus 1))
    (hcomp : ∀ k y, (f ⁻¹' {y}).Nontrivial →
      ∃ m, ∃ t : ℝ, |t| ≤ 1 / 2 ∧ f ⁻¹' {y} ⊆ φ k m '' levelSet (levelTube (1 / 64)) t)
    (hvert : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∀ k m, ∀ p ∈ solidTorus 1, ∀ q ∈ solidTorus 1,
      p.1 = q.1 → p.2.2 = q.2.2 → |p.2.1 - q.2.1| ≤ s → dist (φ k m p) (φ k m q) < ε)
    (hslab : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∃ K : ℕ, ∀ k, K ≤ k → ∀ m, ∀ p ∈ solidTorus 1,
      ∀ q ∈ solidTorus 1, |p.2.1 - q.2.1| ≤ s → dist (f (φ k m p)) (f (φ k m q)) < ε) :
    NearHomeomorphism f
```

## Faithfulness notes

- The move is Freedman's lift followed by a twist, preceded by a compression and followed by a fibre contraction:
  `C^k` contracts the circle coordinate on the clasp arc by `σ = (1/2)^k` (no level change); the lift `L` raises the
  level by `s · β` with `β` the compressed bump (the hook bump `bHook` on the compressed clasp arc, the linear ramp
  in the lifted angle on the rest of the circle); the twist `T` rotates level `y₁` by `m y₁`, `m s = -(2π - σ·3/4)`.
  On the ramp region the twist exactly cancels the ramp (`θ - (2π - σ·3/4)·β ≡ σ·3/8`), so each lifted level curve
  ends in an arc of length `σ · 3/2` — "places each `T_{i+1}` in a fixed rod" — with the rod's angle depending on the
  level; `W^j` then makes the fibre part `(1/2)^j`-small. All four maps are explicit homeomorphisms with explicit
  inverses, tapered to the identity near the boundary of `solidTorus 1`; the level moves by at most `s`.
- The tube radius `1/64` is fixed (independent of `s` and `ρ`): on the `1/64`-tube over the clasp arc the hook bump is
  exactly `0` or `1` (`bHook_mem_of_mem_levelTube`, a case analysis over the twelve pieces of the loop), which is what
  makes the twist cancel the lift to within `σ · 3/2`.
- `levelBoxShrink` of CL-003-LEVELMOVES is not used: it is not compactly supported in the level direction; the
  circle compression is the tapered `thetaContraction` instead.
- `nearHomeomorphism_of_standardLevelStages` is `nearHomeomorphism_of_levelWhiteheadStages` for
  `fixedLevelMoveData` with `r k = (1/2)^k`: the hypotheses are only about the stage charts. Not claimed: any stage
  sequence (a self-similar sequence needs a parametrization of the tube as a charted torus), Theorem 7.4 on a concrete
  continuum, Addenda C/E, the §6 design's charts and mapping-cylinder neighbourhoods (D6/D8).

## Nonvacuity and consumers

- `exists_levelMove` is unconditional; the instances inhabit `LevelMoveData` with the genuine clasped tube (the loop
  is a Whitehead curve: each crossbar pierces the other hook's spanning rectangle). The corollary is nonvacuous
  (no nontrivial fibres: any compact metric continuous bijection). Consumer: Addenda C/E (pair forms) and through
  them §8 Step 3 (`theorem81_assembly`'s `hstar₃`).

## Completion criteria

`tools/lean_check.py --task CL-003-LEVELUNCLASP` over the import closure; all owned declarations on
`propext`/`Classical.choice`/`Quot.sound`, no `sorry`, zero diagnostics; Codex review; handoff.
