# CL-003-CONTRACT — Contractions with variable factor: joint continuity of the PL profile, fibre contraction, circle contraction

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-003-BOXSHRINK-2** (Codex PASS `d3968eaa`; `BoxShrink`) and **CL-003-TWISTS** (MERGED). D8 lane (Lemma 8.1): the "ambient isotopy which may be taken to be the identity near `d`" of Diagram 8.2 is built from these two contractions.
- Dependencies: `CL-003-BOXSHRINK-2` (`BoxShrink`: `profile`, `scale`, `scaleInv`, `profile_of_le_half/mid/one_lt`, `profile_le_self`, `scale_mul`, `scaleInv_mul`, `scale_pos`, `scale_le_one`, `scaleInv_pos`, `scaleInv_eq_one`, `scale_eq_one`, `profileInv_le_one`, `scaleInv_profile_mul_scale`, `scale_profileInv_mul_scaleInv`, `lift`, `abs_lift`, `toReal_coe_mul_lift`, `norm_angle_eq_abs_toReal`, `continuousAt_toReal`), `CL-003-TWISTS` (`WhiteheadModel`). Mathlib: `Continuous.if_le`, `ContinuousOn.if`, `frontier_le_subset_eq`, `ContinuousOn.comp_continuous`, `Real.Angle.toReal_coe_eq_self_iff`.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-CONTRACT/`, `coord/tasks/CL-003-CONTRACT.md` (+ `coord/handoffs/CL-003-CONTRACT-*.md`, outside the candidate diff).
- Source: Freedman 1982, Lemma 8.1 proof (p. 427): "the shrinking homeomorphisms consist of an unclasping (away from `d`) followed by an ambient isotopy which may be taken to be the identity near `d` (see Diagram 8.2)"; Diagram 8.2 (p. 428): "ambient isotopy fixed near `d ∪ S_{n−1}` makes `S_n` small". The contractions are the standard radial (piecewise-linear) shrinks of Bing shrinking, with a factor that is `1` near the disk.

## Exact Lean content (namespace `Poincare4D.BingShrinking.Whitehead`)

```lean
-- ScaleJoint.lean
theorem continuous_scale₂ : Continuous fun q : ℝ × ℝ => scale q.1 q.2
theorem continuousOn_scaleInv₂ : ContinuousOn (fun q : ℝ × ℝ => scaleInv q.1 q.2) {q | 0 < q.1 ∧ q.1 ≤ 1}
theorem scale_one (r : ℝ) : scale 1 r = 1;   theorem scaleInv_one (r : ℝ) : scaleInv 1 r = 1

-- FibreContraction.lean  (c : ℂ) (R : ℝ) (ℓ : Real.Angle × ℝ → ℝ) (hR : 0 < R) (hl₀ : 0 < l₀) (hℓ0 : ∀ q, l₀ ≤ ℓ q) (hℓ1 : ∀ q, ℓ q ≤ 1) (hℓ : Continuous ℓ)
def fibreNorm (p : Ambient) : ℝ := ‖p.2.2 - c‖ / R
def fibreContractionMap (p) : Ambient := (p.1, p.2.1, c + (scale (ℓ (p.1, p.2.1)) (fibreNorm c R p) : ℂ) * (p.2.2 - c))
def fibreContraction : Ambient ≃ₜ Ambient        -- inverse with `scaleInv`
theorem fibreContraction_fst, fibreContraction_snd_fst (θ, y₁ unchanged)
theorem fibreContraction_apply_of_one_le (h : 1 ≤ fibreNorm c R p) : fibreContraction … p = p
theorem fibreContraction_apply_of_eq_one (h : ℓ (p.1, p.2.1) = 1) : fibreContraction … p = p
theorem fibreNorm_fibreContraction (p) : fibreNorm c R (fibreContraction … p) = profile (ℓ (p.1, p.2.1)) (fibreNorm c R p)
theorem norm_sub_fibreContraction_le (p) : ‖(fibreContraction … p).2.2 - c‖ ≤ ‖p.2.2 - c‖
theorem norm_sub_fibreContraction_of_le_half (h : fibreNorm c R p ≤ 1/2) : ‖(fibreContraction … p).2.2 - c‖ = ℓ (p.1, p.2.1) * ‖p.2.2 - c‖
theorem fibreContraction_mem_solidTorus (hr : ‖c‖ + R ≤ r) (hp : p ∈ solidTorus r) : fibreContraction … p ∈ solidTorus r
theorem fibreContraction_apply_of_notMem_solidTorus (hr : ‖c‖ + R ≤ r) (hℓr : ∀ q, r ≤ |q.2| → ℓ q = 1) (hp : p ∉ solidTorus r) : fibreContraction … p = p

-- CircleContraction.lean  (θ₀ : Real.Angle) (y₀ : ℝ) (R₁ R₂ : ℝ) (ℓ : ℂ → ℝ) (hR₁ : 0 < R₁) (hR₁π : R₁ < π) (hR₂ : 0 < R₂) (hℓ) (hl₀ : 0 < l₀) (hℓ0 : ∀ w, l₀ ≤ ℓ w) (hℓ1 : ∀ w, ℓ w ≤ 1)
def cNorm (p : Ambient) : ℝ := max (‖p.1 - θ₀‖ / R₁) (|p.2.1 - y₀| / R₂)
def cFactor (p) : ℝ := scale (ℓ p.2.2) (cNorm θ₀ y₀ R₁ R₂ p)
def cMap (p) : Ambient := (θ₀ + ((cFactor … p * lift θ₀ p : ℝ) : Real.Angle), y₀ + cFactor … p * (p.2.1 - y₀), p.2.2)
def circleContraction (hR₁) (hR₁π) (hR₂) (hℓ) (hl₀) (hℓ0) (hℓ1) : Ambient ≃ₜ Ambient   -- inverse with `scaleInv`; `0 < R₂` is a specification binder
theorem circleContraction_snd_snd (p) : (circleContraction … p).2.2 = p.2.2
theorem circleContraction_apply_of_one_le (h : 1 ≤ cNorm θ₀ y₀ R₁ R₂ p) : circleContraction … p = p
theorem circleContraction_apply_of_eq_one (h : ℓ p.2.2 = 1) : circleContraction … p = p
theorem circleContraction_apply_of_mem_plane (h1 : p.1 = θ₀) (h2 : p.2.1 = y₀) : circleContraction … p = p
theorem cNorm_circleContraction (p) : cNorm θ₀ y₀ R₁ R₂ (circleContraction … p) = profile (ℓ p.2.2) (cNorm θ₀ y₀ R₁ R₂ p)
theorem cFactor_of_le_half (h : cNorm θ₀ y₀ R₁ R₂ p ≤ 1/2) : cFactor … p = ℓ p.2.2
theorem lift_circleContraction (p) : lift θ₀ (circleContraction … p) = cFactor … p * lift θ₀ p
theorem snd_fst_circleContraction_sub (p) : (circleContraction … p).2.1 - y₀ = cFactor … p * (p.2.1 - y₀)
theorem circleContraction_mem_solidTorus (hy₀ : |y₀| ≤ r) (hp : p ∈ solidTorus r) : circleContraction … p ∈ solidTorus r
theorem circleContraction_apply_of_notMem_solidTorus (hr : |y₀| + R₂ ≤ r) (hℓr : ∀ w, r ≤ ‖w‖ → ℓ w = 1) (hp : p ∉ solidTorus r) : circleContraction … p = p
```

## Faithfulness notes

- Both maps are the radial piecewise-linear shrink of `BoxShrink` applied to a *subset* of the coordinates, with a contraction factor `ℓ` that depends continuously on the *other* coordinates and is `1` where nothing should move. `fibreContraction` scales the complex fibre coordinate `w` towards `c` on the ball `‖w − c‖ < R`, leaving `(θ, y₁)` unchanged; `circleContraction` scales `(lift θ, y₁ − y₀)` towards `(θ₀, y₀)` on the box `{‖θ − θ₀‖ < R₁, |y₁ − y₀| < R₂}`, leaving `w` unchanged and fixing the plane `{θ = θ₀, y₁ = y₀}` pointwise. Because the factor only depends on unchanged coordinates, the inverse is the same construction with the inverse profile (`scaleInv`), and the proofs are those of `boxShrink` (CL-003-BOXSHRINK-2); the circle coordinate is handled through the lift exactly as there (`R₁ < π`, identity near the antipode).
- The new ingredient is the joint continuity of the profile family in `(l, r)` (`ScaleJoint`): `scale` on `ℝ × ℝ` by `Continuous.if_le`, `scaleInv` on `{0 < l ≤ 1}` by `ContinuousOn.if` (frontier agreements `r = l/2`, `r = 1`), composed with the continuous factor.
- Supports: the fibre contraction is the identity outside `solidTorus r` as soon as `r ≥ ‖c‖ + R` *and* the factor is `1` for `|y₁| ≥ r` (the ball `‖w − c‖ < R` alone is not a compact support in `y₁`); the circle contraction as soon as `r ≥ |y₀| + R₂` and the factor is `1` for `‖w‖ ≥ r`. As for `boxShrink`, `0 < R₂` is a binder of `circleContraction` although the formulas do not need it (specification of the box; cf. Codex's review of CL-003-BOXSHRINK).
- Not claimed: anything about the Whitehead loop or disks; that is CL-003-RELUNCLASP.

## Nonvacuity and consumers

- `ℓ = 1` gives the identity; `ℓ = l` constant gives the radial shrink of the sub-box. Consumer: `CL-003-RELUNCLASP` (`RelUnclasp.lean`: `exists_unclasp_rel`), where the factors are `1` near the transverse plane through a point of the loop and small on the moved loop away from it.

## Completion criteria

`tools/lean_check.py --task CL-003-CONTRACT research/git_claude/shrinking/WhiteheadModel.lean research/git_claude/shrinking/BoxShrink.lean research/git_claude/shrinking/ScaleJoint.lean research/git_claude/shrinking/FibreContraction.lean research/git_claude/shrinking/CircleContraction.lean`; all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`, zero diagnostics; Codex review; handoff.
