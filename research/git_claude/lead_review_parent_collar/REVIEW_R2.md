# REVIEW, revision 2 — LEAD-CL-REVIEW-PCOLL (reviewer: Claude Opus 5.5, 2026-11-13)

Package: `research/git_claude/lead_parent_collar` (`f00d3dbca`): `PLAN_R2.md`, frozen `source/PCollStatementsR2.lean`,
`PCollConeModel.lean`, `PCollR2Sanity.lean`, `dev/num/jcone2*.py`. Labels as in REVIEW.md: **COMPILED** (official
build here, axioms `propext, Classical.choice, Quot.sound`, no `sorry`), **ARGUED**, **NUMERIC** (floats, evidence only).

## Verdict table

| # | question | verdict |
|---|---|---|
| 1 | Is the revised junction target plausible for BOTH signs? (rerun of the collision search) | **PASS_WITH_SCOPE**: the review-1 obstruction is gone. With my own float transcription of the frozen `jPolarR2`, using the parameters that broke revision 1, I found 0 genuine parent-side collisions and a constant determinant sign in every admissible box, for both signs and both junctions (NUMERIC). Two constraints on the existential choices of `η₀, c` are needed and are undocumented, and one NUMERIC claim of the author is wrong (F2, F3) |
| 2 | Does the plug of `ParentCollarR2` into `SeamCollar` still match the frozen fields? | **PASS** (COMPILED): `seamCollar_of_plugR2` fills the `SeamCollar` constructor. `ParentCollarR2.restrict` shows F3 is fixed: `κ` is decoupled, so every collar restricts to every smaller `ε`, and `pcollA2TargetR2` follows from one collar per tube. The gluing `parentMark = childMark` is still a hypothesis; the lemma cited in PLAN_R2 is not on the reviewed LEAN_PATH (F5) |
| 3 | Is the J0–J4 split precise enough for a Codex worker, with credible sizes? | **PASS_WITH_SCOPE**: the architecture is right, including the Im x-shift closure argument in J3. J1/J2 under-state the model: the redesign changes the radial-row `Im x` coefficient from `1` to `D/D̃`. That is an `O(1)` term, discontinuous at the rim, so `soft_estimates` does not apply to `jLocalR2` as is (F4). Sizes: 1050–1600 is optimistic. My estimate is 1300–2200 (ARGUED) |

**Overall: PASS_WITH_SCOPE.** The BLOCKER of REVIEW.md (F1) is resolved:
- at model level, `coneModel_strictAnti` is checked by the gate and its axioms are clean here;
- in the full frozen formula, by NUMERIC evidence (below).

No frozen statement of revision 2 is shown false. The required changes are documentation and the J-DAG; none of them
needs a re-freeze.

## Builds (this scope, all final builds exit 0)

| module | receipt | content |
|---|---|---|
| `RevPCPlugR2` | `build/RevPCPlugR2-001.json` | `seamCollar_of_plugR2` (plug into the `SeamCollar` constructor), `parentSide_mono`, `compatOn_mono_left/right`, `ParentCollarR2.restrict` (any `0 < ε' ≤ P.ε`, same `lam, κ, η₀, G`) |
| `RevPCAuditR2` | `build/RevPCAuditR2-002.json` | axioms of the above plus the author's `coneModel_strictAnti`, `coneModel2_injective`, `jPolarR2_core`; `example`: one `ParentCollarR2` per tube ⇒ `pcollA2TargetR2` |

`RevPCAuditR2-001` failed: field-notation slip (`P.restrict` instead of `RevPC.ParentCollarR2.restrict P`), fixed
in `-002`. Probes: `dev/probe/runs/009–011`; `009` failed by design (name lookup, see F5).

## Findings

### F1 (Q1, NUMERIC + ARGUED): the redesign removes the obstruction for both signs
`PCollStatementsR2.lean:42-51`. In the cone, the radial jump is now `s(2R−3/2)X + D̃`, so
`k̃ = 1 + (2R − 3/2)y/2 ≥ 1/2` for both signs. The ARGUED mechanism of REVIEW.md F1 now gives monotonicity.

My independent transcription is `dev/num/r2.py`. It is written from the Lean source and does not reuse the
author's script; it covers both signs, both junctions, the rev-1 and rev-2 cones, `collarBase` with `smoothGraph`
for the negative sign, and `jCut`. Parameters as in review 1: `δ = 0.03`, `λ(s) = 0.001·st((s−δ)/0.01)` (Lipschitz
`0.2`, `κ = 0.001`).
- **Review pair:** `|F(p2) − F(p1)| = 6.2e-10` (rev 1, a collision at float/finite-difference level) against
  `2.5e-4` (rev 2) (`dev/num/r2_newton_out.txt`).
- **Newton collision search** (400 seeds per case; seed pairs in the cone at `D/D̃ ∈ {0, 0.003, 0.03, 0.3}`,
  `‖ζ‖ ∈ [0.031, 0.059]`, relative tolerance):
  - rev 1, positive sign: 224 and 203 parent-side collisions (reproduces review 1);
  - rev 1, negative sign: 0;
  - rev 2: 0 in all four cases, for `η₀ ∈ {1/32, 0.02}` (positive sign) and `η₀ ∈ {0.02, 0.009}` (negative sign).

  An earlier run reported 2 "collisions" for rev 2. Both were spurious: `λ ≈ 1e-16 / 1e-20`, below float
  resolution under an absolute tolerance. They disappear with a relative tolerance and `‖ζ‖ ≥ 0.031`.
- **Determinant scans** (`r2_fine_out.txt`): 21600 points per case, `X` through the whole box (cone and cutoff),
  12 angles of `ζ`, `D ∈ {0, 1e-5}`. The determinant sign is constant in every admissible box:
  - negative sign at `η₀ = 0.02` and `0.009`: det in `[−7.6, −0.72]`;
  - positive sign at `η₀ = 0.02` and `1/32`: det in `[−2.1, −0.15]`.

### F2 (Q1, MINOR): two existential constraints are undocumented
The target is `∃ η₀ c`, so the prover can meet both constraints; but PLAN_R2 and `ParentCollarR2` (`η₀_small : η₀ ≤ 1/32`,
`cone_fits : ε + κ ≤ η₀`) suggest wider ranges than actually work.
- **Cutoff threshold (ARGUED + NUMERIC).** In the cutoff region `η₀/2 ≤ |X| ≤ η₀` the weight is `0` and
  `s·∂r/∂X = −2R + (2/η₀)·st'(2 − 2|X|/η₀)·(D̃ − D) ≤ −2R + 4κ/η₀`, using `sup st' = 2` (NUMERIC). For the positive
  sign (`2R = 1/2`) this needs `κ/η₀ < 1/8`. At `κ/η₀ = 0.2` (`η₀ = 0.005`) the determinant changes sign for
  `X ∈ [0.0032, 0.0043] = [0.64, 0.86]·η₀`, in both junctions (`r2_fine_out.txt`). So `c ≤ 1/8` (positive
  sign). A `ParentCollarR2` with `κ/η₀ > 1/8` and positive sign cannot be inhabited. That is harmless for
  `pcollA2TargetR2`, which is existential.
- **Negative-sign box (NUMERIC).** The local arc reaches the corner crossing `σ = 0` at
  `X = gap/(2·jRL true) = 0.01843`. There the port-polar picture of the local collar degenerates: base and normal
  radius swap roles. With `η₀ = 1/32` the rev-2 determinant changes sign at `X ≈ 0.6·η₀` (`r2_out_E0_1over32.txt`;
  the rev-1 determinant there stays at `−3.4`). Separately, the old `jBase_tau` needs `2R|X| < gap/2`, i.e.
  `η₀ < 0.0092`. So for the negative sign `η₀ ≤ 1/32` is far too generous. The same holds for `ε`: `ε + κ ≤ η₀`
  forces `ε < 0.0092`. That is allowed by `pcollA2TargetR2`, but it is not mentioned.

### F3 (Q1, MINOR): one NUMERIC claim in PLAN_R2 §2 is wrong
"robust … `κ/η₀` up to `0.5`" (`PLAN_R2.md` §2, `dev/num/jcone2_params_out.txt`) is not right.
- `jcone2_params.py` scans only cone points at fixed `η₀ = 0.02`, and never the cutoff region at large `κ/η₀`.
- `jcone2_more.py` scans the cutoff region only at `κ/η₀ = 0.05`.

The true positive-sign limit is `κ/η₀ < 1/8` (F2). The claim must be corrected.

### F4 (Q3, MAJOR for the DAG, not for the statements): J1/J2 under-state the model
- **The `Im x` coefficient changes by `O(1)`.** Lowering the base radius by `jCut·(D̃ − D)` changes the
  radial-row `Im x` entry from `1` (`mA`, `JunctionDeriv.lean:69-70`) to `1 − jCut·(1 − D/D̃)`, i.e. `D/D̃` in the
  cone (NUMERIC, `dev/num/jrow_out.txt`):

  | | `D/D̃ = 0.01` | `D/D̃ = 0.707` |
  |---|---|---|
  | rev 1 | `1.0` | `1.0` |
  | rev 2 | `0.033` | `0.71` |

  The weight's `Im x` derivative also carries the factor `D/D̃`. These are `O(1)` model terms, not errors. Near
  the rim (`D → 0`, `‖ζ‖ ↓ δ`) the ratio `D/D̃` takes every value in `[0, 1]`, so the derivative of `jPolarR2` has
  no continuous extension to the compact slice. `soft_estimates` (continuity on a thickening of the slice) cannot
  be applied to `jLocalR2` or to the weight as `JunctionBlend` does. J1 must state the model as a family in
  `(y, μ) = (2sX/D̃, D/D̃) ∈ [0,1]²`, including the cross coefficient. J2(a) must apply the soft estimates only to
  the `D̃`-free parts (`jLocal` at true depth, `jOut`) and treat the explicit `D̃`-terms by hand.
- **Why it is not a BLOCKER (ARGUED).** The changed entries are bounded, so `model_pos` (cross term bounded by
  `C₁`, small `p₁`) still applies once `C₁` is recomputed.
- **Missing terms in J2.** J2 omits the `ζ`-derivative of the lowering term, `jCut·λλ'/D̃ ≤ L`. J2(c) should
  state the explicit cutoff condition `4κ/η₀ < 2R`.
- **J3 and J4 are sound (ARGUED).** The parent side of the box is not convex, because the core is removed.
  Shifting both points to `Im x − t` lands in the convex open box `Im x < 0`, where strong monotonicity holds. In
  that regime `D̃ = D` near the core, which is the original regime. Continuity at the two endpoints holds since
  `D̃ > 0`. Invertibility of the derivative at `Im x = 0` follows in the limit.
- **Sizes.** The analogous D-only development is `JunctionDeriv` (504) + `JunctionBlend` (746) + part of
  `JunctionOpen` (~300). Reuse covers `mA/mB`, `cone_bounds`, `model_pos`, `exists_stD_bound`. The new work is
  the two-parameter model, the line derivative of the `D̃`-weight, the split soft estimates, and the Taylor bound
  in `D̃`. Estimate 1300–2200 lines (ARGUED); J1 + J2 is the bulk, 700–1100.

### F5 (Q2, SCOPE): the gluing lemma is UNVERIFIED
PLAN_R2 §4 cites `SSLeafCarrier.childMark_eq_parentMark`. It is not in any `.olean` on the reviewed LEAN_PATH
(grep), and `#check` fails (probe `009`). `seamCollar_of_plugR2` therefore keeps `∀ a, s.parentMark a = s.childMark a`
as a hypothesis, as in review 1. Everything else in the plug matches the frozen fields verbatim (COMPILED).

### F6 (PASS): other checks
- `jBoxR2` (`:54-55`) has `D̃ > 0`, so the `0 < regDepth` branch of `jWeightR` is locally the formula. `jCut` is
  constant near `X = 0`. J0 is plausible.
- `cone_fits` gives `D̃/2 ≤ √(ε² + κ²)/2 ≤ η₀/2`, so `jCut = 1` on the cone and the jump is exactly `… + D̃` there.
- The boundary reading is unchanged (normal radius untouched, `jLocalR2_normal`).
- The core is preserved (`jPolarR2_core`). The trace is unchanged from review 1, F5.
- `ρ < 1/16` in the target is compatible with `ParentCollarR2.ε_small` (`δ + ε ≤ 1/16`) after shrinking `ε`, which
  `restrict` now allows.

## Required changes (documentation and DAG; no re-freeze needed)
1. PLAN_R2 §2: replace the "κ/η₀ up to 0.5" claim with the cutoff threshold `κ/η₀ < R/2` (`1/8` for the positive
   sign). State the negative-sign box limit `η₀ < gap/(4·jRL true) ≈ 0.0092`, and the resulting `ε` limit (F2, F3).
2. PLAN_R2 §3, J1/J2: state the two-parameter model (`y`, `μ = D/D̃`) with the new radial `Im x` coefficient. Split
   the soft estimates (D̃-free parts only). Add the lowering term's `ζ`-derivative and the cutoff condition. Re-size
   to about 1300–2200 (F4).
3. Point to an existing `childMark = parentMark` lemma (module + name on the LEAN_PATH), or list it as an A0 node (F5).
