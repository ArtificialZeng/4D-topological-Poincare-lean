# PLAN, revision 2 — the junction cone after the review (LEAD-CL-PARENT-COLLAR, 2026-11-13)

Status words as in PLAN.md (PROVED = official build here; NUMERIC = float evaluation, evidence only; ARGUED).
The original theorem is INCOMPLETE.

## 1. What was wrong (review F1–F3, accepted)

- PLAN.md §5 called the new junction terms "`O(L)` errors" and said "`∂_{Im x} D̃ = D/D̃ ∈ [0,1]`". Both are wrong.
  The rev-1 cone `jPolarR` uses `D̃` as the cone WIDTH, but the radial jump `jOut − jLocalR` carries the TRUE
  depth `D` (from `collarRadius1/2 D σ`). For `D ≪ D̃` the monotonicity factor `k̃ = (s(2R−3/2)X + D)/D̃` loses its
  `+1`. For the positive sign (`2R − 3/2 = −1`) this gives `s·∂r/∂X = −3/2 + (y·st)'(y)`, which changes sign.
  Reproduced (NUMERIC, `dev/num/jcone2_out.txt`, `jcone2_more_out.txt`): rev-1 positive sign has a sign-changing
  Jacobian and 87 Newton collisions on the parent side; the negative sign was fine.
- `η` was chosen after the profile (F2); `κ = ε` coupled the profile bound to the collar width (F3).

## 2. Redesign (frozen in `PCollStatementsR2.lean`, hash `STATEMENT_FREEZE_R2.sha256`)

Inside the junction box only the BASE-RADIUS row of the local collar is changed:
```
jCut η₀ X   = smoothTransition(2 − 2|X|/η₀)          (1 on |X| ≤ η₀/2, 0 on |X| ≥ η₀, C^∞)
jLocalR2    = jLocalR with  r ↦ r − jCut η₀ (τ − τ_j) · (D̃ − D)
jPolarR2    = jLocalR2 + jWeightR · (jOut − jLocalR2)          (same weight, same zero-depth branch)
```
So in the cone the radial jump is `s(2R − 3/2)X + D̃`: the SAME regularised depth as the width. The model
radial row becomes `coneModel a b W X = −bX − st(2X/W)((a − b)X + W)` with `W = D̃`, `a = 2(R−L)`, `b = 3/2`.
- Strictly decreasing for both signs and EVERY depth (`D` no longer enters the radial jump): PROVED,
  `PCollConeModel.coneModel_strictAnti` (needs only `0 < a, b`, `b − a ≤ 2`; uses only monotonicity and the
  flat ends of `smoothTransition`, no shape condition), `coneModel_pos`, `coneModel_neg`, 2D version
  `coneModel2_injective`, and `coneModel_separates_review_pair`.
- Untouched: the normal radius (true `D`, so the boundary reading `ρ = r_n ⇔ D = 0` is as before) and both
  phases (`jLocalR2_normal`). On the closed core `D̃ = D`, so `jPolarR2 = jPolarC` there for every profile and
  every `η₀` (PROVED, `PCollR2Sanity.jPolarR2_core`, through the review's `RevPC.jPolarR_core`): the depth-zero
  trace is still `explicitAttachMap`. Off the box it is literally `jLocalR` (`jLocalR2_far`), so it glues to the
  pinned local collar at `|X| = η₀`.
- The cutoff costs `|∂_X jCut|·(D̃ − D) ≤ C κ/η₀`: hence the hypothesis `κ ≤ c·η₀`.
- NUMERIC (both signs, both junctions, `δ = 0.03`): Jacobian determinant of constant sign on 1364 cone points
  per case incl. `D = 1e-7, D/D̃ = 0.01`, the 0.668 peak of `(y·st)'`, and on a wide `X ∈ [−2η₀, 2η₀]` scan
  through the cutoff; constant sign also on the outside extension `D < 0`; 0 Newton collisions in 300 seeds per
  case; robust for Lipschitz up to `~2` and `κ/η₀` up to `0.5` (`dev/num/jcone2_params_out.txt`).

Statement changes: `pcollA3JunctionTargetR2` (`η₀`, `c` chosen per `(sign, j, ρ < 1/16)` BEFORE `δ` and the
profile; `C^∞` on the open box `jBoxR2`, injective with invertible derivative on its parent side `Im x ≤ 0`, open
image of the negative-depth part); `ParentCollarR2` (`η₀`, `κ` separate fields, `IsProfile lam δ (1/4) κ`,
`ε + κ ≤ η₀`; local formula on `η₀ ≤ τ ≤ 1/2 − η₀`, `jPolarR2` on `0 ≤ s_j X < η₀`); `pcollA2TargetR2`
(arbitrarily small `ε`); `pcollParentHalfTargetR2` (the plug, unchanged shape). Unchanged and still accepted:
`pcollEstimate_holds`, `pcollInj_holds`, `pcollCornerHomeo_holds` (they concern `collarCoordR`, not changed).

## 3. DAG for `pcollA3JunctionTargetR2` (too large for this run: ~1050–1600 lines)

| node | statement | lines | who | reuse |
|---|---|---:|---|---|
| J0 | `ContDiffOn` of `jPolarR2` on `jBoxR2` (`D̃ > 0` there; `jCut` is constant near `X = 0`; the `0 < D̃` branch of `jWeightR` is locally the formula) | 150–250 | W | `cda_*` of `JunctionOpen`, `Real.smoothTransition.contDiff` |
| J1 | derivative = model + error at slice points: radial row with `k̃ = 1 + s(2R−3/2)y/2 ∈ [1/2, π + 1/2]`, `y = 2sX/D̃ ∈ [0,1]` (the inequality behind `coneModel_strictAnti`) | 300–450 | E | `fderiv_jLocal_slice`, `fderiv_jOut_slice`, `cone_bounds` |
| J2 | error bounds: (a) soft estimates on a thickening of the compact slice `‖ζ‖ ≤ ρ`; (b) `ζ`-dependence of `w` through `D̃`: `|∂_ζ w|·|jOut − jLocalR2| ≤ C·L` (Taylor `|jOut − jLocalR2| ≤ C D̃` on the cone); (c) cutoff `≤ C κ/η₀` | 300–400 | E | `soft_estimates`, `taylor_est`, `exists_stD_bound` |
| J3 | strong monotonicity (`jPair`) on the convex box `Im x < 0`, then on `Im x ≤ 0` by shifting `Im x ↦ Im x − t`, `t ↓ 0`, continuity at the two endpoints (both have `D̃ > 0`) | 150–250 | E | `strong_mono`, `strong_mono_closed` |
| J4 | `InjOn` and invertible derivative on the parent side; open image of the negative-depth part (IFT) | 150–250 | W | `injOn_jPolar`, `isInvertible_jPolar` |

Risk now: quantitative only (constants `c`, `η₀`); the `O(1)` obstruction of the review is removed at model level
(PROVED) and absent numerically in the full formula (NUMERIC).

## 4. Remaining A2/A3 work (sizes as in PLAN.md §7, updated)

`pcollCornerSmoothTarget` 300–500 (E); `pcollA3OutsideTarget` 150–250 (E); A1 corner chart 200–300 (W);
assembly of `ParentCollarR2` (`pcollA2TargetR2`: regions with `η₀`, continuity at the core, periodicity, tube
separation at `δ + ε` UNVERIFIED) 500–800 (E); plug `pcollParentHalfTargetR2` 200–300 (W; gluing
`SSLeafCarrier.childMark_eq_parentMark` and the review's `RevPCPlug.seamCollar_of_plug` pattern). Admissible
profiles exist (review `RevPCProfile.exists_profile`, any Lipschitz constant).
