# REVIEW — LEAD-CL-REVIEW-PCOLL: frozen parent-collar statements (SmoothStage A2/A3)

Reviewer: Claude (Opus 5.5), 2026-11-13. Package reviewed: `research/git_claude/lead_parent_collar` (`aa79b757c`).
Labels: **COMPILED** = official Lean 4.35.0 build in this scope (receipts in `build/`, axioms exactly `propext`,
`Classical.choice`, `Quot.sound`, no `sorry`); **ARGUED** = mathematics only; **NUMERIC** = float evaluation of the
frozen formulas (`dev/num/`). NUMERIC is evidence, not proof.

## Verdict table

| # | question | verdict |
|---|---|---|
| 1 | Do the frozen statements give exactly the frozen `SeamCollar` parent fields? | **PASS_WITH_SCOPE**: the plug type-checks into the `SeamCollar` constructor (COMPILED). Scope: the Stage gluing `parentMark = childMark` (A0); `κ = ε` makes `ParentCollar` non-monotone in `ε`; vacuous for positive-sign ports because of item 4 |
| 2 | Is the depth-zero trace still `explicitAttachMap` exactly? | **PASS**: on the whole closed core cylinder `‖ζ‖ ≤ δ`, `D ≥ 0` the corrected formulas equal the old ones for EVERY admissible profile (COMPILED), and `trace` has the frozen `seam` shape |
| 3 | Is `L(1 + 16h) < 1` satisfiable with the other profile requirements? | **PASS**: `∀ δ, ∀ ε > 0, ∃ lam, IsProfile lam δ (1/4) ε` (COMPILED), so `L(1 + 16·(1/16)) = 1/2 < 1` |
| 4 | Junction A3: plausible as stated? Is 600–1000 lines sound? | **BLOCKER**: for the POSITIVE sign the frozen cone `jPolarR` is NOT injective (its Jacobian changes sign) where `D ≪ D̃`. That region is inside the parent side (depth-zero annulus and just below it). So `pcollA3JunctionTarget` is false, and `ParentCollar sign k N` with `sign k = false` cannot be inhabited (`cone_formula` + `inj`). ARGUED, with a COMPILED model lemma and a NUMERIC pair of points with the same image. The 600–1000 estimate is not sound: the obstruction is `O(1)`, not `O(L)` |

**Overall: BLOCKER.** The accepted theorems `pcollEstimate_holds`, `pcollInj_holds`, `pcollCornerHomeo_holds` are
unaffected (they are about the corner map and do not involve cones). But the frozen `ParentCollar` /
`pcollA2Target` / `pcollA3JunctionTarget` have to be redesigned and frozen again before anyone writes A2/A3 proofs.

## Review builds (all exit 0)

| module | receipt | content |
|---|---|---|
| `RevPCPlug` | `build/RevPCPlug-001.json` | `seamCollar_of_plug`: from `pcollParentHalfTarget`, a `P : ParentCollar`, `Γ` agreeing with `blockIn ∘ P.G` on `Im x ≤ 0`, the gluing `∀ a, s.parentMark a = s.childMark a`, and the remaining (child/global) fields as hypotheses, builds `Nonempty (SeamCollar B s)`. `ε, ε_pos, ε_lt, parent, seam, parentChart, parentChart_source, parentChart_apply` come from `P` and the plug |
| `RevPCProfile` | `build/RevPCProfile-001.json` | `exists_profile`; `st_half` (`smoothTransition (1/2) = 1/2`); `modelR_not_inj`; `modelRorig_differs` |
| `RevPCCore` | `build/RevPCCore-001.json` | `collarRealR_core`, `jPolarR_core`: corrected = old on `‖ζ‖ ≤ δ`, `D ≥ 0`, for every `IsProfile` |
| `RevPCAudit` | `build/RevPCAudit-002.json` | `#print axioms` for all of the above: `[propext, Classical.choice, Quot.sound]` |

Probes: `dev/probe/runs/002–008` (3 failed drafts of `RevPCProfile`, all syntax/coercion issues).

## Findings

### F1 (BLOCKER, Q4): the corrected cone is not injective for the positive sign where `D ≪ D̃`

`source/PCollStatements.lean:90-97` (`jWeightR`, `jPolarR`), `:165-170` (`cone_formula`), `:127-129` (`inj`),
`:232-239` (`pcollA3JunctionTarget`); PLAN.md:128-132.

*Mechanism (ARGUED, from the existing `JunctionDeriv`/`JunctionBlend` model).* At the junction slice, in the
coordinates input `(X, Im x, Re ζ, Im ζ)` and output `(r, ρ, α, θ')`, the model derivatives are `mA` (local) and
`mB` (outside) (`JunctionDeriv.lean:69-74`), and `jOut − jLocal ≈ jLin = (s(2R − 3/2)X + D, 0, 0, 0)`
(`JunctionBlend.lean:275-276`), `R = jRL`. Only the `r`-row depends on `X`, so injectivity and invertibility come
down to `∂r/∂X ≠ 0` with a fixed sign. The proof of the original `strong_mono` works because the cone width is the
true depth `D`, so the weight term `w'·jLin` contributes the factor `k = (s(2R−3/2)X + D)/D ≥ 1/2` (`cone_bounds`,
`JunctionBlend.lean:435`). In the corrected cone the width is `D̃` while `jLin` still carries the TRUE `D`
(the true depth stays in the radii by PLAN's rule). Hence `k̃ = (s(2R−3/2)X + D)/D̃`, and with `y = 2sX/D̃ ∈ [0,1]`:
```
s·∂r/∂X = −3/2 − (2R − 3/2)·(y·st)'(y) − 2(D/D̃)·st'(y).
```
For the positive sign, `2R = 2·jRL false = 4·gap = 1/2` (`BoundaryPeriodicLocal.lean:100-101`, `gap = 1/8`), so
`2R − 3/2 = −1` and `s·∂r/∂X = −3/2 + (y·st)'(y) − 2(D/D̃)st'(y)`. At `D/D̃ → 0` this equals `−3/2 + (y·st)'`. But
`sup_{(0,1)} (y·smoothTransition)' ≈ 1.936` (at `y ≈ 0.668`), and the quantity is `> 3/2` exactly on
`y ∈ (0.50, 0.79)` (NUMERIC, `dev/num/sup.txt`). So `∂r/∂X` changes sign. The ratio `D/D̃ → 0` occurs at depth
`0 ≤ D ≪ λ(‖ζ‖)`: the depth-zero annulus `δ < ‖ζ‖` and the thin layer just below it. Both lie in `parentSide`, and
both lie in `O` for every `η`, because `λ(‖ζ‖) → 0` as `‖ζ‖ ↓ δ`, so the whole cone `|X| ≤ D̃/2` fits into
`|X| < η`. As `‖ζ‖ ↓ δ` the error terms of the true map, after rescaling `X` by `D̃`, are `O(λ)`; the
`ζ`-dependence of the weight (`O(L)`) enters the determinant only multiplied by `O(λ)` entries. So the sign change
persists for EVERY admissible profile, independently of the threshold `c`. A `C¹` injective map on a connected
open set of `ℝ⁴` cannot have a Jacobian that changes sign (invariance of domain plus local degree). Hence
`InjOn`, and the `C^∞` inverse required in `pcollA3JunctionTarget`, both fail. For the negative sign
(`2R − 3/2 = 2π − 1 > 0`) the model stays monotone when `D ≥ 0` (ARGUED).

*COMPILED model.* `RevPCProfile.modelR_not_inj`: the depth-zero model radial row
`r(X) = −X(1/2 + 1 − st(2X/D̃))` satisfies `r(D̃/4) = r(D̃/2)` for every `D̃ > 0`. The three other model rows do not
depend on `X`, so the linear model itself sends two distinct points to the same image. For contrast,
`modelRorig_differs` shows the original cone (width `D`, depth term `+D`) separates the same two points.

*NUMERIC on the frozen formula* (`dev/num/jcone.py`, `pair.py`). This is a float transcription of `jLocalR`,
`jOut`, `jWeightR`, `jPolarR` for `negative = false`, `j = false`, using the real `gamma`, `normalAngle`,
`smoothWeight`, `collarRadius1/2`. It takes `δ = 0.03` and `λ(s) = 0.001·st((s − δ)/0.01)` (Lipschitz `≈ 0.2 ≤ 1/4`,
`λ ≤ 0.001`). Results:
- The Jacobian determinant at `D = λ/100 > 0` takes the values `−0.48, −0.02, +0.15, +0.19, −0.24` at
  `y = 0.3, 0.5, 0.6, 0.7, 0.9` (`jcone_out.txt`).
- Newton search finds two distinct points `p1 = (τ, Im x, Re ζ, Im ζ) = (1.2501e-4, −5.0e-6, 0.035, 0)` and
  `p2 = (2.4506e-4, −5.00003e-6, 0.0350015, 7.48e-7)` with `|jPolarR p2 − jPolarR p1| = 0.0` in floats. Both have
  `Im x < 0`, both lie in the cone region (`y = 0.50`, `0.98`), and both lie in `parentSide δ ε` for e.g. `ε = 0.01`.
- `cone_formula` gives `G p1 = cdisk(jDisk(jPolarR p1)) = G p2`, but `p1.2 ≠ p2.2`. This contradicts
  `ParentCollar.inj`. (If `jDisk(jPolarR ·) ∉ cReg`, `cone_formula` already fails.) So for `sign k = false`,
  `ParentCollar sign k N` looks uninhabited and `pcollA2Target` (`:179-180`, which quantifies over all `sign`)
  looks false.

*The extension across the boundary is worse.* `O` (`:235`) also contains `Im x > 0` (`D < 0`) on the annulus.
There `−2(D/D̃)st' > 0` for both signs. For the positive sign
`∫₀¹ [(y·st)' + 2st'] dy = 3 > 3/2`, so no transition shape at all keeps the cone variable `X/D̃` monotone at
`D/D̃ = −1` (ARGUED). Asking for `InjOn` / an inverse on the outside extension is therefore the wrong requirement
anyway: smoothness with boundary only needs a smooth extension, plus a diffeomorphism property on `Im x ≤ 0`.

*PLAN errors.* PLAN.md:129-132 classifies the new terms as `O(L)` errors and says "`∂_{Im x} D̃ = D/D̃ ∈ [0,1]`".
Both are wrong: `D/D̃ ∈ [−1, 1]` on `O`, and the decisive change is the loss of the `+D/D̃` part of `k`. That loss is
`O(1)` and does not shrink with `L`.

### F2 (MAJOR, Q4): `η` in `pcollA3JunctionTarget` is chosen after `lam`
`:233-234`: `∃ c, … ∀ lam …, ∃ η`. A `ParentCollar` needs the cone region (depth `< ε`, `|X| ≤ D̃/2 ≲ ε`) inside
`O`, so it needs `η ≳ ε`. But `lam ≤ κ = ε` is fixed before `η`, and `η(lam)` may be smaller than `ε`. The target
as frozen does not give the A2 cone part, even where it holds. PLAN.md:135 (`κ ≤ η/2`) is not reflected in the
statement.

### F3 (MINOR/SCOPE, Q1): `κ = ε` coupling
`:124` `lam_profile : IsProfile lam δ (1/4) ε`. Every other field restricts to a smaller `ε' < ε`: `parentSide δ ε'`
is relatively open, so `emb` restricts. `lam_profile` does not restrict, since `lam ≤ ε'` can fail. A `SeamCollar`
has ONE `ε` shared with the child side, and `pcollA2Target` only gives some `ε`. So either decouple `κ` (field
`κ ≤ ε`, restriction lemma), or state `∀ ε₀ > 0, ∃ P, P.ε ≤ ε₀`.

### F4 (PASS, Q1): the plug type is exact (COMPILED)
`RevPCPlug.seamCollar_of_plug` fills the frozen `SeamCollar` constructor. `parent` and
`parentChart_source/apply` come verbatim from `pcollParentHalfTarget` (`:247-260`), using
`parentPiece ⊆ {Im x ≤ 0}` (`parentPiece_im`) and `Γ = blockIn ∘ P.G` there. `seam` comes from the plug's
`parentMark` clause plus the Stage gluing `parentMark a = childMark a`, which is A0 / the Stage quotient and is
not in the package. Nothing in the plug is weaker than the field it fills. Two scope notes (ARGUED):
- `ParentCollar` has no smoothness field at the depth-zero annulus: `smooth_neg` (`:172-176`) only covers
  `Im x < 0`. So `parentChart_base` must later be derived from the pinned formulas plus the corner, outside and
  junction targets plus A1, as the author says.
- The plug is mathematically plausible from `emb`, `inj`, `off_tubes`, `off_outer` and A0 (openness of
  `blockIn` off the seams).

### F5 (PASS, Q2): trace faithful
`trace` (`:135-140`) has exactly the frozen `seam` data, with `parentMark` in place of `childMark`. The zero-depth
branch of `jWeightR` (`:93`) is reached on `parentSide` only on the closed core, because
`regDepth = 0 ⇔ D = 0 ∧ ‖ζ‖ ≤ δ`. `RevPCCore` (COMPILED) strengthens `PCollSanity`: for EVERY admissible `lam`,
`collarRealR = collarReal` and `jPolarR = jPolarC` on `{D ≥ 0, ‖ζ‖ ≤ δ}`. So the corrected `G` equals the old
`G` on the core cylinder, and the depth-zero trace there is the old trace, i.e. `explicitAttachMap`
(old package). Continuity at the rim from the annulus (`λ(‖ζ‖) → 0`) is ARGUED, as in PLAN §2.

### F6 (PASS, Q3): profiles exist (COMPILED)
`RevPCProfile.exists_profile`: `lam s = c·smoothTransition(s − δ)`, `c = min ε (1/(4(B+1)))`, where `B` bounds
`smoothTransition'` (`JunctionBlend.exists_stD_bound`). The proof gives `C^∞`, `= 0` on `(−∞, δ]`, `> 0` after
`δ`, 1/4-Lipschitz, and `≤ ε`. The same proof works for any Lipschitz constant `L > 0` (so also `L ≤ c_J`).
Satisfiability of the profile is not the problem; F1 is.

## Required changes (for the author / lead; not done here)
1. Redesign the junction cone for `D ≪ D̃` (F1). Two options (ARGUED; existence not checked):
   (a) a transition `χ`, monotone and flat at both ends, with `sup_{[0,1]} (yχ)' < 3/2`, used in place of
   `smoothTransition`. The condition is scale invariant, so it is a SHAPE condition, and Mathlib's
   `smoothTransition` fails it (1.936). Then re-prove `cone_bounds`/`strong_mono` with `k̃`.
   (b) a depth term in the radial jump that scales with `D̃` near the junction (e.g. `D̃` in the junction radii),
   with the boundary reading re-checked.
   Then re-check both signs.
2. Restate `pcollA3JunctionTarget`. Require injectivity and the inverse only on `O ∩ {Im x ≤ 0}`, plus a smooth
   extension across. Quantify `η` uniformly (before `lam`), or bound it below by an explicit cone size (F2).
3. Decouple `κ` from `ε` in `ParentCollar`, or strengthen `pcollA2Target` to arbitrarily small `ε` (F3).
4. Re-freeze `PCollStatements` with a new hash. `pcollEstimate/Inj/CornerHomeo` can be kept unchanged.
5. Re-estimate the junction work after the redesign. 600–1000 lines for adapting `JunctionBlend` is not a valid
   estimate for a design that is currently false. Treat it as design-level (D), with unbounded risk until (1)
   is settled by a model computation like `modelR_not_inj`.
