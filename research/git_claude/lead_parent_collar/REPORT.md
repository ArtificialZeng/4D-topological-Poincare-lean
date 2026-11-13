# REPORT — LEAD-CL-PARENT-COLLAR (SmoothStage A2/A3), 2026-11-13, Claude (Opus 5.5)

The original theorem is INCOMPLETE. No `ParentCollar`, `SeamCollar`, `StageBase` or `SmoothStage` inhabitant
exists. PROVED = official Lean 4.35.0 build in this scope; ARGUED = mathematics only.

## Official builds (all exit 0, receipts in `build/`)

| module | receipt | content | lines |
|---|---|---|---:|
| `PCollStatements` | `PCollStatements-001` | frozen definitions and targets (sha256 in `STATEMENT_FREEZE.sha256`, `e48c17e4…`) | 262 |
| `PCollEstimate` | `PCollEstimate-001` | `pcollEstimate_holds : pcollEstimateTarget` (estimate E) | 190 |
| `PCollInj` | `PCollInj-001` | `pcollInj_holds : pcollInjTarget` (injectivity of the corrected corner map) | 145 |
| `PCollHomeo` | `PCollHomeo-001` | `pcollCornerHomeo_holds : pcollCornerHomeoTarget` (open image, continuous inverse) | 317 |
| `PCollSanity` | `PCollSanity-001` | zero profile = old formulas (`collarReal`, `jLocal`, `jWC`, `jPolarC`); core preservation; `D̃ > 0` on the annulus | 55 |
| `PCollAudit` | `PCollAudit-001` | throwing audit: freeze, safety, full closure (81267 constants), axioms exactly `propext`, `Classical.choice`, `Quot.sound`; proved targets at frozen types; 5 open targets uninhabited; no owned `ParentCollar` producer | 142 |

No failed official build. Failed probes: 13 in total over all drafts (PCollHomeo lineage 9, two timeouts at 240 s
on a loaded machine), below the per-module cap of 15.

## What is PROVED

1. **Estimate E** (replaces the false unit bound). For the full inverse corner coordinate map `cornerInv negative d`
   (from `(σ, α₁, α₂)` to `(τ, ζ)` at a fixed regularisation parameter `d`), for all `d, d' ≥ 0`:
   `|Re ζ_d − Re ζ_{d'}| ≤ (1 + 16|Im ζ|)·|d − d'|`, with `Im ζ = α₂ + ε α₁ − phaseConstant` read off the target.
   Lemmas: `smoothWeight` is 4-Lipschitz in `d ≥ 0` (gap 1/8; consistent with the review's `1/4 > 3/32`),
   `smoothGraph` is 1-Lipschitz in `d ≥ 0`, `t ↦ t − smoothGraph d t` is 4-Lipschitz.
2. **Injectivity.** For every `L`-Lipschitz profile `λ` with `L(1 + 16h) < 1`, the corrected corner map
   `collarCoordR negative λ : ((τ, ζ), D) ↦ (D, σ, α₁, α₂)` (regularised depth `√(D² + λ(‖ζ‖)²)` in the
   regularisations, true depth `D` in the first coordinate) is injective on the whole slab `|Im ζ| ≤ h`
   (all `τ`, all `D`). `cornerInv` is an exact two-sided inverse at every fixed `d`.
3. **Homeomorphism of slabs.** Under the same hypotheses plus continuity of `λ`: the image of the open slab
   `|Im ζ| < h` is exactly the open target slab `|α₂ + ε α₁ − pc| < h`, and the Banach fixed point gives a
   continuous left inverse `cornerQ` on it.
4. **Sanity.** With `λ = 0` every corrected formula is literally the old one, including the zero-depth trace
   branch of the cone weight (`jWeightR 0 = jWC`), so the review's totalised-division value `jWeight = 1` at depth
   zero is never used.

## What is DESIGNED (PLAN.md) but not proved

- The full corrected formula of `Γ⁻` on `{−ε < Im x ≤ 0, ‖ζ‖ < δ + ε}` (PLAN §2): trace branch on the closed core
  (`D̃ = 0`), unchanged outside arc, corrected cone `jPolarR`, corrected local collar `collarRealR`.
- Smoothness and IFT inverse of the corner map on `D̃ > 0` (`pcollCornerSmoothTarget`), ARGUED.
- Junction cones with `D̃` (`pcollA3JunctionTarget`): the monotonicity pairing of `JunctionBlend` with `O(L)` error
  terms; the threshold `c_J` is NOT computed. This is the main open quantitative item.
- Outside arc (`pcollA3OutsideTarget`): from `gammaJacobian_holds`, ARGUED.
- Assembly of `ParentCollar` (`pcollA2Target`) and the plug into the frozen `SeamCollar` fields
  (`pcollParentHalfTarget`, needs A0). Tube separation at the extended radius `δ + ε` is UNVERIFIED.

## Scope deviations (honest record)

- One probe's output was redirected once to `/tmp/pc_out.txt` (outside the allowed write directory). I moved it
  to `dev/tmp/` and deleted the `/tmp` copy immediately; nothing else was written outside the scope.
- Two exploratory probes (`009-PInv`, `010-PInv`) contained `sorry` (goal inspection only); they are not evidence,
  and no source module contains `sorry`.

# REVISION 2 (after review `lead_review_parent_collar/REVIEW.md`, BLOCKER F1)

Official builds (all exit 0): `PCollConeModel-001`, `PCollStatementsR2-001`, `PCollR2Sanity-001`,
`PCollAuditR2-001`. Revision-1 sources and `STATEMENT_FREEZE.sha256` unchanged (re-checked by the audit).
Failed probes in revision 2: 2 (one per module, `PCollConeModel`, `PCollR2Sanity`). No failed official build.

| item | status |
|---|---|
| 1 redesign + numerics + model lemma | DONE. Base-radius row of the local collar lowered by `jCut·(D̃ − D)` in the junction box, so the radial jump carries `D̃` like the width. NUMERIC (`dev/num/jcone2*.py`, outputs `*_out.txt`): rev 1 reproduces the review (positive sign: sign change, 87 collisions); rev 2 constant Jacobian sign and 0 collisions, both signs, both junctions, robust in the profile parameters. PROVED: `coneModel_strictAnti` (both signs, every depth), `coneModel2_injective`, `coneModel_separates_review_pair` |
| 2 frozen R2 statements | DONE. `PCollStatementsR2.lean` (`86fce1c4…`, `STATEMENT_FREEZE_R2.sha256`): `jCut`, `jLocalR2`, `jPolarR2`, `jBoxR2`, `ParentCollarR2` (`κ` decoupled, `η₀` field), `pcollA2TargetR2` (arbitrarily small `ε`), `pcollA3JunctionTargetR2` (`η₀, c` before `δ`, profile; injective + invertible derivative on `Im x ≤ 0`; smooth across), `pcollParentHalfTargetR2`. The three accepted theorems are unchanged (the corner map is unchanged); the audit re-checks them at their frozen types. PROVED sanity: `jPolarR2_core` (= old `jPolarC` on the core for every profile, so the trace is unchanged), `jLocalR2_far`, `jLocalR2_normal` |
| 3 junction injectivity | NOT PROVED: estimated 1050–1600 lines (> 600). Precise DAG J0–J4 with sizes and reuse in `PLAN_R2.md` §3 |
| 4 audit, report, handoff | DONE. `PCollAuditR2`: both freezes, safety, closure 81352 constants, axioms exactly `propext`, `Classical.choice`, `Quot.sound`; 8 open target defs uninhabited (3 rev-1 targets marked SUPERSEDED); no owned `ParentCollar`/`ParentCollarR2` producer |

Corrections to revision 1: PLAN.md §5 "O(L) errors" is wrong (erratum added); `pcollA3JunctionTarget`,
`pcollA2Target` (positive sign) are believed FALSE as frozen (review F1, reproduced numerically) and superseded.
