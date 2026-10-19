# Actual interior correction: local regularity producer

Owner: Codex proof engineer, branch `agent/codex`. Exclusive directory:
`research/git_codex/actual_interior_correction_regularity/`.
Proof and verification commit: `4e4ceeff1b2674f21aa5d49467751d966c29ee05`.

## Proved

For ANY original `MorseChart (m+1) k hk c I f` and constructed `q : RoundingData D eta`,
`morseNorm y < q.R₂`, `s ∈ Icc 0 1`, and
`|modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s y| ≤ 2*q.τ`:

- `original_family_mfderiv_ne_zero`: the literal ORIGINAL
  `morseSublevelIsotopyFamily ... D s` has nonzero manifold differential at `D.χ y`.
- `add_interiorCorrection_mfderiv_ne_zero`: the literal ORIGINAL `f +
  ActualInteriorMorseCorrection.interiorCorrection` has nonzero differential there.
- `actual_interior_corrected_noncritical`: for actual `A : JointRoundings F c eta`
  and actual `p : InteriorAt c`, the same conclusion holds on the SAME capped W
  in its ORIGINAL native-Icc model, at `(A.DI p).χ y`.

No theorem assumes `hunique`, global regularity, existence of only one critical
point on a value fibre, or noncriticality of the result. Generic local theorems
do not even require global smoothness of `f`: DS075's actual uniform spatial
germ and the genuine chart/inverse differentials supply local differentiability.
All indices, including extreme indices, are quantified without extra bounds.

## Proof mechanism and dependencies

- Canonical `ManifoldHandle.lean:18150`'s within-chart proof was used as a
  mathematical guide. Its global `hunique` hypothesis is used only in its OTHER,
  outside-chart branch, which this producer does not invoke.
- `InteriorChartTransport.lean` proves smoothness of both original chart maps
  at the real core point and the actual inverse differential right-inverse
  identity. It transports the canonical
  `CellAttachment.modelSublevelFamily_notCritical_of_strip` using only
  `q.ε_pos`, `q.δ_pos`, `q.δ_lt`, `q.R₀_R₁`, `q.R₀_nonneg`, `q.big`,
  `q.transition`, `q.thin` and the radius bounds.
- DS074 `3f53a4e3` supplies the ORIGINAL correction, unmodified.
- DS075 `41661dcc` supplies the ORIGINAL family/model formula and its uniform
  spatial germ for every real parameter, unmodified; those proofs were NOT
  duplicated. Its original source and existing object are imported.
- Native transport uses canonical
  `Morse.isCriticalPointAt_transContinuousLinearEquiv_iff` and the definition
  `fiveModel = I_native.transContinuousLinearEquiv fiveCoordinates`. No new
  charted-space instance or altered native model is installed.

## Verification

Official Lean 4.35.0; exact argv, pinned environment, source hashes and exit
codes are in `build/*.json` and `VERIFICATION.json`.

- `InteriorChartTransport-004`: exit 0, zero warnings; four terminal axiom queries.
- `OriginalInteriorRegularity-004`: exit 0, zero warnings; four terminal queries.
- `NativeInteriorRegularity-001`: exit 0, zero warnings; native terminal query.
- `Audit-002`: all nine owned declarations checked, including compiler module
  ownership, transitive axiom gate, unsafe/partial/implementedBy checks and no
  owned axiom; exact three main theorem types also emitted.

Earlier failed author attempts are retained; only the successful records above
are claimed. No `sorry`, `admit`, new mathematical axiom or placeholder object
was added. No old source changed, no project-wide rebuild or percentages changed.

## Consumer and honest remaining work

Root's `ActualJointPatch.jointFunction_mfderiv_on_oldMap` can now select this
interior correction on the true original closed handle and use the native
terminal above. The actual finite-sum/global narrow-band assembly remains root
work, not a conclusion of this standalone producer. Full geometric Whitney
cancellation, proper product recognition, DET and Poincare are not claimed.
