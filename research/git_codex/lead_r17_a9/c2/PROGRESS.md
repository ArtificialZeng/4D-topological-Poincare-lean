# LEAD-R17-A9 Continuation 2 Progress Log

- 16:09:24 UTC | start c2 session; inspect c2 scope and downstream B/support references for T0 | 0
- 16:11:00 UTC | T0 complete: A9ZSupportMono-001.json built (exit 0), SUPPORT.md written (nothing downstream constrains B) | 0
- 16:33:56 UTC | A9ZSupportR2-001.json built (exit 0): joinSupportR2, chi1/chi2, smooth depth profile D(u) | 0
- 16:39:57 UTC | A9ZProfilesR2-001.json built (exit 0): smooth scale s(u), combined height h(u), s1Prof/s2Prof | 0
- 16:43:28 UTC | A9ZLocalArcMath-001.json built (exit 0): localArcScaled, exact ∂r/∂d < -3/16 and ∂r/∂τ derivatives, closedCrossSet bounds | 0
- 16:48:42 UTC | A9ZConeMath-001.json built (exit 0): scaleNorm, patchCoord/jOut bridges, 5-line scaleNorm_jPolar_inj & scaleNorm_jPolar_rank | 0
- 16:53:48 UTC | A9ZLocalArcRank-001.json built (exit 0): localArcCoreMap smoothness, localArcRadii_rank & global localArcRadii_inj for both signs | 0
- 17:01:20 UTC | A9ZCollarCoreDef-001.json built (exit 0): CollarPortParams, collarPortParams, outsidePiece, conePiece, localPiece | 0
- 17:12:07 UTC | trimmed <= 300 lines & rebuilt A9ZLocalArcMath-002, A9ZConeMath-002, A9ZLocalArcRank-002, A9ZCollarCoreDef-002 (all exit 0) | 0
- 17:16:25 UTC | A9ZCollarCyl-001.json built (exit 0): 4-strip glued collarCylRaw and continuity | 0
- 17:27:35 UTC | A9ZFirstHalf-001.json built (exit 0): localArc_zero_polar, firstHalfLocal and closedCrossSet/boundary/spine properties | 0

- `2026-11-22T17:48:29Z`: Built `A9ZCollarTrack` (`A9ZCollarTrack-001.json`, exit 0, 298 lines, 4633568 KB).
- `2026-11-22T17:54:03Z`: Built `A9ZCollarFullTrack` (`A9ZCollarFullTrack-001.json`, exit 0, 239 lines, 4605488 KB).
- `2026-11-22T18:00:51Z`: Built `A9ZCollarCore` (`A9ZCollarCore-001.json`, exit 0, 160 lines, 4546848 KB) — unified proper track & core (`collarTrack`, `collarCore`, `collarTrack_proper`, `collarCore_proper`, `collarTrack_zero`, `collarTrack_one`, `collarTrack_fixed`) for both signs on `joinSupportR2`. First probe of `A9ZCollarSeam` found 5 one-line tactic fixes; stopped builds to respect minute-115 cutoff (`18:04Z`).
- `2026-11-22T18:01:54Z`: Moved 10 unbuilt zero-sorry modules (`A9ZCollarSeam`..`A9ZAudit`) from `source/` to `dev/unbuilt/` so `source/` is 100% exit-0 clean (12/12 modules verified, all ≤ 300 lines, ≤ 2 builds, SHA-256 matched, axioms `[propext, Classical.choice, Quot.sound]`). Wrote `TRUTH.md` and `HANDOFF.md`.
