# T0 — truth check of `I4Stage1ArchFree` (R23, frozen) — verdict: SURVIVES

Additions to `lead_h1_i4_stage2_r16_cx/TRUTH_R23.md`, Stage 1 only (paper analysis plus the compiled proof itself).
Here is what was checked.
(a) **Zero steps.** Take a tail whose `frontierSide` is already connected (or empty) and that already has
`FrontierComponentsMeetSide`. `L₁ = 0` is satisfiable: `iterProg _ 0 B X N P` is `P X N`, and every conjunct holds for
`Y = X`. `frontier X ⊆ band R m b₁` holds for large `b₁`, because `frontier X` is compact (`isCompact_compactCompl_of_deep`)
and `X ⊆ {level m < f}`. `H2GenBound n r X` holds with `r` the size of a generating set (`i4FiniteGenH2_holds`). The band
implication is the identity. If `frontierSide` is connected but some frontier component misses the side, then `L₁ = 0` is
impossible, but the statement only asks for `∃ L₁`. Interior 1-handle moves (`isoCount` strictly decreases) then supply the
steps. The empty frontier (`frontier X = ∅`) is the trivial zero-step case: `FrontierComponentsMeetSide` and `I4ArchFree`
hold vacuously.
(b) **`h` above every level the frontier meets.** `b₁ ≥ h` is chosen AFTER `X` and `h`. Nothing ties `b₁` from above, so
`{level b₁ ≤ f} ⊆ {level h ≤ f} ⊆ X` follows from monotonicity of `R.inputs.level`. The moves stay in
`band R m b₁ ⊆ {f < level b₁}`, so they never touch `{level b₁ ≤ f}`. `Y \ band = X \ band` is preserved by
`O ⊆ band`. This puts no constraint on `b₁` from the frontier side.
(c) **`n = 1`.** `minusSide 1` is one fixed side. Every clause is uniform in the side, and the half-handle moves are taken
on `minusSide n` itself. No sign-dependent clause exists.
(d) **Band empty (`b₁ ≤ m`).** The prover chooses `b₁`. It chooses `b₁` so that the compact frontier and the joining paths
lie in the band, so the band is non-empty whenever the frontier is.

No refutation was found, so T1 proceeds as a proof. The compiled evidence is the official build of
`i4Stage1ArchFree_holds` (see HANDOFF.md). Its proof uses every hypothesis (`InvUpTo 3` for joinedness/`EndComponents`,
`ComponentsMeetFrontier` for the interior moves, `X ⊆ {level m < f}` for the band, `{level h ≤ f} ⊆ X` for compactness).
