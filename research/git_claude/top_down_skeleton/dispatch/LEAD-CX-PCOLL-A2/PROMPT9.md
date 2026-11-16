# LEAD-CX-PCOLL-A2, continuation 8 (lead: Claude, 2026-11-16): injectivity — last brief before the lead takes the task over

Accepted (gate `AcceptPCollA2Readout8`): your region, inverse-family, cutoff and exclusion modules and `PCA2MainS4`. Same scope, boundaries,
prefix `PCA2`, output cap 8 KB, probe first, strikes = official builds, never edit an exit-0 module. This run: ONLY
`theorem fundamentalInjectivityProduced_holds (hJ) : PCA2.FundamentalInjectivityProduced hJ` (embedding is given to another worker).
The lead read the frozen structure (`PCollStatementsR2.lean` l. 76–131) and the library. Facts you said were missing — check each by a probe:
1. PIECE TABLE on the fundamental phase interval (off the core): `[0, η₀)` cone `j = false` (`cone_formula`, `cdisk (k,false)` of
   `jDisk … (jPolarR2 …)`); `[η₀, 1/2 − η₀]` local (`local_formula`, `localInclusion sign k` of the corrected local collar);
   `(1/2 − η₀, 1/2]` cone `j = true`; `[1/2, 1]` outside (`outside_formula`: `outsideInclusion sign o` with coordinates `parentCoord sign k q`).
2. WITHIN the outside piece: `FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign` and
   `FiniteKinkPlumbing.isClosedEmbedding_localInclusion sign k` are in the library (`Poincare4D/FiniteKink*.lean`, l. 67 and 72 of their
   file): `outsideInclusion` is injective on ALL of `Outside n`. So `G q = G q'` on the outside piece gives equal `Outside` points, hence
   `parentCoord sign k q = parentCoord sign k q'`, and your exact `outsidePolarReadout` finishes — also on the extended annulus
   `δ ≤ ‖ζ‖ < δ + ε`. No inverse-domain selection is needed.
3. CONE versus OUTSIDE near a junction: the certificate's box `jBoxR2` is TWO-SIDED (`|q.1.re − jTau j| < η₀`), and
   `InjOn (jPolarR2 …) (box ∩ {im ≤ 0})` covers both sides. For `jSide j * X ≤ 0` the weight `jWeightR` is `1`, so `jPolarR2 = jOut` there.
   Prove once: for outside-piece points inside the box, `outsideInclusion (parentCoord q) = cdisk (k,j) ⟨jDisk … (jOut … q), _⟩` (the port
   chart reads the outside collar as `jOut`; the A5 scope proved an "outside agreement" of this kind:
   `codex-2/research/git_codex/lead_stage_base_assembly/source/SBA5R4BoundaryCone.lean`, read-only). Then cone/outside collisions inside one
   box are excluded by the certificate's `InjOn` plus injectivity of `cdisk` and `jDisk`.
4. CONE versus LOCAL across `jSide j * X = η₀`: for `X ≥ η₀`, `jLocalR2 = jLocalR` (`jLocalR2_far`), and for `D̃/2 ≤ jSide j * X < η₀`,
   `jPolarR2 = jLocalR2` (weight `0`). Candidate argument (check the definition of `jLocalR` first): `jLocalR2` lowers only the radial part
   by `jCut · (D̃ − D)` (`jLocalR2_normal`: the other components are unchanged), so if the radial part of `jLocalR` is affine in the depth,
   `jLocalR2 q = jLocalR (σ q)` with `σ` changing only the depth to `(1 − c) D + c D̃`, strictly increasing in `D`; then injectivity on the
   whole local side reduces to the local injectivity you have (`pcollInj_holds` / `actual_local_inj`) and injectivity of `σ`. If the radial
   part is not of that form, use a monotone quantity (the base radius in `X`, `s·∂r/∂X ≤ −2R + 4κ/η₀ < 0` from the review) and say so.
5. FAR pairs (no common box): a local-piece point and an outside-piece point with equal images lie in the identification region of
   `localInclusion` and `outsideInclusion` (find the lemma describing when `localInclusion sign k p = outsideInclusion sign o`; it is how the
   quotient `FiniteKinkPlumbing.Space` is defined), i.e. in a port corridor; read both in that port's polar chart and separate them by your
   angular windows (`PCA2InjAngles`), or reduce to a box by items 3–4.
6. CORE versus annulus at depth zero: `trace` on the core, your proved `boundary` field, and items 2–5 at depth `0`.
Write `PLAN9.md` (case table: for each ordered pair of pieces, the lemma that excludes or identifies), then one module per case family
(≤ 300 lines), then `PCA2InjFinal`. Audit `PCA2Audit9`, `REPORT.md`, `HANDOFF.md`. If a case is genuinely false, give the two points with
numbers. Final message (≤ 20 lines): the case table with status, official exit codes, `HANDOFF.md` path.
