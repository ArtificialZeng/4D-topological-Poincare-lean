# Actual normalized cone consumer

**AUTHOR_COMPILED_ALL27_STD3_SAFETY_PASS.** The new producer proves the reference normalized **strict** hcone-domain implication for the same actual `AxisData`, plus the requested δ/τ numeric inequalities. Independent semantic review: **PENDING**. Human expert: **NOT_REVIEWED**. Original theorem: **NOT_COMPLETE**. No proof commit is claimed; no Git operation was performed.

The new mathematical source is [NativeCancelNormalizedCone.lean](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancel_normalized_cone/source/NativeCancelNormalizedCone.lean), SHA256 `69d48e53e9f0293047796a056c5bdabfb427370140f5a2e661d3dceae8a2cac9`. It imports the frozen previous `NativeCancelOrientedAxisCone`; all four earlier mathematical source hashes still match their frozen READY, and none was modified or recompiled here. Claude/DS sources, scheduler/state and UI were untouched.

## Exact consumer now proved

`CancelNormalizedCone.exists_nativeCancelConeConsts` takes the same actual `B : CancelAxisTube.AxisData D F hp hq`, smooth original g, the actual arm sign `σ=1 ∨ σ=-1`, its raw positivity `0<σ*B.qUq B.u₀`, and **arbitrary** positive `δPrime` and ε. It produces `Nonempty (NativeCancelConeConsts B σ δPrime ε)`.

This new record contains δ,τ and actual proofs of:

- `0<δ`, `0<τ`, `2δ<δPrime`, `4δ²<ε`, `τ²≤1/4`.
- For every original p-coordinate y, with `N=morseNorm 5 y`, `a=B.axial y`, `b=B.perpSq y`, the **literal** premises

  `ρA≤N≤ρB`, `b<(τ²+2δ²/ρA²)*N²`, `0<a`

  imply `χp y∈B.orientedTube σ` and `‖nativeTransverseZeta F hq c₂ (χp y)‖<δPrime`.

This matches the normalized strict cone front-end in [CancelField1085](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Setup/CancelField.lean:1085); it does not mistake that premise for the older closed cone `b≤T²a²+2Δ²`. The output is the original actual oriented native tube, actual ζ and same original g/D/F. `NativeCancelConeConsts` deliberately has **no hdB field**, so neither a desired derivative certificate nor full cancellation data is an input or an output masquerading as proved.

## Real comparison and constant choice

The scalar lemma `normalized_cone_comparison` proves the missing comparison. For A>0, T>0, T²≤1/4 and `0<δ≤TA/4`, take `τ=T/2`. Then

`τ²+2δ²/A² ≤ T²/2`.

The normalized strict hypothesis gives `b<(T²/2)N²`. Since `b=N²−a²` and T²≤1, it follows that `a²>N²/2`, hence `b<T²a²`. This enters the older closed cone with widths Δ,T because `b≤T²a²+2Δ²`. The original `0<a` also yields the older tail condition `−Δ≤a`. No positive-axis/derivative/cone fact is assumed in this comparison.

The producer calls the already proved actual oriented cone theorem to obtain Δ,T and its actual domain conclusion. It then **constructs**

`δ = min(Δ/2, δPrime/4, sqrt(ε)/4, TρA/4)`, `τ=T/2`,

with nested binary minima in source. Each minimum entry is proved positive. The δPrime term gives `2δ<δPrime`; the square-root term gives `4δ²<ε`; the TρA term gives the required normalized-to-closed comparison. Unpacking membership in the actual ζ ball yields the exported strict norm bound. Thus the record is assembled from real proofs, not from an hcone argument.

The original geometric precursor is [CancelField2643](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Setup/CancelField.lean:2643) (`cone_of_ball`, through2724); the new scalar comparison lets the previously proved actual oriented closed-cone control serve its true normalized consumer without rebuilding or reproving the reference bank.

## Actual validation and residual inputs

The exact official executable is Lean4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). `NativeCancelNormalizedCone-001` actually exits0 on its first attempt (9.079s). Its log contains only an unused-variable linter message. `AuditNormalizedCone-001` actually exits0 and covers **only this new module**, all27 declarations including private/generated constructor helpers. It accepts only `propext`, `Classical.choice`, `Quot.sound` and rejects owned axiom/unsafe/partial/implementedBy declarations. The terminal producer's full transitive axiom list is exactly standard3. Both actual commands and hashes before/after are retained in receipts. The two source files, two exact source snapshots and corresponding logs are preserved; there are no uncompiled probes.

The raw `AxisData` entry equation, original chart/band hypotheses and actual σ-arm positivity remain explicit inputs, to be instantiated by the original root/DS geometry producers. The result is not an unconditional `OriginalMorseData` cancellation producer. It does not prove hdB, assemble the full reference `CancelConsts`, construct a compact cancellation field or prove 0/1 cancellation, DET, Whitney, global product, Casson standardness or the original theorem. In particular, the reference's additional `δPrime²<ε` condition is not claimed for arbitrary δPrime and ε; its later outer choice of δPrime remains separate, as in the reference. No hypothesis or conclusion of the frozen axis modules was changed.
