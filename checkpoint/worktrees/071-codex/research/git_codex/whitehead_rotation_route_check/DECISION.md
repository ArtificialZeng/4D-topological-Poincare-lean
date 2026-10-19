# Whitehead descendant rotation: bounded route decision support

2026-10-19. Reviewer: Codex subagent `claude_next_geometry`. This is source/consumer planning, not kernel acceptance of a new theorem.

## Recommendation

**ACCEPT the rotated construction as a deliberately chosen descendant defining sequence, with an explicit relative pair-isotopy producer and actual height-subinduction consumer.** Do not describe it as a coordinate conjugacy of the already defined unrotated `tubeStage`, or declare the arbitrary Freedman design complete. No such infinite conjugacy has been proved, and it is unnecessary if the construction is allowed to choose its defining sequence.

The original M1 proof and fixed unrotated stages remain intact. The earlier M1 packet's instruction against replacing them was appropriate to that task; the new proposal asks for an explicit change of the subsequent construction, not deletion of M1.

## Evidence and exact distinction

- Proposal `6e79bcdf`, arithmetic evidence `f44e0ab1`, M1 `0a79deb5` / handoff `ba661117` were inspected.
- During this check Claude froze the new optional producer as **`e6900cf9`**, `WhiteheadSpanningDiskRotatedStages.lean`. Its status says “decision pending”; it replaces no old definition. This check read its new statements and selected proof structure, but did not rerun its compiler or audit it as an accepted milestone.
- The exact map is `rotChart = tubeChart ∘ rotSrc`, with `rotSrc (u,z)=(u+rotA,z)` and `rotA=cB+1/4`. Source rotation preserves `stageT`, hence the first **image** is unchanged. Iterated image sets generally change from stage two onwards. Precomposition is not conjugation.
- The new candidate already has an all-natural-depth `rotated_piece_package`: exact slice exhaustion by words, same-depth disjointness, children inside parent open balls, and diameter at most `4*wtr^length`. `hatchLow_mem_rotStage_iff` and `hatchHigh_mem_rotStage_iff` concern the existing `spanMap` at the original two hatch parameterizations. This is substantially stronger than the depth-12 script; do not dispatch another duplicate piece induction.
- `WhiteheadSpanningDiskReLevel.exists_relevel` and `injOn_limit_of_pieces` are genuinely stage-independent. They do not demand the old fixed `tubeStage`; they do require the actual compact pieces, literal support containment, and the eventual separation condition on the actual limit-point set.

## Source permission and its limit

Local source: `research/sources/freedman1982.txt`, printed pp.401–403, especially lines1895–1916 (p.402), and pp.408–409, lines2154–2228. The p.402 construction chooses finite solid-torus stages from the link diagram of the prescribed signed six-stage tower, with the stage determined up to smooth isotopy. It also requires coherence across radial Cantor branches. The p.403 embedding of the resulting design into the given Casson handle uses those precise stage pieces and their frontiers.

Thus source-circle phase choices are plausible and legitimate choices of representatives, provided the **same marked link/attaching pair** is retained. This does not authorize replacing the arbitrary signed/ramified tower by a single repeating elementary Whitehead example, or skipping radial coherence. Those are separate existing unfinished obligations, not consequences of the rotation package.

## First precise producer: relative pair permission

The required local extension can be explicit; no general isotopy-extension theorem or unproved all-stage conjugacy is needed for this local step.

Let `N = tubeChart '' stageT`. First sharpen the original `norm_tubeChart_le` estimate to

```lean
theorem norm_tubeChart_le_seventeen_sixtyfourths
    {u : Real.Angle} {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖(tubeChart (u, z)).2‖ ≤ 17 / 64
```

This is a proposed theorem, not a proved signature. The existing proof in `WhiteheadSpanningDiskSlice.lean:104` already bounds arc images by `1/4+2*wtr` and hook images by `1/4+4*wtr=17/64` before weakening to 2. Reuse those estimates.

Choose a continuous cutoff `η(r)=1` for `r≤1/2` and `η(r)=0` for `r≥1`. Define actual ambient homeomorphisms

```
A_t(u,z) = (u + (t*rotA*η(‖z‖) : Real.Angle), z),
A_t⁻¹(u,z) = (u - (t*rotA*η(‖z‖) : Real.Angle), z).
```

Produce their joint continuity, `A_0=id`, preservation of `stageT`, pointwise fixation when `1≤‖z‖`, and the literal equation

```lean
∀ x ∈ stageT, A_1 (tubeChart x) = rotSrc (tubeChart x)
```

The interval runs from 0 to 1. This proves an ambient isotopy of the original elementary link **relative to the full outer collar**, rather than assuming the desired pair equivalence. Conjugating this collar-fixed isotopy inside the parent chart gives the corresponding local next-stage placement with unchanged outer attaching data. Because the normal coordinate stays literally unchanged, this is not a newly inserted normal framing twist. If a smooth-isotopy witness is required by the eventual smooth link model, use a smooth cutoff instead of the continuous piecewise-linear cutoff; a merely continuous witness should not be relabelled smooth.

This producer may be recorded before the height assembly, but should not grow into an unsupported infinite-tower-conjugacy project. All-stage pair/design identification, where actually needed by the chosen final interface, stays explicit.

## Next substantive consumer after the local permission

Consume the existing `e6900cf9` package to build the actual Cantor-valued height sub-induction on the **original two hatch parameter sets**, transported through their existing affine maps into `truncDisk`. Supply the finite compact/disjoint pieces and interior nesting to `exists_relevel`; choose actual Cantor-exit values, summable perturbation sizes, and separation bounds. Then apply `exists_uniform_limit` and `injOn_limit_of_pieces` to the actual limiting set. Preserve the existing collar, full clasp-separation condition, boundary longitude, and box-avoidance conditions. Do not put any desired limit-height, stage decomposition, or avoidance conclusion into the inputs.

Normal-coordinate `diam≤4*wtr^q` is the useful estimate. Transfer through the fixed affine hatch parameterizations yields diameter tending to zero in the original disk domain; no global contraction of `tubeChart` is required. Do not substitute ambient image diameters for domain separation without this transport.

This is the deepest immediately available consumer: it closes the missing all-depth geometry-to-height connection for the chosen elementary stage construction. The arbitrary signed/ramified design, simultaneous multiple threading disks, design-to-original-Casson pair transport, and final standardness/DET remain outside it.

## Comparison with the original M2 contract

The earlier `whitehead_tilted_arc_contract` (`1695c8d6`) is an accurately specified but unproved single hook-B/arc-I fixed-point producer. Even success there leaves other branches, tangency caps, and all-depth control. The new candidate already supplies all-depth control for both original hatch slices of a source-allowed elementary placement. Subject to the explicit pair permission above, it is higher-value work and avoids spending time on a difficult feature of one arbitrary coordinate placement.

No claim is made that the original unrotated problem is false, or that smoothing/DET is an open mathematical conjecture. The full original Lean theorem remains unfinished.

## Scope and independence

Read-only Claude sources. No source, queue, task state, UI, or permissions changed. No existing module was recompiled. The reviewer previously planned the unrotated M2 contract but did not author the rotated-stage proof; the inherited task context limits full independence. This report recommends a route and concrete next producer, not acceptance of the new proof by model agreement.
