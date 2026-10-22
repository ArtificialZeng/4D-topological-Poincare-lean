# Independent review: actual full-cutoff radial root, CP1 and CP2

**Scoped PASS.** The sealed packet proves the original full-cutoff model-root statement and the joint local smooth-extension statement from the original `RoundingData` and `Ratios`. I found no material mathematical defect. This review checks existing compiler evidence; it performs no Lean build. It covers one substantive model-root milestone, with CP2 added to the same review after final sealing.

Reviewed scope: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_cutoff_radial_root`. The review writes only this report and `REVIEW.json` in `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_cutoff_radial_milestone_review`. The mathematical author is a different worker. The original full Freedman theorem remains incomplete and human full-theorem semantic certification is **NOT_REVIEWED**.

## Original input and literal model

[The frozen CP1 target](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_cutoff_radial_root/source/CutoffRadialTarget.lean:25) takes an original index-two, five-dimensional Morse chart, `q : RoundingData D η`, positive `b`, and the existing `Ratios q b`. The only pointwise restrictions are `t ∈ [0,1]` and `a=‖u‖²≤3b/4`. There is no supplied root, smooth branch, nonzero partial derivative, radial field, successful flow, or isotopy. The CP1 and CP2 expanded consumers have exactly the frozen target bodies after whitespace normalization.

[The model equality](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_cutoff_radial_root/source/CutoffRadialModel.lean:30) unfolds the actual `modelSublevelFamily`, `modelRoundedFunction`, and `modelAttachedFunction`, uses the original Morse normal form and the actual recombination identities, then proves the scalar identity by `ring`. Consequently this is the actual zero-level equation, including the complete cutoff. It is not an independently renamed scalar model.

Writing `C=smoothCap ε r δ a`, `Δ=R₁²−R₀²`, `χ= smoothTransition((a+w−R₀²)/Δ)` and `β=C−a+2ε`, the equation is

```text
F(t,a,w) = [w−((1−t)C+t(a+2ε))+(1−t)βχ]/2.
```

The parameter `c` cancels because both terms of `modelSublevelFamily` subtract the same original critical value. The actual native normalization is `jointFunction−c+(b/4)(1−2t)`; the selected original interior correction subtracts `g−c+ε(1−2t)`. With `ε=b/4`, these formulas agree on the selected chart. This is a semantic compatibility check of the existing formulas, not a new native bridge theorem from this packet.

## Bounds, uniqueness, derivatives, and endpoints

[The scale and cap proofs](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_cutoff_radial_root/source/CutoffRadialScalar.lean:30) correctly obtain `ε=r²=b/4`, `δ=b/20`, `b/5≤C≤b/4`, and `a−b/2≤C`. Thus `β≥0`. The actual `q.big` field gives `R₀²≥8b/5`; `q.transition` gives `Δ>2b`, hence `R₁²>18b/5>2b`. The proof never uses `R₀²=2b`. That identity occurs only inside an older witness construction and is absent from the exported `Ratios` contract.

For `t≤1`, the cutoff is monotone in `w`, its coefficient `(1−t)β` is nonnegative, and the explicit `w` term gives strict monotonicity of the whole scalar function. At `w=C`, `a+C≤b<R₀²`, so the cutoff is zero and `F≤0`. At `w=a+b/2`, the first remaining term and cutoff correction are nonnegative, so `F≥0`. The intermediate value theorem supplies a root; strict monotonicity supplies uniqueness. The literal-model uniqueness proof uses an existing unit vector in the nontrivial positive coordinate space. No successful candidate root is assumed.

[The assembled raw theorem](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_cutoff_radial_root/source/CutoffRadialRoot.lean:17) gives `C≤w≤a+b/2`, `w≥b/5>0`, and the same root works for every unit positive direction. The actual split norm identity gives `‖radialPoint‖²=a+w≤2b<R₁²`, without an inner-cutoff-ball claim.

[The actual derivative computation](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_cutoff_radial_root/source/CutoffRadialModel.lean:40) is on the genuine model function and the positive radial vector `(0,v)`:

```text
DₓF(0,v) = w[1+(1−t)βχ'/Δ] ≥ w,
F_t = (C−a−2ε−βχ)/2 ≤ −b/8.
```

The derivative is the vector derivative in `(0,v)`, not the scalar derivative in squared radius. Their factor of `2w` is consistent. [The selected-root endpoint lemmas](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_cutoff_radial_root/source/CutoffRadialRoot.lean:65) give exactly `w(0,a)=C` and `w(1,a)=a+b/2`.

For downstream sign control, if `R=(0,v)` and `D=DₓF(R)>0`, the existing spatial normalization is `V=−R/D`. The actual suspension formula multiplies this by `F_t`, so its forward spatial vector is `−F_t R/D`, which points outward because `F_t<0`. A band field `−R/w` has `dg=-1` and `dw/dτ=-2`; the upward level map therefore uses **negative** flow time `τ=ℓ−s`. From `ℓ=c+b/4` to `s=c+R²/2`, its formal radial formula sends `a+b/2` to `a+R²`. These signs match the existing transport APIs. Constructing those actual native fields and proving their trajectories remains downstream.

## CP2 at time endpoints and the closed disk rim

[The frozen smooth target](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_cutoff_radial_root/source/CutoffRadialSmoothTarget.lean:25) requests an actual positive smooth local extension near every point of `parameterSet b={(t,u) | t∈[0,1], ‖u‖²≤3b/4}`. It includes `t=0`, `t=1`, and `‖u‖²=3b/4`.

[The differential module](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_cutoff_radial_root/source/CutoffRadialDifferential.lean:50) proves joint smoothness of `(t,u,w)↦F(t,‖u‖²,w)`. It computes the actual `w` partial as a continuous linear map, proves its slope is at least `1/2` at every required parameter, and constructs both inverse identities internally. No invertibility certificate enters the raw target.

[The IFT proof](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_cutoff_radial_root/source/CutoffRadialSmooth.lean:19) applies mathlib's genuine `ContDiffAt.implicitFunction` to this equation at the already constructed positive root. The resulting local function has the correct value at the base point, is smooth there, stays positive on a neighborhood, and solves the original literal model equation nearby for every unit positive direction. The neighborhood is in the full real parameter space, so endpoint and rim points do not require an interior-only argument. Global scalar strict uniqueness identifies the local branch with `jointRoot` wherever a nearby point lies in the closed parameter domain; the candidate branch needs no interval-membership input. [The final regularity theorem](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_cutoff_radial_root/source/CutoffRadialSmooth.lean:52) correctly derives `ContDiffOn ℝ ∞ jointRoot (parameterSet b)` by local congruence.

The zero totalization outside `parameterSet` is not asserted globally smooth or continuous. The supplied neighborhood API is the local smooth extension, which is the correct statement at the closed rim. This distinction is preserved in the author report and handoff.

## Existing kernel and provenance evidence

The official Lean 4.35.0 binary identity was checked by its path and SHA256 `d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf` against the stored command/version evidence. I verified all **10 final accepted receipts** against the current sources, source snapshots, objects, logs, environment snapshots, and wrapper; every accepted build exits zero, with no watchdog and no warning/error diagnostics. Local dependency build chronology is valid. Both frozen target hashes remain unchanged.

`AuditCutoffRadial-002` checks **ALL81** across nine mathematical modules: 27 internal/generated declarations and zero private declarations. The module ownership loop uses a nonexporting environment and includes every owned constant, rather than filtering for public theorem names. The checked transitive axioms are contained in `propext`, `Classical.choice`, and `Quot.sound`; the gate rejects owned axioms, unsafe/partial declarations, and `implementedBy` overrides. The final gate retains all 52 CP1 names and their identical recorded axiom sets.

Historical `CHECKPOINT01` binds `AuditCutoffRadial-001`, whose original source snapshot, ALL52 log, and receipt remain intact. Its live audit source and same-named object were legitimately superseded by CP2; they are not misrepresented as the old object. Final `Audit002` now checks the same CP1 mathematics together with CP2 and has matching current source/object bindings. This is not a mathematical failure and no historical gate was rebuilt.

All **18 historical attempts** have retained matching receipt, source-snapshot, log, and environment evidence. Six attempts failed during development; the earlier warning-bearing successful root attempt is also preserved and excluded from the final accepted list. The final inventory verifies all **87 files excluding `MANIFEST.json`**, including sizes, hashes, and exact file membership. Seven named supplier sources and their actual first-resolved inherited objects match `SUPPLIER_PINS.json`; these are separately pinned inherited artifacts, not newly rebuilt supplier source-to-object certificates. The three named prior supplier evidence files also match their pins. No dependency rebuild or broad library census was performed.

Exact final anchors:

| Artifact | SHA256 |
|---|---|
| CP1 target | `d40c6745f3459d7f4ed8cee495e1ad57627fbb8647110a62bdd3f2048cfdea1d` |
| CP2 target | `7050310e79d2f570b75c3531e067f19340c3661c13fef6b7deb6f085c7eec021` |
| Final gate receipt | `f82f4cfce69b39087ab528daa03dd82f0398fe567119c5a30a2a56e2f9506e1d` |
| Final gate object | `226d3af058ffcd6c2940080b739483894ca8e05f85a3cd38c5788466df602ae0` |
| HOST_MANIFEST | `db6ab1a7c5e7c599360ffd07dcf8aca5d4845302ea7a7f5eb13b4c92ab837d31` |
| VERIFICATION | `1f9bd85a02b4529c313d09c99d2c3bcef53f6b3b5435415561fa13d48633b2d6` |
| MANIFEST | `807f92d549a02afb4f34830de19789ce59d9eb1c04e88e3cedb498d0a1628edc` |

`REVIEW.json` records the full accepted receipt/source/object/log/environment bindings, both stage identities, supplier pins, and the sign-context sources read for this review.

## Acceptance boundary

This PASS accepts the original full-cutoff **model root and its joint local smoothness** as a supplier to W11. It does not accept native field construction or patching, chosen `S`/`B` trajectory matching, ODE uniqueness, the unconditional `fullTubeCorrectionTarget`, prescribed Whitney boundary framing, DET, or the full original theorem. There is no root-specific unresolved premise disguised as an input. No substantive defect was found within the reviewed scope.
