# Independent semantic review: actual relative halfhandle collapse

**Verdict: PASS for the specified finite-family relative strong deformation retraction.** No missing required mathematical obligation or mathematical defect was found. This is a read-only semantic review with reuse of existing compile/audit receipts; the reviewer ran no Lean compilation, dependency rebuild, Git/index operation, or author-source edit.

The precise input remains ANY chosen DS141 `FiniteSmoothRetainedFamily F` in its original `R, m, Tb, Cb, Hb, Tt, Ct, Ht` context, with the existing manifold/T2 and finite-index assumptions. This review does not re-prove the supplier of `F` from `R` alone. The construction adds no desired homotopy, kernel-equivalence, continuity, or retraction certificate to that input.

## Scope and provenance

The source revisions supplied by the parent are DS141 `5359433919850d59f0e1eef67b80ee61066c96a2`, isolated DS143 CP1 repair `2fd49be6`, DS144 `d6e33909`, DS145 `eafe2239`, root model `9e313c1dc65b4aba5595ea2862f6286c208b3639`, and DS146 `36b69518ebf44922b58845dc15a75c6a0783e5e3`. Commit identities are supplied provenance; the reviewer did not run Git. Current source bytes are independently bound by SHA-256 below and in REPORT.json. Root owns the final full-commit/tree binding.

The exact combined environment resolves `ActualHalfhandleAdjunctionMap` to the isolated mixed DeepSeek/Codex repair, source hash `dd50a563…`, rather than the preserved DS143 author draft. Both were read, and the resolved repair was reviewed in full. The repair keeps the actual maps and mathematical statement; it proves continuity, closedness, exact actual range and strictness without assuming compactness of the noncompact old tail.

REPORT.json records each semantic source path, exact read ranges/full-file status, whole-file hash, successful receipt/log/object binding, and current combined object resolution. Only explicitly referenced support definitions and Mathlib quotient/strict-map APIs were read. This is not a whole-library census or rebuild.

| Current mathematical source | SHA-256 |
|---|---|
| `WholeHalfhandleRelativeCollapse` | `232ed5a147a2b1d6ec3a6936f4bb23e5b440986345ad6b8057a9088ec7c50ca6` |
| `SquareRelativeCollapse` | `f927e42d61e07f206203023101478dc97d0de2bd827a33058a1f7e29be1ee983` |
| `ActualTwoFootGluing` | `015bcc6ae3aeda303d035944a804d8419bc1bee45661da444699dffeb99d4625` |
| `ActualHalfhandleAdjunctionMap` | `dd50a563b18adf8f0ab5fe8622a2cdf1275f40f28c14e11e41cb2203fc725e25` |
| `ActualEnlargedTailRelativeCollapse` | `c3630081112bfedb05be727795814381f51bd1f1d63cabc8391781a0e1ba3fa2` |
| `ActualFiniteSmoothRetainedHalfhandles` | `677e273bd30606c33d80724fdddc1afa183ae0402675ed1e4116427e8e7265f3` |
| `ActualGluedHalfhandleHomotopy` | `cb2bb6378593f7b1f516c85bbcb051bc940d5a501461bbe4ad114233371ccfed` |

## Obligations

| Obligation | Result | Finding |
|---|---|---|
| actual-space | PASS | Enlarged F is the literal DS140 Aplus subtype in the same CappedCylinder W; no model substitute. |
| geometric-relation | PASS | DS144 glueRel is defined geometrically from actual old-tail/full-foot identifications before proving its equivalence closure equals the kernel. |
| actual-quotient-homeomorphism | PASS | Closed and continuous actual comparison map, exact range and proved kernel equivalence yield the actual quotient homeomorphism. |
| bottom-flip | PASS | The canonical straightener is precomposed with (t,s)↦(t,1−s), so the fixed model sides are t=0, t=1, s=0, rather than the roof s=1. |
| whole-domain | PASS | Collapse is defined on the entire original I×closedBall×I domain, preserving every transverse normal label and including both full feet and the roof. |
| full-feet-and-physical-zero-fixed | PASS | Both complete feet t=0/1 and the physical zero-clock face s=0 are fixed at every homotopy time; actual bottom/top range laws identify that zero face with the literal physical end. |
| all-time-and-branch-formulas | PASS | For every time, old-tail points are unchanged and every actual handle branch is the same original branch map applied to model collapse; no selected-time-only formula. |
| joint-continuity | PASS | DS145 proves joint continuity on I×TotalSpace, descends using IsQuotientMap.continuous_lift_prod_right with locally compact I, then transports through the actual gluing homeomorphism. |
| exact-relative-core | PASS | RelativeCore is exactly the old retained tail or either literal physical end, intersected with actual Aplus through its ambient subtype; it is not all ambient W or the frontier of Aplus. |
| strong-relative-fixing | PASS | Every point of RelativeCore is fixed for every time, by genuine quotient representation and exact old-tail/physical-face classification. |
| time-one-retraction | PASS | H0=id, H1 lands in RelativeCore, r=H1 is an actual continuous map into the core and restricts to identity there; together with all-time core fixing this supplies the strong deformation retraction data. |
| no-hidden-certificate-or-cycle | PASS | The final construction takes the specified original context and ANY chosen DS141 finite family, internally supplies branch homotopies from the explicit root model and does not take a desired collapse, kernel equivalence, joint-continuity or retraction witness. Direct reviewed imports form an acyclic chain. |
| author-gate-binding | PASS | DS146 primary005 and Audit002 receipts match current source/log/object bytes. Author audit covers 28 module-owned declarations including four internal/generated declarations; standard-three axioms and safety checks pass. |
| combined-gate-binding | PASS | Fresh terminal001 and combined Audit001 receipts match current source/log/object bytes. Audit covers 174 declarations in seven mathematical modules plus two acceptance aliases, total 176; aliases add no mathematics. |

## Why this is the actual relative collapse

DS140 defines `Aold` as the original `retainedSet R m`, and `Aplus` as its union with the ranges of the same chosen actual whole maps. DS145's `Enlarged F` is exactly this `Aplus` subtype in the literal capped cylinder `W`. The DS143 repair comparison map is the old-tail inclusion on its left summand and those actual maps on its dependent handle summand. Its range is proved equal to that literal union.

DS144 defines `glueRel` geometrically: an actual old-tail point is related to an actual full-foot representative when their ambient images agree. It then separately proves that the equivalence closure is exactly equality under the comparison map. The reverse direction uses the actual retained-intersection iff for old/handle cases, actual within-handle embedding injectivity, and the actual finite family's pairwise-disjoint ranges for distinct branches. Thus the relation is not defined to be the desired kernel. Closedness plus continuity supplies the genuine quotient-to-range homeomorphism; exact range identifies it with actual `Aplus`.

The root square homotopy uses the genuine existing explicit planar straightener, precomposed with `flip(t,s)=(t,1-s)`. Its axis preimage in the square is precisely `t=0 ∨ t=1 ∨ s=0`. Contracting the standardized vertical coordinate by `1-u` stays in the proved triangle, so it gives a jointly continuous homotopy of the whole square, fixes all three specified sides for every `u`, starts at identity and ends in those sides. This is the correct physical zero-clock face. It does not collapse to the roof `s=1`.

The whole-domain lift changes only the square coordinates `(t,s)`, preserving the complete transverse normal label `v`. Its domain is the original `I × closedBall(0,r) × I`; no normal boundary, full foot, or roof parameter is removed. The fixed-foot statements quantify over all these normal and clock parameters. For bottom and top handles the original calibrated map laws identify `s=0` with the corresponding literal physical end and exclude the opposite end. The top handle's physical height is one, but its inward model clock is still zero. No physical clock law for an arbitrary extension chart is assumed.

DS145 descends a genuinely jointly continuous map. The product/sum/sigma distribution preserves the order `(u,z)`. Its quotient step uses Mathlib's `IsQuotientMap.continuous_lift_prod_right` with the locally compact time interval `I`; it does not infer joint continuity from continuity of each time slice or assume an arbitrary product preserves quotient maps. Composition with the actual gluing homeomorphism gives a continuous map on `I × Enlarged F`. DS146 supplies the required branch homotopies internally from the explicit root collapse.

For every time and every actual branch, DS146 proves

`H(u, gluedBranchPoint F s z) = gluedBranchPoint F s (collapse u z)`.

It also proves that all old-tail points remain fixed. Its `RelativeCore` consists of those `y : Enlarged F` whose ambient value lies in the old tail or in either literal physical end. The subtype already intersects this union with actual `Aplus`. This core is not the whole ambient physical boundary, nor the frontier or the lateral normal boundary of `Aplus`.

The all-time core-fixing proof represents an arbitrary actual point through the genuine quotient. For a handle representative, old-tail membership forces a full-foot parameter; physical-end membership forces `s=0`. The model fixes both cases. At time one every branch lands in a full foot or its physical zero face, hence in the actual core. The explicit `relativeRetraction : C(Enlarged F, RelativeCore F)` is the time-one slice, continuously subtype-valued. Its restriction to the core is identity, and `H1 = inclusion ∘ relativeRetraction`. Together with `H0=id` and all-time core fixing these are the strong deformation retraction data.

The reviewed dependency direction is acyclic: actual finite family → actual comparison map → true two-foot gluing → joint descent; independently the canonical square straightener → flipped square collapse → whole-domain collapse; DS146 combines the latter two branches. No downstream retraction is imported to prove an earlier obligation.

## Existing validation evidence and diagnostics

All selected successful receipts use the pinned official Lean 4.35.0 binary path and have exit code zero. Their recorded source-before/source-after, log and object hashes match the current files. The JSON retains exact commands and receipt hashes. The receipts name environment files but do not hash historical environment contents; this review therefore claims current environment resolution, not an independently reconstructed historical environment hash.

DS146 author primary005 retains **six actual lint warning headers**, all unused Fintype section-variable diagnostics, at source lines 68, 152, 169, 180, 192 and 203. DS145 primary005 also retains **six actual lint warning headers**: four unused section-variable diagnostics and two unused binder diagnostics. Its text has eight occurrences of `warning:` because two Hint lines repeat that word. These are nonblocking build-quality findings; the whole chain is not described as warning-free.

The existing DS146 **Audit002 covers 28 owned declarations**, including four internal/generated declarations and zero private declarations. Its successful audit source checks module ownership with exporting disabled, traverses transitive axioms, permits only `propext`, `Classical.choice`, `Quot.sound`, and rejects owned axioms, unsafe declarations, partial definitions and implementedBy substitutions. The source/log/object bindings match.

The separate fresh combined milestone at
`/Users/zeng/Lean4D-worktrees/integration/coord/milestones/L2-ACTUAL-RELATIVE-HALFHANDLE-COLLAPSE-20261021`
has successful terminal001 and Audit001 receipts, also matching current source/log/object bytes. Its audit covers **174 owned declarations in seven mathematical modules plus two acceptance aliases = 176**. Counts by mathematical module are 33, 22, 18, 44, 14, 15 and 28, respectively. The two terminal abbreviations add no mathematics. The combined scan includes six private and 33 internal/generated declarations. Both audit scopes pass the standard-three/safety gate; author28 and combined176 are distinct evidence. Only the terminal and combined audit were freshly compiled there, importing frozen dependency objects; this is not a whole-project rebuild. The reviewer did not repeat either audit.

## Disposition and limits

All 14 requested obligations are PASS; required MISSING list is empty. No proof repair or author-source change is requested. This report is ready for root's scoped integration decision after full commit binding.

No rounding, relative exchange, global pi0, DET, product, or completion of the original Freedman/Poincare theorem is claimed. The finite physical halfhandle packet is outside this review. The only files authored by this review are REPORT.md and REPORT.json in the exclusive peer scope.
