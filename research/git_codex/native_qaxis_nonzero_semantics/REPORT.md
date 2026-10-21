# Independent bounded semantic review: same actual S on the whole q-ball axis

Verdict: **PASS — SAME ACTUAL CANONICAL S NONZERO ON THE WHOLE q-BALL AXIS**. No concrete semantic defect was found in either new geometry lemma or the final axis proof. The successful new-owned kernel gate has completed and was reused.

The accepted result is exactly the axis branch: every original q-coordinate y satisfying `morseNorm 5 y ^ 2 < 3*epsilon` and `posPart (D.chart q hq).hk y=0` has actual `k.field (chi_q y) != 0`, with k the existing literal canonical assembly on the same C/D/F/g. This includes zero and both sign choices. It is not by itself a whole-q-ball or whole-strip combination theorem, and does not prove escape, Good, a product, cancellation, Whitney/DET or the original Freedman theorem. These remain **OPEN / NOT_COMPLETE** within this review. Human expert review: **NOT_REVIEWED**.

## Bounded source and statement review

The reviewer did not author these sources. I read in full the three new sources `NativeQAxisNonzeroTarget.lean` (38 lines), `NativeQAxisGeometry.lean` (108 lines), and `NativeQAxisNonzero.lean` (249 lines), together with their actual audit source, successful receipts/log and exact printed target/example types. Reference comparison was restricted to `CancelField.lean:1789–1877` and `1940–1960`, the axis part of the q-ball proof and its outside-tube cases. Only the exact relevant signatures of original level transport and the pure-model scalar/plateau/axis lemmas were additionally checked.

The previously reviewed actual CP1/CP2 q transport and [p-ball projection helper](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_pball_nonzero_semantics/REPORT.md) are reused, without repeating their proofs or audits. The earlier [outside-balls result](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_cancel_outside_semantics/REPORT.md) is a complementary milestone, not an assumed conclusion in this proof.

The terminal target retains the original native manifold/T2 context, actual D/F, smooth g, hp/hq, positive epsilon, quantitative radius inequalities, critical-value gap and previously produced canonical full constants C. Its only new pointwise restriction is the intended axis condition `posPart y=0`. There is no chart-stay, sign-transport, capture, orbit, coefficient or desired nonzero certificate in the final input type. No new field definition is introduced.

No Lean process, old proof rebuild/re-audit, whole-tree review, hash census, Git/state operation or UI operation was performed. Only this scope's REPORT and RESULT files were written.

## Actual closed-segment orientation transport

`orientation_projection_iff` (Geometry29–75) is a real sign theorem on the **actual** flow, not an assumed orientation correspondence. Let `T=g x-c2`. It uses the actual inverse-chart coordinate curve `gamma(s)=chi_q.symm(F.flow s x)` on the complete unordered closed interval `uIcc 0 T`, with continuity supplied by the actual chart-flow derivative theorem on that segment.

For every time s in that segment, the original regular-domain level formula gives `g(F.flow s x)=g x-s`. Since both original endpoint levels `g x` and c2 are strictly below g q, the entire segment's level is strictly below g q, for either time sign. If signed uq vanished, nonzero sigma would force uq=0. The actual q-index-1 Morse normal form would then have no negative squared contribution and give height at least g q, contradicting the strict bound. All chart inverse/normal-form evaluations are justified by the actual rm-ball stay and original rm<=R/R' domain facts.

The signed uq curve is continuous and nowhere zero on the closed interval. The intermediate value theorem therefore proves positivity at time 0 iff positivity at time T. Expanding original F.pi and native coordinates gives exactly the stated original-coordinate/projected-coordinate sign equivalence. The proof handles negative T, positive T and T=0; there is no one-sign time shortcut.

The generic lemma's hstay and regular-domain premises are honest local prerequisites. In the final theorem they are **derived internally**, not retained as successful inputs: `stay_of_band` (Nonzero92–95) calls the existing raw original CP1 core using the actual gamma/nu/eta formulas, original ball/radius hypotheses and actual band membership. `horient` (96–101) also obtains regular-domain membership and both strict below-q endpoint bounds from actual canonical/DS184 facts. Its chart inverse at x is the original y by the actual source-domain identity.

## Actual p-endpoint capture and disjointness

`q_level_ge_axis_end` (Geometry79–106) constructs the original p-axis endpoint `z=rhoB*B.axis`, whose original p-chart height is `g p+rhoB^2/2`. Its actual projection is the same selected `chi_q u0`, using the existing actual axis theorem based on the same B.entry.

If the q point has that same actual projection, original F.add and F.flow_injective identify it with the actual flow of the p endpoint at time `g(chi_p z)-g(chi_q y)`. Under the hypothetical violation of the desired lower level bound this time is positive. The actual index-zero forward-flow ray then expresses the q point as `chi_p(l*z)` with `0<l<=1`; rhoB<rm_p keeps that coordinate in the original p-chart image. The point is already in the original q-chart image because y<rm_q. Original D.disjoint gives the contradiction. Capture is a proved consequence of the actual orbit and positive time, not a supplied desired capture property.

For the canonical radius, `rhoB^2=2*gamma+eta/2`. Thus the lemma supplies exactly `lo2=g p+gamma+eta/4 <= g x`, which is the lower-height prerequisite of `psi_q_add_plateau`. The weaker non-strict bound proved is sufficient; no unproved strict version is consumed.

## Completing the same-field axis formula

The main proof internally derives the DS184 gamma/nu/eta and regular-band relations, positive/ordered actual q annuli, and actual mprime bound. It retains the original q chart index in `ModelField.modelField (D.chart q hq).k`. Canonical lo/hi equations identify the actual middle oriented tube with B.orientedTube; no branch changes its sign or window.

Inside that tube (Nonzero134–206), actual sign transport gives sigma*uq(y)>0. The existing actual CP2 positive-scaling theorem gives zeta=0 from the original axis condition; the actual transverse zero-set theorem yields actual Z=0 and hence its q-frame derivative zero. The literal middle beta and q-axis beta equal 1. The imported already-reviewed zero-zeta projection helper identifies the actual projection with the same selected arm, allowing the new p-endpoint capture lemma to prove lo2<=g x.

The exact q annulus square identities and actual Morse level `g x=g q-uq(y)^2/2` then give `psi_q=1-middlePsi`. Sigma=+/-1 and positive signed uq give `sigma*uq(y)=morseNorm(y)`. Applying the actual uq functional to a hypothetical zero of the full local formula, multiplying by sigma, and using sigma^2=1 yields the scalar expression

`theta*norm(y)*(2*(1-middlePsi)-1) - mprime*(1-middlePsi) = 0`.

This contradicts the existing `axis_ineq_q`, with positive theta*norm, its internally derived upper bound by mprime, and the actual cutoff range. The sign of the model negative coordinate, q perturbation and middle reversal matches the reference axis proof. No actual transverse-field vector is replaced by an unrelated model vector.

Outside the oriented tube (207–239), the pure q-axis model lemma handles either sigma*uq<=0 or psi_q=1. The remaining case has positive signed uq and psi_q!=1, hence uq^2>uA^2 and the actual upper band bound. If the lower band bound holds, the internally derived CP1 segment proves actual tube membership at its projection endpoint, and the sign theorem supplies its actual orientation, contradicting the branch assumption. Otherwise the canonical lower-level inequality gives uq^2>=uB^2, so psi_q=0, the q perturbation vanishes and the actual model uq component is nonzero. These cases include every axis point, including y=0, without adding a nonzero-y premise.

Finally (240–247), the existing same-field `k.pullback_field_q_of_sq_lt` identifies the actual derivative of **that same k.field** with the local formula just proved nonzero. A hypothetical zero of actual k.field maps to zero under this linear derivative and contradicts formula nonzero. This is the valid implication from pullback nonzero to original-vector nonzero; it assumes no derivative injectivity or desired ambient nonzero.

The dependency direction has no cycle: original CP1/CP2 and actual axis/projection suppliers feed the new geometry; those new geometry conclusions feed the axis local-formula proof; the existing same-field pullback yields actual field nonzero. The final theorem has no extra hstay/capture/orientation or successful-field premise.

## Reused completed kernel evidence

Official Lean 4.35.0 target001, Geometry001 and Nonzero004 receipts are actual exit0. Current target, both new main sources and audit source match their selected successful saved snapshots and recorded source identities:

- target: `dcc48b3e38f48c1c5cfa29993f980d52da4415f673b4d961ed52b53647f2057b`;
- geometry: `d6ad980a79c92b8830cce60b890480cce9f39b90726931a2abf9aa527d998663`;
- axis proof: `782d3be8b3aba7faae9be3b736c99323da82aba222fed2867dcce318b200c6d1`;
- audit: `6329fef31e8c3c5a9cbe7d02365dfb21a05aa94f52ef9a8c43bebed1aad93fd6`.

The existing `AuditQAxisNonzero-001` actually exits0 after 188.167 seconds. Its actual code and log check all **7+3+3=13** declarations in the three new mathematical modules, including private/generated declarations, plus **2** separately named exact-example declarations. Every checked declaration has transitive axioms only `propext`, `Classical.choice`, `Quot.sound` and no owned axiom/unsafe/partial/implementedBy flag. The exact example explicitly states the same actual k.field and whole-axis conclusion under the original inputs; its full type and axiom list are printed.

The preserved unused-T2 and unreachable/unused scalar-conversion tactic lints are cosmetic. They do not add an assumption, admission or proof hole. No new compiler run or old-bank census was performed for this semantic review.

**PASS is limited to the whole q-ball axis branch of actual S. Full-ball/full-strip assembly and all escape/Good/product/cancellation/topological claims require their separate proofs.**
