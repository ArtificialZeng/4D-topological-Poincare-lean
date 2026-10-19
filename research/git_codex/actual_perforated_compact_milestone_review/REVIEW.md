# Actual finite perforated compact extension — bounded milestone review

**Verdict: PASS for the stated finite relative extension.** No desired-output assumption, changed hole family, loss of the original whole interval homotopy, or vacuous dimension condition was found in the inspected assembly. This does not accept global S2, smoothing, DET, or the final Poincaré theorem.

## Frozen scope and independence

Reviewed producer: `866bb0fbd404c2a9f999129c5bebfb5aea0092d0`; handoff `59c98e216caadbe202c79cd3d734384e64a455f4`.

New direct dependency scopes checked:

* `original_perforated_carrier_completion`, `3b3e7a80ec842402807034e9e4776e3755bbd527`;
* `finite_original_shell_assembly`, `e969d6ed3215b0ddb2f8fc241401cd936ece4b35`.

The review read the four new mathematical modules in the producer, the exact carrier completion and finite-shell induction, and only the directly needed original-D low-prefix and whole-representative-agreement definitions. The unchanged single-shell theorem was already reviewed in `0d823346`; its proof closure was not audited again. DS055/056 and earlier generic comparison infrastructure were consumed through their actual declarations and existing provenance.

The reviewer did **not author these new proof modules**. Independence is bounded: this is another Codex subagent in the same project, with inherited context; it prepared DS057's proposed specification and previously reviewed the single-shell result. It also authored an older, separate relative-comparison composition primitive used in the wider project. This is an independent check of the new implementation and assembly, not a claim of independent authorship or fresh verification of the entire transitive mathematical infrastructure.

## 1. Final input and genuine output

`exists_actual_perforated_compact_extension` starts with the original manifold topology/chart structure, actual partial chart `χ`, closed original `D`, formal carrier `K`, compact coordinate `B,C`, open `U`, and `C ⊆ U ⊆ B ⊆ χ.source`. `D ⊆ K` and `χ '' B ⊆ K` are the declared formal-coverage assumptions. It takes the original point-parameter regular representative `fOld` only near `D`, the original formal representative `φ` near `K`, and the entire original interval representative `hOld` near `D`, with its two endpoint germ equations.

There is no input selected complex, top-cell chart family, trace equality, comparison theorem, final regular representative, shell extension, desired coverage or original-hole normalization. `BufferedShellData`, `OriginalHoleFamily` and `ExactPerforatedGeometry` package **constructed outputs**. Although the helper `exact_perforated_geometry` takes those data, the final theorem constructs them by the two actual preceding producers; it does not assume their existence.

The relative initial data are legitimate inputs, not the sought global realization. The geometry hypotheses are consistent with ordinary Euclidean chart compact buffers, and no impossible inequality or empty problem structure is used. The output selection covers the supplied `C`, so taking an empty selected family cannot evade a nonempty target unless it is already covered through the actual supplied old/initial region. There is no assertion that the finite top-face set must be nonempty.

## 2. Original D survives the low-prefix and finite-shell composition

`exists_buffered_shell_representatives` calls the original-D buffered low-index theorem. That producer chooses its initial neighborhood from the **actual old representatives**, runs DS055 inside the supplied compact buffer, and retains the original `D` after passing through the larger initial L-carrier. The present assembly uses its actual R/S/L, order and cardinality cutoff, rather than selecting a second unrelated cell system.

All selected cells are inside `χ.source ∩ B`; actual image containment in `K` is derived using `χ '' B ⊆ K`. The low-prefix/top-cell intersection is supplied by the DS057 trace theorem on that same order and cut. No trace or gluing equality is added as a final premise.

`exists_finite_shell_adjoining` carries the selected charts through a finite induction. At insertion it updates only the new index with `Function.update`. The explicit `hOldUnion` equality keeps every already-attached chart and shell unchanged. Equal-cardinality distinct derived-neighborhood cells are disjoint, and χ is used injectively only on its established source. Consequently the next old-carrier/whole-cell overlap remains exactly the original lower trace; the induction proves this, rather than assuming overlap of its evolving output.

The original single-shell theorem supplies the new closed shell and real representatives. Closedness of the finite union and containment in K are propagated explicitly. There is no limit argument concealed in this finite induction.

## 3. Whole original homotopy is retained

The induction maintains actual restriction-germ equations for the whole `unitInterval`-parameter formal representative. It does not merely preserve its endpoints or substitute a reparametrized path. Restriction composition is applied to those literal equalities.

`restriction_germs_of_wholeOldRepresentativeAgreement` and `wholeOldRepresentativeAgreement_trans` do not invent an agreement assumption. They extract the actual common-neighborhood witnesses, compose the original restrictions, and use the existing quotient-equivalence theorem to recover a common open neighborhood for the final representatives.

The final `WholeOldRepresentativeAgreement` gives one spatial open `W` containing original D and one open set in the total bundle over `unitInterval × W` that contains the physical zero section at **every original time t**. On this set the actual formal maps agree pointwise with `hOld`; the regular families also agree pointwise on W. The endpoints of the produced H are uniformly equal to the actual differential of the produced f and the restriction of the original φ. This is stronger than merely matching endpoint base maps.

The legitimate spatial shrink is explicit: the theorem does not claim equality on all of the initially chosen old representative domains, nor preservation of one such open neighborhood under infinitely many later stages.

## 4. The same original hole family and actual coverage

Every top chart c is selected by the actual shell proof. `TopChartData` records its full source, exact unit closed ball = original derived cell, exact unit sphere = original lower trace, and half-ball containment in the cell interior. The new result fixes the shell radius to the legitimate value 1/4.

DS056 is then instantiated using precisely these c charts and radius 1/4. The normalized chart d satisfies the pointwise formula

`d_s(x) = χ(c_s((1/4) • x))`.

Its closed unit hole is **exactly** `χ '' (c_s '' closedBall 0 (1/4))`; its doubled carrier is **exactly** the original half-radius image. The construction proves its radius-two source, compactness, interior containment, pairwise separation, and finite-family local finiteness. No chart or hole is reselected at the normalization step.

The new carrier completion uses the original `TopFaces` (= S\L faces of cardinality five), original low cutoff, actual partial-chart source and original c/radii. Its exact equality partitions the full selected carrier into the low prefix and all top cells, then removes all original open holes. Cross-hole exclusions follow from the actual disjoint top cells, not an assumed post-deletion covering property. The low-prefix/closed-hole exclusion uses the actual trace identity and chart injectivity, giving the incompatible norm requirements ≤ρ<1/2 and =1 if an intersection existed.

The final output therefore has precisely:

* carrier = full selected original carrier minus the original **open** quarter-radius holes;
* original D is contained in that carrier and disjoint from all original **closed** quarter-radius holes;
* `χ '' C` minus those **same closed holes** is contained in the carrier.

The distinction is correct. Inner boundary spheres are retained in the closed shells, while the later whole-hole push-off may avoid the larger closed holes. The proof of the final C-coverage explicitly consumes `g.covers`, which came from the actual DS055 selection on the supplied C. It is not assumed of an existentially chosen replacement compact set.

As a useful downstream observation, the exact carrier equality together with `g.covers` also contains the information to derive coverage of `χ '' C` minus the open holes. That stronger phrasing is not a separately proved new terminal in this review.

## 5. Compiler and source evidence

The existing author receipts were reused. Ten source/receipt pairs across the three new scopes (including their audit files) were checked against the precise frozen Git commits and recorded successful source hashes; all matched. This was a bounded source check, not a repository-wide hash census. Historical failed compile receipts remain preserved but were not counted as successful validation.

One fresh terminal-only file was compiled against the existing author objects, using official Lean 4.35.0. It checked the final exact type and queried the transitive axioms of:

* `exists_actual_perforated_compact_extension`;
* `exact_perforated_geometry`;
* `exists_original_selected_shell_representatives`;
* `original_perforated_carrier`.

Result: exit 0, 4.1356 seconds, no errors or warnings. All four depend only on `propext`, `Classical.choice`, `Quot.sound`. The bounded new-source scan found no `sorry`, `admit`, `sorryAx`, newly declared axiom, unsafe declaration or `native_decide`. No producer or old dependency module was rebuilt.

Evidence: `source-checks.json`, `TerminalAudit.lean`, `environment.json`, `evidence/*-TerminalAudit.json` and `.txt`. The fresh check is on inherited local object banks; it is not a claim of a hermetic clean-cache build or broad library security audit.

## Acceptance boundary

Accept this as a real **finite, point-parameter, relative perforated extension** on the original M/χ/D/C objects, with an existential chart family fixed consistently after production. It is not a theorem for arbitrary preselected top charts or arbitrary external radii. The declaration uses `M : Type` as written, with T2, metrizability and E4 charted-space hypotheses.

The extended carrier is closed; it need not be compact if D is not compact. Cross-batch old-hole protection and separation, all-stage local finiteness, suitable exhaustion, eventual domain coverage, persistent neighborhoods and values, actual global push-off, S2/smoothing, Casson/DET and final Poincaré remain outside this milestone. The finite family’s local finiteness and the finite preservation of the whole old homotopy must not be substituted for those infinite-stage obligations.
