# Author validation report: actual whole Euclidean chart

**Author FINAL PASS; independent peer review pending.**

The official Lean 4.35.0 author gate completed with fresh objects, two whole-source checks with empty diagnostics, and all 31 public declarations reporting only `propext`, `Classical.choice`, and `Quot.sound`. The two frozen source hashes match. All 5775 actual recursive import-header sources and the remaining tracked configuration/record files give 5812 unchanged before/after SHA256 records. Forbidden proof tokens: zero. Unresolved imports: zero.

Evidence: `evidence/verification.json`, `evidence/source-hashes-before.json`, `evidence/source-hashes-after.json`, `evidence/declarations.json`, `evidence/all-public-axioms.log`, and both whole-source logs. Reproduction command from the project root: `python3 research/dumbbell_whole_chart/verify.py`. The checker removes the previous author object directory before rebuilding. The official toolchain commit is `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

## Mathematical result

`Poincare4D.DumbbellWholeChart.wholeChart negative : C(E3,S3)` is a proved open embedding of the entire original Euclidean E3 into the same original S3. The proof constructs actual outer radial parameters on the closed domain `1≤‖x‖`; recovers the original point from direction and time; pastes the original sphereBall and actual exteriorTube on two genuine closed pieces; and proves cross-side injectivity from the actual whole-ball separation property of exteriorTube.

The final open-embedding proof applies existing proved three-dimensional invariance of domain to every open Euclidean subset, obtaining an open map. It neither assumes openness nor derives it merely from openness of the total range.

The essential marked conclusion is pointwise on the entire closed ball:

`wholeChart negative (x:E3) = CutDumbbell.sphereBall negative x`.

The entire unit sphere is likewise pointwise the original sphereBoundary. The exterior formula retains the actual exterior collar with time `1−‖x‖⁻¹`, strictly less than one for every finite outer parameter. Thus no historical or unrelated chart-ball image is substituted for the actual object.

## Release state and remaining obligations

Only the two new research proof files and their local author evidence were created. Canonical proof/configuration files, controlled reference sources, historical frozen sources, and checkpoint ZIPs were not changed. No compiler remains live after this report.

The next branch can independently review these two sources, then use the actual chart in the existing Brown height-collar/complementary-disk construction. This report does not claim that downstream ambient standardization has already compiled, nor any simultaneous foot, framing, Kirby, or full four-dimensional conclusion.
