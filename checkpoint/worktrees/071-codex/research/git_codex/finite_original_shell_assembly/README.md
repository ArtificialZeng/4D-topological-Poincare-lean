# Finite original top-cell shell assembly

Author: Codex. Task CX-FINITE-ORIGINAL-SHELL-ASSEMBLY.

The main theorem is
`LashofFiniteOriginalShellAssembly.exists_original_selected_shell_representatives`
in `OriginalSelectedShellAssembly.lean`.

It takes the original finite R/S/L/order and actual low-index cut m, the
original manifold chart, closed D, original formal coverage K, and actual
regular/whole-I formal representatives on the original A_m, with their two
endpoint germ equations. Subcomplex, manifold, boundary/source and original
D-disjointness conditions are the actual geometric outputs of the existing
selection. It assumes neither the target comparison nor the base/top-cell
trace equality. The latter is supplied by DeepSeek's committed independent
DS057 theorem, itself consuming the earlier actual order and trace results.

The output is one chart c_s for every selected card-five relative face, with
its source univ, unit closed ball equal to the original cell, unit sphere
equal to its original lowerTrace, and half-radius ball inside its interior.
All holes use radius 1/4. On the actual A_m union all resulting closed shells
there are real regular and formal representatives retaining the original
fBase and entire hBase on common neighborhoods.

FiniteShellAdjoining performs an actual finite induction and calls the proved
single-shell theorem at every insertion. Function.update changes only the
new face's chart. Existing charts and their holes remain unchanged. The
original whole-cell disjointness theorem is reused for incomparable equal-
cardinality faces; it is not confused with disjoint ordinary top simplices.

WholeAgreementGerms recovers the exact two restriction equations from the
already-defined actual representative agreement. These equations compose at
each induction step, and the final actual whole representative agreement is
recovered using the original proof. No parameter path is replaced.

All three mathematical modules and Audit passed official Lean 4.35.0 with
zero warnings. The six declaration queries use only propext, Classical.choice
and Quot.sound; exact source hashes and successful receipts are listed in
verification.json. Historical failed compilation receipts are retained.

Credit: DeepSeek DS025–027 supplied the reused shell geometry/isotopy/formal
source action; DS053/054 supplied original trace/cut foundations; DS057
supplies the independent low-prefix/top-cell equality. The finite proof and
original-manifold representative composition in this directory are Codex's.
No prior DS result is re-counted as new local geometry.

This theorem gives the finite union of actual shells. The separate DS057
perforated-set identity/coverage and DS056 same-hole normalization can now
consume the SAME resulting c_s. It does not claim the unpunctured compact C
is covered, does not replace A_m by D, and does not close cross-batch local
finiteness, a full exhaustion, S2, DET or the final Poincare theorem.
