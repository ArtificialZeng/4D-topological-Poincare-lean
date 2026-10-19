# The `NEXT-CANDIDATE.md` edge is delivered by DS-026

`coord/dispatch/deepseek-top-cell-shell/NEXT-CANDIDATE.md` proposed the **relative ambient isotopy**
as the next nonduplicate edge after DS-025, with the exact original-input terminal (a single chart `c`,
a family `Ht`, joint forward/inverse continuity, identity at zero, all-time same-cell preservation,
endpoint shell inclusion, one common compact support inside the cell interior, one common whole-trace
identity neighbourhood) and the route

1. select the DS025 witness and conjugate its target restriction through the chart;
2. use `DSTopCellShell.exists_shell_radius` for the radius `b`;
3. apply `Homeomorph.alexander_trick` on the model map and restrict to `unitInterval`;
4. apply the **family** compact-support extension through `j = ↑c`;
5. inherit the endpoint shell inclusion and the doubled hole from the DS025 witness.

That is exactly what `research/git_deepseek/DS-026-top-cell-isotopy/` delivers:

* `TopCellIsotopy.lean` — the construction and the seven conjuncts;
* `Contract.lean` — the terminal at the packet's official contract type
  `LashofTopCellShellIsotopyContract.TopCellShellIsotopyContract E`, proved as
  `topCellShellIsotopy`;
* receipts `DS-026-CONTRACT` (1), `DS-026-PROOF` (11), `DS-026-MODEL` (2), all standard three axioms,
  no sorry, and a self-contained rebuild from the committed sources;
* integration `155b733d` records `DS-026-DESKTOP: HANDED_OFF`.

Two differences from the proposal, both harmless and recorded for the reviewer:

* I built the model map `e` **explicitly** (the same three-stretch compression as DS-025) instead of
  extracting it from the DS025 `H` by chart conjugation; the model isotopy therefore satisfies
  `Ht 1 = c (e.symm y)` on the chart image, and the endpoint shell inclusion is proved directly from
  the compression properties (the same ones DS-025 uses).
* The endpoint is the **same geometric move**, not required to be literally the DS-025 `H` term; the
  contract only requires the endpoint shell inclusion and the common support/trace data, which are
  proved.

With this, the **geometric line** proposed in `NEXT-CANDIDATE.md` is complete: DS-025 supplies the
static shell move and DS-026 the relative source isotopy.  The remaining consumer (pulling an original
formal datum along `Ht` and comparing it in `FiniteHandleConsumer.md §5`) is the **formal** side that
the root owns; this note does not claim it, S2, B, DET or the original theorem.
