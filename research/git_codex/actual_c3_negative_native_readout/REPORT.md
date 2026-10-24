# Original negative C3 native readout

Exact target freeze `4e09c31da`. Author Codex desktop, scope only this directory.

`Poincare4D.ActualC3NegativeNativeReadout.negativeNativeTarget_holds` and `negativeNative_exact_consumer` have precisely the frozen target, with no remaining formula/smoothness input. For every original tree and level-two vertex of sign true, one member of the original parent atlas and one fixed translation read the original truncated C3 map on the nonempty open rectangle `(1/16,3/16) × (31/256,33/256)`.

The proof actually uses Claude's `negativeCornerTarget_holds` (93279dcb0). At each rectangle point it obtains the original patch, proves its normal coordinate is below 1/8, identifies the left-port disk chart, and proves the original track avoids the low spine. This is the negative adaptation of Claude's positive actual atlas argument (2c259e34e), not a new ambient space. The first bound is the actual disk-point bound; the second is proved separately on both true formula branches. The same original truncC3Map and actual fMap survive to the conclusion.

Four final official source-bound receipts, zero warnings. Audit all-owned19/private0/generated5, std3, closure82240, no unsafe/custom axioms; 5 inherited core implementedBy declarations, none owned. One earlier Core receipt had only deprecated-name warnings, preserved and corrected before the final build. No repeated whole-library build or independent milestone acceptance claimed.

Mathematical provenance: the chosen producer implements the finite-stage geometry used on Freedman 1982 pp.385/388; this formula is verified from the project's original definitions, not presented as a quotation from the paper.

OPEN: negative corner image regularization, time-boundary/source seam compatibility, global immersion, generic finite incidence, prescribed framed embedded Whitney disks, DET, infinite Casson standardness/controlled shrinking, unconditional actual handle cancellation and same-W proper product. Full original theorem unproved. No conclusion that the negative corner is smooth or that a source reparameterization alone repairs it.
