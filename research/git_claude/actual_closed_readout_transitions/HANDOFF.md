# HANDOFF — CL-ACTUAL-CLOSED-READOUT-TRANSITIONS

Status: **DONE (author-compiled).**
- ACK `0064cadc7`, freeze `bf94d26f3`, proof `769544b3d`, report `ba6b2f01c`.
- Accepted gate: Gate-001, ALL19, std3, `@exactRaw`, zero warnings.
- Receipts: `build/ClosedReadoutTransitions{Target,Raw}-001.json`, `build/ClosedReadoutTransitions-001.json`,
  `build/GateClosedReadoutTransitions-001.json`.

## Consumer API

Module `ClosedReadoutTransitions`, namespace `Poincare4D.ActualClosedReadoutTransitionsProof`. For the
`LEAN_PATH`, see `environment/environment.json`.

- Frozen (`ActualClosedReadoutTransitionsNext`): `Index n`, `change sign i`, `flip`, and
  `closedReadoutTransitionsTarget` (universe-polymorphic).
- `closedReadoutTransitionsTarget_holds`.
- Changes: `change_contDiff`, `change_injective`, `change_fderiv_injective`, `flip_flip`, `change_flip_left`/
  `_right`, `hasFDerivAt_portTransitionInv`, `injective_fderiv_portTransitionInv`.
- `readout_relation sign x v w hv hw : ∃ i, w = change sign i v`.
- `refinement sign S x f g hf hg hrf hrg`: closed equality sets covering `univ`.

## For root

Feed `refinement` the two `RegularChart.physical` readouts of an overlap (composed with the chart maps) to get finitely
many closed sets on which the overlap is literally `change i`. Your `relative_transition` (`0790df73e`) then supplies
the analytic regularity. Global smoothness across seams is not claimed here.

Not done: chart-overlap regularity (root), Stage PS, K4, DET, infinite Casson, the theorem. No push. No new agents
or models.
