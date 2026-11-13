# LEAD-CX-TRIAD-R5, continuation (lead: Claude, 2026-11-13): corrected decision D2'

Your obstruction is correct and accepted by the lead (`SideCutTransport.side_empty`, `product_compression_not_side_fixed`): the
regular-cut realizations compress the product into `{height ≤ cuts 0}` with `cuts 0 < 1`, so no transport can fix a side that reaches
height 1. The lead's decision D2 ("the transports fix the side pointwise") was wrong. It is REPLACED by:

D2'. The side face is preserved SETWISE, with its horizontal coordinate fixed: with the side product `σ : side ≃ₜ ∂₀ × [0,1]`
(compatible with both end faces), every regular-cut realization and every transport maps side points to side points and commutes with
`Prod.fst ∘ σ` (it may rescale the height on the side, e.g. by the same compression as on the product). The LOWER face stays fixed
pointwise (as in R4). Handles still attach in the interior of the upper face of their stage, away from the side. Everything else of D1–D3
of the original brief stands (same scope, boundaries, items 1–5; prefix `TriadR5`; output cap 8 KB).

Do now: update `PLAN.md` (field diff with D2'), add a compiled sanity lemma showing your obstruction's hypothesis "pointwise side fixation"
is absent and that the vertical product compression `id × rescale` satisfies D2' on `P × [0,1]`, then items 2–5 of the original brief:
freeze `TriadContractR5Target.lean`, the honest product instance with nonempty side, the R4 adapter, audit, report, handoff.
Final message: status per item, official exit codes, `HANDOFF.md` path.
