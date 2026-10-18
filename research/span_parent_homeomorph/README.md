# Parent homeomorphisms preserve the actual span

`SpanParentHomeomorph.homeomorph i f e` constructs
`Span i f ≃ₜ Span i (e.comp f)` for an actual homeomorphism e of the parent.
The literal sum representative is mapped by identity on MappingCylinder i
and e on the parent; `Homeomorph.Quot.congr` descends that actual sum
homeomorphism through the actual adjunction relations. The relation proof
uses only e's injectivity. Both directions have exact formulas on the whole
mapping cylinder, parent, and original B-child points.

This is the final transport needed after the two actual finite-kink parent
SDRs reduce the parent to its graph image: its already proved pinched-interval
homeomorphism can be substituted for e. This source alone does not implement
those preceding replacements, arbitrary parent homotopy equivalence, or the
Poincare endpoint.

Author root compiled the complete source under official Lean 4.35.0 with
zero diagnostics and checked all 7 public declarations: standard three
axioms only, no forbidden token or unresolved import, 4097 actual header
sources and 4130 total hashes unchanged. Evidence and frozen source hashes
are in `evidence/verification.json` and `source-freeze.json`. Independent
review is recorded separately in `research/span_parent_homeomorph_peer_review/`.
