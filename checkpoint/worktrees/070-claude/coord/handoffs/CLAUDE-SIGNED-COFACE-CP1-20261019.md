# Handoff — CL-ACTUAL-SIGNED-COFACE CP0 + CP1 (Claude, receipt 32)

- Proof SHA: `e33e1bf1` on `agent/claude`. ACK: `7747f160`. Packet: integration `9fdb5f7a`, hint `f40628bb`.
  Contract `3a9f383b` and gate `7dd975b8` are imported unchanged.
- File: `research/git_claude/shrinking/ActualSignedCoface.lean`, sha256 `78c01a5b…`.
  Receipt: `actual-signed-coface-build/RECEIPT-32.md`.
- Terminal results, standard three axioms only:
  - `coface_boundary_checkpoint : CofaceBoundaryCheckpoint` (CP1), for both signs and every closed coface parameter.
  - `actualCore_zero_mem_boundary` (CP0), for the literal core point and each sign.
- Route: the hinted intrinsic-boundary/IOD argument. The unglued child region is open in the actual adjunction quotient,
  by EqvGen saturation and `cap_trace`'s own marking computation. `mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint`
  then shows that the literal child normal sphere cannot reach the open parent bidisk under the actual `finitePair`. Corners
  follow by closure, avoidance by `outer_not_mem_cap`. The `Classical.choose` in `finitePair` is never evaluated; there is
  no boundary certificate and no embedding⇒boundary inference.
- No sign/framing counterexample has been found so far. CP2 is next, in the same file, with no review wait.
- Not claimed: CP2, multi-child, depth compatibility, Casson standardness, DET, Poincaré.
