# GPL finite branch capture in a common native chart

Author-compiled on base `feb9b85eb19fef0b4e4d5eba2d828a2dc220cd3d`.
The qualification and integration decision belong to the lead.

- `Poincare4D.GPL.Global.commonCapture_holds` takes the original `Problem D S T`
  and a movable incidence in its two actual windows. It supplies one original
  atlas slot, `η > 0`, and the closed radius-`2η` ball in the stored metric.
  The ball lies in `P.region \ P.fixedSet`, the anchor source and every
  selected original chart source. In each window the selected indices are
  exactly the original pieces whose interiors meet the centre fibre. Every
  window preimage of the ball lies in a selected original interior and its
  restriction `(window ∩ piece.compactSet) ∩ preimage(ball)`.
- The proof removes the compact image of the complement of those interiors
  in each window before choosing the ball. It also imposes `2η < P.buffer`.
  Separation at the centre then places all ball preimages in the original
  windows. This makes each restriction the intersection of the original
  compact piece with a closed preimage, even for a source with no Hausdorff
  assumption. The extension construction works for empty restrictions as well.
- Each restriction is an actual `Piece D S` or `Piece D T` with its original
  source centre and the common target slot. Its parameter open set contains
  the literal compact parameter image and lies in the old source-chart target.
  Its global smooth extension agrees there with the literal native composed
  chart read. The proof pulls the old-to-common transition domain back by the
  old extension and uses `transition_smooth_at` and `extend_near_compact`.
- `Poincare4D.GPL.Global.captureEndpoint_holds` takes a proposed actual common
  endpoint `y = M.into (g b)` inside the open radius-`η` ball and a stored
  metric displacement to `M.into (f a)` below `min (P.buffer / 2) η`.
  It proves both original window memberships and produces indices in the
  same capture families with both original coordinate reads. The triangle
  inequality puts the old endpoint in the outer ball.

The original inputs and suppliers are pinned in
`environment/ORIGINAL-BINDINGS.json`. The source, object and author receipt
hashes match the round-15 integration, the worker commit and this base. The
AcceptGPLGlobalParts files match the lead's gate commit `40e2a3afdf`.

Official Lean 4.35.0 builds used the 240 s wall guard, `-M 8192` and 8,000,000
heartbeats. The successful source-bound receipts are
`GPLCommonCaptureStatements-002`, `GPLCommonCapture-001` and
`GPLCommonCaptureAudit-001` under `build/`. The audit checked both exact
target types, supplier modules and proof uses, and the safety and axiom
closure of all 57 owned declarations (47,607 declarations reached). Both
roots use exactly `propext`, `Classical.choice` and `Quot.sound`.

The proved leaf supplies the local finite families to the GPL route.
Simultaneous Sard choice, a moving output, global transversality and the
original 4D topological Poincaré theorem remain open.

Git staging was blocked by the sandbox at the linked worktree's
`index.lock`. The source, build receipts and objects are present in this
scope as an uncommitted handoff.
