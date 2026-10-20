# DS121 closed proper component meets actual frontier

DeepSeek proved the requested literal topological lemma in
`Poincare4D.ClosedComponentFrontier`:

```lean
theorem closed_component_meets_frontier {S : Set X} (hS : IsClosed S)
    (hproper : S ≠ Set.univ) {x : S} (hlocal : IsOpen (connectedComponent x)) :
    ((connectedComponentIn S (x : X)) ∩ frontier S).Nonempty
```

The `#check` in `source/Audit.lean` confirms the exact binder order and type:
`IsClosed S → S ≠ Set.univ → ∀ {x : ↑S}, IsOpen (connectedComponent x) →
(connectedComponentIn S ↑x ∩ frontier S).Nonempty`. The only import is
`Mathlib.Topology.Connected.LocallyConnected`; there is no extra frontier
witness, ambient-open-component, local-connectedness, compactness, or
finiteness premise.

## Proof route

Write `C = connectedComponentIn S x`. By contraposition, assume `C` misses
`frontier S`. Since `C ⊆ S`, `C ⊆ interior S` follows from
`self_sdiff_frontier` (`S \ frontier S = interior S`). Intrinsic openness
`hlocal` gives, via `isOpen_induced_iff`, an ambient open `V` with
`Subtype.val ⁻¹' V = connectedComponent x`; hence `C = S ∩ V`, and the
interior inclusion makes `C = V ∩ interior S` ambient open. Closedness of `C`
is `hS.isClosedMap_subtype_val` applied to the closed intrinsic component
`isClosed_connectedComponent`. Thus `C` is a nonempty ambient clopen set
(`x ∈ C`), so `IsClopen.eq_univ` forces `C = univ`; then `C ⊆ S` gives
`S = univ`, contradicting `hproper`. The proof uses the suggested verified
API route and does not reprove DS119/120, collar, or density results.

## Build and audit receipts

- Primary mathematics receipt: `build/ClosedComponentFrontier-002.json`,
  exit code `0`, source SHA-256
  `15404119d5ab90223854b492223e98e49d2fc77ff2d34cb7f11d4d72aeab8c07`,
  stable before/after, olean SHA-256
  `3a9dcd51703d48b299f7070b3a19c45ed5c9059e3ee9078cddb3072f64f38a93`,
  empty warnings/errors log (`e3b0c442...`, the empty SHA-256).
- The first math attempt (`ClosedComponentFrontier-001`) failed at one
  identifier (`Set.image_preimage_val` is not the exported namespace); the
  corrected public name `Subtype.image_preimage_val` compiled on attempt 002.
  Both receipts/logs are retained in `files` for audit transparency; the
  primary successful receipt is 002 and it is source-bound to the final
  source hash above.
- All-owned transitive axiom audit: `build/Audit-001.json`, exit code `0`.
  One owned declaration, `closed_component_meets_frontier`, depends only on
  `[propext, Classical.choice, Quot.sound]`; no owned axiom, `sorry`/`admit`,
  unsafe, partial, or `implementedBy` declaration was found.

## Scope, nonvacuity, and next step

Only `research/git_deepseek/DS-121-closed-component-frontier/` was written.
No dependency rebuild or download was performed (the tested DS116
`environment.json` is copied with only this task's own `objects` directory
prepended). No root mathematical source or other task/source directory was
edited. No Git commit was made; Git remains for the guarded host. No parallel
or model subprocess was run.

The lemma is nonvacuous, e.g. for a closed ray in `ℝ` whose intrinsic
components can be open in the ray; the component at the boundary point meets
the ambient frontier. The formal source does not formalize that example.

Next step: the root consumer instantiates this lemma with the original closed
tail set `S`, an intrinsic open component `connectedComponent x`, and the
DS119/120 actual-frontier facts. This closes the closed-tail component/frontier
carrier lemma only; it is not a handle exchange, Whitney/DET, proper product,
or original Poincare theorem.
