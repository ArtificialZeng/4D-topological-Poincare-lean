# Collar germ compression — author handoff

The actual worktree source `CollarGermCompression.lean` proves
`LashofCollarCompression.exists_collar_compression`:

```lean
(V : TopologicalSpace.Opens Poincare4D.Euclidean4)
(hV : LashofHandleContract.attaching ⊆ V) :
∃ e : Poincare4D.Euclidean4 ≃ₜ Poincare4D.Euclidean4,
  e '' LashofHandleContract.handleCore = LashofHandleContract.handleCore ∧
  (∀ x ∈ LashofHandleContract.attaching, e x = x) ∧
  Set.MapsTo e (LashofHandleContract.expanded : Set Poincare4D.Euclidean4)
    LashofHandleContract.expanded ∧
  Set.MapsTo e (LashofHandleContract.collar : Set Poincare4D.Euclidean4) V
```

The source splits actual Euclidean4 into the distinguished real coordinate and
its Euclidean three-dimensional transverse factor. For a positive parameter c,
the axial homeomorphism is `2/(1+c)` times the existing
`radialStretchHomeomorph (1/2) c`; the transverse homeomorphism is the existing
`radialStretchHomeomorph 1 c`. Both are actual global homeomorphisms. The former
fixes ±1 and preserves the interval [-1,1] setwise; the latter fixes the whole
closed transverse unit ball. Thus their product preserves the entire core and
fixes attaching pointwise. For c≤1 it maps the expanded open source into itself.

The same formula is continuous also at c=0, where it ceases to be a homeomorphism
but maps the compact closed collar box
`{x | 1/2≤|x 0| ∧ |x 0|≤2 ∧ ‖transverse x‖≤2}` into attaching. The actual
`generalized_tube_lemma` produces one sufficiently small positive c taking
this entire closed box into V. Consequently the whole original open collar,
not merely a smaller germ or the sample D₂, maps into V.

Official Lean4.35.0: a fresh empty target-object compilation returned exit0 with
zero diagnostics. Native `collectAxioms` checked every owned declaration:
40 total, 1 public, 31 private and
39 internal-detail declarations (the latter categories may overlap).
All are safe/nonpartial, have no implemented-by replacement, and use only
`propext`, `Classical.choice`, `Quot.sound`. The actual target loader path is
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/collar_germ_compression/development/fresh-objects/CollarGermCompression.olean`. No target source or object fallback
was used; source SHA is `8a77455f55d94137437752cc8ac0e0c12885d4e7ac07077a1514bed144295655` and stayed fixed during the gate.

Exactly the two imports are canonical LashofHandleContract and reference
RadialCompression. Their actual selected source/object hashes are recorded in
verification.json. The full 6380-module actual loader list
is recorded, but old dependency caches were not rebuilt or independently
re-reviewed here. These are author mechanics, not nonauthor peer acceptance.
No Git commit was made and no file outside the authorized source/development
scope was modified by this task. Prior intermediate failed compiler attempts
were mechanical namespace/coercion/elaboration errors; the final proof contains
no sorry or new axiom.

This discharges the spatial germ-thickening producer. It does not alone prove
CX-101, the normalized factorization on a parameter neighborhood, or parameter
assembly of the full handle contract. Root owns the separate source-transport
consumer and independent acceptance.
