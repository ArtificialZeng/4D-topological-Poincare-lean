# CX101-MODEL-ASSEMBLY

Owner: Codex; internal engineer supported_avoidance. Actual state: IN_PROGRESS, no completed proof commit. Mathematical source: Lashof pp.313–316, parameter subdivision and finite face assembly. Exclusive write scope: research/git_codex/finite_grid_handle_assembly/. Inputs: exact frozen finite fixed cover, subordinate grid, incoming extension and finite closed-family pasting; their acceptance and the old sample prerequisites remain separate. Completion requires the exact target below, real fresh Lean/all-owned audit, commit/handoff, opposite-engineer review and integration gate. No conditional replacement of the final target is allowed.

# Full model family extension by finite time-first grid assembly

Status: implementation target / NOT proved by this specification. No desired extension,
compatible grid, local-extension certificate or guessed regularity may be an input.
The only final input geometry is the actual original model collar and its common front germ.

```lean
theorem exists_model_family_extension
    (k : ℕ)
    (g : RegularFamily (Cube k × unitInterval) collar Euclidean4)
    (f : RegularFamily (Cube k) expanded Euclidean4)
    (A : Opens Euclidean4) (hXA : attaching ⊆ A)
    (hAE : A ≤ expanded) (hAC : A ≤ collar)
    (hfront : ∀ (p : Cube k) (x : A),
      f.eval (p,⟨x.val,hAE x.property⟩) =
        g.eval ((p,0),⟨x.val,hAC x.property⟩)) :
    ∃ (N : Opens Euclidean4) (_hMN : handleCore ⊆ N) (hNE : N ≤ expanded)
      (F : RegularFamily (Cube k × unitInterval) N Euclidean4),
      (∀ (p : Cube k) (x : N),
        F.eval ((p,0),x) = f.eval (p,⟨x.val,hNE x.property⟩)) ∧
      AgreeNear attaching F.eval g.eval
```

Actual planned proof, with fixed mesh before any stage:

1. Construct finite FixedChart data from SAME original g and attachingWindow.
   Construct a subordinate positive uniform grid with each complete closed cell
   assigned to one of those fixed parameter opens. No stage reselects either.
2. Derive a finite linear processing order from the actual Earlier strict-total
   properties. Use downward-closed finite-prefix induction, removing the maximal
   current cell. Its remaining indices are exactly ALL Earlier predecessors.
3. Maintain an actual current open D containing the whole core, D≤expanded, a
   genuine regular family on original front ∪ processed closed cells, its whole
   original front equality, and one common spatial attaching germ with original g.
4. The actual grid intersection/preimage theorem pulls that family to all lower
   incoming facets of the next cell. Apply FixedChartIncomingExtension using the
   already assigned fixed chart and the actual smaller D/germ.
5. Restrict the old family to the new N, transport the new family to the actual
   closed cell via its proved affine homeomorphism, and use real closed-parameter
   pair pasting. Whole incoming equality supplies the entire seam equality.
   Intersect the two finite spatial germ witnesses; preserve the original front.
6. At the full finite index set, actual grid coverage identifies the processed
   union with the whole parameter cube. Restore that parameter identity; retain
   the original f and original g in the final output above.

Current obligations: actual finite order/prefix algebra; same-source restrictions
and subtype transports; stage successor and final total-parameter restoration.
These must be proved in the new source(s), not packaged as terminal hypotheses.
Inputs currently available: actual grid2 peer, actual incoming-pair2 peer, fixed
chart incoming author1, model-window2 peer, finite closed-family pasting peer.
FiniteFixedFactorizationCover and SubordinateCubicalGrid final peer receipts are
being prepared separately; development reuse is not full dependency acceptance.
The old normalized sample/CX001 chain retains its explicitly provisional status.
This node is model-collar extension, not the final original-U spatial restoration,
full arbitrary-manifold B/S2, or Poincare.
