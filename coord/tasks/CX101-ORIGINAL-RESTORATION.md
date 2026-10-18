# CX101-ORIGINAL-RESTORATION

Owner: Codex; independent implementation scope: `research/git_codex/original_cubical_handle_restoration/` on agent/codex. Status: author-verified conditional reduction, pending commit and independent review. Literature: Lashof Aarhus1970 pp.312–317, original-germ compression and physical-source restoration. Dependencies: exact frozen FlatCollarGermTransport chain; model-family input is an explicit mathematical premise, not an axiom or an accepted result.

Exact theorem statement:

```lean
theorem cubicalIndexOneHandle_of_modelFamilyExtension
    (hmodel : ∀ (k : ℕ)
      (g : RegularFamily (Cube k × unitInterval) collar Euclidean4)
      (f : RegularFamily (Cube k) expanded Euclidean4)
      (A : TopologicalSpace.Opens Euclidean4) (_hXA : attaching ⊆ A)
      (hAE : A ≤ expanded) (hAC : A ≤ collar),
      (∀ (p : Cube k) (x : A),
        f.eval (p,⟨x.val,hAE x.property⟩) =
          g.eval ((p,0),⟨x.val,hAC x.property⟩)) →
      ∃ (N : TopologicalSpace.Opens Euclidean4) (_hMN : handleCore ⊆ N)
        (hNE : N ≤ expanded)
        (F : RegularFamily (Cube k × unitInterval) N Euclidean4),
        (∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
          f.eval (p,⟨x.val,hNE x.property⟩)) ∧
        AgreeNear attaching F.eval g.eval) :
    CubicalIndexOneHandleInput
```

Completion criteria: preserve the exact original CubicalIndexOneHandleInput definition and the same original f/g; actual whole source/front restoration; official native fresh/all-owned standard-three-axiom/safety check; independent semantic review. The frozen author fresh1/all1 has passed; this contract does not replace an independent gate.

Proof Commit SHA: pending. Lean source SHA256: `bbdb413d750aec89bbb253cd840cf57569baec713a1514c370476836b6f4dc0a`.

Next step: independent review and exact binding of the separately implemented model-family theorem. No full CX101/B/S2/Poincare claim follows from this conditional theorem alone. Task allocations and acceptance remain distinct.
