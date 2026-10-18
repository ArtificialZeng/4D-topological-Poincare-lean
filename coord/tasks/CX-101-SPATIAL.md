# CX-101-SPATIAL — Actual common-germ compression and restoration

- Owner: Codex (root and internal geometry implementation).
- Status: AUTHOR_VERIFIED; independent Claude peer review pending.
- Proof commit: pending the following source commit; the separate handoff binds its actual SHA.
- Write scope: `research/git_codex/collar_germ_compression/`, this task contract and task-specific evidence/handoff.
- Source: Lashof, Aarhus 1970, printed pp.312–315, the reduction from a neighborhood of the attaching set to the model collar. The explicit radial formula below is this project's implementation of that source-coordinate reduction, not a verbatim theorem in the paper.
- Prerequisites: accepted canonical `LashofHandleContract` definitions; reference `DifferentialGeometry.Topology.ClosedBall.RadialCompression`; pinned Mathlib. No provisional CX-001/TwoStage/Seam/initial-patch/time-pasting import.
- Consumer: CX-101 arbitrary germ to normalized sample step, followed by parameter-local regular factorization.

## Exact outputs

```lean
theorem exists_collar_compression
    (V : TopologicalSpace.Opens Euclidean4) (hV : attaching ⊆ V) :
    ∃ e : Euclidean4 ≃ₜ Euclidean4,
      e '' handleCore = handleCore ∧
      (∀ x ∈ attaching, e x = x) ∧
      MapsTo e (expanded : Set Euclidean4) expanded ∧
      MapsTo e (collar : Set Euclidean4) V
```

Namespace: `LashofCollarCompression`.

```lean
theorem exists_straightened_front (k : ℕ)
    (U : TopologicalSpace.Opens Euclidean4)
    (f : RegularFamily (Cube k) expanded Euclidean4)
    (g : RegularFamily (Cube k × unitInterval) U Euclidean4)
    (hfg : AgreeNear attaching f.eval (g.along (front k))) :
    ∃ e : Euclidean4 ≃ₜ Euclidean4,
      e '' handleCore = handleCore ∧
      (∀ x ∈ attaching, e x = x) ∧
      ∃ hE : MapsTo e expanded expanded,
      ∃ hU : MapsTo e collar U,
      ∀ (p : Cube k) (x : collar),
        (pullOpen e expanded expanded hE f).eval
          (p,⟨x.val,collar_subset_expanded x.property⟩) =
        (pullOpen e collar U hU g).eval ((p,0),x)
```

Namespace: `LashofCollarGermTransport`. `pullOpen` is an actual regular-family producer proved via open embeddings of total parameter spaces.

```lean
theorem restore_handle_extension (k : ℕ)
    (U : TopologicalSpace.Opens Euclidean4)
    (f : RegularFamily (Cube k) expanded Euclidean4)
    (g : RegularFamily (Cube k × unitInterval) U Euclidean4)
    (e : Euclidean4 ≃ₜ Euclidean4)
    (hcore : e '' handleCore = handleCore)
    (hfix : ∀ x ∈ attaching, e x = x)
    (hE : MapsTo e expanded expanded) (hU : MapsTo e collar U)
    (N : TopologicalSpace.Opens Euclidean4)
    (hcoreN : handleCore ⊆ N) (hNE : N ≤ expanded)
    (F : RegularFamily (Cube k × unitInterval) N Euclidean4)
    (hfront : ∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
      (pullOpen e expanded expanded hE f).eval (p,⟨x.val,hNE x.property⟩))
    (hgerm : AgreeNear attaching F.eval (pullOpen e collar U hU g).eval) :
    ∃ (V : TopologicalSpace.Opens Euclidean4) (_ : handleCore ⊆ V)
      (hVE : V ≤ expanded) (H : RegularFamily (Cube k × unitInterval) V Euclidean4),
      (∀ (p : Cube k) (x : V), H.eval ((p,0),x) =
        f.eval (p,⟨x.val,hVE x.property⟩)) ∧ AgreeNear attaching H.eval g.eval
```

## Acceptance and next obligation

The producer must have arbitrary open V containing the whole attaching set, preserve the entire core setwise, fix attaching pointwise, and fit the entire fixed collar into V. It must not assume an arbitrarily thin germ contains a preselected thick collar. The front transport must be exact for original f/g and all parameters; restoration must recover the full original front and an actual common germ on an open source containing the original core.

The positive-parameter homeomorphisms are built from reference radial stretches. The zero-parameter map is a continuous degeneration used only for the compact tube argument, never claimed to be a homeomorphism. This gives the required positive parameter in every attaching neighborhood.

Actual official Lean 4.35.0 author gate: fresh three complete source files, exit0, no diagnostics, all55 owned declarations (including private/generated) pass native collectAxioms and safety checks, only propext/Classical.choice/Quot.sound. Receipt: `coord/milestones/CX-101-SPATIAL/20261018T035556Z/verification.json`. Imported canonical/reference caches are read-only and reused; this scoped author check does not rebuild or independently re-certify every imported object. Claude semantic/fresh review is still required. No L1 accepted milestone is claimed yet.

Nonvacuity: V=collar with canonical attaching_subset_collar is an actual admissible input; the identity regular family supplies the original f/g example. No codimension inequality or nonexistent object is hidden in the statement.

Remaining: actual local parameter factorization on a fixed compact collar, compatibility on incoming parameter faces, finite parameter subdivision/assembly, and unaccepted prior CX-001 prerequisite receipts. This does not prove CubicalIndexOneHandleInput, Lashof B, smoothing S2, Casson standardness, DET or Poincare. See `research/git_codex/cubical_germ_bridge_review/NOTES.md` for the precise next consumer.
