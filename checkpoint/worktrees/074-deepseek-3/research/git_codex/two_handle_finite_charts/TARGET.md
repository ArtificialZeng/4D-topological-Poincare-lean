# Actual index-two fixed factorization charts

Write scope: this new directory only. Existing proofs, caches, receipts, worktrees
and Git state remain read-only. The original theorem is not complete.

The source is exactly `LashofTwoHandleGeometry.Space = Plane × Plane`, with
`Plane = EuclideanSpace ℝ (Fin 2)` and the original `collar`:
`1/2 < ‖side‖ < 2`, `‖free‖ < 2`. Define the fixed physical window

```lean
def attachingWindow : Set Space :=
  {x | (3/4 : ℝ) ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 5/4 ∧ ‖x.2‖ ≤ 5/4}
```

Prove actual compactness, `attaching ⊆ attachingWindow`,
`attachingWindow ⊆ collar`, and nonemptiness. These are geometric conclusions,
not compact-window or domain-containment inputs.

The precise main producer is the specialization of the new generic theorem:

```lean
variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] [T2Space Q]

abbrev FixedChart (g : RegularFamily P collar Q) :=
  LashofGenericRegularAmbient.FixedChart g attachingWindow

theorem exists_finite_attaching_factorization_cover
    [T2Space P] [CompactSpace P] (g : RegularFamily P collar Q) :
    ∃ (s : Finset P) (c : s → FixedChart g),
      (∀ j, (c j).center = j.val) ∧
      (∀ p : P, ∃ j : s, p ∈ (c j).V)
```

Also produce a centered chart at each supplied original `p₀`. The existing
generic `FixedChart` retains actual parameter-open V, its literal center,
compact support in the same whole original collar, true collar homeomorphisms
R with joint forward/inverse continuity, identity at the center, both directions
fixed off support, and one actual Space-open L containing the entire physical
window and contained in collar. Its chart map is precisely the original fiber
`τ x = g.eval (center, x)`, is a local homeomorphism, and satisfies
`τ (R p x) = g.eval (p.val, x)` on L. No global injectivity, target chart,
factorization, cover, output homeomorphism or future germ/front is an input.
All these charts are chosen before every later spatial germ or parameter grid.
Arbitrary compact Hausdorff P, including the empty case, and arbitrary Hausdorff
Q are retained. Include a literal all-k inclusion-family witness on
`Cube k × unitInterval` with the original attaching germ and a nonempty window.

Direct consumer: later actual p2 incoming-face/finite assembly. This task does
not prove that assembly, general Lashof B, S2, Casson/DET or Poincaré.

Prerequisite identity: use only flat `LashofHandleContract` throughout. Reuse
the three frozen generic sources from the author submission identified by the
parent as commit `33825281c0a1451c7cc07a3e5f12e0c7bc0feda3`, under
`/Users/zeng/Lean4D-worktrees/auto-codex-3/research/git_codex/generic_regular_factorization/`.
They have an author fresh3/all37 gate and exact provenance locks, but are not
opposite-engineer accepted. Record that pending boundary explicitly. Reuse the
actual p2 `TwoHandleGeometry` object from the root nonauthor peer prefix
`research/git_codex/two_handle_geometry_peer/evidence/objects`, with its source,
peer freeze and object hash checked. That internal peer receipt does not assert
formal opposite-engineer acceptance of the whole p2 chain.

Verification: official Lean 4.35.0; fresh complete own source in an initially
empty object prefix, no own-target fallback. Native all-owned census includes
private/generated constants and rejects own axioms, unsafe/partial and
implemented-by replacements; only propext/Classical.choice/Quot.sound. Record
actual loader and selected source/object hashes before/after, reconfirm each
reused generic source/object against its frozen author gate. Old dependencies
are reused read-only, not freshly rebuilt or mathematically reaccepted here.
