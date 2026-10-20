# DS113 — compact-hole frontier lemmas

## Exact results

Context: `{X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]`.

```lean
theorem frontier_connectedComponentIn_subset_compl
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    frontier (connectedComponentIn U x) ⊆ Uᶜ
```

```lean
theorem component_frontier_meets_closed [ConnectedSpace X]
    {K : Set X} (hK : IsClosed K) (hKn : K.Nonempty)
    {x : X} (hx : x ∈ Kᶜ) :
    (frontier (connectedComponentIn Kᶜ x) ∩ K).Nonempty
```

```lean
theorem component_meets_outer_frontier [ConnectedSpace X]
    {K L : Set X} (hK : IsClosed K) (hKn : K.Nonempty)
    (hL : IsClosed L) (hKL : K ⊆ interior L)
    {x : X} (hx : x ∈ Kᶜ)
    (hnot : ¬ connectedComponentIn Kᶜ x ⊆ L) :
    (connectedComponentIn Kᶜ x ∩ frontier L).Nonempty
```

The third result is in the same connected context as the second, as stated in
the task ("with same context").  The `[ConnectedSpace X]` argument is
mathematically necessary: on the two-point discrete space
`X = {0, 1}`, take `K = {0}`, `L = {0}`, and `x = 1`.  Then `X` is locally
connected, `K` and `L` are closed, `K.Nonempty`, `K ⊆ interior L` because the
space is discrete, `x ∈ Kᶜ`, and `connectedComponentIn Kᶜ x = {1} ⊄ L`, but
`frontier L = ∅`, so the claimed intersection is empty.  The proof guide for
the third result explicitly chooses `z ∈ frontier C ∩ K` from the second
result, whose context includes `[ConnectedSpace X]`.  Root's connected
manifold context supplies this instance.

No compactness, relative compactness, supplied frontier witness, desired
disjointness, or group certificate is an input to any of the three results.

## Proof shape

1. `connectedComponentIn U x` is open in `X` because `U` is open and `X` is
   locally connected.  If `y ∈ frontier C ∩ U`, then the component of `y` in
   `U` is an open neighbourhood of `y`, hence meets `C`; equality of connected
   components in `U` gives `y ∈ C`.  Since `C` is open, `y ∈ interior C`,
   contradicting `y ∈ frontier C`.  Thus the frontier lies in `Uᶜ`.
2. `frontier C ⊆ K` follows from item 1 applied to the open set `Kᶜ`
   (`(Kᶜ)ᶜ = K`).  Also `C` is nonempty (`x ∈ C`) and `C ≠ univ` (any point of
   the nonempty `K` lies outside `C ⊆ Kᶜ`).  In the preconnected space `X`,
   `nonempty_frontier_iff` then gives a nonempty frontier, which must meet `K`.
3. Choose `z ∈ frontier C ∩ K`.  From item 2, `z ∈ closure C`, and
   `z ∈ K ⊆ interior L`, so the open set `interior L` meets `C`; hence
   `C ∩ interior L` is nonempty.  The hypothesis `¬ C ⊆ L` gives a point of
   `C ∩ Lᶜ`.  If `C` avoided `frontier L`, closedness of `L` would give
   `C ⊆ interior L ∪ Lᶜ`; the preconnected set `C` cannot meet both disjoint
   open sets `interior L` and `Lᶜ` (`IsPreconnected.subset_or_subset`).
   Therefore an actual point of `C ∩ frontier L` exists.

## Build and audit

- Primary mathematical build: `build/CompactHoleFrontier-003.json` /
  `build/CompactHoleFrontier-003.log`, EXIT 0, source SHA-256 stable
  before/after, environment SHA-256
  `2600368dce29ebd28294a183b2842ff0887fcefc891027e4fdfe633d9c5e2eb7`.
  The success log contains one unused-binder warning for `hx` in item 1; `hx`
  is required by the contract but is not needed by the proof (the statement is
  also true when `x ∉ U`, where the component is empty).
- Preserved failed receipts: `build/CompactHoleFrontier-001.json` / `.log`
  (invalid pair notation under `Disjoint` and a wrong named argument for
  `disjoint_compl_right`) and `build/CompactHoleFrontier-002.json` / `.log`
  (unknown constant `Set.eq_empty_iff_forall_not_mem`).
- First all-owned audit: `build/Audit-001.json` / `.log`, EXIT 0.  3 owned
  declarations, no private/generated extras, no unsafe/partial/implementedBy
  declarations, and dependency set exactly
  `#[propext, Classical.choice, Quot.sound]`.
- Lean: official `lean-4.35.0-darwin_aarch64`; environment SHA-256
  `2600368dce29ebd28294a183b2842ff0887fcefc891027e4fdfe633d9c5e2eb7`.

## Source hashes

- `CompactHoleFrontier.lean`:
  `b7a80f9e384fe79b574204070e3922447c52d3fce7057deb934dbaf99c24b38e`
- `Audit.lean`:
  `f828b56c546643118596e3f8d1e99419c2c40ee99d8d5e42eab04a11997ebfd9`

## Limits

These lemmas supply only the frontier facts listed above.  They do not identify
closed Morse tails with open complements: that regular-collar bridge remains
explicit future work.  They do not prove the compact-hull/finite-component
covering theorem, which root owns separately, do not perform the first
Freedman1982 p440–441 end improvement, and make no Poincare/DET/end-improvement
completion claim.
