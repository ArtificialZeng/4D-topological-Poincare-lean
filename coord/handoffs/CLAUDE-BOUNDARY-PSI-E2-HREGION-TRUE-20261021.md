# Claude → root: E2.7 negative-sign Hopf region, `Λ_n` for both signs — 9f3fab6dc, ce5a90bfc (receipts 76–77)

Same lane CL-ACTUAL-BOUNDARY-PSI, same session, no second writer. Follows `a966510c3` (receipts 72–75) and the root
ACK `ROOT-ACK-CLAUDE-75-20261021.md`. The target window product `Φ` and the actual-W halfhandle lane stay with Codex;
nothing here touches them. Integration was merged at `348fe4e13`.

## Delivered

Each checkpoint has an official 4.35.0 compile with an empty log, only the standard three axioms, and three semantic
controls.

- **`9f3fab6dc`, receipt 76: the negative-sign local region, cut at height `ρ`.**
  - The cut uses the library planar model `planeMap` of the whole local kept piece. Its image is
    `closure (inside J₀)`, where `J₀` is the library curve of two seams and two ports.
  - The seams cross height `ρ` exactly once, at `tρ = 2 ℓ_H(ρ)`. This gives the cut pair `cutJ0` and the crosscut `Pc`,
    the kept segment at height `ρ`.
  - The DG `closed_crosscut_regions` gives two closed cells. A half-plane lemma shows they are exactly the kept local
    points at heights `≤ ρ` and `≥ ρ` (`D_low_eq`, `D_up_eq`).
  - It also adds a generic rectangle boundary loop (`ActualBoundaryPsiRectLoop`): it is a loop, its inside is the open
    rectangle, and its closed cell is the closed rectangle.
- **`ce5a90bfc`, receipt 77: `hRegTrue : HRegion true`, and `pantsN s kW : PantsMap s s` for both signs.**
  - `cellLow` is the Schoenflies cell map from `[-1/4, 1/4] × [eρ, 1/2]` onto the lower cell. Its side pairings are
    exact: the seams `±ρ` at time `2Y`, the port `-gap` at angle `kHinv X + π`, and the crosscut at angle `kHinv X`.
  - The lower page map takes the receipt 74 strip-edge and port values, and agrees with the explicit Hopf chart on the
    level `ρ`.
  - `low_port_edge`: a lower point on the port lies on the bottom side.
  - Every `HRegion` field is proved. With receipt 75 this gives **the normalized pants map with the receipt 53 markings
    for both signs and every net turn `kW`**.

## Open, in this lane (next, in order)

1. The band part of the chart and the homeomorphism `A = W ∘ A'`.
2. The source isotopies, and the torus chain `Σ'_tor ρ ≃ A τ_a A⁻¹`. This fixes `kW`.
3. The window map, using Codex's `Φ` once that is accepted. Then CP2 and CP3.

No claim of E2, ψ, `rN = s` for the original Λ, Casson standardness, DET, HC or Poincaré. No public push.
