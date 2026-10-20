# Compile and axiom receipt 55 — the two straightened holes have opposite reflections (E1.3c, orientation part)

- Same task. Builds on receipt 54 (`0f4dbdbe3`). It uses library local degree only.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiOrient.lean`, 454 lines, sha256
  `4c9f6c7e5d194e75a43e9b7b2a25343fb213cd9c8525e681d15dd2931302445e`. Namespace `Poincare4D.PlanarOrient`.
- Built with `compile-small2.sh` (receipt 54 overlay). Official Lean 4.35.0: exit 0, empty log (`compile-psi-e1i.txt`).
- Owned audit (`AuditOrient.lean.txt`): `AUDIT-ORIENT owned declarations=59 nonstandard=0` (`audit-psi-e1i.txt`).
- Controls (`ControlPsi-e1i.lean.txt`, `control-psi-e1i.txt`; exit 1). Both fail semantically:
  1. The normal reflection claimed orientation preserving. It leaves `1 = 0` in `ZMod 2`.
  2. The polar straightening claimed to read the angle with the opposite sign. It leaves `mk s h = mk (-s) h` with
     `s ≠ 0`.

## Proved

Coordinates: the library product chart `euclideanProductChart 0`, with line coordinate `sC` and normal coordinate `hC`.
Its own orientation never enters, because only relative parities are compared.

- `parity_refl₀`, `parity_reflAt`: the reflection `(s,h) ↦ (s, a - h)` has parity one. This uses the library
  half-space reversal lemma.
- `polar`: the polar straightening of a round boundary.
  - `continuousOn_polar` and `injOn_polar`: it is continuous and injective on the slit-plane domain.
  - `polar_round`: `polar (r(1+h)•L(e^{i(φ₀+μs)})) = mk s h` for `|μ s| < π` and `h > -1`.
- **`parity_chart_eq_parity_polar`** (one hole). Let `G` be a compactly supported plane homeomorphism and `κ` a chart.
  Suppose `G ∘ κ` sends the line onto the round boundary along the circle path, the upper half plane outside it and
  the lower half plane inside it. Then `κ` has the parity of `polar` at the image point.
  - Ingredients: the library boundary-trace theorem with trace `id`, compact-support degree one, composition,
    translation and congruence.
- **`reflections_ne`** (two holes). Suppose hole A is charted by hole B's chart reflected through a height, both
  satisfy the one-hole hypotheses with the same circle path, and hole B's chart is injective on a connected open set.
  Then the two boundary reflections satisfy `LA ≠ LB`.
  - Each `L` is the identity or the reflection (receipt 54), so exactly one is the reflection, and ONE gauge bit
    `rN` absorbs both.

## Not claimed

- The concrete instantiation: the compression-model interface, the arch-top ribbon charts `γ(1/2 + s, ∓(ρ + h))` and
  their local side facts, and the pants map `Λ`.
- Everything after it (E1.4, E2, ψ).
