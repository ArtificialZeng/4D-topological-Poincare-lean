# CX-CLAUDE-W11 geometric 2/3 cancellation — checkpoint 1 report

- **Lane.** Claude proof engineer, contract `a6aadae1e` plus `CONTINUE.md` (`69531f001`). Worktree `claude-q`, branch
  `agent/claude-q`; this scope only.
- **Mathematical source.** Freedman 1982 §10, p. 451: "Since the Morse cancellation lemma proceeds in the topological
  category each (Zᵢ; ∂⁻Zᵢ, ∂⁺Zᵢ) is a topological product". This uses the standard geometrically cancelling handle-pair
  model.
- **Category.** TOP. The 3-handles are attached by the topological isotopy ι, so smooth handle cancellation does not
  apply directly.

## Proved now (checkpoint 1)

**`Poincare4D.Geometric23Cancellation.domeAbsorptionTarget_holds`.** For every base space `B` and every continuous
`φ : B → ℝ` with `φ ≥ 0`, the literal fibrewise rescaling `domeAbsorption` is a homeomorphism
`{(z,t) | -1 ≤ t ≤ φ z} ≃ₜ B × [-1,0]`. It:
- preserves the base coordinate (rel vertical side);
- fixes the lower face `t = -1` pointwise;
- is the identity wherever `φ z = 0`;
- sends the top graph `t = φ z` onto the top face `t = 0`.

It is the final absorption step of the cancellation lemma. The base is arbitrary, so it applies verbatim over an actual
lower face.

## Receipts

| step | result |
|---|---|
| Target001 | exit 0; frozen at `011cec7f8`, `TARGET_FREEZE.sha256` |
| Main001 | exit 1, kept: a denominator non-vanishing goal stated in Pi form |
| Main002 | exit 0, empty log apart from `#print axioms`; std3 |
| GateG23C-001 | exit 0: owned 24 + target 23 = COUNT 47, std3 only, no owned axiom/unsafe/partial/implementedBy, exact example |

## Exact missing realization map (actual on-W API is insufficient)

The actual on-W realization is the recursive adjunction realization:
- `codex/research/git_codex/actual_finite_common_critical_attachments/CommonCrossingProducer.lean:20`, `CommonCrossing`:
  `homeo : scales.cut.adjunction ≃ₜ SublevelSpace g (c + scales.b/4)`, with `scales.cut.cells/face/allCellMap`,
  `lowerCopy/cellCopy`, `deep` and the end traces;
- iterated in `codex/research/git_codex/actual_protected_finite_critical_attachments/ProtectedFiniteSequence.lean:40`
  (`ProtectedFiniteData.stages`, `homeomorph : model ≃ₜ SublevelSpace g b`).

It realizes cells and their attaching faces only. For a 2-crossing at `c₂` and a 3-crossing at `c₃ > c₂` it does NOT
provide:
- **M1.** Embeddings of the 2-cell's belt sphere and the 3-cell's attaching sphere into one common regular level
  `g⁻¹(m)`, `c₂ < m < c₃`, compatible with the stage `homeo`s.
- **M2.** A chart at their common point exhibiting ONE standard transverse point (`ℝ²×0` against `0×ℝ²` in `ℝ⁴`),
  with the two spheres meeting nowhere else.
- **M3 (the realization transfer).** A homeomorphism of the union of the two thick cells with a collar of the lower
  cut, rel lower cut and vertical side (end traces), onto the standard cancelling-pair model.

Under M2, M3 is the genuine geometric content of W11: the push of the attaching sphere to a single meridian disk of
the 2-handle. It is OPEN, and no chart or product certificate is assumed for it.

## Next producer (model geometry, OPEN)

- **Statement.** An explicit standard cancelling-pair model on an actual base. The slab together with a model 2-handle
  (a chart from D²×D³ with attaching region S¹×D³) and a model 3-handle (a chart from D³×D² with attaching region S²×D²,
  meeting the belt sphere in exactly one transverse point) equals `domeRegion φstd` for an explicit continuous,
  compactly supported `φstd ≥ 0`.
- **Combination.** With `domeAbsorption`, this gives the model product. M3 then transfers it to the actual block.

## Consumer edge

The chain from this checkpoint to the endpoint:
1. `domeAbsorption` (+ model geometry + M3).
2. The per-block product chart `Bᵢ ≃ₜ Cᵢ`.
3. `codex-4/research/git_codex/compact_block_stage_gluing` `CompactBlockCharts.chart` (Codex4, ALL63).
4. `CompatibleExhaustionHomeomorphs`.
5. CL-Q-CORE `sameWBareProductOfExhaustionTarget_holds` (`10df0444e`).
6. The product binder of `poincare_of_actual_bare_proper_product`.

## Not claimed

W11 itself, any actual-W cancellation, Whitney/DET, the proper product or the original theorem. Human review is
NOT_REVIEWED.
