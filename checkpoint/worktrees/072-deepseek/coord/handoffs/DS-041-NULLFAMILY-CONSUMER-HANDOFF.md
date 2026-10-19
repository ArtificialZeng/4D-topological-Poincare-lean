# DS-041 COMPLETE — compact-carrier null-family consumer

**Scope**: `research/git_deepseek/DS-041-nullfamily-consumer/CompactNullFamilyConsumer.lean`,
namespace `Poincare4D.BingShrinking`, using the packet's `environment.json`, `compile.py` and
`objects/`.  Claude's `NullFamily`/`LargeFiberValues` and DS-040's producer are **used read-only and
never redefined or edited**.

## Result — actual compiler success

Official receipt (`build/CompactNullFamilyConsumer-001.json`):

- **exit_code: 0**, **seconds: 2.41**, source SHA256 begins `7c35dee0b0b556d0`
- only a deprecation warning (`Set.mem_setOf_eq`), no error

Terminal axiom queries (same environment):

```
'Poincare4D.BingShrinking.nullFamily_iff_finite_large_diam_of_compact'
  depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4D.BingShrinking.NullFamily.image_of_continuousOn_compact'
  depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4D.BingShrinking.largeFiberValues_finite_of_nullFamily_of_continuousOn_compact'
  depends on axioms: [propext, Classical.choice, Quot.sound]
```

All three contract targets are proved with the exact hypotheses and conclusions of the packet:

1. `nullFamily_iff_finite_large_diam_of_compact` — the ε/2-slack equivalence between the two-point
   `NullFamily` and the diameter-threshold finiteness, with boundedness from the compact carrier
   (`hK.isBounded.subset (hdK i)`).
2. `NullFamily.image_of_continuousOn_compact` — **consumes**
   `FreedmanCompactNullImage.finite_large_diam_image_of_compact` (DS-040) rather than recopying its
   proof, with the image carrier `hK.image_of_continuousOn hf`.
3. `largeFiberValues_finite_of_nullFamily_of_continuousOn_compact` — applies the existing
   `largeFiberValues_finite_of_nullFamily` to the image family with the identity as the intervening
   map (`uniformContinuous_id`), retaining the original `hfib`/`hnt` via `simpa`; no
   `UniformContinuous` of the original full space remains in the terminal.

## Assumptions preserved

Empty and singleton members remain allowed; the index type is arbitrary; `Z` carries no
topology/metric; no assumed fibration, no assumed `LargeFiberValues` finiteness, no repository audit,
no subagents, no Claude/DS040 edits.  This consumer alone does **not** construct α₂ or prove Freedman
Theorem 8.1, and no global-nullity claim for merely proper maps is made.

Compiles used: 7 (each 2–3 s), measured window 07:24:11Z → 07:25:08Z.
