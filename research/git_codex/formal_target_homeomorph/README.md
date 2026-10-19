# CX-FORMAL-TARGET-HOMEOMORPH

Author: Codex. Source: elementary target-homeomorphism invariance of the actual
Lashof formal-family/germ definitions already fixed in FormalSpatialGerms and
RegularDifferential. No new mathematical hypothesis or source/model rewrite
is used.

## Actual formal transport

For fixed E, original M and X ⊆ M, existing charted-space structures on M,Q,Q',
and an actual homeomorphism e : Q ≃ₜ Q', the compiled `targetRepresentative`
keeps the original open spatial domain and the entire original map.source.
Its base is e∘F.base and its physical tangent target is `(e×e)∘F.map.toFun`.
Continuity, section/projection equations and fibre injectivity are proved.
The original uniform spatial and whole-zero-section agreement witnesses
remain valid, so this descends to the literal original formal quotient.

`LashofFormalTargetHomeomorph.targetIso (E:=E) (M:=M) e X` is an actual
simplicial isomorphism
`formal (E:=E) M Q X ≅ formal (E:=E) M Q' X`.
Its inverse is target postcomposition by e.symm. Both inverse equalities and
parameter naturality are proved on original germs; restriction_targetIso
states the exact restriction square. The target types share one universe so
the simplicial objects lie in the same SSet category; all original concrete
application types are Type 0. No dimension, compactness, differentiability,
model equivalence or desired comparison hypothesis is used here.

## Actual differential at representative level

`target_differential_agrees` proves the original microbundle differential is
natural whenever a given regular family g on the SAME original domain has
point values `g.eval z = e (F.family.eval z)`. This is a direct evaluation
formula, not an assumed derivative/naturality premise. The proof intersects
the two independently generated actual differential sources and checks both
original physical-point evaluations there. It uses the already required
compact Hausdorff parameter and metrizable original source assumptions of
regularDifferential. The actual microbundle differential is not a smooth
Fréchet derivative.

The separately completed DS051 producer (DeepSeek proof commit
24a8b91e8e12d3fd25c3b1a7cd119d5f1c52f0f2) supplies the actual regular
target family/germ map and its point-value formula. RegularTargetSSet now
constructs the actual regular target simplicial isomorphism and restriction
square. TargetDifferential proves germ-level actual differential naturality
and the full simplicial square, with no further naturality premise:

```lean
differential (E := E) M Q X ≫
  (LashofFormalTargetHomeomorph.targetIso e X).hom =
  (LashofRegularTargetHomeomorph.targetIso e X).hom ≫
    differential (E := E) M Q' X
```

The same E, M, X, representative spatial domains and literal regular/formal
objects occur on both sides. This theorem consumes DS051; it does not
reimplement the regular producer.

## Consumer and boundaries

Root's chart_handle_comparison will combine this actual target transport,
the separately owned formal-model independence, and existing actual source
chart transport to apply the original index-one/two/three comparisons on an
original manifold chart. This packet does not duplicate model independence,
regular target representatives, source-chart geometry, or global iteration.
No global smoothing, DET, Casson standardness, or final Poincaré theorem is
claimed.

## Author evidence

Six mathematical modules and FormalAudit compiled using official Lean
4.35.0 with zero warnings/errors. All 20 public declarations use only
propext/Classical.choice/Quot.sound. Exact commands, source digests and final
logs are in formal-author-verification.json (first 15 statements) and
target-square-author-verification.json (final 5 statements). Existing producers were not
recompiled. Independent semantic review belongs to the assembled consumer
milestone. Temporary failed exploratory receipts remain locally retained.
