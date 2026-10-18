# Independent review: actual cut-parent ball and folding quotient

**FINAL PASS.** Reviewed by `geometry_replacement`; no author source, canonical source, reference source, or configuration was changed.

The reviewed source is `research/cut_parent_ball/CutParentBall.lean`, SHA256 `45621655de78aaa4ca6554a192a8f107014f7c51fab8279d83a0cd186a0ac948`. Its 17 public declarations were read in full. The final migration changed only the two imports to `Poincare4D.CutParentCross` and `Poincare4D.CutGeneratorTube`; the proof body is byte-for-byte identical to the previously read 17-declaration body. The independent check uses the completed canonical 440 dependencies and a newly compiled local object, without importing an author-built `CutParentBall` object.

## Semantic findings

- `homeomorph` composes the actual cut-parent-to-extended-cross homeomorphism with the proved closed-cross radial homeomorphism. The target is the closed unit ball in actual Euclidean four-space. The inequalities required for the fixed normal radius and long radius 1 are proved by arithmetic; there is no ball-model hypothesis.
- Both `ballCocore` maps and the entire `ballTube` map use this same homeomorphism. Their closed embeddings, disjoint co-core images, full normal-disk endpoint equations, and complete tube/co-core range intersections follow by genuine injectivity and the previously proved actual cut-space formulas. The proof never treats the noninjective fold as injective.
- `ballFold` is the original fold after the inverse of that same ball homeomorphism. It is a continuous actual quotient map. The two complete co-core products fold to the same original co-core with their entire three-dimensional parameters unchanged. The entire tube folds to the original tube at the exact positive circle parameter `3/4 + t`; there is no hidden reparametrization.
- `ballFold_eq_iff` transports both directions of the complete original fold fiber theorem. Its only unequal fibers are the two different co-core copies of the same complete `Cocore` parameter; it does not discard either normal or interval coordinates.

No mathematical defect or repair request was found.

## Independent formal gate

The official Lean 4.35.0 toolchain compiled the whole final source to this review's fresh `objects/CutParentBall.olean` with exit 0 and an empty diagnostic log. The independent all-public scanner includes abbreviations and permits leading indentation; it found and queried all 17 public declarations. Every query passed, and the only observed axioms were `propext`, `Classical.choice`, and `Quot.sound`.

The complete actual import-header closure contains 5039 source files. Including configuration and review provenance, all 5077 tracked hashes remained unchanged across the check. The final author freeze matched exactly; forbidden proof tokens and unresolved imports were both absent. Hidden package directories are excluded from source lookup.

Machine-readable evidence is `evidence/verification.json`; the exact queries are `evidence/AxiomAudit.lean`. Source hashes before and after, complete commands, empty source log, axiom log, selected search paths, and fresh object hashes are retained in the evidence directory. The preread checkpoint and final semantic-read hashes are preserved separately.

## Scope

This proves the actual cut-open one-kink parent is a closed Euclidean four-ball and records the same homeomorphism's transported markings and actual folding quotient. It does **not** prove standard placement or local flatness of the marked co-core/tube configuration, an independent drilled-slice or one-handle marked comparison, a preferred longitude, Kirby zero framing, or a Casson-handle standardness theorem. In particular, this source alone does not establish that the transported co-core and tube images lie in the Euclidean boundary sphere. Those remain separate geometric obligations.
