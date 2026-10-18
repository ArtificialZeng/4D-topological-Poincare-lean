# Independent semantic audit: AttachingMarkHomotopy

Result: **pass, no correction requested**, no author-source edits.

Frozen source: `formal435/Poincare4D/AttachingMarkHomotopy.lean`, SHA-256 `a91b9fbf610dcdb9c0af64de4350890e5bf9bd336b29d461bdd40c136cff6010`.

The projection from the actual outer solid torus uses the actual radius-3 sphere/circle homeomorphism; its section uses the actual zero normal. `normalContraction` is the explicit full normal-disk homotopy `(z,w) ↦ (z,t*w)`, with the closed-disk bound and joint continuity proved. Its direction is section-after-projection to identity. The reverse composite is exactly the circle identity. Thus `projectionHomotopyEquiv` is a genuine equivalence of the whole solid torus with its circle.

`attachMap_sectionCircle` uses the exact, previously proved protected-tube central-mark formula; it identifies the entire section composite with the actual periodic generator circle, without replacing the protected mark by another map. Composing the full normal-disk homotopy gives `attachingMap_homotopic`. The already proved center-circle equivalence then supplies the inverse and the two inverse homotopies for `attachingHomotopyEquiv`. Its forward map is explicitly reset to the actual `attachMapContinuous`, with the inverse homotopies transported using that proved homotopy. The final application theorem is definitionally the actual protected attaching map.

No homotopy-equivalence or generation input is assumed. This module proves the attaching leg is an equivalence onto the whole parent homotopy type. It does **not** infer a homotopy pushout theorem or the child-inclusion equivalence for the ordinary adjunction; the collar/gluing comparison remains separate work. No relative framing is claimed.

Fresh complete-source Lean `4.35.0-rc3` elaboration exited 0 with an empty diagnostic log. All eight public declarations were independently queried for axioms: only `propext`, `Classical.choice`, and `Quot.sound` occur. Source and three relevant dependency hashes were unchanged. Full evidence is in `research/attaching_mark_homotopy_semantic/`.
