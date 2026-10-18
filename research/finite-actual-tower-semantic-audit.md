# FiniteActualTower generic collared pushout: independent audit

PASS for frozen SHA256 `95cba65393667968cae6211b64e224ad29562c77ba3f2e71eb8f66a9d8d189cd`. No source edits. The file remains research material outside the frozen 133-module source collection.

The hypotheses are an actual compact attaching space A, a Hausdorff child B, an actual continuous product collar c:A×I→B with embedding, exact zero section i, and open strip image, together with an actual homotopy equivalence e:A≃ₕX whose forward map is closed embedded. Neither absorption nor a cofibration nor the desired pushout equivalence is supplied as an input.

`exists_absorption` actually calls the collar attachment homeomorphism at epsilon=delta=1 and a=1/4. Its product formula at cylinder time 1 gives collar time 0, hence the actual free end maps exactly to i. The marked transport therefore gives a genuine homeomorphism from the double-cylinder model to the ordinary adjunction. The `DoubleCylinderHomotopyEquiv.childEquiv` input is the actual e and its closed embedding; its homotopy is already proved relative to the attached seam.

The first equivalence has forward map childMap composed with a genuine self homotopy equivalence alpha of B (absorption after original cylinder inclusion). The proof does not silently erase alpha: it precomposes by alpha inverse and uses alpha.right_inv to prove the resulting forward map homotopic to literal childMap. It then explicitly replaces the forward map along that homotopy and constructs both inverse homotopies. Thus `childEquiv_apply` really is the exact ordinary adjunction child inclusion.

This is a generic ordinary-adjunction equivalence under the displayed actual collar hypotheses. It does not itself construct a finite tower, prove manifold or collar invariants for successive stages, or establish an infinite Casson-handle result. No unrestricted pushout invariance theorem is assumed.

Fresh direct-source official Lean 4.35.0 checking exited 0 with an empty log. Eleven fresh-source axiom queries cover marked transport, actual absorption, comparison, rescaling, forward-map identity, the homotopic correction, and the exact final child equivalence. They exited 0 with no warnings and only the standard axioms `propext`, `Classical.choice`, `Quot.sound`. The source and five dependency hashes stayed unchanged. Evidence: `research/finite_actual_tower_semantic/verification.json`, `kernel.log`, `axioms.log`, and `FreshAxiomAudit.lean`.
