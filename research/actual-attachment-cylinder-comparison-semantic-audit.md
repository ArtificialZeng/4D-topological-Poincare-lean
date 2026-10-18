# Independent audit: actual attachment / child mapping-cylinder comparison

Frozen source: `formal435/Poincare4D/ActualAttachmentCylinderComparison.lean`, SHA-256 `693939a12688c9a00d71fc22ef79533358eb9765d5f6572b93a5db5f63ffd95e`. No source edits.

Result: **pass within the stated geometric comparison scope**. No repair recommendation.

The generic `markedAdjunctionHomeomorph` transports the cell component of an actual adjunction along an actual homeomorphism whose attaching marking agrees pointwise. Its proof uses the reference quotient homeomorphism induced by the sum of that cell homeomorphism and the identity of the lower component. The exact marking equality makes the two generating quotient relations correspond. This is topological quotient transport, not an invocation of homotopy-pushout invariance.

The concrete `freeEnd` is the actual child's mapping-cylinder product at time 1, with its genuine continuous map. `CylinderNext` attaches that end to the actual parent's actual protected attaching map. The concrete comparison uses the already proved actual child-collar absorption homeomorphism, whose free-end value is exactly the child's original outer marking. Thus its target is precisely the actual `ActualPlumbingAttachment.Next`, rather than an abstract object with a desired comparison field.

`comparison_parent` fixes the entire parent component pointwise. `comparison_child` correctly maps an arbitrary mapping-cylinder point through the actual absorption before the child inclusion. It does not falsely say that every original child point is fixed by absorption: the child collar is resized. `comparison_free_end` preserves the required attaching marking exactly. Parent / child plumbing signs remain independent throughout.

The endpoint is an actual homeomorphism between these two concrete attachment models under the parent and the marked free end. This module does not prove that replacing an attaching map by a homotopic map preserves an ordinary pushout, that the resulting double cylinder is homotopy equivalent to the child, or any manifold recognition / framing / Casson-handle standardness statement. Those require separate proofs.

Independent verification: a fresh direct-source Lean check and eight key axiom queries succeeded with zero warnings; only `propext`, `Classical.choice`, and `Quot.sound` occur. The target and seven relevant dependency-source hashes were unchanged. Evidence: `research/actual_attachment_cylinder_comparison_semantic/{Axioms.lean,kernel.log,axioms.log,verification.json}`. These checks use the preserved rc3 environment; the official stable 4.35.0 project migration/build is a separate verification gate.
