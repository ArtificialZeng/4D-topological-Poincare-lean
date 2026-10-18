# Independent semantic audit: ActualAttachmentHomotopyType

Result: **pass; no defect found and no source correction requested**. No Lean source was edited.

Frozen source: `formal435/Poincare4D/ActualAttachmentHomotopyType.lean`, SHA-256 `5c7e5311a22621c4c06d4db58eb2ffb0dfe5dd4bb73f322f3d49f32e9936825d`.

The entire module was read, together with the actual cylinder comparison and double-cylinder homotopy-equivalence construction it invokes. In particular, the comparison is an exactly marked homeomorphism of the genuine adjunction quotients. It transports the cylinder cell by the already constructed absorption homeomorphism, fixes the parent side, and agrees with the actual child marking on the free end. It does not assume homotopy invariance of an ordinary pushout.

`collarRescalingEquiv` is a self **homotopy equivalence**, whose forward map is the actual absorption homeomorphism composed with the mapping cylinder's original inclusion. It is not assumed or asserted to be the identity or a surjective original-inclusion homeomorphism. The direction of the `originalEquiv.symm` in its definition is correct.

`throughCylinder` composes the proved double-cylinder child equivalence with the actual marked comparison homeomorphism. Its forward formula is therefore exactly

```
throughCylinder b = actualChildInclusion (collarRescalingEquiv b).
```

The double-cylinder result used here derives its seam-fixed homotopy from the actual rectangular strictification. Its descended homotopy genuinely fixes the untouched child branch. The closed-embedding hypothesis concerns the given attaching map; this is supplied by the previously proved actual attaching-map embedding. No HEP, deformation, or ordinary-pushout invariance conclusion is introduced as a premise of the actual endpoint.

`candidate` first applies the inverse homotopy equivalence of the collar rescaling, then `throughCylinder`. Consequently its forward map is the actual inclusion composed with `a.toFun ∘ a.invFun`. The proof uses precisely `a.right_inv` to homotope this composite to the actual inclusion. It does not replace that composite by equality, and it does not confuse the two inverse-homotopy directions.

`childEquiv` then replaces the candidate forward map by the actual child inclusion using that established homotopy. Its inverse remains the candidate inverse. The new left inverse follows by postcomposing the homotopy `inclusion ~ candidate` with that inverse, then the candidate's left-inverse homotopy. The new right inverse follows by precomposing with the inverse, then the candidate's right-inverse homotopy. Thus the equivalence's forward map is literally the actual inclusion, as the definitional `childEquiv_apply` records.

Finally `coreCircleEquiv` composes the actual child's previously proved core-circle homotopy equivalence with this exact child-inclusion equivalence. Its forward formula is the actual child inclusion applied to the actual child core circle. This identifies the homotopy type of the actual compact two-piece attachment with the circle. It does not by itself establish an infinite Casson handle, an open four-manifold recognition, a relative framing, or the original Poincaré benchmark.

Independent verification directly elaborated the frozen source under Lean `4.35.0-rc3`, exit 0 and empty diagnostics. All nine public declarations were inspected for axioms: exit 0, only `propext`, `Classical.choice`, and `Quot.sound`, no `sorryAx`. The source plus eight relevant dependency hashes stayed unchanged. Exact commands, declaration list, hashes, and logs are in `research/actual_attachment_homotopy_type_semantic/`.
