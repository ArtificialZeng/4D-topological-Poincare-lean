# Independent finite kink-core tower review

Verdict: pass for actual finite compact singular-core stages and their actual
successor maps.

Reviewed source SHA256:
`d6940a7cbd8b7256038e2a63bb6e979767147c0025f4d4b4acca76c648bb35ec`.

`RawStage` stores only an actual topological space, compactness, Hausdorffness,
and an actual continuous closed embedding of the terminal core. It contains
no retraction, homotopy type, nullhomotopy, group-killing, or standardness field.
The initial stage is the actual selected singular disk image. Every successor
space is the actual adjunction quotient attaching another copy of that image
through its actual boundary to the actual marked circle in the previous
terminal copy. The new terminal is the actual child quotient map. Its closed
embedding and the quotient's Hausdorffness follow from the proved injective
attaching maps. Compactness is inherited from the actual compact quotient.

The generic gluing lemmas receive an actual parent retraction and an actual
parent homotopy fixing its terminal core. These are induction invariants,
not additional assumptions on the final actual recursive tower. The quotient
`collapse` map reduces the parent to its terminal core; `expand` reinserts that
core into the actual parent. Both respect the actual attaching relation by
the exact left-inverse identity on the terminal. The parent homotopy descends
through the actual quotient because the whole terminal is fixed, and joint
continuity uses the actual product quotient-map theorem.

`exists_next_retraction` concatenates that descended parent homotopy with the
proved actual two-core homotopy from `NextCoreRetraction`. Both pieces fix the
new child pointwise, including their common endpoint. Its retraction is an
actual composite of quotient maps and the already constructed two-core
retraction. `stage_retraction` then proves the invariant by genuine natural
number induction, starting from the identity and reflexive homotopy at stage
zero. The reference strong-deformation-retract and homotopy-equivalence
packages are assembled afterwards from those proved actual invariants.

The actual entire successor inclusion is nullhomotopic. The descended parent
homotopy identifies that inclusion with the composite through the previous
terminal core. The previously proved nullhomotopy of the entire old core in
the actual two-core attachment then makes this composite nullhomotopic.
Consequently `successor_kills_all_classes` kills every actual based
fundamental-group class under the actual induced map; it does not assume
that the displayed double-point loop generates the group or merely prescribe
an abstract group homomorphism.

Scope is correctly limited to these actual finite compact core spaces.
Neither the raw package nor the endpoint theorem turns a closed inclusion
into an open embedding. The module does not construct an open-embedding
`SeqSystem`, a thickened four-dimensional manifold tower, a framed attaching
pair, or a standard Casson handle. It therefore cannot by itself instantiate
an infinite open-manifold tower result which requires those further inputs.

The frozen source passed an independent direct Lean 4.35.0-rc3 check with
exit code zero and an empty diagnostic log. Independent checks of
`stage_retraction` and `successor_kills_all_classes` both reported only
`propext`, `Classical.choice`, and `Quot.sound`. All seven recorded source and
dependency hashes were unchanged across the audit. No source was edited.
Evidence: `research/finite_kink_core_tower_semantic/` and
`research/FiniteKinkCoreTowerSemanticAxiomAudit.lean`.
