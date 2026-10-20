# Actual level-isotopy extension across an original regular slab

Task CX-ACTUAL-LEVEL-ISOTOPY-SLAB-EXTENSION. Author: Codex
`/root/native_spatial_field_peer`. Scope is TOP, on the original capped W.

## Exact bounded result

`exists_actual_native_sublevel_extension` accepts the original native smooth
function g, compact sublevels, both original end identities, a<b, genuine
regularity of ALL THREE strata on [a,b], and a genuine compact continuous
isotopy I of the **literal upper level** {g=b}. Joint continuity of both maps
and inverse maps, I(0)=id and a real common compact support are part of the
actual isotopy contract. The original-data theorem does **not** accept a
product, collar, field, flow, extension or attachment-invariance certificate.

It internally invokes `exists_actual_regular_collar_attachment`, which itself
produces the actual full original slab product using the already proved
native regular-slab supplier. It returns a self-homeomorphism E of the
**unchanged original** `SublevelSpace g b`, with:

- g(Ez)=g(z) and the inverse formula at EVERY point;
- E(z)=z and E⁻¹(z)=z on ALL original g(z)≤a;
- E(x)=I(1)x at EVERY literal upper-level point, and the same inverse endpoint;
- a genuine compact support, the actual upper-level support K times the
  ENTIRE closed [a,b], mapped through the SAME internally produced product;
- both physical-end membership equivalences (forward and inverse).

`exists_original_morse_sublevel_extension` accepts the actual
`OriginalMorseData` and internally derives smoothness, compactness and BOTH
end identities. Real regularity of the closed band and the genuine isotopy
remain explicit, as intended. The theorem
`exists_original_morse_sublevel_extension_fixing_ends` improves preservation
to pointwise fixing of BOTH whole original physical ends, in BOTH directions,
when the original isotopy fixes its physical-end traces at all times.

## Actual formula and complete faces

The existing product is based on the literal lower level. We explicitly use
its proved `sliceHomeomorph C b` to identify that reference with the literal
upper level. In its coordinates the extension is

    (x,s) ↦ (e_ab⁻¹(I((s-a)/(b-a))(e_ab(x))), s).

The inverse uses the SAME time and genuine inverse isotopy. The complete
lower face is pointwise fixed because I(0)=id. The old complete lower
sublevel is glued by identity using the already proved
`adjunctionHomeomorph`, then transported by the actual full collar
realization. The proof of the upper endpoint uses the actual slice
identification and (b-a)/(b-a)=1; there is no arbitrary-fiber identification.
All compactness, continuity, original-value and full-face formulas are real
proof bodies. No whole-W Boundaryless instance is used.

`compactLevelIsotopyOfSimultaneous` consumes the actual previously proved
simultaneous smooth ambient family, including its genuine joint inverse, to
supply the topological isotopy data. `identityLevelIsotopy` gives a resident
without assuming a level is nonempty. No claim that the original TOP slab
product is smooth is made.

## Changed attached-handle source (CP2)

`changedAttachmentHomeomorph E i φ` consumes the EXISTING proved
`adjunctionHomeoOfLowerEquiv`, in old-to-new direction. Its target attaching
map is explicitly **E.homeo ∘ φ**. It proves:

- every old lower-copy point goes to the copy of E(x);
- every point of the ENTIRE original cell copy is retained;
- both exact inverse point formulas;
- equivalence of membership in the complete cell image and complete lower
  image, in both directions;
- literal protected lower-copy formula for original g≤a.

It does not identify E∘φ with φ. Applying this construction to the E actually
produced by the original-data theorem introduces no desired map premise.
The cell and seam are the original i and original φ, not replacement models.

## Sources and scope boundaries

The proof is the explicit standard product-collar isotopy formula above.
Internal fully proved inputs are the same-g actual regular slab / actual
collar quotient, LevelSlices, Attachment.Homeomorph and Attachment.Union.
Pinned source commits are in environment.json and verification.json.
No old mathematics, dependency objects or reference sources were modified.

This does NOT supply a common regular level for all actual Morse spheres,
disjointness of independently transported belts, Whitney disks, algebraic or
geometric dual spheres, framing extension across a Whitney disk, handle
cancellation, an infinite proper product, DET, or Poincare. The accepted
isotopy input is genuine already constructed ambient geometry, not a hidden
assumption of any of these missing conclusions.

## Verification

See verification.json and the immutable copies of successful actual official
Lean 4.35.0 receipts. Audit enumerates EVERY declaration owned by the ten
mathematical modules (public, private and generated), checks its transitive
axioms against only propext / Classical.choice / Quot.sound, rejects owned
axioms, unsafe, partial and implementedBy. Exact terminal types and explicit
#print axioms are emitted by Audit. No old library was rebuilt.
