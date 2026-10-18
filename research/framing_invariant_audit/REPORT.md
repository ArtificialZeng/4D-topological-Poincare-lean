# Relative normal winding and the remaining preferred-framing comparison

This is a source-grounded framing audit plus a new compiled relative-normal result. No previous frozen source, canonical source, or delivered archive was changed. The final Poincare endpoint, preferred zero framing, and Casson standardness are not claimed.

## Primary-source requirement

Freedman, *The topology of four-dimensional manifolds*, JDG 17 (1982), printed pp.376–378 and 381, was read in the local primary text `research/sources/freedman1982.txt` and checked against the recorded PDF identity. PDF SHA-256: `e1f8fa0954129889038b709a41e5583488e8527831351558af176b8326a713c7`. The relevant extracted text is around lines 844–935 and 1028–1034.

Printed p.377 specifies an identification of the outer attaching region with a product such that the core-boundary circle and its parallel have linking number zero. Here linking is defined by the **signed intersections of the actual immersed core C and an actual normally displaced copy C'**, with the specified boundary parallel. It explicitly warns that the raw unplumbing product identification generally gives **twice the signed number of self-plumbings**, rather than zero. Printed p.378 then requires zero-framed simple linking circles for the next-stage attachments. Printed p.381 explains that zero framings are essential to the proper attaching-pair/end data. These are additional geometry; simple connectivity does not select them.

There are two comparisons to prove, not one:

1. The child's raw outer product longitude versus its own immersed-disk preferred zero longitude.
2. The parent's generator-tube longitude versus the standard zero-framed simple linking circle in the one-handle description.

The parent's generator represents a nontrivial H1 class already in the one-kink handle. One must not assume it bounds an oriented Seifert surface in the current boundary to define an ordinary self-linking there. The standard Kirby-diagram zero framing needs its actual handlebody/peripheral reference structure. A preferred normal longitude of the child's immersed-disk boundary does not automatically determine that parent comparison.

## Existing actual interfaces

- `Poincare4D/KinkyPlumbing.lean:51`: `signedSwap` exchanges the complex planes and, for the negative case, conjugates **both** exchanged coordinates. The crossing frame at `:248` parametrizes the two ordered tangent planes. `det_crossingFrame` at `:275` gives the actual local sign, not merely a sign label. Its sign is not by itself a global intersection invariant.
- `Poincare4D/GlobalPlumbingCore.lean:135`, `:315`, `:338`: actual full core map, its exact double fiber, and its outer-circle/marking equation. The raw outer marking retains the normal complex coordinate (`FiniteKinkPorts.lean:160`).
- `Poincare4D/FiniteOuterTorusTwist.lean:52`, `:62`, `:110`, `:179`: actual product and outer-torus homeomorphisms with whole normal-disk formulas, norm preservation and integer composition. These implement a correction once its integer and geometric meaning have been proved; they do not choose a preferred zero.
- Native official Mathlib `Topology/Covering/FundamentalGroupCircle.lean:49`, `:56`, `:61`, `:75`: actual circle winding isomorphism, winding number, continuous-lift formula, and the integer-degree loop computation. This one previously uncached official module was actually built under Lean 4.35.0 before use.
- The reference `Topology/FundamentalGroup/Circle.lean`, `CircleDegree.lean`, `CirclePowerDegree.lean` were read as possible interfaces. This audit does **not** certify their complete latest-version endpoints or import them into the new proof. The new proof uses native Mathlib winding instead.
- `Topology/Manifold/ClosedSolidTorusTwist.lean:18`, `:46` gives the actual disk-rotation diffeomorphism and slope action `(q,p) -> (q+k*p,p)`. The torus-intersection module counts intersections of slope curves in a two-torus; that is not a theorem about signed intersections of immersed two-disks in a four-manifold. The inspected transverse-intersection persistence/open-cover homology interfaces do not already provide the required relative self-intersection/linking comparison.

## New actual result, now frozen

`PuncturedNormalWinding.lean`, namespace `Poincare4D.FramingInvariant`, SHA-256 `8b84670d257a3205775f317489a29e8628cf4981e71fde509be530bfe5c8c849`.

- `PuncturedDisk r` is the literal closed complex normal disk with zero removed.
- `polarCoordinates r` (`:48`) is a genuine homeomorphism to `Ioc 0 r × Circle`. It is proved with explicit continuous inverse maps `w -> (norm w,w/norm w)` and `(a,c) -> a*c`; no polar-chart or weak-topology field is assumed. For nonpositive r both sides are empty, so no hidden positivity premise is needed in this general homeomorphism.
- `normalAngle` and `normalWinding` (`:80`, `:83`) map an actual punctured-disk based loop through its actual normalized phase into the period-one circle and apply native winding. `normalWinding_homotopic` (`:164`) proves based-homotopy invariance.
- `normalRotationLoop` (`:119`) is the actual normal trajectory along the positively parametrized base circle. `normalRotationLoop_productTwist` (`:125`) proves its pointwise equality with the already proved actual product-twist normal coordinate. `normalRotationLoop_outerTwist` (`:172`) gives the same whole-trajectory bridge for every actual finite outer torus, including n=0.
- `normalWinding_rotation` (`:147`) proves winding **m** for every integer m and every positive real reference normal a <= r. It uses the actual continuous lift `t -> m*t` and native winding's endpoint-difference theorem. It does not assign the answer m by definition.

Thus this establishes a real, computable rotation invariant relative to the fixed complex product coordinates and calibrates the actual existing twist action. It does not identify those coordinates with the immersed disk's preferred zero longitude, classify all tube maps up to isotopy, or compare the new explicit tube with an older chosen tube.

## Shortest next genuine geometric route

The root-owned constant-normal global core push-off and its whole-germ physical chart are the right starting point, and are not duplicated here.

1. Use the actual complete intersection classification and actual affine-sheet germs to compute the two local determinant signs. Check the orientation convention inherited from the outside complex product against the physical local chart. The signed swap preserves ambient real four-orientation (two conjugations and a 2+2 exchange), while the ordered branch frame carries the plumbing sign. That orientation-compatibility statement still needs a formal theorem; a C0 charted-space instance alone does not supply it.
2. Define the finite signed count for those actual maps and prove the raw count is `2 * epsilon` per kink, then its finite sum for several disjoint local pieces. A finite count relative to explicit charts must be distinguished from a chart-independent relative intersection invariant until the orientation/transition and invariance obligations are proved.
3. Prove a genuine boundary-rotation/intersection-variation theorem. In the stated complex convention the expected calibrated formula is `I(C,C'_g) - I(C,C'_1) = winding(g)`, with the sign itself checked against the actual source/ambient boundary orientations. This requires actual normal displacements/extensions and their intersections, or a proved relative Euler/intersection construction. Native circle winding and the product-twist formula alone do not prove it.
4. Only then can the computed correction be selected and shown to give actual zero intersection for the child's preferred longitude. Declaring the correction to be minus twice the signed kink count is not the missing proof. A concrete displacement with controlled zeros could prove the needed special case without building a universal intersection theory, but its continuity, boundary equation, all intersections and signs must still be verified.
5. Separately identify the parent's explicit generator tube with the standard framed simple-linking-circle model/peripheral reference. Free homotopy of central circles, closed/open tube embeddings, and preservation of the complex normal coordinate do not establish this comparison. Existing frozen attachments use their actual raw markings; no result here silently relabels them zero-framed Casson attachments.

## Author verification and provenance

Official Lean 4.35.0 author gate **PASS**: one fresh complete source with empty diagnostics; all **25** public declarations queried; only `propext`, `Classical.choice`, `Quot.sound`; no forbidden proof token or unresolved import. The actual import-header closure has **4976** sources, and **5013** tracked source/configuration/provenance hashes stayed unchanged. Evidence: `evidence/verification.json`, `evidence/AxiomAudit.lean`, source and axiom logs, before/after hash manifests, `source-freeze.json`. Independent review is separate. `read-source-hashes.json` records the primary and inspected-interface identities; `read-source-hashes-after.json` verifies those read-only materials remained unchanged.
