# Independent audit: actual open core and marked circle

Result: pass. Reviewed frozen `GlobalPlumbingOpenCore.lean`, SHA256 `f2ee4d8a011080566468ec656c92c93314d37817cc796d2a70b0f0e4624e6177`, together with the actual intrinsic-interior and pinched-quotient constructions. No source edits were made.

`coreMap_isQuotientMap` first obtains the actual compact closed-disk-to-compact-core quotient map. It restricts this quotient to the preimage of the proved open target subset `coreOpenSet`. The source homeomorphism identifies that preimage exactly with the actual open radius-three disk by `core_mem_interior_iff`; the target homeomorphism only reorders the two actual nested subtypes into `interiorCore`. Composing these actual homeomorphisms with the open-target quotient restriction proves the new quotient property. The argument never assumes compactness of the open disk.

The open raw pinched data uses this actual map, the two actual hole centers, convexity of the open ball, and exact fibers transported from the proved global core fiber formula by the injective inclusion of the open source in the closed disk. No retraction or homotopy-type conclusion is supplied as a field.

The entire intrinsic interior retracts to its actual interior core using the previously constructed global homotopy and its proved interior preservation. The noncompact-source pinched-quotient theorem then supplies the actual core-circle homotopy equivalence. The displayed final inverse is pointwise exactly `markedCircle`, the connector-circle map of that same actual open-core quotient composed with the actual core inclusion. The marked-circle closed embedding follows from actual injectivity and compactness of the circle, rather than compactness of the ambient open space.

Scope: the actual intrinsic open interior has the homotopy type of its specified embedded circle. This does not supply a framing of the outer attaching region, a comparison with a standard smooth handle, or an infinite tower manifold.

Independent direct-source Lean check: exit 0, zero warnings. Seven key declarations (the two homeomorphisms, actual quotient property, actual raw data, marked-circle embedding, final homotopy equivalence, and exact inverse formula) were queried and use only `propext`, `Classical.choice`, `Quot.sound`. Five source/dependency hashes stayed unchanged. Evidence is in `research/global_plumbing_open_core_semantic/`.
