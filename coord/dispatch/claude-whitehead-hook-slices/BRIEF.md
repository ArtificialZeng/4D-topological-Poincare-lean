# CL-WHITEHEAD-HOOK-SLICES — actual one-stage geometric producer

Owner: existing Claude Desktop, agent/claude. Continue after handoff c188cdec. Exclusive new source: research/git_claude/shrinking/WhiteheadHookSliceGeometry.lean plus its own build/evidence and handoff. Keep existing sources unchanged unless a narrowly necessary correction is first identified.

## Consumer and boundary

The real next consumer is the finite compact descendant pieces for Freedman 1982 printed pp.408–409, before the A/B height sub-induction (80fd491a and 3fc14a7b). Root retains the actual tubeChart. Do not replace the tower by a rotated model. The full proposed all-depth shrinking contract is not yet discharged or assumed. First prove a useful actual one-stage hook-slice description and separation; do not expand another generic limit/extension library.

Read only handoff11, WhiteheadSpanningDiskTube.lean hookA/B formulas and their parameter lemmas, WhiteheadTube constants/source, and directly required imported APIs. Your interval script is useful external arithmetic evidence. Its Pi enclosure and the connection of the orbit tree to iterated slice geometry are not Lean-certified by that script; record this boundary.

## Exact original geometry to formalize

Use wtr=1/256, wtε=1/32, d(ζ)=1/4+wtr*ζ.re, source radius 0≤R≤2 and real hook parameter -π/2≤φ≤π/2. Reuse the original hookA_param/hookB_param inverse parametrizations and tubeChart_hookA/B. For 0<a, the ambient angle slice θA+wtε*a (respectively θB-wtε*a) cuts the actual hook exactly when

    d(ζ) * cos φ = a,   ||ζ||≤R,   -π/2≤φ≤π/2.

Prove both implications with the genuine Angle equality/no-wrap argument and original source constraints, not by redefining tubeChart or assuming the desired slice equation. Define the compact real-parameter slice from this exact equality and prove its continuous image is the corresponding original hook image intersected with that ambient angle plane. Preserve ζ and the source-radius constraint.

Let dmin=1/4-wtr*R and dmax=1/4+wtr*R; prove dmin>0 and actual dmin≤d(ζ)≤dmax. Produce:
- the exact slice is empty when a>dmax;
- for 0<a<dmin, its φ≤0 and φ≥0 parts are compact, disjoint, cover the slice, and have an explicit positive parameter-angle separation (a bound via arccos(a/dmin), or an equivalent proved inequality);
- for dmin≤a≤dmax, prove the explicit cap-angle confinement |φ|≤arccos(a/dmax), or an equivalent monotone-cosine bound sufficient for the subsequent diameter estimate. Do not assert connectedness, finiteness of connected components or a homeomorphism without proving it.

These are a bounded producer package for the actual hook caps. If the exact geometric identity demands a correction, report the formula-level reason and preserve the model; routine proof/API repairs need no further permission. Once these terminals compile, hand off the exact remaining multi-stage nesting/diameter obligation. Do not silently assume a contraction of tubeChart (core speed4), global disjointness, or all-depth nullity.

## Validation

Reuse the existing official4.35 source/object banks and namespace. Compile only the new module and its named terminal axiom queries; standard three axioms, no sorry/admit/custom axioms. Proof commit followed by handoff SHA. Author-compiled data may be consumed immediately; no routine independent recompile wait. Original Casson/DET/Poincare remain incomplete.

## Preserve current slice WIP (observed before delivery)

The existing session had already started WhiteheadSpanningDiskSlice.lean with original generic-slice classification and tube containment before reading this packet. That exact bounded work is approved and preserved as a direct prerequisite. Finish its current proof, then the hook slice package; no second writer or duplicate reimplementation. The UI notification is queued, not yet an ACK.

## Accepted no-wrap correction (author ACK d73a3da6)

Claude correctly identified a missing condition in root's Angle-plane wording: positive a alone does not prevent a shift by64π from returning to the same angle. The actual Angle equivalence and angle-plane emptiness statement must include 0<a<64π (or a stronger original relevant-range bound proved from the consumer). The real-parameter slice defined by d(ζ)cosφ=a is empty for a>dmax without this extra bound; do not conflate these two assertions. All sub-induction relevant 0<a≤dmax satisfy the no-wrap range; prove that inclusion. Root accepts this correction; implementation may continue immediately and this is not an unproved mathematical input or a change to the original Poincare goal.
