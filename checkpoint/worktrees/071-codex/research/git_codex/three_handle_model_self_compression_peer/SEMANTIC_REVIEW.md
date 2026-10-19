# Full nonauthor mathematical review

Both frozen bodies were read in full: ThreeHandleModelWindow61lines and
ThreeHandleModelSelfCompression338lines, including every private definition,
proof and inverse. Their exact hashes are in SOURCE_LOCK.json. This reviewer
is not their author; Regions is a prior reviewer-authored prerequisite.
The root fixed-chart consumer was also read in full as development context,
not imported or used as an accepted premise. No semantic blocker was found.
Mechanical disposition awaits the frozen author handoff and fresh2 gate.

## Actual source and fixed window

The imported source is literally Side=EuclideanSpace ℝ(Fin3),
Free=EuclideanSpace ℝ(Fin1), Space=Side×Free. In Window14–18, W₀ is defined
by9/16<sideNorm<15/8 and freeNorm<7/4. Bounds on its closure use closed norm
inequalities (26–31). The strict margins9/16>1/2,15/8<2,7/4<2 prove
closureW₀⊂collar, not just W₀⊂closurecollar (33–40). The product compactness
uses Side and Free separately (42–51). closureD₂⊂W₀ (53–59) follows from
5/8>9/16,7/4<15/8 and3/2<7/4, retaining every boundary point of closureD₂.
No alternate Region or p2 source definition is introduced.

## Genuine arbitrary-neighborhood margins

SelfCompression13–39 proves positive_margin by the compact closed coordinate
box minus the given actual OPEN set. If that complement is nonempty, continuity
of φ attains a minimum there; the zero-sublevel inclusion forces that minimum
strictly positive. ε=min(minimum/2,1/32) then bounds ALL box points. If the
complement is empty the box already lies in the open. This is not a certificate
input or an unproved uniformity assumption.

For D the sublevel function is max(sideNorm−1,freeNorm−1), whose zero-sublevel
is precisely core in the box. For B it is max(abs(sideNorm−1),freeNorm−1), whose
zero-sublevel is precisely attaching. Taking one minimum ε>0<1/16 supplies an
actual enlarged core box in D and a full two-sided attaching shell in B. The
input D/B can be arbitrarily small opens, not only standard radial boxes.

## Scalar side map and genuine Side3 inverse

axisCoordinate (75–96) is the actual piecewise-linear real homeomorphism
s↦2(s−1) for s≤1, s↦s−1 otherwise, with the stated continuous inverse.
The supported REAL radial compressor is conjugated by it. In the original
radius variable this fixes every s≤1/2 or s≥2 and fixes1 exactly. The complete
interval[9/16,15/8] maps into(1−ε,1+ε), since its axis-coordinate image lies in
the CLOSED radius7/8 interval. The compressor fixes0 and has a strict image
bound on that entire closed interval. A continuous injective real function is
monotone in one direction; fixing0 and2 rules out decreasing. Thus the selected
a is a real strictly increasing HOMEOMORPHISM, not just an order estimate.
The upper bound for all s≤15/8 follows by monotonicity, so negative radii in
that quantified statement do not cause an illicit restriction.

radiusLift (155ff) uses a(max(1/2,normu))/max(1/2,normu) times the ORIGINAL Side3
vector. The denominator is everywhere positive, including u=0; below radius1/2
it is literally the identity. Its actual norm equals a(normu), with positivity
proved from strict monotonicity and a0=0. The inverse is the same formula for
a.symm, with both inverse laws and both continuous maps proved. It does not
collapse angular directions or replace Side3 by a scalar radius coordinate.
No undefined division at zero or global chart on S² is used.

## Product map, exact ONTO properties and whole closures

The actual FreeFin1 supported compressor fixes the WHOLE closed unit interval,
compresses closed radius7/4 into open radius1+ε, and fixes all vectors of norm≥2.
Injectivity proves both closed-unit and open-radius2 membership iff statements,
including the nontrivial reverse implications. It needs no second free direction.
The product of the Side3 homeomorphism and this genuine Free1 homeomorphism is
a global homeomorphism d of the SAME physical four-dimensional source.

SelfCompression244–337 takes ONLY D,B and actual core/attaching containment.
The norm iff statements give core, expanded and collar membership in BOTH
directions; homeomorph_image_eq uses the ACTUAL inverse to turn those iff
statements into exact image equalities. Therefore expanded and collar are
preserved ONTO, not merely by MapsTo. At side norm1 the entire side scalar is1;
on the whole closed free unit interval the free map is identity. Thus every
attaching VECTOR is fixed, rather than merely its norm or a setwise pair.

The closed M₁ bounds (side≤3/2,free≤5/4) are inside the two compressor control
windows, so its entire closure maps into the produced D box. The entire closed
W₀ bounds, INCLUDING the9/16 and15/8 side rims and the free7/4 boundary, map
into the produced B shell. Neither MapsTo conclusion silently replaces closure
by an open window, assumes radial D/B, or drops a boundary face.

## Direct consumer and precise limit

The current root fixed-chart consumer calls the theorem with D equal to the
current front domain and B=A∩L, where A is its current attaching germ and L the
preselected chart's fixed factorization germ. It uses exact collar image equality
to construct dc:collar≃collar, conjugates the SAME preselected whole-collar R,
and uses closureW₀→A∩L to prove actual WHOLE source factorization. closureM₁→D
pulls back the original front as a genuine RegularFamily; exact core image keeps
the final transported domain around the entire core, and pointwise attaching
fixation keeps the SAME attaching germ. These are the declared contracts this
producer truly supplies. The consumer's development proof is not a prerequisite
or a claim of acceptance made by this review.

The hypotheses are nonvacuous: D=expanded and B=collar are actual admissible
opens, core/attaching are actual compact nonempty sets, and even the identity
satisfies this particular broad input choice. Arbitrarily small neighborhoods
are the theorem's substantive general conclusion. No model family, desired d,
onto law, collar certificate, Schoenflies or global triangulation is an input.
No pointwise core fixation, compactly supported total d, smoothness, full p3
lifting/finite assembly, LashofB, S2 or Poincaré is asserted.
