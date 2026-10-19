# Countable Morse assembly: bounded source-driven decision

ID CODEX-COUNTABLE-MORSE-SOURCE-SPEC. Owner Codex. Status SPECIFICATION_APPROVED_FOR_REGULAR_COLLAR_CP1.
No existing mathematical file was modified. No old finite theorem is re-audited.

## A: already proved suppliers — do not repeat

1. `Poincare4D.ControlledMorseLevels.exists_capped_common_regular_controlled_levels`
   source L/research/parallel_codex/proper_controlled_morse_levels/ControlledMorseLevels.lean:102.
   Inputs: same original native g, smooth/proper/compact sublevels, finite compact critical locus;
   both original smooth proper Morse f0/f1; original controlled compact exhaustion K.
   Output: ell : Nat -> Real, D : CompactExhaustion SAME W; StrictMono ell;
   forall n, (n:Real)<ell n; D n={g<=ell n}; original whole-time/end control;
   EVERY ell n is regular for g, f0 and f1 separately.
   Cofinality/Tendsto atTop follows from n<ell n: no new Sard problem.
2. `exists_actual_controlled_morse_sublevels` (ActualControlledMorseLevels.lean:19)
   constructs these data on the actual punctured homotopy-sphere W, conditional on
   the explicit compatible puncture smoothing. That smoothing remains a real premise.
3. `Poincare4D.ProperJointHandles.exists_joint_family`
   JointHandleSeparation.lean:245: arbitrary original endpoints a,b regular on ALL
   three strata -> Nonempty (JointFamily U g f0 f1 a b N), from same global Morse
   g/f0/f1, original noncritical boundary neighborhood N and genuine end product forms.
4. `HasJointSlabHandles` at line373 is exactly an existential original N together
   with forall j, Nonempty (JointFamily U g f0 f1 (ell j) (ell(j+1)) N).
   Existing actual consumer chain through resume012 already returns it.
5. Critical values may repeat across points/strata: use the actual allCriticalValues
   set and a378 protected finite all3 producer; DO NOT reuse the old interior-only
   ordered-slab endpoint formula that excludes all endpoint critical points inside.

## B: why naive finite carrier iteration is insufficient

Actual CommonStage.transport has carrier := S.carrier.
The zero-critical-value theorem says D.model = original SublevelSpace g a.
Thus a critical-free tail adds NO source collar at all under the old finite
carrier convention. A sequence of expanding TARGET homeomorphisms does not
make that unchanged source into a countable exhaustion of noncompact W.
The new CountableMorseSourceCheck only proves a tiny genuine resident of this
zero-value source, not any infinite no-go theorem or global model.

## Approved executable CP1: genuine source regular collar

Let X:=CappedCylinder(U:Set P), L_a:={x:X // g x=a}, T_ab:={t:R // t in Icc a b}.
SOURCE C_ab := L_a * T_ab, full interval, not just the unchanged old lower carrier.
face inclusion i(q):=(q,<a,...>); actual attaching(q):=<q.val,g q<=a>.
Task terminal, from original smooth g/compact sublevels/two original end values
plus a<b and all THREE regular strata on [a,b], internally construct
H : C_ab homeomorphic-to {x:X // g x in Icc a b} by actual supplier202f.
Then construct
 E : AdjunctionSpace i attaching homeomorphic-to SublevelSpace g b
with EXACT E(adjunctionLower attaching x).val=x.val for ALL lower x,
and E(adjunctionCell i attaching(q,t)).val=(H(q,t)).val for ENTIRE collar.
Record the original seam, full collar level formula, and two distinct original
end traces (old lower end image UNION all collar points in that original end).
The first face q,a is mapped to q.val using H's actual complete flow at time0;
never assume an unrelated source chart's face is literally identity.
Use generic adjunctionHomeomorphUnionImage plus compactness/closed embeddings
and the already proved actual level-rate formula. Do not define source as curved
original slab merely to erase the actual product-collar geometry.
No full-level smooth atlas, boundaryless-W instance or desired product is input.

## Approved next CP2: buffered literal transitions

Choose r_n < s_n < r_(n+1), with [r_n,s_n] regular for ALL three functions;
existence uses already locally finite critical values and actual regular r_n.
A real regular buffer collar grows the previous source from target g<=r_n to
initial lower g<=s_n, along the complete level-r_n face. Its lower-copy map
is the LITERAL quotient constructor; its actual realization fixes the entire
old original lower point set. Pulling the attaching face back along the previous
realization is ordinary actual gluing, not inventing transition via NEXT inverse.
Then apply a378 to actual F_n on [s_n,r_(n+1)] with protected d=r_n.
The new source adds the true collar and all subsequent original finite cells.
Desired exact compatibility:
 forall x, (H_(n+1) (j_n x)).val=(H_n x).val,
where j_n is the composition of literal collar and cell lower-copy constructors.
It must NOT be DEFINED as H_(n+1).symm o inclusion o H_n.
With true growing source, exact compatibility implies eventual stability on
every fixed old compact stage; all original end traces are recursively retained.

## Later independent CP3, NOT proved here

Prove the actual countable tower embedding/topology/colimit, coverage of W,
continuity of forward AND inverse, local finiteness and original end provenance.
A tower constructor and finite homeomorphisms alone do not prove this.
Use a genuine source direct limit / quotient final topology with explicit
inclusions, never a type defined to be W or a desired homeomorphism certificate.
Do not claim cancellation, Whitney trick, DET, smoothing or Poincare.

## Verification and ownership

Protected finite dependency a378ebaa546aacfb8d269d3759738d4868db1634.
Protected regular dependency b004164606fdcbe00408339d129d2bac5c8da6fb.
Actual static slab product202f637e58ebd3d5ef42d7a046fcfe36c4e0fd24.
Spec is a source-driven decision; CP1 code will be separate approved scope
actual_regular_collar_attachment/. Runtime/compiler acceptance will be separately
recorded. Future infinite conclusion remains MISSING.
