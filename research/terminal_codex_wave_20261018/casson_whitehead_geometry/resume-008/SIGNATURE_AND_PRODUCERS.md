# Exact relative-recognition signature and concrete producers

The independent target stays `IndependentSignedClasp.correctedCandidate b`,
defined in frozen003 before and independently of the original comparison.
Its original core and reflected corrected parallel stay unchanged; frozen007
proves the latter's intrinsic ZeroFraming. That is a closed framing premise,
not a two-component recognition theorem. Frozen006 is now root accepted;
frozen007 is independently ROOT_ACCEPTED for the literal original target for both signs
(receipt `periodic_lift/resume-010/root-acceptance.json`, fresh4/all88).

## Literal source, target and working boundary

Put `s := IndependentSignedClasp.oneSign b`,
`r := FiniteSingleCancellation.tubeRadius s`,
`K := StandardDottedComplement.Space (1/2)`, and
`O := FiniteKinkPorts.OuterTorus 1`. The literal original retained map is

```
O_b(a) := GlobalSelfPlumbing.outerMark b
  (FiniteSingleCancellation.outerCoordinates
    (FiniteCorrectedOuterMark.markingTwist s a))
F_b := SingleKinkCancellation.parentComparison b
W_b := IndependentSignedClasp.correctedCandidate b
R_b := IndependentSignedClasp.actualReferenceGenerator b
```

K is exactly `{(z,w):C×C | |z|²+|w|²<=1 and 1/2<=|z|}`. Its physical
spherical boundary face is equality in the first inequality. The deleted
slice has dotted core D={z=0}; the cancellation marking R={w=0} is the center
of R_b on the spherical face. A homotopy in the interior of K does not identify
this boundary link. All normal disk parameters here are CLOSED disks, with
center and rim included. r is the actual positive finite generator radius,
not the candidate's independent radius 1/100.

The requested construction has outputs

```
A_b : K ≃ₜ K
 e_b : O ≃ₜ O
alpha_b : (loopCircle × NormalDisk r) ≃ (loopCircle × NormalDisk r)
 B_b : (ReferenceCancellation.Disk × NormalDisk r) ≃ₜ
       (ReferenceCancellation.Disk × NormalDisk r)
```

with proved whole-map equations

```
A_b (F_b (O_b(a))) = W_b (e_b(a))                 for EVERY a : O
B_b (attachingInclusion r u) = attachingInclusion r (alpha_b u)
A_b (R_b u) = R_b (alpha_b u)                    for EVERY u
```

and a proved framing effect of e_b on the retained core and its actual normal
parallel. Neither an ambient comparison nor a structure containing it is an
input. Pointwise fixing R_b, or requiring e_b isotopic to identity, is only a
possible sufficient normalization, not a mathematical necessity. A permitted
nontrivial alpha_b must have the displayed actual extension B_b.

The two latter equations are precisely `hi` and `hφ` of
`DifferentialGeometry.Topology.adjunctionHomeomorph`. They produce an actual
self-homeomorphism of `ReferenceCancellation.Filled` at r. Composition with
`SingleKinkCancellation.filledToReference b hr hle` gives the comparison on
the SAME original `RestrictedFilled b hle`; composition with
`FiniteSingleCancellation.filledToSingle s` reaches the SAME original finite
corrected filling. Its retained-map equation must be proved through the
actual `adjunctionLower` restriction, not inferred from an unnamed range.

## What the current actual producers control

`CoreExplicitCancellation.parentHomeomorph_ballFold` supplies the exact formula

```
F_b (CutParentBall.ballFold b x) =
  StandardSliceCut.ballFold ...
    ((CoreExplicitCancellation.cutBallHomeomorph b ...).symm
      (StandardFoldComparison.actualBallExtension b x)).
```

This formula is on EVERY original cut-ball point. The intermediate maps are
actual homeomorphisms, but their construction uses chosen ambient sphere
straightenings. In particular `DumbbellAmbientStraightening.ambientHomeomorph`
is selected only after a proved existence theorem, and its specified
restriction is the full actual dumbbell ball. Its whole feet and complete
generator tube restrictions are proved. There is no supplied explicit formula
for its restriction to the retained outer bands. Inventing one would be an
error. `parentComparison_restrictedTube` gives exactly

```
F_b (restrictedTube b hle (theta,w)) = R_b (angleShift theta,w).
```

The existing `diskShift_boundary` extends that original angle shift across
the attaching disk. None of these results compares the retained torus with W_b.

## Concrete geometric producer selected for this run

The compiled producer is the actual cut-band decomposition needed for a
boundary relative comparison, retaining the FULL original normal disk.
The fixed band domain is

```
Band side := {q : Circle | if side then Re(q)<=0 else 0<=Re(q)} × Disk
Disk := closedBall (0:C) (1/100)
p=(q,v);  a=(correctedParameter b).symm p
```

This last equation is essential: p is the common ALREADY corrected parameter.
Then `O_b(a)=rawOriginal b p` and `W_b(a)=orientedTube b p`. In these variables
the literal original base is 3q and normal is (25/2)v. The marking twist has
been absorbed ON BOTH sides by the same homeomorphism `correctedParameter b`;
no correction is omitted, and no target is defined from original geometry.
The target retains its frozen normal reflection.

On the target write X=(1+Re(v))Re(q), Y=(1+Re(v))Im(q). The cut longitude is
(3/4)X on the right half and 1+(3/4)X on the left half. The actual frozen
normal is

```
M_b(q,v) = 1/2 + Y/8 + i*(eps_b*X*Y-Im(v))/8.
```

The target band is `(time,(height(M_b),M_b))` in the SAME
`StandardSliceCut.CutSpace (1/2)`. Its fold is literally the frozen candidate
at every original retained parameter. At q=+i and -i its complete normal disks
are, respectively,

```
M(+i,v)=5/8+conj(v)/8,    M(-i,v)=3/8-v/8.
```

`endNormal_value` and `endBody_value` prove the equivalent real-coordinate
formulas without replacing either disk by its center. Both signs have these
same endpoint disks. The actual full target bands are closed embeddings,
disjoint in the cut space, and avoid the whole finite-radius generator
cylinder. Each meets precisely its assigned foot, at these two disks.

On the source, the same two half circles give actual lifts through the original
`halfOutside` pieces. Their full co-core end disks are
`(y,normal)=(+3,(25/2)v)` and `(-3,(25/2)v)`. The source bands are closed
embeddings and disjoint before folding. Their exact intersection with the
complete feet is proved, including exclusion of the other foot.

The actual original cut-ball sphere coordinates are also proved. Put

```
z_side(q)=(3q-center(side))/|3q-center(side)|,  w(v)=(25/2)v.
c_b,false=(z_false,w)
c_b,true = signedSwap b (z_true,w).
```

Here `center(false)=1`, `center(true)=-1`, and `signedSwap` is the ORIGINAL
signed cross plumbing map, including its original conjugation convention.
`originalBand_cross_coordinates` proves these are the actual extended-cross
coordinates. The gauge equals 1, and `originalBallBand_coordinates` proves
that the actual original cut-ball point is the Euclidean normalization of
`ClosedCrossBall.coordinates(c_b,side)`. Thus these are actual S3 bands, not
uncontrolled interior curves.

Finally let `C_b=actualCutComparison b` be the already constructed cut-ball
map underlying F_b, and `T_b=originalFootCoordinates b` its proved common foot
map. `actualCutComparison_feet` proves

```
C_b(ballCocore b side x)=ballFeet side(T_b x)   for EVERY co-core x.
```

`original_endpoint_parentComparison` applies this to both full source end
disks under the SAME F_b. This evaluates the noncanonical chosen maps ONLY by
their proved restrictions. It does not identify T_b(sourceEndCocore) with the
independent target end disks.

These maps and endpoint equations are inputs to the missing simultaneous
boundary homeomorphism matching both retained bands, both complete feet, and
the generator cylinder. They do not by themselves supply that homeomorphism.
The next obstruction is geometric placement of those WHOLE bands relative to
the marked feet/generator, not another linking invariant. No generic isotopy,
unknotting or collar theorem with its wanted output will be assumed.

## Primary-source convention

The already inspected Freedman pp376–380 (Diagrams 2.2–2.7) and pp394–395,
including footnote 8, specify the pair with preferred framing. They do not
force arbitrary parameterwise smooth isotopy of the old chosen charts. This
run keeps that setwise-pair interpretation while tracking sufficient literal
parameters for the actual gluing API. No new smooth-atlas assertion is made.

The accepted finitePair and InfiniteCorrected homeomorphism are closed results,
not pending hypotheses for this packet. Arbitrary-finite/tree compatibility,
standard slices, design/shrinking, Casson standardness and the original
Poincare theorem remain beyond this one-block recognition problem.
