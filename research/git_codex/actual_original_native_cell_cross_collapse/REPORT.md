# Native cell cross collapse: exact original consumer report

## What is actually proved

The literal model is
`w(a,b)=min 1 (max 0 (2*(a-b)/max a b))`,
`R(x,y)=(w(norm x,norm y) smul x,w(norm y,norm x) smul y)`,
`H(t,p)=(1-t) smul p+t smul R(p)`.
Both R and JOINT H are continuous. Continuity at zero is proved by an actual
norm bound; the scalar quotient is not asserted continuous there. Both
coordinate norms weakly decrease. R enters the two axes and fixes every axis
point. H fixes every axis point, starts at identity and ends at R, and preserves
SAME closed and open polydisks for every t in I (any radius, empty cases included).
For EVERY real t on `2*norm y<=norm x`, R=(x,0),H=(x,(1-t)smul y), symmetrically
on the opposite wedge, including zero. Thus the major SOURCE coordinate is exact.

The actual old joint plumbing models give continuous physical closed-cell strong
deformations. Mixed uses the old recognized model; each self cell uses its ACTUAL
disjoint leftSource/rightSource localData, never f=g on the whole source. All
native coordinates/radii/maps/source labels stay the supplied old ones. The
WHOLE old cap-image UNION g-image recognition proves every original image point
is fixed and the terminal RANGE is EXACTLY that image union intersected with the
same cell. This is more than a conditional two-germ recognition.

For each actual branch bundle an OPEN strict dominant wedge contains its original
core circle because the actual radius is positive. Actual compact source/normal
control produces strictly smaller positive collar cuts inside the retained
common collar. On EVERY parameter/time:

`e(Hphysical(t,collar(u,cut,w))) = e(collar(u,cut,(1-t)smul w))`

and, using the real retained source/chart inverse,

`extendedCrossCollapse(t,collar(u,cut,w)) = collar(u,cut,(1-t)smul w)`.

The circle and radial source cut remain POINTWISE identical. Both sides belong
to the actual chart domain; all-time target membership and joint physical
continuity are proved. Negative cut iff INTERIOR, zero iff FRONTIER, positive cut
outside the old closed cell. Positive cut uses the OPEN chart extension, not an
invalid inverse of the closed-cell Homeomorph.

The SAME original finite family obtains these thinner collars in old mutually
disjoint V_i. Whole images are pairwise disjoint and their finite support is
compact, including EMPTY indices. Literal parameter inclusion proves support
lies in the OLD common collar images. The native charts match all six actual
branch cases; on actual closed-cell points the physical cell homotopy equals
the entire collar normal-scaling formula. The adapter supplies hWhole from the
old original packet and retains EVERY previous field, including canonical patch
rebuild P and native linearizations. Main requires only original T/hT/w; both
SAME-witness forget raw types are supplied.

## Exact producers and frozen interfaces

All names below have prefix `Poincare4D.ActualNativeCellCollapse.`.

| Raw predicate | Producer | Raw file | Frozen author commit |
|---|---|---|---|
| nativeCrossCollapseTarget | nativeCrossCollapseTarget_holds | NativeCrossCollapseTarget.lean | 8107455e3 |
| jointCellCollapseTarget | jointCellCollapseTarget_holds | JointCellCollapseTarget.lean | 560b94c26 |
| thinCollarCollapseTarget | thinCollarCollapseTarget_holds | ThinCollarCollapseTarget.lean | 560b94c26 |
| allOriginalCrossCollapsesTarget | allOriginalCrossCollapsesTarget_holds | OriginalCrossCollarTarget.lean | 2cced3b8c |
| originalCellCrossFromReadyTarget | originalCellCrossFromReadyTarget_holds | OriginalCellCrossTarget.lean | 2cced3b8c |
| originalCellCrossPairTarget | originalCellCrossPairTarget_holds | OriginalCellCrossTarget.lean | 2cced3b8c |
| originalCellCrossForgetTarget | originalCellCrossForgetTarget_holds | OriginalCellCrossForgetTarget.lean | 0ae314a53 |
| originalCellCrossPairForgetTarget | originalCellCrossPairForgetTarget_holds | OriginalCellCrossForgetTarget.lean | 0ae314a53 |

Raw files are under source/. Failed raw parse/elaboration attempts are archived,
not accepted contracts; final successful raw bytes are unchanged from the commits
listed here. `AuditOriginalCellCross` checks producer types are LITERALLY mkConst
of these raw predicates and checks45 actual suppliers in the original consumer
closure, not merely imports. It checks ALL210 owned declarations including private
and generated declarations: std3 only, no new axiom/unsafe/partial/implementedBy.
Closure95784,private0,generated38. Counts are audit coverage, NOT project progress.

## Binding and environment

21 final source-bound official Lean4.35 modules have zero warnings. Each final
receipt binds source and archived source bytes, wrapper/environment before and
after, archived environment, compiler command, log, and resulting olean. Parent
provider path is retained and only this scope's unique objects directory is
prefixed. No shadow module or SmoothInverse provider substitution. Local accepted
receipt verification succeeds; no full-library rebuild/hash campaign was run.
All failed/error and earlier warning logs remain immutable and unaccepted; no
successful proof imports a failed module or sorryAx. No model/session was launched.

## Remaining gaps, without inflated claims

1. The old actual H tube homotopy is generally not equal off zero to normal
   scaling in SAME nonlinear K coordinates. Construct an actual full-foot K
   isotopy and a globally supported tube coordinate replacement, then prove
   ENTIRE overlap compatibility and global whole-U strong deformation.
2. Global marked regular-neighborhood/kinky-handle recognition is incomplete.
3. Prescribed WHOLE Whitney framing/sign/winding is not supplied by these free
   local normal frames. Embedded Whitney/DET, infinite Casson standardness and
   controlled shrinkage, actual marked2/3 handle cancellation and SAME-W proper
   product/smoothing/full topological Poincare remain incomplete.
4. Independent major mathematical semantic review is still PENDING. Author
   compilation/source integration is not independent mathematical acceptance.
