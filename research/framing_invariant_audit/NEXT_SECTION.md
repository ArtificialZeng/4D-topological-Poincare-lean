# Next concrete normal-section construction (one actual kink)

Read-only implementation recommendation after the frozen winding result. No frozen proof source is modified and none of the following new construction is claimed Lean-verified.

**Yes, an explicit section is available.** Work in the actual source disk `|z|<=3`, with the two removed local-hole disks centered at ±1 and radius 1/4. Choose a positive real normal `0<w<=normalRadius`. Let epsilon be +1 for the positive kink and -1 for the negative kink.

Choose elementary continuous radial cutoffs:

- alpha(z)=0 for |z|<=7/4 and alpha(z)=1 for |z|>=2, with 0<=alpha<=1 (linear interpolation suffices).
- beta_+(z), beta_-(z) equal 1 on the disks |z∓1|<=3/8 and zero for |z∓1|>=1/2, again in [0,1]. Their positive supports are disjoint. Put beta=beta_++beta_-.

Define

`P(z) = (z^2 + (9/4)*(1-alpha(z)))/9`,

`F(z) = (1-beta(z))*P(z) + beta(z)`.

Use `N(z)=w*F(z)` for epsilon=-1, and `N(z)=w*conj(F(z))` for epsilon=+1. The choice of conjugation is important: the two new zero indices must both be **-epsilon**, not opposite to each other. Two mutually opposite indices would sum to zero and fail to cancel the raw contribution 2*epsilon.

## Why the exact bounds work

1. On each hole neighborhood |z∓1|<=3/8, F=1, hence N=w. The actual old constant-normal hole maps and all seam germs are unchanged.
2. On the support of beta, |Im z|<1/2 and |z|<3/2, so alpha=0 and Re P >= (9/4-1/4)/9=2/9>0. Convex interpolation with 1 introduces no zero there.
3. Where alpha can differ from zero, |z|>7/4 and hence |z^2|>49/16>9/4. Thus the outer interpolation introduces no zero. The only zeros are exactly z=±(3/2)i, both in the genuine outside region, outside the two hole disks and strictly before the retained collar begins at base norm 2.
4. If |z|<=2, norm P <= (4+9/4)/9=25/36<1. If |z|>=2, alpha=1 and P=z^2/9, whose norm is <=1 on the source disk. Since beta is in [0,1], norm F<=1 everywhere. Therefore norm N<=w<=normalRadius: the existing joint push-off map can actually be evaluated without adding a bound hypothesis on a desired section.
5. On the whole outer band |z|>=2, beta=0 and F=z^2/9. In particular the actual boundary is `N(3*exp(i theta))=w*exp(-2*epsilon*i theta)`. This is an exact whole-boundary formula, not merely its degree. It agrees with the corresponding product twist after the actual angular-coordinate conversion.
6. Near each new zero, alpha=beta=0. The actual normal germ is `w*(z^2+9/4)/9` or its conjugate. The two derivatives are nonzero, and their real determinants have sign -epsilon. The new outside graph/core intersections are transverse and simple.

## Actual geometric proof obligations

The proposed next Lean source can construct these cutoffs, the actual continuous section N, the exact norm/constant-hole/boundary equations and its precise two zero germs. Composing the root-owned joint actual push-off with `(z,N(z))` then gives a real normally displaced core, not an assumed filling.

The full intersection classification must still show precisely: the two existing cross-branch intersections (unchanged because N=w near both holes), plus these two same-sheet outside zeros, and no others. Root's quotient preimage classification and whole physical germ chart are the relevant inputs. In the outside chart, the ordered core/graph tangent determinant is det(DN); multiplication by positive w preserves its sign. Thus the candidate explicit signed sum is 2*epsilon+2*(-epsilon)=0 once the orientation calibration is proved.

The orientation convention cannot be inferred from a C0 atlas. One can likely use the existing **unsheared** actual interior local/outside/seam maps: their overlap changes are translations and the signed swap, whose real four-determinant is +1. The local crossing frame and the outside complex product must be linked by those actual coordinate equations. A full arbitrary-manifold orientation/intersection library is not necessary merely to calculate this fixed model's four determinant signs, but a coherent orientation certificate is still necessary for interpreting their sum geometrically.

## What a zero-count candidate still does not prove

A zero count for this one explicit perturbation, even with the exact boundary twist, is not automatically the already intended preferred-longitude invariant. One still needs either:

- an oriented relative intersection/linking definition and invariance under allowed changes of normally displaced core with that fixed boundary; or
- a model-specific relative normal-section index theorem identifying the boundary winding with the signed-zero/intersection variation, with the actual local cross contributions and orientation conventions.

The latter may be shorter: prove the planar section index formula and actual quotient/germ comparison for this normal bundle, rather than first implementing universal four-manifold intersection theory. Merely defining “preferred” as existence of some perturbation with zero count would replace this missing invariant comparison by a weaker new definition and is not justified.

Finally, this is the **child outer longitude** correction. It does not identify the parent's non-nullhomologous generator tube with the standard zero-framed simple-linking-circle reference, and it does not retroactively turn the frozen raw-marked tower into a zero-framed Casson tower. That parent peripheral comparison remains separate.
