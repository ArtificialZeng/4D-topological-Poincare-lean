# Periodic boundary tube: smooth-atlas route and remaining inputs

Read-only API study after the local flowbox construction. No formal source was changed or new theorem assumed. This is a possible route, not an implemented tubular-neighborhood theorem.

## A raw-coordinate smooth atlas is plausible, but still must be proved

Use the original local coordinates `(sigma,theta1,theta2)`, the original seam coordinates `(Complex base,normal phase)`, and outside Cartesian coordinates. Do not declare the max-based shear or the absolute-value port straightener smooth.

On a left local/seam overlap, `rho=r+sigma`, `alpha=theta1`, `beta=theta2`. On a right overlap, `rho=r-sigma` and `(alpha,beta)=(theta2,theta1)` or `(-theta2,-theta1)` modulo `2*pi`, according to the actual signed swap. These overlaps have sigma strictly positive/negative respectively, and rho is bounded away from zero. Thus the max in the local radius formula reduces to an affine branch there. The Cartesian conversion is polar and smooth on these actual open overlaps.

Each inverse-angle formula must use the actual short phase window. Angle changes are locally translation by an integer multiple of `2*pi`; principal argument is not globally continuous. The negative right-end lift near `3*pi/2` must be compared with the canonical seam lift near `pi/2` using the actual conjugation and the required period shift.

The intrinsic lateral corner at sigma zero does not itself obstruct an abstract smooth structure: a single original local chart covers it, and chart self-transition is the identity. This would not assert that the unrounded physical boundary is a smooth Euclidean submanifold.

Must construct: raw-coordinate partial homeomorphisms covering an open neighborhood of the whole circle, all pairwise `contDiffGroupoid` compatibility proofs, and the resulting `IsManifold` instance. The present topological `ChartedSpace` alone does not supply these.

## Ambient corner smoothing is a usable local ingredient

`Topology/Manifold/FramedCornerSmoothing.lean`, `DifferentialGeometry.Manifold.exists_isotopy_smoothing_framed_corner`, assumes only `0<eta`. It constructs actual planar homeomorphisms `H(t)`, joint continuity of H and inverse, identity outside the eta ball, and the exact endpoint formula on the strip `|u|<=eta/8`:

`H(1)(x,|x|+u)=(x,smoothAbs(delta,x)+u)`.

Its endpoint ambient map is a homeomorphism; the displayed smoothed graph shear is a diffeomorphism. The theorem does not assert that the ambient isotopy is smooth, and does not directly smooth a closed curve in an arbitrary manifold.

For our finite corners, one must first put the actual planar graph into this form inside a raw smooth chart, choose disjoint chart neighborhoods avoiding all other curve parts, and cut off in the third coordinate. Simply taking `H(t) times id` has cylindrical support and need not be identity near the angular edge of a chart. A transverse bump in the time parameter can give an actual supported product homeomorphism, but its inverse, extension by identity, and equality on the intended strip must be proved.

The original `Path.trans` parametrization can retain nonsmooth speed changes even when its image is smoothed. Must construct an actual smooth periodic immersion parametrizing the smoothed image and prove injectivity and nonzero derivative. There are two honest output contracts. Keeping the old exact zero section would additionally require the marked reparametrization and pulling the tube back; this was our intermediate choice, not a requirement of the user’s final theorem. A simpler route may use the new actual smooth circle as tube core. Prove its actual homotopy to the old generator (allowing a proved degree plus/minus-one circle reparametrization), or calculate its composite with the actual coordinate to have degree plus/minus one. Then generator status is derived, not an input. No tube transport back to the polygonal parametrization is necessary on this route.

`Topology/Manifold/AddCircle/SmoothEmbedding.lean`, `AddCircle.isSmoothEmbedding_periodic_lift`, is a useful Euclidean consumer: inputs are an actual `ContDiff` periodic lift `gamma : Real -> E`, injectivity on `[0,1)`, and nonzero derivative on `[0,1]`. It is not an arbitrary-manifold smoothing constructor.

## Wider normal/exponential search: no ready arbitrary-circle tube constructor found

Searched `Geometry/Submanifold`, `Geometry/Exponential`, `Geometry/Comparison/Soul`, the manifold normal-bundle files, and Mathlib's manifold tree, in addition to the earlier sphere-specific tubular results.

`Geometry/Submanifold/NormalBundle/Defs.lean` defines the orthogonal normal spaces of an actual Riemannian isometric immersion and their sigma total space. This alone does not construct the smooth rank-two vector-bundle topology/trivializations needed below. `NormalBundle/Point.lean` has useful diffeomorphisms for a singleton source, not our circle.

`Geometry/Comparison/Soul/NormalExponential.lean` proves `normalExp_isLocalDiffeomorphAt_zero`, but assumes a totally convex subset with empty relative boundary, a complete Riemannian manifold, metric-norm compatibility and associated smooth bundle constructions. A general smoothed embedded circle is not known to be totally convex, so that theorem cannot be directly invoked here.

`Geometry/Exponential/Smoothness/Framed.lean`, `isLocalDiffeomorphOn_framedExpMap`, assumes a smooth Riemannian metric, boundaryless smooth finite-dimensional manifold, an actual open domain in a fixed tangent frame, inclusion in the exponential domain, and injectivity of the derivative everywhere in that domain. It concerns a fixed-base exponential chart, not a tube along a varying circle.

`Geometry/Metric/ExponentialNeighborhood.lean`, `exists_smooth_exp_zeroSection_neighborhood`, does give joint smoothness near a zero section, but its exact context includes compact ambient M, a complete compatible Riemannian metric and the relevant tangent-bundle/Riemannian instances. Our open neighborhood N must not be declared compact to use it. The local exponential-domain and ODE APIs can be extracted instead, with their actual domain hypotheses proved.

`Geometry/Metric/Construction/Existence.lean`, `nonempty_smoothRiemannianMetric`, provides a smooth metric once the actual smooth manifold, finite-dimensional context, sigma-compactness and Hausdorffness are supplied. It does not produce a complete compatible metric on our open N automatically.

## What the rank-two circle APIs really buy

`Topology/VectorBundle/CircleBase/OrthonormalFrame.lean`, `exists_orthonormal_frame_of_orientable_totalSpace_circle`, requires an actual smooth Riemannian rank-two vector bundle over `AddCircle 1` and a smooth orientation on its total space. It then produces a genuinely periodic smooth orthonormal frame. Neither the actual normal bundle nor its orientation is supplied by the existence of our embedded circle.

`Topology/VectorBundle/CircleBase/SolidTorusDiscApplications.lean`, `nonempty_solidTorusCarrier_diffeomorph_closedDisc_of_orthonormal`, requires that same actual bundle plus a supplied smooth orthonormal frame. It classifies its abstract closed unit disk bundle. Its actual-sublevel version additionally requires an actual diffeomorphism from the bundle total space to a carrier. It does not embed that disk bundle into the surrounding boundary.

The right raw local-to-seam linear part has one radial reversal and one angular interchange; conjugating both angular factors adds two more sign reversals. This suggests compatible orientation choices in both plumbing cases, but actual overlap determinant/orientation proofs are still required before invoking the oriented-bundle theorem.

Must construct: the smoothed circle's actual smooth normal rank-two bundle (or actual smooth complementary two-frame), its orientation/trivialization, and a varying-base exponential/retraction map with exact zero section and invertible full derivative there. A local inverse theorem then gives local open embeddings. These are mathematical obligations, not fields to add to an input package.

## Compactness can finish only after the actual transverse map exists

Mathlib `Set.InjOn.exists_isOpen_superset` requires a single actual map into a Hausdorff space, injectivity on a compact zero section, continuity there, and local injectivity near every zero-section point. It then gives injectivity on an open neighborhood. `generalized_tube_lemma` can fit a uniform product disk radius after a genuine periodic product domain and zero section have been built.

Thus the smooth route may avoid hand-solving every periodic transverse transition, especially if the tube core is the new smooth generator rather than the old parametrization. It still needs a newly implemented generic smooth-embedded-circle tubular construction or an explicit framed exponential proof. The existing abstract disk-bundle solid-torus theorem is downstream of that gap.

Even a successful tube leaves an integer framing ambiguity. Proving zero framing still requires a specified geometric reference push-off/longitude and a computed comparison; neither smoothing, orientability, the boundary generator calculation nor an arbitrary bundle trivialization determines that integer.
