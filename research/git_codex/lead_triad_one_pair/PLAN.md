# Cancelling-pair plan

Status BLOCKED by the corner smoothness obstruction. The frozen R3 target is read-only. This plan
chooses the standard unknotted, trivially framed 2/3 pair. Construction is
conditional on the local smoothness compatibility check below. No global
instance has been constructed. The original theorem remains INCOMPLETE.

## Explicit spaces and attaching maps

Write D^n for the closed Euclidean unit disk and S^(n-1) for its boundary.
Use the orthogonal splitting R^5 = R^2 × R^3 to describe Sphere4, and put
rho = 1/2 and R = sqrt(1-rho^2). These formulas use the standard linear
isometry with the project's EuclideanSpace R (Fin 5).

- A = Sphere4 × [0,1], with its two product faces.
- The 2-handle is D^2 × D^3. For (s,v) in S^1 × D^3 its attaching map is
  alpha2(s,v) = ((sqrt(1-rho^2*norm(v)^2)*s, rho*v), 1) in A.
- B is the literal adjunction A union_alpha2 (D^2 × D^3), with the raw
  outgoing face specified by Layer.upper_eq, including the seam corners.
- Parametrize that outgoing face by beta into S^2 × S^2. On the new free
  face beta([a,t]) = (t, N(a)), where N(a) = (sqrt(1-norm(a)^2),a).
  On the retained old face write (x,y) =
  (R*a, sqrt(1-R^2*norm(a)^2)*t) and set beta([(x,y),1]) = (t,S(a)),
  where S(a) = (-sqrt(1-norm(a)^2),a). Both formulas agree on norm(a)=1.
  N and S are topological hemisphere parametrizations. Their coordinate
  smoothness at the equator is not asserted.
- Put cap(b) = (sqrt(1-rho^2*norm(b)^2),rho*b) in S^2, for b in D^2.
  The 3-handle is D^3 × D^2 and alpha3(s,b) = beta^(-1)(cap(b),s).
  Its attaching sphere is (p,s), p=(1,0,0), while the 2-belt is (t,p).
  These are precisely the factor spheres of InstanceOnePair.
- X is B union_alpha3 (D^3 × D^2), with the raw final faces from Layer.
  L = Sphere4 and U = Sphere4 would parametrize its two ends after the
  cancellation homeomorphism and a compatible smoothing are proved.
- Planned regular cuts are 1/3 and 2/3. A Morse height would have its
  index-2 point between these cuts and its index-3 point above 2/3.
  Lower-fixed transports would compare regular sublevels with these same
  characteristic adjunction stages.

At s=p and norm(b)=1 the 3-handle corner attaches to
2-cell (0,cap(b)), an interior point of the 2-handle free face.
This is the local compatibility test, before any construction modules.

## Field-by-field supply obligations

Names below for new lemmas are proposed statements, not existing proofs.
Every proposed construction is suspended until the compatibility test passes.

### Faces, separately for A, B and X

- lower — the image of the product lower face through preceding inclusions.
- upper — the product upper face for A, then the literal Layer.upper_eq formula.
- lower_closed — new quotient_faces_closed, compactness of the lower image.
- upper_closed — new quotient_faces_closed, union of compact retained/free images.
- disjoint — new quotient_end_disjoint, injectivity and disjoint attaching region.

### Each Layer, with k=2 and k=3 and n=1

- inclusion — adjunctionLower for alpha2 or alpha3.
- inclusion_embedding — new quotient_old_embedding for these compact Hausdorff adjunctions.
- attach — alpha2 or alpha3 above, with the redundant Fin 1 label.
- attach_embedding — new alpha2_embedding / alpha3_embedding from their formulas.
- attach_upper — new alpha2_upper / alpha3_upper by product height / beta inverse.
- cells — adjunctionCell for the same quotient.
- cells_embedding — new quotient_cell_embedding using injectivity of the attaching map.
- quotient — the identity homeomorphism of the literal adjunction model.
- old_eq — reflexivity for that model.
- cell_eq — reflexivity for that model.
- seam — the adjunction quotient relation.
- lower_eq — the defining lower face image.
- upper_eq — the defining raw outgoing face, with full FreeFace.

### Filtration

- initialFaces — the product Faces on A.
- middleFaces — the raw outgoing Faces on B.
- two — 1.
- three — 1.
- twoLayer — the alpha2 Layer just listed.
- threeLayer — the alpha3 Layer just listed.
- initialProduct — new initial_product, the product map identifying the final lower face.
- initial_lower — new initial_product_lower, second coordinate equals zero.
- initial_upper — new initial_product_upper, second coordinate equals one.
- initial_bottom — new initial_bottom, quotient inclusions preserve the lower point.

### Homology

- orientationTwo — new disk_foot_basis_two, H_2(D^2×D^3,S^1×D^3)=Z with core orientation.
- orientationThree — new disk_foot_basis_three, H_3(D^3×D^2,S^2×D^2)=Z with core orientation.
- twoBasis — new alpha2_relative_basis, the SAME characteristic map gives H_2(B,A)=Z.
- threeBasis — new alpha3_relative_basis, the SAME characteristic map gives H_3(X,B)=Z.
- two_generator — new alpha2_generator, image of its oriented relative core is basis(1).
- three_generator — new alpha3_generator, image of its oriented relative core is basis(1).

### Classes

- map — zero, after boundary coefficient 1 makes its kernel zero.
- square — new connecting_square using that kernel and the SAME threeBasis.
- faithful — new lower_relative_vanish, H_3(X,L)=0 from an actual lower-fixed product retraction.

### Marks

- ascending — beta inverse of (t,N(a)), with the SAME 2-cell.
- descending — alpha3(s,a), with the SAME 3-foot.
- ascending_embedding — new belt_tube_embedding from the 2-cell embedding.
- descending_embedding — alpha3_embedding.
- belt_eq — the beta formula for the 2-cell free face.
- foot_eq — the definition of alpha3.

### Each EndCollar, for L and U

- face — lower or upper end parametrization after the cancellation comparison.
- embedding — new end_embedding for the chosen parametrization.
- range_eq — new end_range identifying its exact face.
- smooth — new end_smooth in the chosen smoothing of X.
- collar — transported product end collar, following ProductInstance.bottomCollar/topCollar.
- zero_target — transported product zero-target lemma.
- zero_eq — transported product zero equation.
- face_iff — transported product boundary-coordinate equation.
- forward_smooth — new end_collar_forward in the SAME smooth atlas of X.
- inverse_smooth — new end_collar_inverse in that atlas.

### Each ClosedFour, at the two regular cuts

- carrier — Sphere4 and S^2 × S^2 respectively.
- topology — their existing product/subspace topologies.
- charts — existing sphere and product charts.
- compact — existing compact sphere/product instances.
- hausdorff — existing Hausdorff instances.
- manifold — existing smooth sphere/product instances.

### Each LevelCollar

- base — the corresponding ClosedFour above.
- collar — new regular_morse_collar for the chosen height and cut.
- level_source — new regular_level_source, the complete cut is in the source.
- level_target — new regular_level_target, every (p,c) is in the target.
- height_eq — new regular_collar_height, its second coordinate is the SAME height.
- forward_smooth — new regular_collar_forward.
- inverse_smooth — new regular_collar_inverse.

### Regular

- height — new cancelling_morse_height on X, with the two specified critical indices.
- smooth — new cancelling_morse_smooth.
- lower — new cancelling_height_lower, value 0 on the exact lower face.
- upper — new cancelling_height_upper, value 1 on the exact raw upper face.
- cuts — 1/3 and 2/3.
- cut_order — rational inequalities.
- regular — new cancelling_cut_submersion at both exact levels.
- collars — the LevelCollars above.
- initial — new initial_cut_homeomorph from A to the first sublevel.
- middle — new middle_cut_homeomorph from B to the second sublevel.
- initial_upper — new initial_cut_upper identifying the whole first cut.
- middle_upper — new middle_cut_upper identifying the whole second cut.
- initial_transport — new initial_lower_fixed_transport.
- middle_transport — new middle_lower_fixed_transport.
- initial_start — first regular realization is its time-zero endpoint.
- initial_end — SAME composite characteristic inclusion is its time-one endpoint.
- middle_start — middle regular realization is its time-zero endpoint.
- middle_end — SAME threeLayer.inclusion is its time-one endpoint.
- initial_fixed — transport fixes every lower point throughout.
- middle_fixed — transport fixes every lower point throughout.

### Each StandardHandleSmooth and its CollaredFace subrecords

- charts — new disk_product_corner_charts, standard product disk charts.
- manifold — new disk_product_corner_manifold.
- euclidean_smooth — new disk_product_coordinates_smooth.
- euclidean_tangent — new disk_product_coordinates_injective.
- boundary_eq — new disk_product_boundary, Foot union FreeFace.
- foot_collar — radial first-factor collar, including its corner.
- free_collar — radial second-factor collar, including its corner.
- CollaredFace.charts — standard sphere-times-disk four-dimensional halfspace charts.
- CollaredFace.manifold — their smooth product manifold instance.
- CollaredFace.smooth — new disk_face_smooth for its literal inclusion.
- CollaredFace.tangent_injective — new disk_face_tangent_injective.
- CollaredFace.collar — the corresponding radial partial homeomorphism.
- CollaredFace.zero_in — new radial_zero_target.
- CollaredFace.zero_eq — new radial_zero_eq.
- CollaredFace.face_iff — new radial_face_iff.
- CollaredFace.forward_smooth — new radial_collar_smooth.
- CollaredFace.inverse_smooth — new radial_collar_inverse_smooth.

### OneTriad

- compact — new adjunction_compact, compactness of the two finite adjunctions.
- hausdorff — new adjunction_hausdorff for the closed attaching relations.
- manifold — new cancelled_triad_manifold, SUBJECT TO THE LOCAL COMPATIBILITY CHECK.
- lower_manifold — existing Sphere4 instance.
- upper_manifold — existing Sphere4 instance.
- faces — the final raw Faces above.
- boundary_eq — new cancelled_boundary, intrinsic boundary equals those exact ends.
- lowerCollar — lower EndCollar above.
- upperCollar — upper EndCollar above.
- resident — an existing sphere unit vector.
- filtration — the SAME two adjunction layers above.
- homology — the SAME characteristic bases above.
- classes — the SAME connecting-map class lift above.
- marks — the SAME characteristic belt/foot tubes above.
- regular — the SAME regular-cut data above.
- twoSmooth — the standard 2-handle corner data above.
- threeSmooth — the standard 3-handle corner data above.
- two_cells_smooth — new characteristic_two_smooth in the final smooth X.
- three_cells_smooth — new characteristic_three_smooth in the final smooth X.
- two_cells_tangent — new characteristic_two_immersion, full rank even on its free face.
- three_cells_tangent — new characteristic_three_immersion, full rank even at its corners.
- two_attach_smooth — new regular_alpha2_smooth.
- three_attach_smooth — new regular_alpha3_smooth.

## Compatibility test before construction

The candidate obstruction concerns the conjunction of two_cells_smooth,
three_cells_smooth, three_cells_tangent, StandardHandleSmooth's standard
Euclidean-coordinate immersion, and threeLayer.upper_eq (full free face).
At the explicit corner above, the entire 3-foot near that corner is in an
interior patch of the 2-free face. A boundary defining coordinate of X is
nonnegative. Its restriction to that smooth, two-sided 2-free-face patch
has a minimum at the corner, so its differential vanishes. The seam then
kills the normal derivative in every 3-foot direction. The full 3-free
face lies in the smooth final upper boundary, so it kills the normal
derivative in every 3-free direction. Those two distinct face tangent
hyperplanes span the five-dimensional handle tangent space. Thus the
3-cell derivative has image inside a four-dimensional hyperplane and
cannot be injective. An archived compiled probe will test this argument.
If verified, construction stops under item 1 and the exact incompatible
fields are reported without altering the target.

## Completed compatibility decision

The archived LocalCornerObstruction probe 008 passed and the module
officially compiled with exit 0. CornerModel probe 011 and its official
build also passed. The rank obstruction applies to the explicit corner
described above. Construction stopped under item 1. REPORT.md gives the
exact field conflict and distinguishes the kernel-checked local theorem
from the written manifold-chart derivation. The requested triad and
boundary theorem remain absent. The obstruction audit probe 012 passed.
