# Actual half-disk ordinary-position producer: precise remaining contract

2026-10-17. Read-only review of the named old sources; new CompactOrdinaryPosition is separately authored by explicit subsequent assignment. No complete original-filling producer is claimed here.

## Decision and exact reuse

Produce a globally smooth disk on the actual closed half-disk H BEFORE composing with phi. This avoids extending every Sard and finite-pair induction to two nonsmooth corners.

- CorneredSelfSeparation.lean:17, exists_small_separated_doublePerturbation: actual protected local injectivity plus compact regular buffer gives uniform near-diagonal separation for every small double-cutoff parameter. It DOES NOT select generic parameters or perform the full self/external finite induction.
- FiniteWhitneySelfPosition.lean:22 and ReusableFiniteWhitneySelfPosition.lean:23: produce actual finite self-exception sets, but require global smoothness and immersion on the whole closed ball. They cannot be applied directly to d composed with phi.
- CompactWhitneySelfPosition.lean:23: now supplies the actual arbitrary-compact-H replacement. A real ambient regular buffer is constructed; the perturbation has GLOBAL derivative control. Control only at an arbitrary nonconvex compact S would be insufficient.
- TwoSidedOrdinaryPosition.lean:129: same final map, compact-core finite external hits, transverse difference derivatives and uniqueness on BOTH the whole disk and the whole external source. Its protected mixed-triple condition is an explicit initial condition, not already derived from a boundary collar.
- CompactOrdinaryPosition.lean now gives the arbitrary compact-S versions. Its fourth theorem, exists_relative_two_sided_ordinary_position_of_protected_curves, actually calls the new RelativeCurveAvoidance and discharges hprotected; it does not ask for boundary values to have unique fibres in the whole original disk.

The fourth theorem's precise new input is:
  gamma : kappa -> Real -> Complex^2, all differentiable, Countable kappa;
  forall i w in S, w notin W -> forall u,
    delta w = f_i u -> exists j t, delta w = gamma_j t.
The remaining old inputs are: delta globally smooth and immersed on compact S, proper globally smooth self-transverse external planes, delta-self-transversality on S, external transversality on K, K compact inside allowed open W, and W subset S.
Its output is the SAME final g with finite self E, complete S-fibre uniqueness away from E, finite transverse external coincidences on K with unrestricted external source, both ordinary-source conclusions, small C0/C1 error and unchanged germs outside an actual compact subset of W.
It first avoids curves while preserving self/external transversality, derives hprotected from fixed germs, then invokes two-sided position.

No old CountableCurveAvoidance source was found in the checked local trees. FinitePointAvoidance is not a direct replacement: a curve image is generally uncountable. Root's actual RelativeCurveAvoidance correctly uses CountableImageAvoidance on (z,t) -> delta(z)-gamma_j(t), dimension 3 < 4.

## One actual producer still to assemble

Suggested target: exists_ordinary_halfDisk_filling_of_actual_boundary.
Input: original continuous d; globally smooth boundary germ sigma; open J containing the ENTIRE diameter and upper semicircle Gamma; EqOn d sigma J; actual protected-collar immersion/self-position and full external membership facts; proper normal external surfaces; selected ordinary exit and required mutual-disk boundary data.
Output: one globally smooth d1, unchanged original germs near Gamma, arbitrarily small C0 error on H, finite E subset H with complete H-fibre uniqueness off E; ALL strict-half-disk external hits finite, transverse and ordinary on BOTH source sides.
Do not input final E, final ordinarity, or a finished clearing step.

Executable assembly:
  relative smooth/immersed patch filling
  -> compact simultaneous self/external position
  -> the fourth ordinary consumer above
  -> actual phi image/derivative/exception transportation
  -> ActualFamilyEndpointClearing.exists_finite_family_clearing_of_actual_geometry.

Cell's new CompactSimultaneousPosition exists_relative_simultaneous_filling has now been directly compiled, supplying self/transverse position rather than assuming it. Its final author gate was pending when this note was written.

## Conditions that must really be discharged

1. Original d may be arbitrary continuous OUTSIDE H. A globally smooth output cannot retain all those exterior germs. First choose a smooth cutoff rho=1 on compact H minus J, with support in strictH, and set D=sigma+rho*(d-sigma). Then D=d on all H, equals sigma near Gamma and outside an interior compact set. Existing ContinuousWhitneyFilling can smooth this actual preparation relatively. Only error on original H matters.
2. K compact inside W does NOT imply all strictH hits lie in K. Use nested cores K0 inside W inside K1 inside strictH: preserve the clean compact transition annulus by a uniform positive C0 distance to the CLOSED external target; outside K1 use exact fixed germs. Alternatively derive an equivalent actual clean-collar localization. Do not silently replace whole interiorHits by compact-core hits.
3. Avoiding sigma(Gamma) on K DOES discharge mixed protected triples when every protected external hit lies on Gamma. It does NOT fix a nontransverse self-coincidence between TWO protected boundary branches. Such an unchanged bad pair cannot be repaired by a relative perturbation. Verify the actual Whitney arcs/collar provide protected self-position. Boundary-only embedding, when available, is different from the prohibited assumption of whole-disk uniqueness of boundary values.
4. The current two-sided input is f_i : Complex -> Complex^2. The real clearing entrance permits general ChartedSpace Complex N. Passing from proper f:N to finitely many actual charts and recovering WHOLE fibres still needs a genuine compact-preimage/source-chart argument, not treating local charts as globally proper planes.
5. The actual clearing entrance (ActualFamilyEndpointClearing.lean:59-84) additionally needs finite mutual-disk intersections/no-triples and a selected ordinary exit germ. A single-disk ordinary producer does not manufacture these family data.

## Read snapshots

research/core_reembedding/CorneredSelfSeparation.lean: 1cd4f8f2836a5984d4584bb9a1aa0b1491df62783547d7538840965d225eab22
research/core_reembedding/FiniteWhitneySelfPosition.lean: 05580e851f9c4aa4161a01563a945cc30848f1878cd3863197e7f3574fe15191
research/core_reembedding/TwoSidedOrdinaryPosition.lean: ef02db5aaf99cf5aaaf891c238bf273738508455c258e399a84a7f7c2ce56163
research/core_reembedding/ActualFamilyEndpointClearing.lean: c2c8d577d8a493fc5ef297206b9ec1ef639501c806fe5edbe9b56daac69b5db1
research/core_reembedding/ActualFamilyRegularHomotopy.lean: e634beb211cda65ca82ecca6941923ce7e400d487b901c66da36a442af7a3927
research/core_reembedding/ContinuousWhitneyFilling.lean: fc1ab3df99bb2b56ca9a7ae6f5c02940c44c10f7edb52c357538df0975e04f56
research/core_reembedding/MixedTriplePosition.lean: db41df13d8a36b877c8d9fc2fb6abb9334ea981928e64d292a3ef944372aec1b
