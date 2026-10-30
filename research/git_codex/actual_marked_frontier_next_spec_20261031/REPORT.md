# Actual prescribed marked frontier: precise next construction

Task CX-ACTUAL-MARKED-FRONTIER-SPEC-20261031, registered by integration a87928d90787f04dcd58cbc161e3159181c5c2c7. This is a read-only mathematical/interface diagnosis. No new Lean theorem, compilation, producer, independent acceptance, framing-zero result, relative block homeomorphism, or original Poincare completion is claimed. The parent is separately proving `ActualUnitCapWholeOuterMark.unitWholeOuterMarkTarget`; that unit exterior adapter is not repeated here.

## 1. Actual present interfaces and the invalid shortcut

In `actual_original_marked_boundary_nonlinear_overlap/source/SameGMarkedOverlapTarget.lean`, `Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.SameGMarkedOverlap` gives a genuine same-G inverse chart and a partial diffeomorphism `coordinates` (Xi) with:

```lean
coordinates_formula : ∀ p, coordinates p = chart.symm (markedBoundaryPhysical c β p)
physical : ∀ p ∈ markedBoundaryAnnulus placed.placed.child.delta ×ˢ
  ball (0:ℂ) placed.placed.child.radius,
  G.H (coordinates p) = markedBoundaryPhysical c β p
zero : ∀ z ∈ markedBoundaryAnnulus placed.placed.child.delta,
  coordinates (z,0) = (z,0)
```

Here `markedBoundaryPhysical c β (z,w) = c(z,β+w)` is the actual independently marked map Gamma. The zero law holds on an **open annulus**, not just on the unit circle. Its open domain is essential for the full horizontal derivative, including the radial direction.

The structure deliberately does **not** give `‖(coordinates (θ,w)).1‖=1`. Therefore neither Gamma's containment in the SAME fixed cut range nor its equality with that cut's outer parametrization follows. Equality on the zero section, equality of derivatives, or a setwise normal-tube neighborhood does not supply that pointwise whole-product assertion.

A local smooth model shows why the implication is false: take cap(z)=(z,0), free G.H=id, beta=0, and the marked chart c(z,w)=(z+epsilon*w,w), epsilon>0. Then Xi=c, it fixes the entire zero plane, is a smooth invertible shear, and has normal block A=id. At theta=1 and any sufficiently small positive real w, the marked point has base norm 1+epsilon*w>1. It is outside the unchanged disk×normal-disk cut. This is an analytic local diagnostic, not a machine-checked counterexample to the original theorem. It shows even zero normal winding would not justify an unchanged-cut whole-frontier identity.

The parent's new free outer formula correctly identifies `G.H(theta,w)` with the model outer mark at reflected base `FiniteKinkPorts.outerRadius n • conj(theta)` and SAME chi(w). It does not identify `G.H(Xi(theta,w))` with that point. The reflection is a base-orientation convention that must remain explicit.

## 2. Recommended genuine next raw: annular jet isotopy retaining the normal loop

The useful next proof constructs an actual nonlinear family from the real coordinate map. It does not ask for a successful isotopy or assume an annular loop is nullhomotopic. The parent has now registered a new mathematical author in `actual_annular_normal_jet_isotopy`; the following is its appropriate generic contract.

For f : complex×complex → complex×complex, define the actual continuous-linear blocks

```lean
A_f z := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
  ((fderiv ℝ f (z,0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
B_f z := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
  ((fderiv ℝ f (z,0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))
J_f p := (p.1, A_f p.1 p.2)
Psi_f q := (1-q.1) • J_f q.2 + q.1 • f q.2
```

These names are specification notation, not a claim the declarations already exist. `ActualFootProductIsotopy.kNormal` and `kShear` already define the exact A and B expressions in `actual_original_full_foot_product_isotopy/source/FootIsotopyTarget.lean`; they can be reused rather than duplicated. `nativeLinear` from the older native-normal-linearization packet is **not** J_f: it retains the shear B in its first component.

Minimal generic inputs:

```lean
(f : ℂ × ℂ → ℂ × ℂ) (O : Set ℂ) (rho : ℝ)
(S : Set ℂ) (V : Set (ℂ × ℂ))
(hO : IsOpen O) (hrho : 0 < rho)
(hf : ContDiffOn ℝ ∞ f (O ×ˢ ball (0:ℂ) rho))
(hzero : ∀ z ∈ O, f (z,0) = (z,0))
(hInv : ∀ z ∈ O, (fderiv ℝ f (z,0)).IsInvertible)
(hS : IsCompact S) (hSO : S ⊆ O)
(hV : IsOpen V)
(hAxisV : (fun z : ℂ => (z,(0:ℂ))) '' S ⊆ V)
```

Required **outputs**, obtained from those inputs:

1. `A_f z` is invertible for every z in O; its actual operator-valued family is smooth on O, and its actual inverse family is smooth there. No successful family of linear equivalences is an input.
2. Psi is jointly smooth on `univ ×ˢ (O ×ˢ ball 0 rho)`, fixes `(z,0)` for every real time and every z in O, starts at J_f and ends at f.
3. The literal zero derivative formula, for all real t, is
   `D Psi_t(z,0) (u,v) = (u + t • B_f z v, A_f z v)`.
   Thus every real-time zero derivative is invertible, without any winding or orientation-zero condition.
4. `Nonempty (ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom Psi_f O rho S V)` using the actual existing compact-time/core producer. This outputs one positive common radius, an open base around S, an open time neighborhood of [0,1], genuine all-time open embeddings, augmented injectivity and whole-image control in V.

Plain real time t is sufficient. A smooth-transition time substitution can be added later when needed, but is not needed to prove this generic leaf or to fit the existing all-real-time hypotheses.

### Why the derivative argument is valid

Because hzero holds on OPEN O, differentiating the restriction z↦f(z,0) gives `Df(z,0)(u,0)=(u,0)`. Thus `Df(z,0)` has block form `[[Id,B],[0,A]]`. Invertibility of the full block map forces A invertible: injectivity follows by comparing `(0,w)` with `(B w,0)`; surjectivity follows by taking the second coordinate of the full inverse applied to `(0,v)`. Its actual inverse is `A_inverse v = (Df(z,0).inverse (0,v)).2`. Smoothness of fderiv on an open product and smoothness of operator inversion give smooth normal/inverse families.

Differentiating z↦A(z)w at w=0 removes the derivative-of-A term. Therefore `DJ_f(z,0)(u,v)=(u,A(z)v)`, and linear interpolation has the displayed triangular derivative. Its explicit inverse on a target pair `(u,v)` is `(u-t • B(z)(A(z).symm v), A(z).symm v)`.

This is **not** the incorrect claim that a convex interpolation of diffeomorphisms is globally diffeomorphic. The actual compact uniform-zero-family theorem is used to shrink to a genuine whole-product embedding room around S and [0,1]. No assertion is made outside that room.

## 3. Exact reuse DAG and APIs

| Leaf | Actual existing support | New obligation |
|---|---|---|
| Open-axis horizontal jet | `ActualNativeNormalLinearization.native_horizontal_jet`, `actual_original_full_foot_normal_linearization/source/NativeNormalJetCore.lean:15` | Instantiate with center=0; derive full triangular block from the open-axis equality |
| Smooth normal/shear coefficients | `native_derivative_smooth`, `NativeNormalSmoothCore.lean:14`; `ContDiffOn.fderiv_of_isOpen`, `.clm_comp`, `.clm_apply` | Restrict the derivative to `(z,0)` on O, produce A/B and J_f smoothly |
| Smooth actual inverse | Mathlib `ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`, `Analysis/Calculus/ContDiff/Operations.lean:870` | Derive A invertible first; compose the actual inverse map on O; do not assume it |
| Explicit interpolated zero jet | Existing `native_linear_hasFDeriv` and `native_interpolation_jet` illustrate the complete-jet proof | J_f differs from nativeLinear, so compute the fibre-only derivative and triangular inverse explicitly |
| One common all-time whole room | `ActualUniformZeroFamilyRoom.uniformZeroFamilyRoomTarget_holds`, `actual_uniform_zero_family_room/source/ZeroFamilyRoomCore.lean` | Feed literal Psi, smoothness, zero law, triangular invertibility; use arbitrary compact S, not a contractible ball assumption |
| Actual Gamma consumer | `SameGMarkedOverlap.coordinates_source`, `.zero`, `.coordinates_in_tube`, `.physical`; `SubcoreTube.image_in` | Instantiate with S=unit sphere and prove actual G.H-composition endpoint/zero/whole-open-image formulas |

Do not redevelop IFT, compact injection rooms, ODE flows, or the old foot path. The old foot path's `radialSource center t z` contracts an expanded BALL and uses `center_normal=Id`; that is not a valid annular-loop-to-identity argument. The new annular family retains A(z) at every time and therefore retains its possibly nonzero homotopy class.

## 4. Exact actual-Xi instantiation

Let `Dov : SameGMarkedOverlap cap g C P G c beta a Smark Rmark U` be the **same** already-produced overlap. Use:

```lean
f := Dov.coordinates
O := markedBoundaryAnnulus Dov.placed.placed.child.delta
rho := Dov.placed.placed.child.radius
S := sphere (0:ℂ) 1
V := Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius
```

The double `.placed` is real: `Dov.placed` is a `PlacedMarkedBoundary`, whose `.placed` is a `MarkedBoundaryRefinement` with `.child`.

- O is open because it is a positive metric thickening. The compact sphere lies in O by `child.delta_pos` and distance zero.
- Positive rho is `child.radius_pos`.
- `Dov.coordinates_source` places the entire OPEN product in the partial diffeomorphism's source. Its smoothness/invertible derivative apply at every `(z,0)` in that product, not merely to a circle tangent. Its self-model partial diffeomorphism uses `ICoord`; ordinary native ContDiff/fderiv conversion must be explicit if the elaborator needs it.
- `Dov.zero` is exactly the needed open-axis identity.
- V is open, and `tube.source_contains`/`tube.radius_pos` place the whole zero circle in it.
- Carry the already-supplied original equality `hfree : G.jets.free.H = G.H` when using `tube.image_in`: that field belongs to `sameGDiskFamily`, whose H is `G.jets.free.H`. The bare `SameGMarkedOverlap` structure does not itself store hfree, although its producer required it. The original normalization supplies it internally from its two endpoint equalities; it must not be hidden or forgotten.

The actual wrapper should OUTPUT genuine all-time physical embeddings `G.H(Psi_t p)` into the SAME U (via the same tube chart and hfree), zero `=cap z`, and whole endpoint equalities:

```lean
G.H (Psi_0 (z,w)) = G.H (z, A_f z w)
G.H (Psi_1 (z,w)) = markedBoundaryPhysical c beta (z,w)
```

Shrink to a literal annulus and a closed half-radius if a closed solid-torus family is requested; compactness and the output open base permit this. Do not enlarge the original selected marked torus or change its c/beta/parameter labels. Caller obstacle avoidance can be added by a genuinely open coordinate V derived from the original compact/closed obstacle theorem; arbitrary `SameGMarkedOverlap` alone does not provide those original cap/g compactness hypotheses.

At the circle, a separate native inverse-chain-rule leaf should identify A with the SAME `NormalizedMarkedComparison.transition.symm`. `MarkedComparisonNormalCore.markedComparison_fderiv` and `markedNormalTransition_actual` identify the forward normal block, while Xi is the actual inverse marked coordinate germ. Then `reading_value` identifies `A(theta)1` with the actual obstruction reading. This is a comparison/transport statement, not zero winding.

An original-only consumer can append this actual family to the SAME `NormalizedRealizedWithUnitWholeCut` witness, retaining epsilon/N/Z/G-prime/old Ready/U/cuts/finite labels/signs and all fields. The new generic data, frame inverse identities and room must all be supplied internally. No chosen successful isotopy, frame-nullhomotopy or ambient extension becomes an added original-theorem premise.

## 5. What still separates this from a relative standard block

The next raw above is genuine new geometry but not the entire marked-frontier theorem:

1. `A(theta)` maps a fixed round normal disk to a generally theta-dependent **ellipse**, not onto the same fixed round normal disk of `FiniteKinkPorts.OuterTorus`. One still needs an explicit entire-fibre-domain normalization retaining the O(2)/integer loop (e.g. actual polar/positive-factor normalization, or a TOP radial ellipse normalization with its own continuity/homeomorphism proof). A pointwise angular or derivative equation does not solve this full-disk issue.
2. A family of collar embeddings is not automatically an ambient compactly supported isotopy. DG already supplies `PartialDiffeomorph.exists_contDiff_compact_isotopy_eqOn_fibers_of_fixed` in `Topology/Diffeomorph/CompactLocalIsotopy.lean:124`, and its preserving-linear-map precursor at line12. These require a genuine spacetime partial diffeomorphism, fixed-set AND inverse-reflection properties, compact source and whole trace containment. The uniform-room augmented injection plus joint smooth/invertible augmented derivative is a promising way to build that partial chart. Those inputs must be proved; don't call the existing theorem with a selected path as a new deep success assumption.
3. A coordinate isotopy supported inside the actual free tube can be conjugated by its actual chart and extended by identity only after proving whole support/domain preservation. No new ambient-X extension theorem was located or verified in this bounded read. It is not already supplied just because a coordinate path exists.
4. The honest final relation has the shape `Phi_1 (G.H(theta, normalParam(theta,w))) = Gamma(theta,w)` for a constructed ambient/relative map and explicit normalParam. It is not the false unchanged relation `G.H(theta,w)=Gamma(theta,w)`. Any moved physical cut must retain a literal identified source/model and documented transported marking, not be silently renamed the old Rc.
5. The fixed finite block target `ActualReembeddingContract.BlockMappingCylinderPresentation` identifies its negative face **setwise** as range(correctedMark). `FiniteCorrectedOuterMark.range_correctedMark` explains why arbitrary outer twists preserve this set. It does not extend an arbitrary nonzero boundary twist over the whole block relative the core or prove a parameterwise actual-Gamma comparison.
6. `NormalizedMarkedComparison.extension_iff` still says extension iff actual integer=0. No theorem here computes that integer or shows it vanishes. The prescribed Whitney frame, native push-off/Euler signed accounting, embedded Whitney/DET, infinite Casson/controlled shrinking and actual marked handle cancellation remain distinct unproved inputs toward the full original theorem.

## 6. Required evidence for any subsequent acceptance

Freeze the exact new generic/actual target before proving it. Compile real sources with official Lean4.35 under existing finite guards; audit owned declarations/std3/safety and actual supplier closure; bind successful receipts to source bytes. Preserve the same actual Xi/open annulus/old witnesses and the possibly nonzero normal class. Independent review should explicitly test the shear local model and the variable-ellipse issue. This report does not supply new compilation evidence or authorize automatic old queue revival.
