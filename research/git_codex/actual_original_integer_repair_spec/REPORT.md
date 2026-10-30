# Read-only route audit: actual integer, finite standard cut, and genuine next consumer

No Lean proof/source edit, rebuild, environment edit, queue revival or agent was used. This report preserves the current unit-cap/normalized-G/mark/U/ledger. It is a bounded diagnosis, not a new theorem or a mathematical-open claim.

## Decision and priority

The immediate genuine finite-block consumer is **finite planar source-disk/closed-foot normalization**, not another arbitrary-integer wrapper and not a zero-obstruction assertion. The existing transported whole-cut theorem still takes its actual h/B/full-foot formulas as inputs. After those are supplied, literal matching of the independently prescribed current mark to a standard/twisted model is another genuine geometric consumer. A relative normal-Euler/signed-double-point comparison is relevant to that marking match or to a later framed Whitney operation; it does not replace the missing source-disk geometry.

The current cap's integer is neither proved zero nor forced zero by normal triviality or full nonlinear collar overlap. The explicit finite block already has a generally nonzero corrected parameter marking. Therefore do not freeze a target asserting `D.integer.value=0`, or even equality to the signed-kink correction, for arbitrary cap/mark inputs.

## Current actual integer: exact meaning

`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_same_cap_boundary_frame/source/NormalizedMarkedComparisonTarget.lean:20`, namespace `Poincare4D.ActualOriginalSameCapBoundaryFrame`, defines `NormalizedMarkedComparison cap P G c β M` with:

```lean
reading : C(Circle,Punctured)
reading_value : ∀ u, (reading u).val=(transition u).symm 1
sigma_free_value : -- the genuine quotient coordinate of M.sigma is reading
integer : ActualIntegerFramingObstruction.IntegerLoopData reading
extension_iff : HasNonzeroExtension M.sigma ↔ integer.value=0
```

`normalizedMarkedComparisonTarget_holds` in `NormalizedMarkedComparisonMain.lean` constructs those fields using the SAME actual G-free frame and independently marked section M.sigma. `ActualGFrameBoundaryObstruction.actualGFrameBoundaryObstructionTarget_holds` in `actual_g_frame_boundary_obstruction/source/GFrameBoundaryObstructionMain.lean` gives the actual quotient-coordinate extension/nullhomotopy criterion. Neither evaluates the integer geometrically as zero or a signed-double-point sum.

The exact integer is an argument-lift winding, not an arbitrary label. `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_integer_framing_obstruction/source/ActualIntegerFraming.lean` supplies `IntegerLoopData.value_eq_integerWinding`, `actual_extension_iff_integer_zero`, and at line83:

```lean
theorem integer_zero_coordinate_independent
    (D D' : ActualIntegerFramingData d hd S E sigma) :
    integerWinding D.loop=0 ↔ integerWinding D'.loop=0
```

Its source explicitly does not assert invariance of the signed integer under orientation reversal. A signed relative-Euler formula must account for the actual G-free frame orientation relative to the complex source orientation and incoming ambient orientation, not merely assume the integer has the native intersection-sign convention.

`WindingTwists.lean` in that same directory already supplies `standardTwist (m:ℤ)`, `integerWinding_standardTwist m : integerWinding (standardTwist m)=m`, homotopy invariance, and `standardTwist_null_iff`. These are coordinate-loop theorems, not physical cap repair producers.

A basic obstruction check is the trivial normal bundle over a disk with prescribed boundary section u↦u^m. It is a free trivial bundle for every m, but the prescribed nonzero boundary section extends nonvanishingly exactly when m=0. Even positive real normal changes can carry this winding: C(u) can be complex multiplication by u^(-m), giving C(u)^(-1)(1)=u^m. A flat cap with an annular marking `(z,w)↦(z,z^m w)` illustrates the same distinction while retaining a full nonlinear collar. This is an explanatory sanity check, not a claimed new Lean counterexample. Thus cap signs alone cannot determine an arbitrarily chosen marked section's integer.

## Exact finite standard-cut suppliers and their still-visible inputs

All paths below start `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/`.

- `actual_standard_local_cut/source/StandardLocalCutTarget.lean`: `ActualStandardLocalCut.standardLocalCutTarget`, proved in `StandardLocalCutCore.lean`, takes actual P/G, signedSwap, CutRadius and a positive upper radius. It produces a SAME-G `RealizedCut`, common radial map and every `LocalSignedComparison`. It has **no sigma, integer or zero-framing premise**. `canonicalStandardLocalCutTarget_holds` in `CanonicalStandardLocalCut.lean` internally supplies normalization/signedSwap under actual oX. This is local comparison, not a whole marked block.
- `actual_whole_finite_cut_comparison/source/WholeFiniteCutTarget.lean`: `ActualWholeFiniteCutComparison.transportedWholeFiniteCutTarget`, proved by `_holds` in `WholeFiniteCutCore.lean`, still explicitly requires:

```lean
(h : S ≃ₜ closedBall (0:ℂ) (FiniteKinkPorts.outerRadius n))
(B : OutsideBase G a ≃ₜ FiniteKinkPorts.Base n)
(hBmap : ∀ z, (B z).val=(h z.val).val)
(χ : ℂ ≃ₜ ℂ) -- fixes 0, transports both actual radii, commutes with conjugation
(∀ u, ‖u‖=a → χ u=(GlobalSelfPlumbing.portRadius/a) • star u)
(∀ i side u (hu:‖u‖≤a),
  (h ⟨center (i,side)+u, ...⟩).val =
    FiniteKinkPorts.center (κ i,side)+(GlobalSelfPlumbing.portRadius/a) • star u)
```

It then constructs whole outside/trace/local comparison maps and a `WholeFiniteCutComparison` for the SAME actual RealizedCut R. No integer condition occurs. The plain `wholeFiniteCutTarget` assumes those component maps and full trace squares explicitly.
- `actual_whole_finite_outer_mark/source/WholeFiniteOuterTarget.lean`: `ActualWholeFiniteOuterMark.wholeFiniteOuterTarget`, proved by `_holds`, additionally fixes **complexLens** source and lower/upper exterior-boundary formulas. Its final literal equality is `realizedMap ... (outerMark sign (standardOuter ... θ w)) = G.H (boundaryParameter e θ w).val` for every θ and closed normal parameter w. This is the free G marking on that lens, not the current unit-cap independent Gamma or correctedMark comparison. A unit-disk original adapter and actual source-foot normalization are still genuine obligations.

The historical `CX-CODEX4-ACTUAL-GLOBAL-SOURCE-NORMALIZATION` TASK and `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_global_source_normalization/source/GlobalSourceTarget.lean` were inspected read-only. Their `actualGlobalSourceNormalizationTarget_holds` is the already supplied **4D supported K_t normalization**, fixing every `(z,0)` and the entire frontier, then defining H'=G.H∘K₁. It cannot move the original planar centers or supply h/B. The similar name is not the missing planar disk/foot normalization. No historical writer is restarted.

## Explicit finite block and arbitrary integer model marks

`dbd9f7237b4abe6dd075ef2f7838fe348f081f9b` supplies `ActualKinkyBlockMappingCylinder.actualBlockMappingCylinderTarget_holds` in `actual_kinky_block_mapping_cylinder/source/KinkyBlockCylinderMain.lean`. Exact target:

```lean
∀ (n:ℕ) (sign:Fin n→Bool),
  Nonempty (ActualReembeddingContract.BlockMappingCylinderPresentation sign)
```

`actual_reembedding_contract/source/ReembeddingCoreTarget.lean` defines `negativeFace sign = range (FiniteCorrectedOuterMark.correctedMark sign)`. Its presentation requires a whole mapping-cylinder homeomorphism, pointwise core and positive-boundary equations, the actual corner image, edge projection and **set equality** for the entire negative cylinder. It does not take current cap, sigma, D, integer=0 or a parameterwise Gamma comparison. Thus it is a set-relative explicit model theorem, not an identification of the current marked neighborhood with that model.

Primary existing model APIs are in `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/`:

- `FiniteOuterTorusTwist.lean`: `outerTwist (n:ℕ) (m:ℤ) : OuterTorus n ≃ₜ OuterTorus n`, with literal base/normal formulas, full disk norm preservation, center fixing, addition, inverse and boundary identities. `productTwist` uses existing `closedSolidTorusTwist`. This realizes every integer as an actual full solid-torus parameter map; it is not a disk-interior/cap repair.
- `FiniteCorrectedOuterMark.lean`: `correction sign = (-2:ℤ)*∑ k,(if sign k then -1 else 1)`; `correctedMark sign = outerMark sign ∘ outerTwist n (correction sign)`. It supplies whole-product formula, closed embedding, same range as outerMark, same boundary image and `normalCircle_winding_positive = correction sign`. The generally nonzero correction is not the current D's computed value.
- `FiniteCorrectedIndex.lean`: `FiniteCorrectedSection.normalIndex_eq_signed_sum` proves the above value for the **explicit model normalField** by its actual zero determinants; it does not mention the current cap or M.sigma.
- `FinitePeripheralHomotopy.lean`: winding/count equality gives homotopies of explicit peripheral curves. Its source explicitly does not assert ambient isotopy or a preferred framing. A boundary-curve homotopy is not a full marked-pair homeomorphism.

Composing outerMark with an arbitrary outerTwist m keeps its whole image and zero circle. Consequently an arbitrary integer-twisted parameter mark can be represented on the same underlying model, and its set-relative mapping-cylinder data are unaffected by the image equality. What is **not supplied** is a homeomorphism of the actual realized cut with the fixed model carrying the independently fixed current Gamma parameter map to that twisted mark. Equality of integer classes alone is not that whole-map theorem. No extension of an arbitrary boundary twist over the entire finite block relative to its fixed core is inferred from the solid-torus homeomorphism.

## Existing repair / sign APIs and their actual domains

- `actual_original_zero_prescribed_framing/source/ZeroPrescribedMain.lean`: `ActualOriginalZeroPrescribedFraming.originalZeroPrescribedFramingTarget_holds` produces some integer m and `Z : ZeroPrescribedCorrection ... m`. Its output zero winding and extension are for **Z.disk.beta on complexLens**, with the transported literal old theta. It requires ProtectedGenericDisk/OpenWholeCollar/NativeRoom/lens data, not the present arbitrary unit cap/G'/independent M.sigma. It changes the disk.
- `actual_integer_original_euler/source/IntegerEulerMain.lean`: `ActualIntegerOriginalEuler.integerOriginalEulerTarget_holds` proves a real insertion difference `newWinding = oldWinding + orientationSign(actualTransition ...)*m`, under the actual protected-lens insertion and coordinate matching. `actual_prescribed_relative_euler_assembly/source/PrescribedEulerMain.lean` supplies the earlier single-patch relative difference too. These are proved applicable-domain results, not a current-cap total signed-double-point formula.
- `actual_zero_correction_ledger/source/ZeroLedgerCore.lean`: `ActualZeroCorrectionLedger.originalZeroLedgerTarget_holds` retains the old protected family, actual inserted disk and post-insertion ledger/whole collar. Its crossing conclusion is `NativeIntegerOriginalSheetCrossings` on that same lens replacement. It does not identify it with the current unit cap, preserved P/G/U, or D.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_integer_smooth_prescribed_boundary_germ/source/IntegerSmoothGermZeroConsumer.lean`: `zero_prescribed_correction_smooth_germ` supplies a smooth anchored normal germ for the SAME Z.disk.beta, not the current cap.
- `actual_integer_signed_crossing_next_spec/source/IntegerSignedCrossingTarget.lean` contains native signed crossing/ledger **raw definitions**. No corresponding `_holds` producer was found by exact-name searches in the inspected Codex source roots. They cannot be counted as completed current sign-ledger suppliers. Current incoming orientation and normalized signedSwap also do not, by themselves, evaluate D.integer.

No existing source lemma was found evaluating the current independent marked unit-cap integer by the actual native signed-double-point ledger, or producing an allowed same-current-cap cusp/kink/boundary repair with the whole current ledger and old U retained. This is a repository applicability gap, not a claim that the mathematics is open. Reframing a free global bundle or reparametrizing the actual marked chart would not silently solve prescribed extension.

## Minimal valid next raw: actual planar configuration first

The immediate bounded raw should consume the SAME actual `G : CompatiblePlumbingData cap disk P`, fixed enumeration `κ:P.representatives≃Fin n`, and actual `a, ha:CutRadius G a`; output h/B, not assume them. It should require/prove:

1. `h : disk ≃ₜ closedBall 0 (FiniteKinkPorts.outerRadius n)` with the exact whole prescribed exterior circle formula;
2. the full closed-foot affine-conjugation formula displayed above for every actual `(i,side)` and all `‖u‖≤a`, preserving labels and the SAME closed feet;
3. `B : OutsideBase G a ≃ₜ FiniteKinkPorts.Base n` and literal hBmap; handle n=0 genuinely;
4. reuse a reflected common radial map χ and its exact whole foot/normal-disk transport to discharge the existing whole-cut consumer without replacing cap/G'/R/U/ledger.

**Orientation consistency is part of raw validity.** For nonempty feet the demanded conjugation reverses planar orientation on an open foot. A global disk homeomorphism must then have reversing exterior circle degree. Do not simultaneously prescribe `h(z)=outerR*z` on the unit exterior circle. A consistent choice is `h(z)=outerR*conj z` there, with the induced actual boundary reparameterization recorded explicitly in the later unit-cap outer-mark comparison. Existing `ActualOriginalOutsideTransport.reflected ψ := conj.trans ψ` and its zero/closedBall/conjugation lemmas in `actual_original_outside_transport/OutsideTransport.lean` handle χ; StandardLocalCut's positive radial ψ cannot itself be required to equal conjugation on its outer circle.

Candidate genuine reusable support, read-only checked: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Manifold/AffineBallTransport.lean`:

- line198 `exists_compact_diffeomorph_affine_of_subset p q A₀ A₁ hA hV hseg` produces a positive-radius affine germ and a diffeomorphism supported in V; hA is positivity of det(A₀⁻¹A₁).
- line350 `exists_compact_diffeomorph_eqOn_closedBall_of_partialDiffeomorphs_of_subset` gives **the entire prescribed closedBall 0 2 equality** between supplied source/target charts, with both enlarged chart balls and center segment inside V and positive orientation product. This is the useful full-foot API. `AffineBallIsotopy.lean` has isotopy counterparts.

A finite protected composition still must build actual collision-free transport rooms/corridors and retain previously fixed whole feet and the exterior collar. Factoring out one global conjugation makes source/target local chart orientations agree for compactly supported positive diffeomorphisms. The existing PL finite-disk move is setwise and assumes IsPLBall; a round Euclidean ball is not automatically a PL polyhedron, and setwise movement does not establish the literal affine formula. This report does not claim those candidate APIs already constitute the required finite configuration producer.

## Genuine subsequent framing consumer, with no false zero shortcut

After finite-source normalization/full cut comparison, a parameterwise current-Gamma-to-standard-mark theorem remains. A valid relative-Euler accounting leaf would define/count the **actual transverse push-off intersections** of this cap in its SAME native ambient, with boundary derivative prescribed by M.sigma, and prove (after explicit orientation conventions):

`actual relative push-off intersection = oriented(D.integer.value) + 2*sum(actual native double-point signs)`.

The geometric push-off count must be an actual finite signed intersection count, not a fresh integer chosen to make the equation true. Then equality of oriented D with `correction(actual signs)` additionally requires a genuine geometric proof that this relative push-off term vanishes, or else retain the residual integer and compare to an explicitly twisted model. No such vanishing premise is supplied merely by the currently retained normal frame/overlap/SDR. The independent M.sigma must also be identified with any prescribed Whitney section before claiming that kind of framing repair.

This accounting and the whole-map marked-pair comparison are real geometry, but **relative Euler alone does not close the prior h/B/full-foot standardization**. A repair changing cap must explicitly reconstruct/transport its packet, collisions, actual signed ledger, markings and U containment; old protected-lens Z cannot be renamed the current cap. These are the exact limits to retain when selecting the next original consumer.
