# E1 and A1 at H2 frame R2

The input is `O : AnchoredOutput seed`, i.e. `H1Output (anchoredOriginalRealization seed)`. `h1Target_of_i3_i4_i5` produces this exact anchored output modulo `i3GeometryW`, `i4GeometryWR21` and `i5GeometryW`. The raw tails and the parity-preserving buffered sequence are `O.ends.raw` and `O.ends.selected`. All statements below refer to those tails.

## E1

- `E1SelectionR2 w` is the conjunction of frozen `E1Selection w` and `∀ i, w.select i % 2 = i % 2`. The underlying selection requires strictness, `select 0 = 0`, forward cuts, odd width `finish i - middle i`, `low i ≤ first i`, `finish i ≤ high i`, and eventual unboundedness of `low`. The already compiled `e1R2_arithmetic_exists` produces the actual `Windows O`, using `selected.buffer`, `StrictMono.id_le` and a unit-width Q. Use it and retain the optional consecutive cuts.
- Frozen `E1Between w i b x` requires both `b.canonical.carrier` and `x.canonical.carrier` to be subsets of `tail w (w.low i) \ interior (tail w (w.high i))`. Its actual inputs are the B and X cores from the C2 and D1 constructions, which remain open. The nonempty carrier of any such core follows from `canonical_carrier_nonempty`. `CoreData.opening.push_in` at zero gives inclusion in each opened carrier. Use D1's literal B inclusion and X closure, closedness of `Z.carrier`, and A2's literal three-way enlargement equation. The raw shell sandwich follows from `tail_antitone` and `interior_mono`. The high bound can be enlarged by `ImprovedEnds.cofinal` on the compact ambient carrier. Investigate the missing lower support bound for the time-one pushed whole shell and the actual slab footprints, including whether it follows from an existing collar control.

## A1

- Frozen `A1Target w` requires at each i a `Nonempty (UnroundedShell S C)` for each of (first, middle), (middle, finish), (first, finish). Here `S = tail a \ interior (tail b)` and `C = (frontier (tail a) ∪ frontier (tail b)) ∩ cylinderBoundary U`.
- `UnroundedShell` requires a smooth `triadModel` atlas with smoothly injective inclusion differential, compactness, nonempty ambient interior, and the exact chart-at criterion that both distinguished nonnegative coordinates vanish iff the point lies in C. The input windows are the actual selection above. Cut zero has empty frontier. Positive cut functions and their physical-face regularity are provided by `O.neat`.
- Use `tail_shell_compact`, `tail_shell_frontiers_disjoint`, nested interiors and a resident on a positive frontier to obtain an interior shell resident. Near each active cut, write the carrier as one weak inequality, choosing the sign according to the cut. In a physical-boundary chart preserve the boundary coordinate and use the signed defining function as a tangential coordinate. Look for a reusable inverse function theorem chart and subatlas constructor using the model's fixed two nonnegative coordinates. Verify the overlap smoothness, inclusion derivative and exact corner condition on the original subtype.

## Result

- E1 selection proved as `e1a_selection_holds`. `e1a_selection_at_anchored_seed` links the witness to the recorded H1 producer with its exact remaining I3–I5 inputs.
- E1Between reduced by `e1a_between_iff_core_escape` and `e1a_between_of_support`. The exact remaining condition and the sufficient A2 support bound are recorded in `HANDOFF.md`.
- A1 proved as `e1a_a1` on the same chosen windows. `e1a_shell` covers any strictly ordered pair of raw cuts. The local charts use the Euclidean IFT in one or two coordinates and the smooth half-space extension theorem at the physical boundary.

## Lead decision after AcceptH2E1A1

E1 selection and A1 are accepted. E1Between stays open as a B3/D1 carrier-construction obligation. By `e1a_between_iff_core_escape`, it is exactly eventual lower-tail containment of the actual B/X canonical carriers. H1 cofinality gives the complementary upper bound.

## Continuation 2, A3

- T1. `chamfer_local` supplies the smooth scalar germ, derivative one in the inward diagonal, exact separation germ, and equality of carriers off the corner square. `chamfer_on_A1_chart` transports it through the actual A1 coordinate interface. `actual_A1_chart` and `chamfer_at_actual_ridge` exhibit this germ at an actual nonempty ridge.
- T2. `round_raw_shell_with_atlas` works on any strictly ordered pair of actual H1 cuts, including the chosen Y and Q. One uniform width handles both compact ridges. The rounded carrier agrees outside any prescribed open ridge neighbourhood, keeps an interior point, has a globally regular defining germ at its zero level, and admits a corner-free smooth atlas with injective inclusion derivative.
- T3. The accepted standalone A2 layout is inhabited by `actualA2_holds` and `actualA2_pre_rounding_counterexample`. Its Q⁺ at index zero has an interior seam marked upper. `actualQplus_no_boundaryData` and `actualQplus_no_roundedInput` prove emptiness there before admissibility. `roundedInput_of_protected_bands` compiles a conditional adapter from a compatible carving, including both face residents, seed room, R2, and the collar-band R3 clauses. Its actual geometric inputs remain open.
- T4. `actualQplus_unmarked_frontier` finds a real unmarked frontier point for the same Q⁺, so the exact instantiated inclusion of frozen A3 fails independently. `a3Target_of_protected_bands` checks the unchanged frozen target for future markings from bands that cover the frontier. No frozen source was edited.

## Continuation 3, common A2 and A3 layout

- T1, partial. `canonicalLayout`, `canonicalSlabs` and `canonicalPush` are instantiated on the anchored H1 output, using the same selected windows, accepted collar and fitted carriers. The intrinsic marks and their actual side and horizontal residents are non-vacuous. They cover the frontier, exclude interior seams and preserve the full A2 geometry. The port fails the common-layout requirement at the new pushed-corner obstruction below.
- T2, done and non-vacuous. `a2_on_canonical` proves frozen `A2TargetR2` on that layout. `canonical_a2_nonvacuous` supplies the B/X dummy slots using existing triads only for the A2 inhabitance check.
- T3, reduced. `canonicalQ_no_roundedInput`, `canonicalQ_no_R3` and `canonical_no_joint` prove emptiness at an actual index. An A3 implication on this port would be vacuous. `canonicalQ_side_required` shows that every regular frontier-covering marking of the unchanged Q carrier must have side accumulation at its actual pushed quadrant. `a2_a3_of_reshaped_bands` is a compiled reduction to one common `SlabPreservingMotion`, its `ReshapedCarriers` equations, and `MarkedCollarSupply` for both pieces on the final layout. The latter still requires the three face collars, one compatible protected R3 product and endpoint band prescription, and one interior middle-height seed point outside the side band on each piece. `sharp_shared_correction_at` is a non-vacuous repair on one actual shared-cut patch with sharper chart-ball footprints, and `sharp_fitted_extends_with_A2` extends that fit to all A2 indices. The global correction and both marked supplies remain open.
- T4. `CANONICAL.md` records the interface and B1 rebasing, including the required pushed raw-face ranges. Frozen A2 and A3 were used directly. The obstruction is to this fitted marking, and no layout-independent refutation was established.

## Continuation 4, corrected common layout

- T1 done and non-vacuous on the anchored windows. `joint/H2JStatements` gives the image interface, actual inverse-cut reads and identity A2 inhabitant. `joint/JOINT_PLAN.md` lists the active planes, rim depths and exact missing fit fields.
- T2 partial. The entire field at both ends of each actual positive cut, including both middle ridges at zero, and the whole first-cut motion at every positive index compile. They are non-vacuous. Exact frozen A2 holds on the moving intermediate `firstCorrection`. The full slab-fixed common motion still needs the selected fit's middle and finish clearance, smooth signed footprint depths at its rims, and compatible profiles at the unresolved joins and squeeze breaks. The fit contract alone does not guarantee a solution.
- T3 reduced through `JointMarkSupply.Y` and `.Q` on the one actual correction. Keeping the old Q wall prescriptions is vacuous for A3, including on `firstCorrection`. A full A2 witness with a fixed-strand obstruction is independently inhabited by `actual_A2_can_lack_slab_fixed_A3`. It refutes an arbitrary fit transport principle, while the selected canonical fit's new geometry remains open.
- T4 done as the downstream interface and rebase boundary in `CANONICAL.md`. `jointLayout O B X` remains open.

## Continuation 5, designed joint fit

- T1 done and non-vacuous. `fit/FIT_DESIGN.md` and `H2KStatements` give the certified choice from the actual anchored windows. Smooth inverse reads, the strict slab and ridge clearances, dense slab interiors and fresh wall reads compile.
- T2 done and non-vacuous. `H2KJointLayout.jointLayout`, `jointSlabs`, and `jointPush` are closed definitions, and `a2_on_joint` is frozen A2 on them. The index-zero shared bevel genuinely changes both raw chambers.
- T3 reduced to the actual `JointMarkSupply` on this fixed layout. The existing adapter yields A3, R2, reviewed collar-band R3b and the seed memberships. The actual frontier coverage, face residents and middle-height seed points compile at every index. The full smooth pieces, three face collars, and compatible global height, field and product bands remain open.
- T4 done. `CANONICAL.md` records the exact H2K imports for B1, B2, and B3/D1. E1Between remains an obligation of B3/D1.
