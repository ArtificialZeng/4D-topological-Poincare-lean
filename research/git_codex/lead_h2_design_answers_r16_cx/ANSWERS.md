# R16 H2 design answers

F references use the supplied text transcription. I read diagrams and missing formulas in the local scan, using the printed page numbers.
The old → new clauses below are proposals for a lead-approved frame revision. Helper predicates named in proposed clauses have their required content specified here.

## 1. Initial region and parity

- **Text.** F:3461 sets W₀ = W. The “crucial asymmetry” in F:3510–3521 alternates the physical end in the relative pair. Diagram 10.6 (F:3600–3609, p.444) draws a leftmost Z₀
  with M₀ and no displayed B₀ block. F:3614–3621 counts B threes by the relative H₃. F:3683–3686 separately requires an odd Q width. F:3766–3767 inverts the even chunks.
- **Choice.** Keep `select 0 = 0`, with the initial shell cut out of the whole W and only its inner frontier. Preserve parity at **every** selected slot, as well as odd Q
  width. Reject unrestricted strict reindexing for the joint construction. H1's `BufferedControlsR2.zero/parity` give `first 0 = 0` and `first i % 2 = i % 2` under this
  choice, matching `tailLower` with the parity in `CellularExportR4.support` and `JointExportR4.identified`. A parity-preserving E1 choice still owes actual adjacency or a
  cover witness for the H6 itinerary.
- At zero the frame uses the even lower face, physical bottom. `ImprovedEnds.zero` makes the outer frontier empty and the anchored realization retains the deformation onto
  bottom, so H₃(W, bottom) = 0. The degree-three basis and the frame's rank equality give H3 INIT, `CellularExportR4.initialEmpty`. Both H6 versions then derive empty initial
  removal while retaining addition from B₁. The global COMPARE pair uses physical top, as specified in H3 R4.
- **Frame edit.** `E1Selection`, final clause: `∀ c, ∃ N, ∀ i, N ≤ i → c ≤ w.low i` → `(∀ c, ∃ N, ∀ i, N ≤ i → c ≤ w.low i) ∧ (∀ i, w.select i % 2 = i % 2)`. Choose later
  indices in the required parity above the carving and seven-stage bounds. `A1Target` → **NO CHANGE**, using `frontier univ = ∅` at zero and H1's `neat` at positive cuts.
- **Degeneracy.** `select i = 2*i` passes strictness and zero but uses the even physical end at chunk 1. An all-odd rule would make E1 false at zero. A1 itself is false for a
  raw window with `middle i = first i` (the shell is a closed frontier with empty interior for a neat regular cut). E1 excludes it. The rank-zero B₀ threes are intentional.
  INIT alone says nothing about the number of B₀ twos.

## 2. Carvings, rounding and B1 maps

- **Text.** F:3586–3591 allows slabs “whether stuck on or carved out.” F:3637–3641 describes the raw Y faces with frontiers. F:3651–3662 uses both end slabs and the tree of
  components for three zero maps and two face isomorphisms. F:3683–3693 fits the toward slab into Q and aligns two away slabs. F:3712–3715 includes those internal slabs in Z.
- **Choice.** Use one width-two collar, fixed H1 tails, and literal closed unions as the **pre-rounding** carriers. Choose the opened representatives by an actual
  collar-supported displacement/chamfer, with coherent seam maps for Y⁺, Q⁺ and Z. Keep 10.7/10.8 slabs in the cores. Use the opening on the Y carrier, and the face-specific
  collar maps for the two raw faces. On their common ridge the two face maps separate, with both maps homotopic in Y⁺ to the carrier restriction.
- Reject requiring raw intersecting face marks as literal inclusions into the two regular faces, or using a single restriction on their ridge. B2 needs separated prescribed
  heights. A3/A4 and `H2TargetR21` need the actual marked realizations and fixed handle germs. The common opened seam and its product coordinate are used by H6
  `Itinerary.continuation/faces/side_agree`. Keep a literal carrier equality wherever the chosen model realizes it.
- **Frame edits.** In `A2Target`, replace each `(L.Yplus i).carrier = w.Y i ∪ (S.Yslabs i).carrier` by
  `Nonempty (MarkedCollarOpening S.collar (w.Y i ∪ (S.Yslabs i).carrier) (L.Yplus i))`, and make the identical substitution for the Q⁺ and Z equalities with their respective
  existing unions and targets. The three openings must agree on unchanged shared marks and use the same coordinate on the aligned product seam. An opening is an isotopy of
  closed embeddings of the stated raw union, from inclusion onto the stated opened carrier, fixed off the collar, with specified side and face germs.
- In `B1Target`, `(I : SlabInclusions L)` → `(I : SlabFaceMaps L)`. In each of the three clauses, `Pi1Zero A B (I.carrier/lower/upper i)` →
  `∀ (x : A) (a : FundamentalGroup A x), FundamentalGroup.map (I.carrier/lower/upper i) x a = 1` using the corresponding continuous map. The map record carries the Y opening
  restriction and the two collar maps with the homotopies just specified. The two `Pi1Data` clauses and `A3Target` need no change. `A2PushOff` can still certify the push
  stage on the raw union: in its two `NeighbourPush` clauses use `(w.Y i ∪ (S.Yslabs i).carrier)` and `(w.Q i ∪ (S.Qslabs i).carrier)` in place of the two opened carriers.
- **Degeneracy.** At a point of the first frontier on the upper physical end, both `Windows.Ylower` and `Yupper` contain the point. This occurs already on a transverse
  product shell. `SlabInclusions.lower/upper` place it in both opened marks, and `RoundedInput.boundaryData.lower/upper` imply 0 = 1. The common-map variant has the same
  contradiction. Also, a literal slab step with an inward 270° corner cannot supply `A3Target`'s `CorneredPiece`: its native tangent cone is nonconvex, whereas an invertible
  derivative sends a quadrant tangent cone to a convex cone. These are input obstructions, rather than refutations of existence with correctly opened marks.

## 3. B3a and B3b joins

- **Text.** F:3577–3584 makes the appropriate faces single levels and vertical boundary a product. F:3663–3664 and F:3712–3719 ask for ordered relative 2/3 handlebodies.
  F:3680–3682 reads incidence from the middle level. The paper gives no equation identifying a whole critical passage with just one attached closed disk product.
- **Choice.** Put the regular passage in a distinct product extension of the old cut, transporting its horizontal coordinate by the side product. Use the one-handle
  adjunction on the resulting **characteristic** attachment face off the side, then identify its rounded output with the actual upper sublevel by a marked collar realization.
  Preserve the same parametrized core and the same S.f, with its pullback through the final time-one opening. Reject the direct one-layer adjunction of two literal regular
  cuts. H2 B4 needs the same function and centres. H3 MIDDLE and `JointExportR4.flowExport/orbitSamples` need the same marked cuts, centres and flow.
- **Frame edit.** In `B3aTarget`, `∀ p : Crit S, Nonempty (AttachedCut (M.cut p))` → `∀ p : Crit S, Nonempty (CollaredAttachedCut (M.cut p))`. Companion change in
  `H2FMorseData.lean`: `NativeCut.carrier_eq` uses the extended characteristic old body in the quotient, with a separate marked realization onto the actual upper sublevel.
  The new certificate records the genuine below and above sublevels and their level faces, the regular product extension, transport of the foot to the extended face, and
  exact inclusion/cell equations for that layer. The regular-side coordinates are identified before and after straightening, with the actual side height S.f. Choose distinct
  critical values before fixing S.f and these one-point cuts.
- In `B3bTarget` keep the first height equation. Replace the two conditional trace/centre existence clauses after it by `NativeHandleMatching M`: bijections from native
  critical points of indices 2 and 3 to the corresponding canonical labels, with the existing trace/centre equations on corresponding labels and compatibility of the
  regular-cut realization at successive layers. The product case has no labels but retains the height and the side identification.
- **Degeneracy.** For B3a on literally level-marked cuts with nonempty side, take x at height `below` on the side product. It is on `before.upper`, outside the foot by
  `foot_away`. `Layer.upper_eq` plus `AttachedCut.inclusion_eq` keeps x on `after.upper`. Literal regular marking there gives height `above`, contradicting `below < above`.
  The current carrier-only equations can avoid that contradiction by leaving the faces unidentified with the actual levels. Also, `NativeCut.onlyCritical` is impossible for
  distinct same-index points with the same S.f value, since every interval containing one contains the other. `B2Target` permits this. B3b's original forward clauses can be
  vacuous for an empty `Crit S` and do not themselves rule out unmatched canonical cells.

## 4. C2 oriented slides

- **Text.** F:3663–3682 specifies “sliding 3-handles over each other,” retaining all the twos and the kernel threes. The boundary entries are signed intersections with the
  ascending spheres.
- **Choice.** Use an oriented framed band sum in the common four-dimensional 2-handle upper level, with an embedded band missing the side and the other feet and a framed
  parallel of the donor attaching sphere. For `.slide i j _ c`, change column j by c times column i, realized by abs(c) unit slides with the sign of c. `.negate` changes the
  orientation of the labelled cell, `.swap` relabels, and the identity cases have stationary witnesses. Keep the endpoint's exact two traces and kernel-three traces in B.
  Coordinate the C1 basis choice with the C3 images of the retained generators.
- Reject witnessing only the incidence matrices. `H2TargetR21` needs the retained characteristic classes, and `JointExportR4.cellular.pairs`, its oriented COMPARE, and D1
  need the actual old and new feet and the complementary labelled threes.
- **Frame edit.** In the per-stage clause of `C2Target`, `M j.succ = M j.castSucc * (K.change.ops.get j).toMatrix` → that equation `∧ Nonempty (OrientedThreeStep K j)`. The
  step records the exact pre/post labelled framed feet and oriented characteristic cells, unchanged two traces and protected face collars, with endpoint label identifications
  agreeing with the original and `slidTwo/slidThree` labels. Its cases are the unit-band sequence, orientation change and relabelling described above. The retained-trace
  clauses stay as written.
- **Degeneracy.** A zero incidence matrix with at least two three labels makes the old matrix condition true for a nonzero slide even with stationary stages. It cannot
  certify a band or actual transport. A requirement of one nontrivial band for every op would be false for `.slide _ _ _ 0`, `.swap j j), and vacuous when the operation list
  is empty. The empty list still requires the existing endpoints and retention equations.

## 5. D1 relative reorder and D2

- **Text.** F:3683–3693 makes room in Q⁺ and aligns the slabs. F:3712–3719 moves the unused Y⁺ threes under Q⁺ and uses “reordering the levels” on X. The upside-down
  attaching loops are trivial via the upper-face π₁ isomorphism. F:3822–3825 subsequently requires a regular passage from Bᵢ and Bᵢ₊₁ to Xᵢ.
- **Choice.** Reorder on the actual closed carving by one compatible **family of attachment diagrams**. Transport the unused Y⁺ feet across the marked product join, prove
  geometric foot/belt avoidance where levels interchange or give the actual preparatory slides, then straighten the height. Fix the external lower/upper face germs, physical
  side coordinates and retained B collars. Allow the internal joining face to move in its prescribed product collar with a common parametrization from both sides. Keep the
  exact label bijections and transport the dual foot data.
- Reject independent cell isotopies as the attachment equivalence, and a freeze of the moving internal level pointwise. For D2 use the actual dual attaching circles in the
  identified upper levels. Their old co-cores null-homotope the belts in Y⁺, and `Pi1Data` gives nullity in the upper face. Supply disjoint embedded spanning disks where
  the model needs them, with any required framing checked separately. `H2TargetR21` uses D1's carving and final Morse provenance, H3 uses the common regular passage, and H6 uses the
  preserved side marks and all X handle labels.
- **Frame edit.** In `D1Target`, `B.carrier ⊆ Z.carrier ∧ X.carrier = closure (Z.carrier \ B.carrier) ∧` → the same prefix followed by
  `Nonempty (RelativeAttachmentReorder Z K Qcore V) ∧`. The witness specifies the successive sided gluing and regular levels, compatible framed feet, the single relative
  transport on each common seam, and the above support constraints. Its endpoint tracks agree with `V.moveTwo/moveThree`. `D2Target` → **NO CHANGE**.
- **Degeneracy.** D1's individual embedding condition permits, for example, two congruent disjoint marked cells in a product chart to pass through the same image at an
  intermediate time, then return to their prescribed disjoint endpoint ranges. The old clauses do not test whether that motion defines a family of attachments. An
  unconditional interchange of a 3 and a 2 with intersecting attaching and belt spheres would need clearance evidence. Empty unused-three families need no moves and still
  require the Q⁺ and seam comparisons.

## 6. Diagram 10.6 and seven-fold inclusions

- **Text.** F:3605–3613 specifies exact incidence and product lines. At F:3623–3632 (missing formulas on printed p.444), the bars denote actual compact 4-regions and the
  “seven-fold maps” are seven successive inclusions, with the last landing at the indicated target. Reading the bars in the scan gives these active keys for the legacy
  arrays.

| Key | Source | Target |
|---|---|---|
| (0, 0) | 0 1₀ 2₀ | 0 1₀ 2₀ 3₀ |
| (1, i ≥ 1) | 5ᵢ 6ᵢ | 4ᵢ 5ᵢ 6ᵢ 7ᵢ |
| (2, i ≥ 1) | 9ᵢ 1ᵢ 2ᵢ | 8ᵢ 9ᵢ 1ᵢ 2ᵢ 3ᵢ |

- Read slots 0–5 as S¹–S⁶. For positive i, the visible footprints are S¹ on 6ᵢ–7ᵢ, S² on 4ᵢ–5ᵢ, S⁴ the higher strip over the latter, S⁶ the outer strip at 8ᵢ–9ᵢ spanning both
  layers, S³ on 1ᵢ₋₁–2ᵢ₋₁, and S⁵ on 2ᵢ₋₁–3ᵢ₋₁. These are positions in the scan. F:3727–3731 supplies the S³ product over ∂⁻Bᵢ minus ∂⁺Zᵢ₋₁ and the closed differences for the
  away slabs S², S⁴, S⁶. F:3742–3758 supplies successive finite termini, the S¹-to-S⁵ face relation, and room for the next slabs. Align S² and S⁴ in the two unit bands and
  let S⁶ span both, checking the face order against the fixed physical collar.
- **Choice.** Take the ambient closure of the indicated difference of the **actual marked faces** for the compact S³ base face. Verify the resulting seam and the [0,1]
  interval. Give the three inclusion families actual labelled regions with the indicated domain of indices and seven compact successive enlargements (eight stages counting
  the source). Reject a raw possibly nonclosed difference and treating the rectangular legacy arrays as three families at every index. Use padding only in inactive slots of
  the frozen raw type.
- For H3, F:3768–3778 uses S¹ᵢ and S²ᵢ at Nᵢ. The scan at F:3824–3825 uses S⁴ᵢ and S³ᵢ₊₁ at M¹ᵢ. F:3846–3852 adds S⁶ᵢ and S⁵ᵢ₊₁ at M²ᵢ (their first sevenths at the
  intermediate level). `SlabLevelsR2.M2_in` currently uses the **same** extra slot at i and i+1, so no uniform six-slot assignment reads this formula literally. Send this
  index correction belongs to the H3 owner. F:3880–3886 then returns the tubes to their B levels for the `OneMoveActionR4` support/level fields.
- A2e and `JointExportR4.cellular.support` need the actual incidences. In the odd convention the possible row is an Xᵢ three and the columns are Xᵢ twos, Bᵢ twos and Bᵢ₊₁
  threes, with reversal in the even convention. The labelled diagram supplies the permissible passages, with the attaching/flow proof still owed. H6
  `Itinerary.faces/continuation/two_legs` use the corresponding marked adjacencies after exchange (F:3902–3904).
- **Frame edit.** In `E2Incidence` replace the two global resident conjuncts `(∃ i s, (D.slabs i s).carrier.Nonempty) ∧ (∃ i f, (D.source f i).Nonempty)` by
  `Nonempty (Diagram106Incidence D)`. The witness identifies `source/target` at the active keys with the six bars above, supplies residents for each active source and each of
  the six positive-index footprints, records their marked seam and side incidences (including neighbours), and ties each seven-stage sequence to those enlargements. Inactive
  keys have empty endpoints and empty stages, solely to fill `Blueprint.seven`. Keep the `closure ((L.B (i + 1)).lower \ (L.Z i).upper)` equation and record the correct face
  order and [0,1] in the witness.
- Companion change in `LegacySlabs.source_in/target_in`: allow the boundary of the **specific successor** slabs S³ᵢ₊₁/S⁵ᵢ₊₁ where the bars use them, in addition to the
  existing current boundaries. In particular 2₀–3₀ runs along S⁵₁. The witness identifies which region lies on each mark and verifies A2e at both relevant neighbours.
  `E2Target` keeps its current shape.
- **Degeneracy.** `E2Incidence` permits all but one arrow source to be empty, and a constant compact 4-ball chain satisfies `SevenDeath` with zero maps on trivial π₁. Empty
  bases also satisfy the raw `CarvedSlab` fields. None of these checks recovers a printed bar. An attempt to require the initial bar at every i would additionally put a fixed
  nonempty initial region in unrelated later boundary carriers.

## 7. C3 and the H3-facing comparison

- **Text.** F:3620–3621 says the characteristic 3-handle basis must “represent a basis” of the relative tail module. F:3633–3638 places representatives in finite Y.
  F:3652–3654 adds the slabs. F:3854–3873 uses relative chain groups, excision and identification of the paired intersection numbers in the parallel decomposition.
- **Choice.** For C3, use the enlarged pair of `classToTailTargetR21`. Adjoin the actual external collar strips to the tail and their marked lower parts to its lower set.
  Prove the same degree-three homology via a relative collar retraction where available, or a relative excision computation. Match each oriented singleton retained-cell class
  and the chosen C1 basis vector under the two actual maps. Keep the literal branch when the realized core and its lower face already map into the literal tail pair.
- Reject a universally literal-core comparison and an abstract basis isomorphism. `H2TargetR21` consumes the two images and the bijectivity of inclusion on H₃. C1's lifts and
  the equality of ranks alone cannot give equality on the specific generators.
- For H3 use one same-B export. Keep INIT, MIDDLE, PAIRS, SUPPORT, signed FLOW/ORBITS and `identified` as H3-facing obligations. Supply COMPARE via coherent oriented relative
  fundamental chains of the marked characteristic cells and lower-stage boundary corrections. Prove the literal `compare_d` and naturality with the actual tail-pair maps in
  both directions, with the even sign convention. The bare chain equation admits zero maps. Keep the characteristic normalization as an explicit owner obligation when
  producing `JointExportR4`. H5/H6 consume the same flow, signed labels and actual level returns through the migration gate.
- **Frame edit.** **NO CHANGE** to `C3Literal` in `H2FStatements.lean` or the alternative in `H2FFrame.C3Target`. The H3 obligation is beyond this file.
- **Degeneracy.** If even one point of the canonical B core is in a carved collar piece outside the selected tail, `C3Literal` contradicts its ambient `g` equation at that
  point. At rank zero the basis matching is vacuous, with the maps of pairs and inclusion bijectivity still required. `compare2 := 0` and `compare3 := 0` in `JointExportR4`
  satisfies `compare_d` for any `globalD`. For a genuine nonzero relative cell generator it cannot supply that generator's normalized characteristic chain.
