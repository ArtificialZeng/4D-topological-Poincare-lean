# FOR_B1_B2 — What H2 Rows B1 and B2 (R3c / `WAVE_R31.md`) Need from Layout R2 and A3

## 1. Canonical R2 & A3 Exports Available Now (`Poincare4D.H2N`)
- **Fit & single-ball index-0 certificate** (`H2NFitR2`): `designedFitR2 O : ∀ i, FitAt O i`, `designedFitR2_zero_no_extra O : (designedFitR2 O 0).bottomExtra = none`, `fit_positive_away_clearance`.
- **Canonical layout, slabs, push & A2** (`H2NLayoutOf`, `H2NA2R2`): `jointLayoutR2 O B X : H2F.TriadLayout U`, `jointSlabsR2 O B X`, `jointPushR2 O B X`, `a2_on_jointR2 O B X : H2F.A2TargetR2 (jointLayoutR2 O B X) (jointSlabsR2 O B X) (jointPushR2 O B X)`.
- **Closed A3 collar supply & rounded inputs** (`H2NSlabRolesR2`, `H2NA3R2`, `H2KRoundedAdapter`):
  - Chamber collars (all `i : ℕ`, `0` included): `yChamber_collarData_exists O i`, `qChamber_collarData_exists O i`.
  - Short-slab collars + half-height off-side seeds: `slabTriadR2_collarData_exists O i j`, `ySlabMarksR2_collarData_exists O i`, `qSlabMarksR2_collarData_exists O i`.
  - Joint supply: `jointMarkSupplyR2 O B X : JointMarkSupply (jointLayoutR2 O B X)`.
  - Rounded `FrameDataR31` inputs: `jointYInputFrom (jointMarkSupplyR2 O B X)` and `jointQInputFrom (jointMarkSupplyR2 O B X)`.
  - Leaf A3 theorem: `a3_on_jointR2 O B X` — supplies `H2F.A3Target`, `Nonempty (B2S.StandaloneR3b.AdmissibleInputR3 ...)` on every `Yplus i` and `Qplus i`, and interior off-collar seeds `((jointMarkSupplyR2 O B X).Y i).seed`, `((jointMarkSupplyR2 O B X).Q i).seed`.

## 2. Needs of Row B1 (`H2F.B1TargetR2` / `H2FStatementsR31`)
1. **Rebase onto R2**: port `B1X` (`B1XResidual`) from `A2X.a2Layout` / `actualSlabPush` onto `jointLayoutR2 O B X`, `jointSlabsR2 O B X`, `jointPushR2 O B X` (`B1X.raw_Y_groups` already gives `Subsingleton (FundamentalGroup (w.Y i) y)` on `canonical_selection O`).
2. **Face retractions**: build `I : ∀ i, H2F.SlabFaceMapsR2 (jointPushR2 O B X i)` via `H2F.CornerRetractionR2` on `((jointLayoutR2 O B X).Yplus i).lower` and `.upper` covering pushed `Ylower i` / `Yupper i`, using the disjoint decomposition `(jointLayoutR2 O B X).Yplus i = yChamber O i ⊔ ySlabMarksOf (designedFitR2 O) i` (`image_off_slabsOf`).
3. **`π₁` packages for B1 & B2**: produce `B2S.Pi1Data ((jointLayoutR2 O B X).Yplus i)` and `B2S.Pi1Data ((jointLayoutR2 O B X).Qplus i)` for all `i : ℕ` (`0` included via `qChamber_zero_bevel_nonempty O` and `designedFitR2_zero_no_extra O`).

## 3. Needs of Row B2 (`H2F.B2Target` / `B2S.StandaloneR3b.B2R3b`, Revision R3c)
1. **Direct R3b boundary input from A3**: for each chunk `i`, `AdmissibleInputR3` on `(jointYInputFrom (jointMarkSupplyR2 O B X) i).boundaryData` and `(jointQInputFrom (jointMarkSupplyR2 O B X) i).boundaryData` is ALREADY inhabited by `(a3_on_jointR2 O B X).choose_spec.2` (`MarkedCollarSupply.r3bInput`), where `D.N = C.bands.near ∩ Z.carrier`.
2. **Physical-end incidence for R3c (`B2CPhysicalEndGermSupplyR3b` & R3c end-marked seed)**:
   - On `jointLayoutR2 O B X`, `yChamber O i` and `qChamber O i` lie inside `freeBand O i`, disjoint from `cylinderBoundary U` (`smoothImage_free`, `mark_free_off_physical` in `H2NChamberPieceR2` / `H2NChamberGermR2`).
   - Short slabs `slabTriadOf (designedFitR2 O) i j` meet `cylinderBoundary U` ONLY on their `.lower` face (`collarZero`), which lies in `.boundary ⊆ D.N` (`marked_in`).
   - Hence `cylinderBoundary U ∩ Z.carrier ⊆ D.N` (no unmarked physical ends in `interior Z.carrier \ closure D.N`), directly discharging the end-containment premise needed to avoid the `r3b_reviewed/local` obstructions (`HalfBirth.not_prepared_zero_one_supply`, `reversed_unpaired_minimum_obstructs_low_supplies`, `exists_seed_without_interior_working_support`) when pairing R2+A3 with the R3c carrier-local Morse/crossing supplies (`B2CIntrinsicNoCoreOrbitSupplyR3b`, `B2CTradeCrossingSupplyR3b`).
