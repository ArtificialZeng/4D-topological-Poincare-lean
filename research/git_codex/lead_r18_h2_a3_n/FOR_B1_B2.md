# H2 handoff to B1 and B2 (from layout R2 and A3)

Canonical R2 layout (`H2NA2R2`, namespace `Poincare4D.H2N`):
- `jointLayoutR2 O B X : Layout (canonicalWindows O)`
- `jointSlabsR2 O B X : SlabLayout (jointLayoutR2 O B X)`
- `jointPushR2 O B X : ∀ i, SlabPushR2 (jointSlabsR2 O B X) i`
- Accepted A2 certificate: `a2_on_jointR2 O B X : A2TargetR2 (jointLayoutR2 O B X) (jointSlabsR2 O B X) (jointPushR2 O B X)` (`H2NA2R2`).
- Closed A3 certificate (`H2NA3R2`): `a3_on_jointR2 O B X` yields `A : JointMarkSupply (jointLayoutR2 O B X)` with `A3Target (jointLayoutR2 O B X) (jointYInputFrom A) (jointQInputFrom A)`, plus `Nonempty (B2S.StandaloneR3b.AdmissibleInputR3 (jointYInputFrom A i).boundaryData)` / `(jointQInputFrom A i).boundaryData` and interior off-collar seeds `(A.Y i).seed` / `(A.Q i).seed` for every `i : ℕ` (including `0`).

## What row B1 (`B1TargetR2`, `H2FStatementsR2`) needs from R2 and A3
`B1TargetR2 (jointLayoutR2 O B X) faceMaps` requires, for every `i : ℕ`:
1. `faceMaps : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i)` — carrier map is `jointPushR2 O B X i`; face maps (`lower`, `upper`) compose `jointPushR2 O B X i` with the corner retractions on `(jointLayoutR2 O B X).Yplus i` / `Qplus i`.
2. Simply-connected window `∀ y : (canonicalWindows O).Y i, Subsingleton (FundamentalGroup ((canonicalWindows O).Y i) y)`.
3. `Pi1ZeroMapR2 (faceMaps i).carrier`, `Pi1ZeroMapR2 (faceMaps i).lower`, `Pi1ZeroMapR2 (faceMaps i).upper`.
4. `Pi1Data ((jointLayoutR2 O B X).Yplus i)` and `Pi1Data ((jointLayoutR2 O B X).Qplus i)`.
   - Component decomposition of `Yplus i` / `Qplus i` on R2: disjoint union of pushed raw chamber `yChamber O i` / `qChamber O i` (`H2NChamberPieceR2`) and two short collar slabs `ySlabMarksOf (designedFitR2 O) i` / `qSlabMarksOf (designedFitR2 O) i` (`H2NLayoutOf`, `H2NSlabRolesR2`); homeomorphism `rawMotionAt_homeo O i` (`H2NChamberFacesR2`) transports `π₁` from raw chambers, and `ballSlabHomeo` (`H2NSlabCollarR2`) identifies each ball-slab component with `BallCyl`.
   - Note: `B1TargetR2` does NOT depend on `A3Target` or `RoundedInput`; it consumes `jointLayoutR2`, `jointSlabsR2`, `jointPushR2` directly.

## What row B2 (`B2Target`, `H2FStatements` / `B2CStatementsR3b`) needs from R2 and A3
For each `i : ℕ`, B2 produces `MorseState (YR i).boundaryData` and `MorseState (QR i).boundaryData` satisfying `B2Target (YR i) _` and `B2Target (QR i) _` on the ONE canonical A3 witness `YR := jointYInputFrom A`, `QR := jointQInputFrom A` from `a3_on_jointR2 O B X`:
1. **Direct inputs already supplied by `a3_on_jointR2 O B X`**:
   - `YR i : RoundedInput ((jointLayoutR2 O B X).Yplus i)` and `QR i : RoundedInput ((jointLayoutR2 O B X).Qplus i)` via `jointYInputFrom A` / `jointQInputFrom A` (`H2KJointSupply`).
   - `AdmissibleInputR3 (YR i).boundaryData` and `AdmissibleInputR3 (QR i).boundaryData` (directly in the conclusion of `a3_on_jointR2`, via `A3ProtectedBands.admissibleR3`).
   - Interior off-collar seeds `(A.Y i).seed` and `(A.Q i).seed` in `interior _ \ closure _.boundaryData.N` (discharging non-empty interior Morse-seed room, sourced from the `ballSlab` components in `H2NSlabRolesR2`).
2. **Input needed from B1**:
   - `Pi1Data ((jointLayoutR2 O B X).Yplus i)` and `Pi1Data ((jointLayoutR2 O B X).Qplus i)`, required by `B2S.StandaloneR3b.B2R3b` / `b2R3b_of_leaves` (`B2CStatementsR3b`).
3. **Remaining geometric B2 leaves on `AdmissibleInputR3` (revision R3b/R3c, `WAVE_R31.md`)**:
   - Instantiate `b2R3b_of_leaves` (`B2S.StandaloneR3b`, `B2CStatementsR3b`) on the chosen `AdmissibleInputR3` witnesses by supplying `B2S1R3b`–`B2S8R3b` via the crossing-section, ordering-extension, and zero/one-crossing suppliers (`B2CProductCrossingSectionsR3b`, `B2CA3OrderingExtensionR3b`, `B2CZeroOneCrossingSupplyR3b`).
   - Beware opaque choices (COMMON §3.4): `a3_on_jointR2` existentially quantifies `A : JointMarkSupply (jointLayoutR2 O B X)`; if B2 needs explicit geometric access to the chamber `ChamberFlowData` / `A3ProtectedBands` inside `A`, consume `jointMarkSupplyR2OfChambers O B X` (`H2NSlabRolesR2`) directly or carry any extra certificate before applying `a3_from_jointMarkSupply`.
