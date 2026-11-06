# Exact original joint framed replacement in the selected thickened family

Source-only specification for `CX-ORIGINAL-JOINT-FRAMED-FAMILY-SPEC-20261107`, integration `919ba1c65`. The original supplier is `Poincare4D.ActualOriginalWhitneyThickenedFamily.actual_original_whitney_thickened_family` (`OriginalWhitneyThickenedFamilyMain.lean:108–109`), source integration `0fae821db`. Its named target is `originalWhitneyThickenedPairTarget`, and its checked full literal is `originalWhitneyThickenedPairLiteralTarget` with `originalWhitneyThickenedPair_contract_iff`. The new generic supplier is `ActualNativeWhitneyFramedReplacementFromPair.nativeWhitneyJointFramedReplacementFromPairTarget_holds`. Its exact raw froze at `476a4659d90786abd4540c37105281d4614b6025` / `f919a39da6f12909d906e46d433f8766af567058`. Its final author verification now records a source-bound exact supplier with SHA-256 `674ce2aca0fddcfe3d472f2f275fb54bdec6108bc9a5e143ab6bc764c3da52b2`, 10 owned declarations and dependency closure 62,508. Pin that accepted object and its source integration before the original application. This report does not prove or compile the proposed original application.

## One public target on the original input

Use the outer prefix of `originalWhitneyThickenedPairTarget` (`OriginalWhitneyThickenedFamilyTarget.lean:316–328`). There are no extra geometric hypotheses at the outer entry point. Keep the same `T,hT,w`, original ambient `X := ieSet T (T.children 1 w).1` with the same charted-space and manifold instances, and the old existential and conjunction order:

```lean
∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  ∃ F g : ℂ → ieSet T (T.children 1 w).1,
    OriginalImmersionWitness T hT w F g ∧
    NativeSelfTransverse g (OriginalExpandedDisk T w : Set ℂ) ∧
    selfTriples g (OriginalExpandedDisk T w : Set ℂ) = ∅ ∧
    (selfPairs g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
    ActualPairInvolution g (OriginalExpandedDisk T w : Set ℂ) ∧
    (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)).Finite ∧
    ∃ oX : DifferentialGeometry.ManifoldOrientation JFour (ieSet T (T.children 1 w).1) 4,
      OriginalWhitneyJointFramedReady T hT w g oX ∧ OriginalUnitPlaneData T hT w g
```

`OriginalWhitneyJointFramedReady` denotes the exact old `OriginalWhitneyThickenedReady` body with one strengthening in its innermost selected repaired branch. Follow this unique path of old definitions and retain all preceding and trailing fields at each level:

| Old definition | Unique change to reach the new leaf |
| --- | --- |
| `OriginalWhitneyThickenedReady`, FamilyTarget:166–299 | Replace the `NormalizedRealizedWithThickenedCornerLedger` conjunct at 285 with its strengthened body. Keep `d0,cap,a`, all original collar/marked-boundary, cut, plumbing, geometric and downstream mark clauses. |
| `NormalizedRealizedWithThickenedCornerLedger`, FamilyTarget:90–164 | Replace only the terminal `protectedThickenedCornerSphereFamilyProperty`. Keep the same normalizations, marked comparison, push-off, overlap and protected-field suppliers. |
| `protectedThickenedCornerSphereFamilyProperty`, SelectedTarget:182–240 | In the terminal family, retain `fixedSelectedSphereProperty` and strengthen only `selectedThickenedCornerSphereProperty`. Keep `∀ caller`, `χ,V,ε,e,mu`, positive and negative shifts, all supported homotopies and caller ranges. |
| `selectedThickenedCornerSphereProperty`, SelectedTarget:103–179 | At lines 177–179 strengthen `repairedSphereAtWithThickenedCornersProperty` under the existing admissible nonzero `v`. Keep all `eta,etaSign,nu,qUnit,qLower,qUpper,E,finiteJ` and labels, including the same values of `hS,hG,hUnitHit`. |
| `repairedSphereAtWithThickenedCornersProperty`, AtTarget:25–81 | Keep the same selected `S',H,V,E',hu'` existential chain, all sphere smoothness, rank, self-position and repair homotopy, ledger transport, group and coefficient clauses. Strengthen only the last signed-pair consequent at lines 75–81. |

At the last line, let `i := some (Sum.inl k)`, `j := some (Sum.inr k)`. The exact strengthened leaf under the existing `∀ L`, old label realization and `L i = L j` is

```lean
matchedCircleWithBothThickeningsForPairProperty S' g R E' i j ∧
  JointFramedPairOutput oX S' g R E' i j
```

`JointFramedPairOutput` is only a name for the **complete conclusion** of `NativeWhitneyJointFramedReplacementFromPairTarget.lean:70–152` at these parameters. The full literal should inline those lines, starting `∃ (D : ProtectedOriginalSignedBoundaryData S' g R E' i j) (C : CorrectedOriginalWhitneyData D), ...`. It must include the exact original `Δ` source, corrected sphere and both corner-germ families, all smooth and signed splice/relative data, the dependent same `s/h/V/P`, compact protected `Q`, same final `O/β`, both new sphere laws, same cap/self ledgers, `N`, punctured source, literal corrected normal mark, integer zero winding, continuous nonzero extension, positive frame and same corrected/transported terminal tube. Do not quantify over fresh `S'`, `E'`, `R`, `F`, `g`, or `oX` inside this leaf. The two new sphere laws are attached to its one `β` before `N`, as in the generic supplier. The raw includes no success premise or new generic package with a pre-proved output input.

The exact edit in the existing full original literal is at `OriginalWhitneyThickenedFamilyLiteral.lean:725–730`, or its fully expanded source theorem `Main.lean:748–753`. Replace the terminal `pairClause true _ S' g Rrepair E' (some (Sum.inl k)) (some (Sum.inr k))` by its conjunction with the inlined new conclusion. Preserve the surrounding closing scopes, followed by `MarkedBoundaryFrame`, `MarkedBoundarySolidTorus`, refinements/placement and `OriginalUnitPlaneData`. Keep the `pairClause false` for all other distinct equal-label pairs. The original `none` label retains the original unit incidence and all of its old fields. All actual admissible nonzero parameters are still quantified, with one repaired sphere and ledger per old parameter and a separate pair result per `k` inside that repair. This does not assert simultaneous disjointness of the disks for different `k`.

## Proof skeleton using the original witnesses

1. Invoke `actual_original_whitney_thickened_family T hT w` once and unpack its single `F,g,hWitness,hNativeSelf,hTriples,hSelfPairs,hInvolution,hDouble,oX,hReady,hUnit`. Preserve exactly those witnesses and reassemble the old prefix. Set `R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)` and use `OriginalDiskSourceTarget.lean:17` to identify `OriginalExpandedDisk T w` with the exact `closedBall 0 R`. For `0 < R`, the same witness supplies `0 < r₀` and `closedBall z₀ r₀ ⊆ ball 0 R` at `OriginalImmersionCapPairTarget.lean:39`. Its center lies in `ball 0 R`, so nonnegativity of distance gives the desired strict radius. This avoids adding a numerical radius hypothesis. `OriginalImmersionCapPairTarget.lean:33–38` supplies smoothness `hWitness.2.2.2.1`, rank on the original entire source and interiority of `g` on the whole plane. Restrict the latter to this closed ball. Use `hDouble` on the original ball, not on the earlier cut radius `r`. These four facts thread down the adapters unchanged with `oX`.
2. Use implication transformations on the original checked output, retaining existing choices by `Exists.imp` and ordinary conjunction reconstruction. `ActualOriginalBoundaryIsolationAssembly.andMapKeepingLeft` is already used for this exact witness traversal at `OriginalWhitneyThickenedFamilyCore.lean:98–120`. Keep separate private transforms for the selected, protected and normalization tails if needed for elaboration. At `NormalizedRealizedWithThickenedCornerLedger`, the existing `OriginalWhitneyThickenedNormalization.lean:104–109` gives the exact same destruct/repack order `ε,N,Z,G',…hE,hFamily`. The protected and selected unpack patterns are in `OriginalWhitneyThickenedFamilyAdapter.lean:48–58,85–92`. The only changes are the new final clauses, not fresh calls that recreate preceding data. In particular keep both the old original sphere family and its normalized versions.
3. In the protected branch, retain `hUnits : ∀ k, mu k = 1 ∨ mu k = -1` from `SelectedTarget.lean:202–203`. In the selected branch, keep the original `hFeet` and `hSigns`, the actual `finiteJ`, and `hRepair`. For the same `v` with the old admissibility `v.val ∈ ball 0 nu` and `v.val ≠ 0`, introduce the same `vi := ⟨v.val, ball_subset_ball hSign.le v.property⟩`. Open `hRepair` once into the same `S',H,V,E',hu'` and all old fields. `OriginalWhitneyThickenedAtCore.lean:25–31` has the complete destruct order through `hValues,hCoefficients,hArcs,…hCorners`. The actual finite self-pair clause is definitionally `spherePairs S'`. The same selected transported ledger supplies the new finite premise by

   ```lean
   letI : Fintype J := finiteJ
   letI : Fintype (expandedSphereHits S' g R) :=
     Fintype.ofEquiv (Option (Sum J J)) E'
   have hFinite' : (univ : Set (expandedSphereHits S' g R)).Finite := Set.toFinite _
   ```

   Here `J := cutIndex cap g r`, from `SelectedTarget.lean:159–160` and `FamilyMain.lean:638–639`. The old early finite set at `SelectedTarget.lean:138` belongs to pre-repair `S v.val`. It cannot be passed directly to the new call, which uses `S'`. The alternative exact transport is `(E vi).symm.trans E'`.
4. At the retained `∀ L … ∀ k …` branch, obtain `hPair := hCorners L hRealizes k hMatch` from the same repair; return it as the unchanged left conjunct. For the right conjunct use the same `hPair` in the generic joint supplier with `μ := mu k`, `hUnits k`, and the two actual signed coefficients. Read the old lower and upper source coordinates from `hFeet vi k` and the literal `hSigns v k` in `SelectedTarget.lean:143–157`. The prior private proof `same_native_coefficient` at `FamilyAdapter.lean:20–31`, and its two uses at lines 59–72, show the small dependent transport for those old coefficients. Next use `hValues i`/`hValues j` at `AtTarget.lean:46–47` and `hCoefficients` at lines 53–57: the literal old and repaired sphere sources are equal and the literal closed-ball cap sources are equal, so transport `positiveFrame` and the orientation arguments by their first and second projections. The old coefficient equations and the repaired coefficient equality then give `-mu k` for `i`, `mu k` for `j`. Equality of incidence proof terms at fixed coordinates follows by proof irrelevance, not by choosing new orientation data. Invoke

   ```lean
   nativeWhitneyJointFramedReplacementFromPairTarget_holds
     X (Option (Sum J J)) oX S' g R E' i j (mu k)
     hR hSmoothS' hSmoothG hRankS' hInteriorS' hRankG hInteriorG
     hSelfPairsS' hDoubleG hFinite' hPair (hUnits k) hLower' hUpper'
   ```

   Package that exact returned tuple as the right conjunct without opening and reselecting any of its `D/C/v/P/O/β/N/w/F/Pₜ` witnesses. `selectedResidualWhiskerClause` in `ResidualGroupClauseTarget.lean:16–35` still provides a realized `L` with the original equality for every `k`, so the new leaf can actually be consumed without assuming a fresh group match. The target should retain this old condition instead of dropping the old accessor. If a later caller needs one choice of `L` uniformly for all pairs, use this already supplied `L` and apply the strengthened old branch; no new group argument is needed.

The output fixes the same original repaired sphere, exact ledger, original pair labels and all old data. The generic contract does not separately identify `D.Γ/D.Δ` with arc witnesses obtained by independently unpacking the old existential matched-corner proposition later. Use the actual arcs and marks in the one returned `D` for the downstream sphere-avoiding arc and cap clearing. An extra assertion of equality with a separately extracted old arc would need an explicit witness-retention contract and cannot be read from this conjunction. The planned caller uses the original pair once and the one returned `D` throughout.

## Compiler binding and remaining boundaries

The generic joint-framed environment currently lacks `OriginalWhitneyThickenedFamilyMain`, Core and Literal. The only paths in the validated old family environment absent from the generic joint-framed environment are `actual_original_whitney_thickened_family/objects` and `/source`. Append these two after the entire generic environment to introduce only those new providers. A bounded comparison of the old verification's direct imports and named providers found no different first resolved object except the missing family modules. `MixedDerivativeAlgebra`, `ControlledMixedTripleCore`, `SmoothInverse` and explicit `OriginalC3SmoothInverseCompat` already agree. Pin the old family official author verification `480cd5105962d8124688a09eb49001f062a5f09813d7246702bdd9ab132a8771`, source integration `0fae821db`, and the actual `OriginalWhitneyThickenedFamilyMain` source `1c5df845c095d0635a361baf4aa236f6c64c0768e1eb009c7d587046ac3e8056` and object `f85fc71a77bf89bdc9209988528dae71510b5e179ea967883caa1686f7925e6e`. Preserve the finite guards and original `maxRecDepth`/`synthInstance.maxSize` pattern. Freeze both actual Target and fully expanded Literal before the supplier proof. A check that dropping the new right conjunct recovers the exact old named/literal target verifies scope without adding a separate progress packet.

No missing geometric premise was found for this exact application. The needed positive radius, orientation, sign, finiteness, native regularity and original pair/thickening data are supplied by the existing original family. This original target still precedes actual selected-hit sphere-avoiding cap clearing, sign/finite iteration, embedded Whitney disks and DET. It does not close the full original theorem.
