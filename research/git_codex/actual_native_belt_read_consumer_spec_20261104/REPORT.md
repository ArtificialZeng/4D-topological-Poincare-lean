# Same-original native belt/read consumer: exact next geometry

Task `CX-NATIVE-BELT-READ-CONSUMER-SPEC-20261104`. This is a bounded source-based specification by internal Codex `handle_cellular_consumer_spec`. Only this report and `SPEC.json` were written. No proof, compiler, environment, Git operation, model, or independent semantic review was performed here. All proposed statements below remain to be proved.

## Result of the trace

The new cellular normalization supplies the actual transported closed source cores, their entire attaching boundaries in the transported **lower**, diagonal read/core bijectivity, and whole other-cell zero. It does not yet identify the positive boundary of those transported cells with the actual original upper level, nor compare its normal reading with the old smooth native belt tube.

The next smallest concrete geometric target is the **positive-face level detection law for the actually constructed `a`**:

```lean
g (upperSelectedPoint A.cut a p h₂ (q,b)).val = c+A.b/4 ↔ ‖b.val‖ = 1
```

This should hold for the entire original `ClosedCell 2 × ClosedCell 3`, with SAME `F/g/A/a` and original source parameters. It is not a theorem about an arbitrary `a` satisfying only the old deep-fixing fields. Its supplier must retain the construction `a = endpoint flow ∘ controlled pasting ∘ physical union` and expose the actual suspension `S`.

This target gives genuine upper-level provenance for the selected cocore boundary. The existing read formula then gives its literal normal-coordinate reading. It is a prerequisite to, rather than a declaration of, the final native incidence comparison.

## Already proved and not to be repeated

All relative integral homology here is the current `External/CanonicalTopology` framework. In `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_cellular_read_normalization/source/`:

* `ActualMarkedSourceCore.lean`: `actualSourceCoreMap`, its exact `upperSelectedPoint(q,0)` formula, actual entire-boundary-to-transported-lower proof, and `actualMarkedSourceCore`.
* `ActualReadMaps.lean:18`: `actualReadMapsTo` uses genuine lower-copy provenance to construct the true pair map.
* `ActualSameCoreRead.lean:78`: `actualSameCoreRead_bijective` compares full normalized source functions with the existing physical same-chart source-core read. It explicitly does **not** identify differently scaled physical carriers.
* `ActualCrossCellRead.lean:35`: `differentCore_transport_pair_zero`; line 53 `literal_read_core_composition`; line 75 `differentCore_literal_pair_zero`. The same actual common-deep comparison is used for every cell.
* `OriginalCellularReadNormalizationMain.lean`: entire original producer retains old tuple and supplies the read normalization internally.

Existing `verification.json` records ALL69, closure64879, standard three axioms, final zero-warning `OriginalCellularReadNormalizationMain-001.json` and `AuditOriginalCellularReadNormalization-001.json`. This is author compilation evidence, not a new independent review in this report.

The actual read formulas are in `actual_original_upper_selected_read/source/ActualUpperSelectedRead.lean:89` (`actualUpperSelectedRead_closed_cell`) and :98 (`actualUpperSelectedRead_fibre`):

```lean
R (upperSelectedPoint A.cut a p h₂ (q,b)) = closedDiskRead q
R ⁻¹' {(x : OnePoint OpenCore)} =
  range (fun b : ClosedCell 3 => upperSelectedPoint A.cut a p h₂ (closedCore x,b))
```

Their finite fibre is a complete **three-dimensional closed cocore disk in the upper sublevel**. Calling it a belt sphere in a four-dimensional regular level requires the missing level intersection law above.

## Two precise mismatches with the old native count

The already-proved native consumer is `Poincare4D.ActualOriginalSphereIdentification.actual_original_band_native_count_literal` in `actual_original_native_outward_count/source/OriginalBandNativeCountMain.lean:32`; its frozen contract is `OriginalBandNativeCountTarget.lean:33`.

Its data are the actual `D₂`, `D₃`, regular band `R`, smooth transport family `B`, the transported **belt-two** tube `O/T`, and the transported **attaching-three** tube `Q/S`. Its counted map is

```lean
tubeIncidenceDegree Q S e (originalParallelBeltFamily D₂ h₂ B t ht v)
```

The collapse tube here is the attaching-three tube; the domain sphere is the belt-two sphere. A selected-two cellular read applied to an attaching-three cycle has the opposite assignment of source and collapse tube. A genuine incidence/role-swap or symmetric local intersection comparison is still required. The mere fact that both maps have sphere dimension two does not identify them.

The old native belt also has the literal original value

```lean
g (closedHandle D₂ (beltSphereInclusion 2 3 v)) =
  c₂ + (handleRadius D₂)^2/2
```

by `actual_morse_level_spheres/ActualLevelSpheres.lean:26`, while the new upper read is defined only on `g≤c₂+A.b/4`. There is no permission to evaluate this read on a point outside that upper carrier. For the original family chart, the actual bounds even place the original-radius belt beyond this small upper cut: `A.boundI` says `q.R₂ < handleRadius (F.interior.D p.val)`; `q.big` is the bound used in `actual_bounded_end_pair/ActualCutModelPair.lean` to instantiate `2*(q.r²+2*q.ε+q.δ)≤q.R₀²`; the recorded ratios give `q.r²=b/4`, `q.ε=b/4`, `q.δ=b/20`. Thus the source-level inequalities give `8*b/5≤q.R₀²<handleRadius(D₂)²`, hence its belt energy is greater than `c₂+4*b/5`, not inside `c₂+b/4`. This arithmetic observation has not been added as a Lean lemma by this report.

Consequently one needs an explicit small-radius/same-chart radial comparison and an actual regular-level transport to the old native band. It cannot be replaced by assuming the old positive belt is pointwise fixed. Regularity only on the new negative shell does not prove regularity all the way to the original-radius positive belt.

## Exact suspension APIs for the first leaf

The real type is

```lean
Poincare4D.NativeJointSuspension.GeneralComparisonSuspension
    U (Poincare4D.ActualJointGlobalRegularFamily.normalizedFamily A) (A.b/200)
```

Definition: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/native_joint_suspension/GeneralComparisonSuspension.lean:27`. Relevant fields are:

```lean
H_smooth : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H
level_rate_zero : ∀ z, |H z| ≤ 2*ε → z.2 ∈ Icc (0:ℝ) 1 →
  (mfderiv (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) H z (Z z) : ℝ) = 0
active_eq : active = Prod.fst '' tsupport χ
spatial_zero_outside : ∀ z, z.1 ∉ active → (Z z).1 = 0
```

`general_suspension_endpoint_transport/GeneralSublevelTransport.lean` supplies:

* :21 `GeneralSuspensionDynamics.forward_sublevel_iff F x : H(x,0)≤0 ↔ H(F.forward x,1)≤0`.
* :56 `GeneralComparisonSuspension.dynamics S`, actual complete dynamics from `S`.
* :62 `GeneralComparisonSuspension.endpointHomeomorph S : W≃ₜW`.
* :68 `endpointHomeomorph_point`: endpoint is `(S.dynamics.flow (x,0) 1).1`.
* :86 `endpoint_sublevel_iff`: only the non-strict sublevel statement is currently exposed there.

Crucially, the scalar zero-band lemma is already proved; do not reprove its no-exit argument:

`/Users/zeng/Lean4D-worktrees/codex-desk/research/terminal_codex_wave_20261018/proper_joint_handles/resume-009/ScalarBandSign.lean:12`, namespace `Poincare4D.NativeSuspensionFlow`:

```lean
scalar_zero_of_band_derivative
  {f : ℝ→ℝ} (hf : Differentiable ℝ f) {L a b : ℝ} (hL : 0<L)
  (hd : ∀t∈Icc a b, |f t|≤L → deriv f t=0)
  {t₀ : ℝ} (ht₀ : t₀∈Icc a b) (hz : f t₀=0) :
  ∀t∈Icc a b, f t=0
```

The actual `GeneralSublevelTransport` imports `ScalarBandSign`. Its existing proof already provides the derivative of `H ∘ flow`, the active time bounds, and the endpoint product formula. Adapt that proof using `scalar_zero_of_band_derivative`: for active trajectories, zero at either endpoint forces zero at the other; for off-active spatially stationary points, the cutoff-one property handles a zero scalar value. No confinement of the whole scalar path to the narrow band is needed.

The desired first new exposed theorem therefore has the exact generic shape:

```lean
theorem GeneralComparisonSuspension.endpoint_zero_iff
    (S : GeneralComparisonSuspension U H ε) (x : CappedCylinder (U:Set P)) :
    H (S.endpointHomeomorph x,1)=0 ↔ H (x,0)=0
```

This statement is a new proposed API, not a proved declaration in this report.

## Exact smallest raw positive-belt-level consumer

The helper must take the real construction equation, not just an arbitrary homeomorphism `a` or its deep-fixing law. With original topology/smooth-manifold/T₂ instances, same original functions/family, `hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g`, `A : JointRoundings F c ρ`, define:

```lean
(S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
(a : A.cut.adjunction ≃ₜ upperCarrier F A)
(ha : ∀z, (a z).val = S.endpointHomeomorph
  (controlledAllStrataPastingHomeomorph A
    (A.cut.unionHomeomorph hg.continuous z)).val)
```

The proposed raw is:

```lean
theorem constructedSelectedCell_upper_level_iff
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ)
    (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (a : A.cut.adjunction ≃ₜ upperCarrier F A)
    (ha : ∀z, (a z).val = S.endpointHomeomorph
      (controlledAllStrataPastingHomeomorph A
        (A.cut.unionHomeomorph hg.continuous z)).val)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (h₂ : F.interior.k p.val=2)
    (q : ClosedCell 2) (b : ClosedCell 3) :
    g (upperSelectedPoint A.cut a p h₂ (q,b)).val = c+A.b/4 ↔ ‖b.val‖=1
```

No positive-face conclusion, successful homotopy, normal read, basis value, count, or unit may be a premise. The original final consumer must construct `S` from the actual original data and return all the old original witnesses and fields, plus this law for the **same** `A/a`. `actual_joint_deep_transport/ActualDeepUpperTransport.lean:37`, `exists_actual_joint_upper_transport_fixing_deep`, already returns actual `S`, actual `E`, and `E=S.endpointHomeomorph`. The current later original tuple forgets `S`; either retain that genuine source witness explicitly in the construction or build the full tuple once from this actual producer. Do not run unrelated choices and identify their witnesses afterwards.

The exact proof DAG is:

1. Prove/expose `endpoint_zero_iff` from the existing actual dynamics and scalar zero lemma.
2. Use `actual_native_interior_pair/OriginalInteriorCell.lean:34`, `nativeInteriorSource_original_cell`, to retain the literal original source map and all its `interiorParameters`. `all_strata_common_cut_attachment/InteriorCommonCut.lean:18` defines these as `(parameters d (q,0)).1`.
3. Prove actual selected physical positive-face detection for `controlledInteriorFaceHomeomorph`, using its definition (`controlled_all_strata_attachment/ControlledInteriorFace.lean:56`) and `actualCutHomeomorph`/`boundedModelInitialHomeomorph` rather than guessing their effect. `BoundedModelAdjunction.lean:96` exposes the entire cap formula `boundedModelEndPair_cell`; `BoundedInitialComparison.lean:27` exposes `boundedModelInitial_apply`.
4. The cap formula is genuine and useful: `end_rounding_same_cut_comparison/CapTransport.lean:15` is conjugation by `Homeomorph.refl (NegativeDisk k) × j`, preserving the **normalized negative disk** coordinate; `FilledCapCoordinates.lean:25` gives the actual recombination by positive `capRadius`. This is not the claim that the raw negative vector is fixed. The gauge rectangle-to-ellipsoid endpoint and `EndConeRounding.coneRound` then determine the exact positive boundary. The latter preserves `negPart` through primary `DifferentialGeometry/Topology/Morse/Attachment/ModelCell.lean:5717`, `modelSharpUnionRound_negPart`; its `posPart` norm formula is at :5774.
5. Lift by actual point formulas `controlledInteriorLiteralPair_apply` and `controlledAllStrataPastingHomeomorph_on_region`. Then `ActualAllStrataPairPasting.normalizedFamily_on_interiorRegion` (`actual_all_strata_pair_pasting/AllLocalPairs.lean:25`) identifies the initial normalized value. Finally use `ActualJointGlobalRegularFamily.normalizedFamily_one` (`actual_joint_global_regular_family/NormalizedRegularFamily.lean:32`), whose exact value is `g x-c-A.b/4`, together with step 1 and `ha`.

## The next comparison after this raw, and honest remaining inputs

For `v : CellBoundary 3`, use `⟨v.val,v.property.le⟩ : ClosedCell 3`. The new law makes

```lean
(x : OpenCore, v : CellBoundary 3) ↦
  upperSelectedPoint A.cut a p h₂ (closedCore x,⟨v.val,v.property.le⟩)
```

a continuous map into the **literal** original `FullLevel U g (c+A.b/4)`. The existing entire-cell read formula reads exactly `(x : OnePoint OpenCore)` on it. Proving that this is a true open normal product in that level, and proving that the entire finite-value fibres meet that level only in these boundary spheres, are real geometric consumers of the proposed iff. They do not require differentiating `a`.

Then compare this actual topological normal product to the genuine small native belt product using the same original chart, explicit radial positive-factor homotopy and actual endpoint isotopy/local-pair homology. The smooth derivatives must be taken only on the native smooth tube used by the old count. An arbitrary `a` is not known smooth, and the global normalized spatial field has no cocore-tangency or positive-belt-stationarity field. `ActualDeepSuspension.lean:37` only localizes its active set to `c-b<g`; this does not make it disjoint from the positive belt or the small positive face.

Finally, the original band-to-cellular coefficient still requires the genuine real attaching-three cycle/triple-boundary naturality to land in this same literal pair, the native/tiny-radius and regular-level comparison, a true belt/attaching role-swap/local-sign comparison, and the actual integral/degree normalization. The existing old count proves an actual tube degree equals a complete finite native derivative-sign sum, with a proven global orientation factor; it does not prove that our new relative cellular coefficient equals that degree or that either integer is zero/unit. Source 3-disk/naturality mathematics and source 2-core bijectivity are already complete and are not the next task.

Existing old-count evidence: proof `b23633fcb9f9b11d02257b0f25374cadaee6770d`, source integration `0be2f311a0874d3de09b6fe1583d2d7c7f161e5b`; verification ALL60/closure67359/std3, zero-warning `OriginalBandNativeCountMain-001.json` and `AuditNativeOutwardCount-001.json`. Independent substantive review remains pending in that record. The complete original theorem remains unproved.
