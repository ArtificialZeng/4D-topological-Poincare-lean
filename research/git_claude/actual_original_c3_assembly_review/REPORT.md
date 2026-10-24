# CL-ACTUAL-ORIGINAL-C3-ASSEMBLY-REVIEW: report

## Header

- Reviewer: Claude-Q, solo (no new agents or models).
- Contract: integration `0c9b5f55a`. ACK: `c97b82055`.
- Subject:
  - root proof `5478f334b` and handoff `091a914e4`;
  - frozen `originalC3TransverseAssemblyTarget` (`383ba1279`);
  - native supplier `ed153414f`.
- Source: Freedman 1982, printed pp. 385 and 388 (Theorem 4.1, Lemma 4.2).
- This review is semantic only. It does not certify the paper's full theorem; the original theorem remains OPEN.

## Inputs and verification reuse

**Files read.**
- In `actual_original_c3_transverse_assembly/source/`: `OriginalC3AssemblyTarget`, `CompactLocalTarget`, `CompactLocalCore`, `OriginalC3Germ`, `OriginalC3AssemblyMain`, `AuditOriginalC3Assembly`. Each equals both commit `5478f334b` and its receipt's source sha:

| module | source sha |
|---|---|
| OriginalC3AssemblyTarget | a517d8fb119d |
| CompactLocalTarget | c7060f588097 |
| CompactLocalCore | 6399c21f562f |
| OriginalC3Germ | 0b4e0aae6e0e |
| OriginalC3AssemblyMain | 0602acddf36f |
| AuditOriginalC3Assembly | 262aa3ae7a3c |

- In `actual_phase_lift_compression_repair/source/`: `ThirdCoreNative{Target,Coordinates,Marking,Transverse,Main}`, `TwoLiftOpposingTransverseTarget`, `TwoLiftNormalTransverseTarget`, `TwoLiftOriginalTorusGerm`, and the statement of `actualTwoLiftCompressionTarget` (`TwoLiftTarget`). Each equals commit `5478f334b`.

**Receipts reused, not rebuilt.**
- The six root receipts are `CompactLocalTarget-001`, `OriginalC3AssemblyTarget-001`, `CompactLocalCore-001`, `OriginalC3Germ-002`, `OriginalC3AssemblyMain-002` and `AuditOriginalC3Assembly-001`. All have exit 0, zero warnings and a clear watchdog.
- The Audit log prints ALL24 (12 + 5 + 3 + 2 + 2), generated 13, closure 89722, axioms `[Quot.sound, Classical.choice, propext]` and the PASS line (`AuditOriginalC3Assembly.lean:68`).

**My suppliers.**
- Root's `environment.json` prepends my two committed object directories, `actual_c3_local_source_chart/objects` and `actual_truncated_third_core_incidence/objects`.
- Root's `VERIFICATION.json` pins `C3LocalChart.lean` at `c675ce3bc0d0` and `TruncC3CanonicalIncidence.lean` at `52fa5a7d96ee`, equal to my receipts.
- `5f3988c1a`, `ec1455a02` and `2a5a5f3eb` are not reproved.

**Not done.** No build, no dependency hashing and no probe. Root's uncommitted `RetainedUnit*` work in progress is out of scope and was not reviewed.

## Q1. Same literal map and original source; open 2-D germ — PASS_WITH_SCOPE

- **Same map.** `chartedC3 T w χ x := truncC3Map T w (χ (e2Prod x))` (`OriginalC3AssemblyTarget.lean:27-29`). This is the literal `truncC3Map` of `5f3988c1a` composed with a chart, not a re-chosen map.
  - The hit is the literal `originalHit = Sum.inr (1/8, crossingSource m s)` (`:22-25`).
  - The forward formula of χ on its whole source is frozen in the target (`:44-46`).
  - The same χ, from ONE `obtain` (`OriginalC3AssemblyMain.lean:34`), is used for the germ, the differentiability, the transversality and the final witness (`:35-61`).
- **Open 2-D neighbourhood.**
  - χ is a Mathlib `OpenPartialHomeomorph` (open source and target); its source contains `(1/8, 7/36)` (`:43`).
  - The germ clause `chartedC3 T w χ =ᶠ[𝓝 nativeCrossing] nativeTrack c negative` (`:47`) is a germ on an open neighbourhood in `E2`.
  - The proof intersects two genuinely open sets: `e2Prod⁻¹ χ.source` (`OriginalC3Germ.lean:32-34`) and `e2Prod⁻¹ nativeParameterDomain` (`:35-37`). The second is open by `ThirdCoreNativeMarking.lean:21-24` and contains the crossing by `:26-29`.
- **Quotient equality.**
  - After two `Subtype.ext` steps, the goal is equality in the ambient `BlockUnion` (`OriginalC3Germ.lean:40-42`).
  - The left side is my chart consumer: `fVal (truncC3Map (χ x)) = thirdCoreTrack …`, via `truncC3Map_inr`, rfl.
  - The right side is `nativeTrack_original` (`ThirdCoreNativeMarking.lean:44-80`).
  - This is an actual equality of quotient points, not an incidence certificate.
- **Beta conversion.** It is correct (`OriginalC3AssemblyMain.lean:44-52`).
  - `betaPt s = -(crossingAngles s).2` in `Circle`, by `Circle.ext`, `neg_betaPt` and `Circle.coe_neg`.
  - My `truncC3Map_single_torus_incidence` is then rewritten to `β := -(crossingAngles negative).2`; the `change` to `originalHit` is proof-irrelevant.
  - So `-(β : ℂ) = (crossingAngles s).2` matches the native patch `originalTorusPatch c u (-v)` (`ThirdCoreNativeTransverse.lean:53-55`).
- **nativeCrossing.**
  - `nativeCrossing = e2Prod.symm (1/8, 7/36)` (`ThirdCoreNativeTarget.lean:22`).
  - `hmeet` (`OriginalC3AssemblyMain.lean:53-56`) shows `truncC3Map (originalHit) = chartedC3 χ nativeCrossing` through `apply_symm_apply` and the chart hit.
  - `markedTrack_crossing` (`ThirdCoreNativeCoordinates.lean:25-30`) puts the crossing exactly on the unit torus `(u, v)`.
- **Tangent transport.**
  - `native_transverse_congr_germ` (`OriginalC3Germ.lean:49-68`) uses `EventuallyEq.mfderiv_eq` for the derivative.
  - The only transport is `same_point_tangent_transport` (`TwoLiftOriginalTorusGerm.lean:52`): an `h ▸` between two names of ONE ambient point, which is the identity on `EuclideanSpace ℝ (Fin 4)`.
- **Scope.** The germ is two-dimensional around the hit only. The seam `t = 0` and the cut `t = 1/4` lie outside χ's source.

## Q2. Actual additive marking, actual derivatives, actual full tangent equivalence — PASS_WITH_SCOPE

- **Additive marking.**
  - `markedTrack` (`ThirdCoreNativeTarget.lean:25-27`) uses the offsets `1 + ρᵢ − ρᵢ(crossing)`, with `ρ = trackRadii` from root's `2d055245d`.
  - `nativeTrack_original` rewrites with the ACTUAL marked-chart formula `incoming_marked_chart_apply` on the annulus (`ThirdCoreNativeMarking.lean:58`), i.e. `innerCentre + (‖z₁‖−1, ‖z₂‖−1)`.
  - It also uses root's `thirdCoreTrack_radial_formula` (`:56`).
  - It closes by arithmetic showing that the additive centre equals the crossing radii (`:74-80`).
- **Actual derivatives.** In `ThirdCoreNativeTransverse.lean`:
  - `A = C ∘ angularColumns`, by `mfderiv_comp` plus `angularCoordinates_derivative` (`:67-70`).
  - `B = C ∘ normalColumns ∘ D`, by `mfderiv_comp` plus `markedTrack_E2_derivative` (`:71-76`). That derivative comes from `HasFDerivAt` of `trackRadii` (`ThirdCoreNativeCoordinates.lean:72-83, 108-118`).
  - `C` is injective because `c.symm ∘ c = id` near `z` (`ThirdCoreNativeTransverse.lean:15-30`).
  - `D` is injective by root's `trackRadii_rank` (`:77-81`).
- **Full equivalence.**
  - The kernel of `A.coprod B` is zero by `angular_normal_kernel` (`ThirdCoreNativeCoordinates.lean:85-106`; `ThirdCoreNativeTransverse.lean:84-92`).
  - `finrank ((ℝ×ℝ) × E2) = 4` (`:93-94`), so `L := linearEquivOfInjective` is a genuine `≃L[ℝ]` onto `TangentSpace JFour (S p)` (`:95`).
  - `NativeSheetTransverse` (`TwoLiftOpposingTransverseTarget.lean:23-30`) requires exactly this equivalence: `L (v, w) = dS v + df w`.
- **No assumed certificate.** The final target's only hypotheses are `T`, `hT`, `w`, `0 < δ < π/4` and `0 < ρ` (`OriginalC3AssemblyTarget.lean:33-41`). The torus-sheet transversality is PRODUCED by `thirdCoreNativeTarget_holds` (`OriginalC3AssemblyMain.lean:37-43`) and is not assumed.
- **Scope.** This is transversality at the single retained pair only.

## Q3. One sphere and its full non-cap ledger; witness swap or vacuity — PASS_WITH_SCOPE

- **One sphere.**
  - The avoidance radius `r` is computed first, from the literal `f = truncC3Map` and the canonical incidence (`CompactLocalCore.lean:33`).
  - Then ONE call `actualTwoLiftCompressionTarget_holds … (min ρ r)` (`:34-37`) fixes `d ε a b θ ell` and `S` (`:40`).
  - Every conclusion uses this `S`: signed caps (`:43-46`), the central hit `p` (`:49-50`), `S p = f y0` (`:55`), radial-disk and sheet transversality (`:56-61`) and the ledger (`:62-81`).
  - No two producer calls are identified.
- **Full non-cap ledger.**
  - `∀ q y, S q = f y ∧ q ∉ caps ↔ q = p ∧ y = y0` (`:62-81`).
  - The quantifier `y` runs over the WHOLE compact `Sum`: the child core disk, the track up to `t₁`, and both seam copies.
  - Non-central non-cap points are excluded by the avoidance annulus (`:66-70`). Central points are forced by the incidence to `(u, −β)` and `y = y0`, and then to `q = p` by the unique central hit (`:71-79`).
- **Separation of sources.**
  - The global compact source (for the ledger) and the local differential source `g` are separated in `compactLocalTransverseTarget`.
  - In the final target they are linked DEFINITIONALLY: `g := chartedC3 T w χ = truncC3Map ∘ χ ∘ e2Prod`, with the frozen forward formula and the germ.
  - The ledger also gives `f⁻¹(S p) = {originalHit}`, so the single local sheet carries the entire incidence at `S p`.
- **Note: unused hypotheses (not a defect).** `CompactLocalCore.lean:26` takes `_hgm` (MDifferentiableAt `g`) and `_hfg` (`f y0 = g x0`) but does not use them.
  - Both are redundant: `f y0 = c(u,−β) = originalTorusPatch 0 = g x0` follows from `hi.1` and the meet clause of `hTorus`, and differentiability is implicit in the equivalence.
  - The docstring "Both meet at an explicitly identical point" (`CompactLocalTarget.lean:14-16`) therefore describes a hypothesis that is never used. The result is still correct, and is in fact slightly stronger.
- **Non-vacuity (hand argument, not compiled).**
  - `LevelTree` (`finite_branching_plumbing_tower/BranchingData.lean:12-17`) is inhabited by the constant tree: `width d = 1`, `kinkCount = 1`, any signs, `children d : Fin 1 ≃ Σ v : Fin 1, Fin 1`.
  - `NoTerminalVertices` (`core_casson_target/CandidateTargets.lean:35-36`, `0 < kinkCount`) holds for it. Under `hT`, `width (d+1) = Σ_v kinkCount d v ≥ width d ≥ 1`, so `Vertex T 2` is always nonempty.
  - `δ = 1/2 < π/4` and `ρ = 1` are admissible. The inputs are satisfiable and the theorem is not vacuous.

## Q4. Scope and the immediate missing consumer — PASS_WITH_SCOPE / MISSING

**Correctly excluded (PASS_WITH_SCOPE).** Root's REPORT (`:11, 36-42`) and the Audit (`:68`) exclude:
- whole-`Sum` manifold and seam regularity: the doubled seam is kept and no global smooth surface is asserted;
- the oriented unit sign (gap 1);
- controlled generic finite cap intersections (gap 2);
- other ramified cores and seam semantics (gap 3);
- framed, embedded Whitney disks and DET (gap 4);
- infinite standardness and smoothing (gap 5).

The theorem itself asserts differentiability and transversality only at `nativeCrossing` / `p`.

**MISSING-1 (scope wording).** The ledger is complete only for the TRUNCATED source: the child disk ⊕ the track with `t ≤ t₁ = 1/4`.
- The ORIGINAL track lies in the same low-spine complement and `saSet` for every `t < 1` (`TruncatedC3Incidence.lean:109-118`). So the remainder `1/4 < t < 1` of the same original extended C3 lies in the same ambient `ieSet` and is NOT in the ledger.
- REPORT line 9 says "a unique retained original-C3 incidence outside those caps", and HANDOFF.json says "complete non-cap incidence ledger". Both should read "…of the truncated compact source (t ≤ 1/4)".
- Gap 3 does not mention the track remainder explicitly.

**MISSING-2 (cap region).** The ledger quantifies only `q ∉ lowerCore ε ∪ upperCore ε`.
- `SignedPair S q` (`OriginalC3AssemblyTarget.lean:57`) pairs cap points of `S` with each other, with opposite local signs (see my `39d951e87`). It says nothing about `S(caps) ∩ truncC3Map(Y)`.
- Those cap incidences are therefore uncontrolled, and no algebraic count `S · C3` is yet defined from this theorem.

**MISSING-3 (footprint not exported).**
- `actualTwoLiftCompressionTarget` supplies the cap disk `d`, its collar agreement and the `jointCap` formulas (`TwoLiftTarget.lean`).
- The final target keeps `d` only existentially and constrains neither its range nor the range of `S` on the caps.
- So no downstream consumer can derive avoidance of the track remainder, of other children's cores or of the parent core by shrinking `ρ`. That information must be added to the SAME existential, or a separate theorem about a re-chosen `S` would be a witness swap.

**Immediate exact original-data consumer still missing.**
- *(a) Oriented retained coefficient — root's current task, not duplicated.*
  - It must be stated for the SAME `χ, d, ε, θ, ell, S, p, L`.
  - The C3 orientation must be the ORIGINAL one, induced from `coreDisk (T.sign 2 w)` across the literal seam (`track_zero_seam`). The `(∂t, ∂r)` order of χ is only a chart convention, and χ never reaches the seam (`t > 0`).
  - The comparison needs the boundary orientation of the core circle against the increasing `r ↦ radialSource m s r`. That is seam semantics (gap 3), not local-chart data.
- *(b) The first consumer not yet assigned: the SAME-witness incidence extension.* It extends the existential of `originalC3TransverseAssemblyTarget`, unchanged, by two conjuncts on the same `S`. Proposal only, not compiled:

```lean
-- inside the SAME ∃ χ … ∃ d ε a b θ ell, after `let S := twoLiftCompressionMap c d ε β θ ell`
(∀ q ∈ lowerCore ε ∪ upperCore ε, ∀ y : TruncatedC3Source T w t₁, S q ≠ truncC3Map T w y) ∧
(∀ (q : CellBoundary 3) (t : I) (z : ThirdCircle T w), t₁ < (t : ℝ) → (t : ℝ) < 1 →
    fVal T (T.children 1 w).1 (S q) ≠ ActualThirdCoreTrack.thirdCoreTrack T w t z)
```

- The first conjunct is the strong (avoidance) form for the cap region. I have NOT established that the caps avoid C3. If the cap disks must meet C3, the replacement is the controlled form: the cap incidences are finite, natively transverse, and cancel in `SignedPair` partners (gap 2).
- Deciding which form holds is a computation of the footprint `d(closedBall 0 1) ∩ range truncC3Map`. It needs the cap disk of `actualTwoLiftCompressionTarget_holds`, and I do not claim it here.
- Other children's cores and the parent core (gap 3) come after this, in the same SAME-witness form.
- Full Lemma 4.2 is NOT inferred.

## Verdict

| question | verdict |
|---|---|
| Q1 | PASS_WITH_SCOPE |
| Q2 | PASS_WITH_SCOPE |
| Q3 | PASS_WITH_SCOPE (note: redundant unused `_hgm`/`_hfg`) |
| Q4 | PASS_WITH_SCOPE for the exclusions; MISSING-1/2/3 |

- No DEFECT was found: no witness swap, no assumed certificate, no vacuous input, and no mismatch between source, receipt and commit.
- No new geometry was coded; the proposal above is a target shape only.
- The full original theorem remains OPEN.
