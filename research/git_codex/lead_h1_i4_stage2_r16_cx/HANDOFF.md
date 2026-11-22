# Stage 2 of I4, R16

## Frozen target status

| Target | Status | Evidence |
| --- | --- | --- |
| T1 | Degenerate inputs audited. Two proof-route inferences refuted on compiled models. No full frozen statement refuted. | `TRUTH_R23.md`, `I4SDegenerate`, `I4SRankCounter`, `I4SRelativeCounter`, `I4SRelativeClassCounter` |
| T2 | **DONE**. Exact frozen `I4NullLoopInteriorCollar U`. | `I4S.i4NullLoopInteriorCollar_holds`, `I4SInteriorCollar` |
| T3 | **DONE**. Exact frozen `I4BandRelPi1Leaf R`, with lower offset zero. | `I4S.i4BandRelPi1Leaf_holds`, `I4SBandRelPi1` |
| T4 | **REDUCED**. The uniform `r`-step induction and the subtractions it consumes are compiled. Selecting a generator site and returning the fixed-band input remain open. | `I4S.i4Stage2ArchFreeR23_of_controlled_generator_step`, `I4SStage2Reduction` |
| T5 | **REDUCED**. The conditional assembly is compiled. The requested theorem with Stage 1 alone still requires T4. | `I4S.i4GeometryWR22_of_stage1_and_controlled_generator_step`, `I4SAssembly` |

All names prefixed here with `I4S` are in `Poincare4D.H1.Handle.I4S`.
All builds in this scope use the same `environment/environment.json`.
The permitted I3 objects imported under that environment, including `I3CInteriorCutRequest` and `I3CDiskGeneralPosition`. No earlier environment record was needed.

## Exact remaining statements

`I4S.I4Stage2ControlledGeneratorStep (R : OriginalRealization U) : Prop` is the named sufficient residue in `source/I4SStage2Reduction.lean`. Given an actual closed neat tail with the stated R23 inputs and nonzero relative H₂, and a finite spanning set, it asks for one member of that set and a single interior two-handle site. For every actual result, its trace quotient must kill the member and its `Stage2BandState R m n b₂ Res.tail` must hold. The latter may use a different source index but keeps the same output index. The proof chooses `L₂ = r`, uses empty steps for already-zero groups, and reuses the single-interior preservation, trace quotient, and subtraction excision theorems.

`I4S.I4Stage2SourceBandGeneratorDisk (R : OriginalRealization U) : Prop` is the more restrictive sufficient residue in `source/I4SSourceBandStage2.lean`. It asks for a continuous disk in `band R m b₁ ∩ interiorStratum U` with its whole boundary on the frontier and the represented relative class a member of the supplied spanning set. It is a route specification with an open geometric clause. The proof `I4S.controlled_generator_step_of_source_band_disk` converts such a disk to a site, verifies killing, and returns the same source band.

The requested `I4Stage2ArchFreeR23 R` remains open. No change was made to `i4GeometryWR22_of_stage1_stage2_R23`. The conditional assembly is exactly

```lean
(R : OriginalRealization U) →
  I4S.I4Stage2ControlledGeneratorStep R →
  I4Stage1ArchFree R → i4GeometryWR22 R
```

## What the proved geometry supplies

- `i4NullLoopInteriorCollar_holds` runs I5's same single-circle germ approximation, retains its frontier homotopy, and builds the inward collar by using the opposite defining scalar. Compact level-window motion pushes the inner filling into the open tail while fixing its attaching seam. `interior_two_site_of_collar_request` uses the existing I3 disk general-position and site suppliers. This route starts from an already inward filling and bypasses isolated-contour extraction.
- `single_interior_site_kills_filling_class` uses excision into the contractible ambient space to show injectivity of the connecting map. It identifies the core class by its homotopic boundary and kills it by factoring through a pair with full subspace.
- `i4BandRelPi1Leaf_holds` clips the tail one level above the source band. The clipping is neat because its two level faces are disjoint. Compactness gives finite based generators on each component and finitely many side entrance components. A single upper index contains the finitely many required homotopies. This proof uses the existing finite null-cover machinery.
- `bandRelPi1From_after_single_interior` preserves the old source-to-output test when the trace stays in the output band. `archFree_of_single_interior_two` preserves the corner injection because the attaching circle meets one old frontier component. `single_subtract_retains_band_data` preserves frontier confinement and the original deep tail in a band containing the support closure.
- `frontier_loop_has_band_relative_square` reads the precise geometric output of T3. The square has one frontier edge, one side edge, and two fixed corner edges. `minusBoundary_class_has_relative_null_loop` gives a global null loop in the **full** minus boundary when that boundary is path connected. Its proof corrects by a side loop and uses the zero side-to-minus relative map. `relative_class_has_full_boundary_disk_of_r23_tail` upgrades the global result to a literal relative disk representing any specified class. It reuses `H1I2.neat_all_joined` and the side-meeting hypotheses to establish connectedness of the full minus boundary. A fixed-band smooth half-site still requires a separate argument.
- The cylinder model has a singleton corner and relative path straightening. Its nonzero relative class cannot be represented by a map of pairs whose boundary is entirely in the model frontier. This refutes the asserted inference from relative straightening to an absolute attaching disk in that generality. The compiled statements are `model_frontier_side_is_singleton`, `circle_cylinder_relative_pi1_and_nonnullloop`, and `model_relative_class_not_represented_from_frontier`. Their ambient model is outside the `OriginalRealization` signature.
- A disconnected frontier can require more component-supported generators than the abstract group rank bound. The two-summand cyclic example is compiled. The existing connected-frontier loop-representation result is used only with its stated premise.

## Non-vacuity

| Proof family | Classification and producer |
| --- | --- |
| T2 collar, marked-circle filling, interior push and paste | **NON-VACUOUS**. `anchored_constant_disk_collar_input` supplies a literal disk, open band neighborhood, and frontier boundary on the positive anchored original tail. The I5 producer also supplies embedded germs on that input. |
| Interior site, class-kill, rank drop, and preservation | **NON-VACUOUS** for the geometric input interfaces. The collar and I3 supplier produce a site. `handleNeatTargetR2_holds` supplies actual results, and `exists_result_of_iterProg_stepW` shows that the weak sequences have terminal results. The nonzero generator-kill premise is explicit and needs the open selection step for Stage 2. |
| T3 band theorem and compact-control helpers | The ambient realization is **NON-VACUOUS** by `I4C.exists_anchored_r23_realization`. The actual tail producer is `actual_anchored_stage_three`, conditional on `i3GeometryW`. Full unconditional anchored stage-three input inhabitance was not established. |
| T4 and T5 reductions | `actual_anchored_stage2_input` produces the relevant state conditionally on I3, Stage 1.5, and the now-proved band theorem. The positive-rank selection clause and Stage 1.5 have no unconditional supplied witness in this scope. The reductions are labelled conditional. |
| Rank zero and model counterexamples | **NON-VACUOUS**. The zero relative module, circle cylinder and explicit torsion summands inhabit their algebraic or topological inputs. Only the path test in the empty band and the physical-side input to the interior collar are vacuous by their predicates. |

## Decision remaining with the lead

The interior route needs an independent argument that supplies the exact missing frontier-only disk and fixed-band continuation. The available relative geometry instead suggests a half two-handle route under the existing R22 placement predicate. A replacement that proceeds component by component also needs a justified move budget and a band-control mechanism for all subsequent supports. The `H2GenBound` parameter alone is insufficient for the algebraic inference that every generator can be taken in one component. No unverified change was passed to the frozen assembly.

## Verification

The throwing audit in `I4SAudit` passed with official exit 0. Receipt `build/I4SAudit-001.json` records 25 imported owned modules and 76,719 reachable declarations. The only reachable axioms were `propext`, `Classical.choice`, and `Quot.sound`. The audit checked exact theorem types, open terminal names, and the prohibited declaration flags.

All 26 current source modules, including the audit, match successful official receipt source and object hashes under the single scope environment. The frozen collar receipt is `I4SInteriorCollar-001.json`, the band receipt is `I4SBandRelPi1-001.json`, the rank induction receipt is `I4SStage2Reduction-002.json`, and the conditional assembly receipt is `I4SAssembly-001.json`.
