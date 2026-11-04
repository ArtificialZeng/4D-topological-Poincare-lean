# Retained SAME-S original sphere consumer specification

Status: read-only source analysis complete. The full original theorem remains unproved. This task wrote no Lean, ran no compiler or Git command, changed no environment, and started no model. The typed target designs below have not been compiled.

The existing full S8/S14/S15 tuple **does retain enough information to recover the current a from the SAME retained S**. No strengthening of its construction contract is required. Mere zero trace is insufficient, but the actual tuple retains hE, hevalue and ha. The next missing step is the explicit original-chart axis/zero assembly and the consumer of the two real suppliers, with explicit dependency routing.

## The retained construction, not an added success premise

In S15 Target lines 53, 56 and 65, respectively, the same witnesses satisfy:

```text
E = S.endpointHomeomorph
(e x).val = E (controlledAllStrataPastingHomeomorph A x).val
(a z).val = (e (A.cut.unionHomeomorph hg.continuous z)).val
```

Composing exactly these identities internally gives, for every original adjunction point z:

```text
(a z).val
 = S.endpointHomeomorph
     (controlledAllStrataPastingHomeomorph A
       (A.cut.unionHomeomorph hg.continuous z)).val
```

This formula already occurs as the local `haconstruct` in S8 Main lines 77–80, where it is used at line 82. S8 Target retains the three constituent equations at 82/85/94; S14 Target at 93/96/105; S15 Target at 53/56/65. S15 Main lines 39–46 destructure S14 and return the same ρ/A/S/E/e/a/C and fields. Its chosen-read branch retains the same R at 48–52. It does not discard S or retain only the trace.

The generic consumer may honestly accept these constructor witnesses and their old equations. The ORIGINAL consumer must obtain them internally from `actual_original_same_band_read_extension`. It must not accept the desired full-a cocore formula, radial-field agreement, axis zero, or the final homotopy as new original outer hypotheses.

## Exact original axis and zero calculation

```text
In the unchanged geometric context (P,U,g,f₀,f₁,u,v,N,F,c,ρ,A), set
W := CappedCylinder (U : Set P)
I := unitInterval
q := A.qI p
hk := F.interior.hk p.val
alpha := c + A.b/4
H := normalizedFamily A
zcell(z) := closedPositiveSphere z : ClosedCell 3
x(z) := selectedCellParameters F p h₂ ((⟨0, by simp⟩ : ClosedCell 2), zcell z)
v(z) := (x(z).2 : EuclideanSpace ℝ (Fin (5 - F.interior.k p.val)))
radius(s) := Real.sqrt ((1 - (s : ℝ))*q.r^2 + 2*(s : ℝ)*q.ε)
y(s,z) := recombine hk 0 (radius s • v z)
axis(s,z) := (F.interior.D p.val).χ (y(s,z))
selected(z) := upperSelectedPoint A.cut a p h₂
                 ((⟨0, by simp⟩ : ClosedCell 2), closedPositiveSphere z)
small(z) := (F.interior.D p.val).χ
              (recombine hk 0 (Real.sqrt (2*q.ε) • v z))
```

The index equality cast is exactly `selectedCellParameters` / `handleIndexHomeomorph`; its positive component is a continuous isometric copy of the original z vector, so its norm is one without choosing a new direction. All z and all s in unitInterval are retained. The initial-axis supplier is stronger than needed: it handles the entire closed disk including b=0 and returns the physical point, original inverse chart, both full vectors, norm and energy. Use its first equality with `b = closedPositiveSphere z`.

The actual bounds are obtained from A/q, not assumed as success inputs: `A.ratiosI p` gives r²=b/4, ε=b/4, δ=b/20. Thus radius(s)²=b(1+s)/4 lies in [b/4,b/2]. The RoundingData big bound `2*(r²+2ε+δ) ≤ R₀²` gives R₀²≥8b/5. Together with R₀≥0 and b>0 this gives radius<R₀<R₁<R₂≤(A.DI p).R. Prove y lies in the partial chart source, using `A.sameI p` for the original χ, then use χ.continuousOn for the continuous axis. Global continuity of the partial-homeomorphism function is not an available premise.

For each axis point, negPart=0 and posPart=radius(s)•v(z). The true cutoff is in its attached region since morseNorm≤R₀. `smoothCap_lower` applies at zero using q.δ_pos and q.δ_lt. The model family consequently evaluates to `(radius²-(1-s)*r²-2*s*ε)/2 = 0`. Transfer this through `normalizedFamily_chart_formula A p y hy s` (donor line 890) and `(A.sameI p).1`; this is the whole actual H=0 statement at every time. The donor theorem has no S, vector-field or radial-trajectory premise.

At s=0, sqrt(r²)=r by q.r_pos. The initial-axis equality and the retained construction chain identify `S.endpointHomeomorph(axis(0,z))` with the CURRENT selected upper point. At s=1 the same positive vector gives the small original native positive sphere of radius sqrt(2ε)=sqrt(b/2). This is not the old handleRadius sphere; the initial untransported sphere has g=c+b/8, while the terminal sphere has g=c+b/4. No stationary-belt inference is valid.

## Typed generic conclusion and genuine inputs

-- UNCOMPILED TARGET DESIGN; W/I/axis/selected/small expand exactly as above.
retainedSphereFinishProperty F A a S p h₂ : Prop :=
  ∃ γ : C(unitInterval × CoreSphere, CappedCylinder (U : Set P)),
    (∀ s z, γ (s,z) = axis(s,z)) ∧
    (∀ s z, normalizedFamily A (γ (s,z), (s : ℝ)) = 0) ∧
    ∃ f₀ f₁ : C(CoreSphere, FullLevel U g (c + A.b/4)),
      (∀ z, (f₀ z).val = (selected z).val) ∧
      (∀ z, (f₁ z).val = small z) ∧
      ∃ K : f₀.Homotopy f₁,
        ∀ s z, (K (s,z)).val =
          (S.dynamics.flow (γ (s,z), (s : ℝ)) (1 - (s : ℝ))).1

With the exact notation above, use this generic target signature:

```lean
-- UNCOMPILED TARGET SIGNATURE, in the same P/manifold/topology instances
-- as InitialCocoreAxisTarget; F : JointFamily U g f₀ f₁ u v N.
∀ (c ρ : ℝ) (A : JointRoundings F c ρ) (hg : Continuous g)
  (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
  (E : CappedCylinder (U : Set P) ≃ₜ CappedCylinder (U : Set P))
  (hE : E = S.endpointHomeomorph)
  (e : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set (CappedCylinder (U : Set P))) ≃ₜ
         ({x : CappedCylinder (U : Set P) | g x ≤ c + A.b/4} : Set _))
  (hevalue : ∀ x, (e x).val = E (controlledAllStrataPastingHomeomorph A x).val)
  (a : A.cut.adjunction ≃ₜ
         ({x : CappedCylinder (U : Set P) | g x ≤ c + A.b/4} : Set _))
  (ha : ∀ z, (a z).val = (e (A.cut.unionHomeomorph hg z)).val)
  (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
  (h₂ : F.interior.k p.val = 2),
  retainedSphereFinishProperty F A a S p h₂
```

The uncompiled design uses the same topology/manifold instances as the existing initial-axis target. Only the original construction equalities are generic inputs. `γ`, its continuity, the axis formula, H=0 and the final-level homotopy are outputs proved internally. The consumer requires no nonempty index-two family; the ORIGINAL ∀p/∀h₂ field is vacuous when it is empty.

`actual_axis_finish_homotopy` is already an actual supplier at ZeroFinishHomotopy line 64. Instantiate it with X=CoreSphere, H=normalizedFamily A, εSusp=A.b/200, SAME S and the axis γ. It returns a homotopy into `{y | H(y,1)=0}` whose full physical formula is `fst(S.dynamics.flow (γ(s,z),s) (1-s))`. The starting point and the remaining duration both move with s. Use `normalizedFamily_one` (line 32) for the point-preserving identification with `FullLevel U g (c+b/4)`. All homotopy points stay in this actual level by codomain membership, not by an unrelated regular-band assumption. At s=0 rewrite via the retained chain and initial axis; at s=1 use the actual flow initial law.

## ORIGINAL whole-tuple consumer

Use exactly S15 Target outer inputs: P and its existing instances; U,g,f₀,f₁,u,v,N,F; RegularEndpoints; c in allCriticalValues; η>0; smooth g; compact sublevels; original bottom/top function equations. Destructure `actual_original_same_band_read_extension` and retain every witness and field. Append the following conjunction inside the SAME ∃C suffix, immediately before the existing index-three connecting family at original line 93:

```lean
(∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
            retainedSphereFinishProperty F A a S p h₂) ∧
```

No new outer hypothesis is introduced. The same S/E/e/a/C is used for every p/h₂, and the same read existential, deep-infinity, whole read specification, product and guarded SAME-band extension remain. All existing lower/deep/end, common pair, normalized read, trace, connecting and guarded native-three fields remain. `SPEC.json.original_uncompiled_target_design` contains the complete expanded proposed target. Removing only the new field and restoring the definition name mechanically reproduces the exact current S15 definition bytes; this textual retention check passed. This is a target design, not a new theorem.

## Executable consumer dependency order

- **R0** (EXISTING_ORIGINAL_AUTHOR_COMPILED): actual_original_same_band_read_extension. Input: Exactly the original S15 outer hypotheses, no new success premise. Output: SAME ρ,A,S,E,e,a,C; all old fields, same chosen-read existential branch, native-three guarded band family.

- **R1** (MISSING_CONSUMER_ASSEMBLY_SPECIFIED): Internal equality composition, already occurs as local haconstruct in S8 Main77-80. Input: R0.hE, R0.hevalue, R0.ha. Output: ∀z,(a z).val=S.endpointHomeomorph (PA(U z)).val.

- **R2** (NEW_SUPPLIER_AUTHOR_SOURCE_BOUND_NOT_INDEPENDENTLY_REPROVED_HERE): actual_initial_cocore_axis. Input: F,A,hg.continuous,p,h₂,b=closedPositiveSphere z. Output: PA(U(selectedPoint(0,z))).val=axis(0,z), same original chart and canonical index cast.

- **R3** (MISSING_CONSUMER_ASSEMBLY_SPECIFIED): Explicit radius axis; original partial chart source containment and continuousOn composition. Input: q.r_pos/q.ε_pos/q.δ_pos/q.δ_lt/q.big/q.R₀_nonneg/q.R₀_R₁/q.R₁_R₂/q.R₂_le, A.positive/A.ratiosI/A.sameI, norm(v z)=1 from canonical cast. Output: γ:C(I×CoreSphere,W), exact axis formula; radius²=b*(1+s)/4; morseNorm y<R₀<R₁ and original chart source.

- **R4** (MISSING_CONSUMER_ASSEMBLY_SPECIFIED_DONOR_ROUTING_REQUIRED): normalizedFamily_chart_formula + modelRoundedFunction_eq_attached_of_norm_le + smoothCap_lower + modelSublevelFamily. Input: R3 exact axis/bounds, A.sameI, real model identities; no field/radial-S agreement. Output: ∀s z,normalizedFamily A(γ(s,z),s)=0.

- **R5** (NEW_SUPPLIER_AUTHOR_SOURCE_BOUND_NOT_INDEPENDENTLY_REPROVED_HERE): actual_axis_finish_homotopy. Input: SAME R0.S, γ from R3, hγ proved in R4; H=normalizedFamily A, εSusp=A.b/200. Output: f₀,f₁:C(CoreSphere,{y|H(y,1)=0}), actual homotopy K with K(s,z).val=fst(flow_S(γ(s,z),s)(1-s)).

- **R6** (MISSING_CONSUMER_ASSEMBLY_SPECIFIED): Point-preserving zero-final-level/FullLevel identification; extensional endpoint rewriting. Input: R1,R2,R5; normalizedFamily_one. Output: retainedSphereFinishProperty F A a S p h₂; current upperSelectedPoint at start, same-vector small original native sphere at end, all-time g=alpha.

- **R7** (MISSING_ORIGINAL_CONSUMER_ASSEMBLY_SPECIFIED): Return same original witnesses, append new ∀p ∀h₂ field inside same ∃C suffix. Input: R0 whole tuple; use generic R1-R6 for every p/h₂. Output: originalRetainedSphereFinishTarget; all S15 fields and SAME R branch preserved; no new original outer inputs.

## Donor and current provider boundary

Current S15 environment: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_same_band_read_extension/environment/environment.json`; SHA256 `bf1a8f9b7b8e455240cd224a4a526b8468ebe5496d889d3c6090f9c6a2bf9e19`. Literal first-object lookup found no RadialSuspension, InitialCocoreAxisCore/Main or ZeroFinishHomotopy module. OriginalSameBandReadExtensionMain resolves to its own S15 object, with exactly one matching object in the path. No provider or environment was added here. The final consumer must explicitly add nonshadowing leaf providers/imports and check the resulting resolver; keep the complete S15 parent unchanged.

The reusable donor is only `normalizedFamily_chart_formula` at line 890. `radial_trajectory` at 520 requires real same-S normalized-field agreement; `radial_suspension_endpoint` at 778 constructs a special existential Srad. Neither may replace retained current S or a. Import the existing donor explicitly only after checking compatibility and no shadowing, or place the exact chart-formula proof in an explicit new source module with preserved provenance. This analysis does neither.

Donor source SHA256 `e785707a175164780c291117cd7c8ca751f6497273f9bc11a2637a2d88acbd4a`; object `11fff46788ee2fd805c6aa31c1f2df55b35f9e9a6a2bc9cc6295b2e56ae55023`. The real RadialSuspension-002 receipt is exit0, and current author source, integration source, snapshot, log and object hashes match its recorded digests. The receipt lacks an immutable environment snapshot and historical driver hash; no absent provenance or fresh transitive rebuild is claimed. Receipt SHA256 `a936b3b1537cf9df770f56629d3ce7a718bc4957820db1c887cfc38f98184406`.

## Source and author-receipt evidence

These are bounded source/API checks, not fresh independent compilation or a new audit of every imported proof. Selected source/object/receipt/log/source-snapshot/environment-snapshot files were hashed against the existing author binder and receipts, including source-before/after equality and exit0. Every selected comparison passed. The exact checks and author-reported gates are recorded in SPEC.json. Inherited provider limits remain explicit there; a current object pin does not retroactively supply an absent historical object/driver/environment binding.

- `actual_constructed_cell_level_trace`: existing author binder `54a03f104b3a1e56df67c29ff31c88bfe48e344b748157e0985fbd40f43618c5`, status `AUTHOR_COMPILED_SOURCE_BOUND_STD3_NOT_INDEPENDENT_REVIEW`, owned 34/private 8/generated 15/closure 64908, 13 calls/5 failed/0 guards.

- `actual_original_upper_level_normal_product`: existing author binder `78b9ad33cfb77016abd59b71346e92553bacba474ae8878c7e89dede46bd89f3`, status `AUTHOR_COMPILED_SOURCE_BOUND_STD3_NOT_INDEPENDENT_REVIEW`, owned 55/private 0/generated 40/closure 67429, 8 calls/4 failed/0 guards.

- `actual_original_same_band_read_extension`: existing author binder `309624d76911ee195329a34977eab0b11b222e002b6b1767ed64fc39f0517669`, status `AUTHOR_COMPILED_SOURCE_BOUND_STD3_NOT_INDEPENDENT_REVIEW`, owned 11/private 0/generated 7/closure 67485, 3 calls/0 failed/0 guards.

- `actual_initial_cocore_axis`: existing author binder `7f6bfbac282913ac7e5fc79b1fadbdc91f5e5c280cb7821954b8663af77930dc`, status `AUTHOR_COMPILED_SOURCE_BOUND_STD3_NOT_INDEPENDENT_REVIEW`, owned 24/private 2/generated 9/closure 37888, 8 calls/2 failed/0 guards.

- `actual_suspension_zero_finish`: existing author binder `933969b92b4ca044e5ac136311aea46a856897cb28ec6906b82508d9a9cff71f`, status `AUTHOR_COMPILED_SOURCE_BOUND_STD3_NOT_INDEPENDENT_REVIEW`, owned 14/private 0/generated 0/closure 52301, 7 calls/2 failed/0 guards.


For the live initial-axis and finish leaves these are observed source-bound author artifacts, not independent acceptance or an inferred frozen Git publication. Per-file last-source Git references below are reused only from the prior exact dossier when the current source SHA matches; no Git operation was performed now. Existing S8/S14/S15 checkpoint commit references are separately labelled in SPEC.json.

| Source/API | Current source SHA256 | Source location and exact lines |
|---|---|---|

| s8_target | `683183cfd4e5c6bda91899b610859fea94b177187e8c0df490ad6e069f8db621` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_constructed_cell_level_trace/source/ConstructedCellLevelTraceTarget.lean` — 82,85,94: retained hE/hevalue/ha |

| s8_main | `4440e93e9ac8067656f0b49e6853330b7de4ec965ca434ba0a9c6a54bb5c8c26` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_constructed_cell_level_trace/source/OriginalConstructedCellLevelTraceMain.lean` — 18: original theorem; 23-25: actual S/E; 35: hevalue; 56: constructed a; 77-82: local haconstruct and its trace consumer; 83-84: retain equations |

| s14_target | `e500e81db582c24b92cb2ad5a09429e5e90a6c76b484ddfdcb7ba1c1661c2b9f` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_upper_level_normal_product/source/UpperLevelNormalProductTarget.lean` — 40: closedPositiveSphere; 93,96,105: same retained hE/hevalue/ha |

| s14_main | `4c4af43a9e8370fa84363ecf5497beda3499d3dc98accba7c49bb6ab3657ea00` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_upper_level_normal_product/source/OriginalUpperLevelNormalProductMain.lean` — 36: actual_original_upper_level_normal_product; 77,80,89: literal retained construction equations |

| s15_target | `412dca301971ac3ea785d6b36a302be2c257941bfa3572f1081be457ac7c1c35` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_same_band_read_extension/source/OriginalSameBandReadExtensionTarget.lean` — 38-99: exact whole original target; 53,56,65: construction equations; 79-99: full C/read/trace/product/three/native suffix |

| s15_main | `77f94e4bc82a48776869849b5778e3960843a31987d14392835d81b8d356621a` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_same_band_read_extension/source/OriginalSameBandReadExtensionMain.lean` — 38-52: consume same S14 tuple and return same S/E/e/a/C with SAME R; 73,76,85: literal equations |

| roundings | `4af78e6a132c4f1135428c37228df817c7dc815a6dd86af1622023d312a483f1` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_joint_rounding_contract/ActualJointRoundingContract.lean` — 16-20: Ratios; 31-65: JointRoundings; 41: sameI; 53: ratiosI; 56: original handle bound |

| normalization | `02c59299424d1906fc77e638858979a93f56e8bdc59fa4a339d97283b52a62da` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_joint_global_regular_family/NormalizedRegularFamily.lean` — 20: normalizedFamily; 32: normalizedFamily_one |

| selection | `3e18a4381aa37e146f0765782c8bc96decca2458de744b377831b5f602d08507` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_selected_cell_collapse/source/SelectedCellCollapseTarget.lean` — 27: handleIndexHomeomorph; 32: selectedCellParameters; 38: selectedPoint |

| upper_selection | `49109f88d8c664a3ae40a2ae156da7bf325dfa0640fd085422e592b776adce8e` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_upper_selected_read/source/UpperSelectedReadTarget.lean` — 29: upperSelectedPoint is actual a(selectedPoint) |

| endpoint | `9af5c4915921ba3d1bfbeb267851ccd778410463f956efa498f3d5ff50d1bfb0` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/general_suspension_endpoint_transport/GeneralSublevelTransport.lean` — 56: actual dynamics chosen from SAME S; 62: endpointHomeomorph; 66: endpointHomeomorph_point |

| initial_target | `9a0156008aab44960af387dd6aeea0e5ee6ec2c22cb7ab2d89ae0f72eacc517c` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_initial_cocore_axis/source/InitialCocoreAxisTarget.lean` — 25-49: full original closed disk axis, original chart/inverse/full vectors/norm/g energy |

| initial_core | `95f225962eabf6535620f545b52b90829dffdab5dbbc77d30c4712bf755534b0` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_initial_cocore_axis/source/InitialCocoreAxisCore.lean` — controlled_axis_coordinate and initialCocoreAxisTarget_holds; consumer uses first component only |

| initial_main | `e1e3826a08126668dd1ed71829547287ca86d38736342bc18834946e1af8c8b9` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_initial_cocore_axis/source/InitialCocoreAxisMain.lean` — 22: actual_initial_cocore_axis; 27-49: exact literal supplier |

| finish_target | `6bc9d9b3c2cdff3341cf2e751c576d9a06f1aab9524890e321894b6389fd75d2` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_suspension_zero_finish/source/ZeroFinishTarget.lean` — 20: arbitrary-start zeroFinishProperty; 29: axisFinishHomotopyProperty; 48: axisFinishHomotopyTarget |

| finish_core | `989ac62f7d96a97df6b5eac5b02ec3d02faae00e0db05b64a9a0333315ced578` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_suspension_zero_finish/source/ZeroFinishCore.lean` — zero_from: SAME S arbitrary-start zero/time preservation; supplier proof is not re-audited here |

| finish_homotopy | `5c35ef8939613dca5e00fd7bb2292298261b2944f3c63d12b16b9d26ccae5012` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_suspension_zero_finish/source/ZeroFinishHomotopy.lean` — 20: axisFinishHomotopyProperty_holds; 26-62: actual joint-flow formula and endpoints; 64: actual_axis_finish_homotopy |

| radial_donor | `e785707a175164780c291117cd7c8ca751f6497273f9bc11a2637a2d88acbd4a` | `/Users/zeng/Lean4D-worktrees/integration/research/git_claude/actual_free_face_level_isotopy/source/RadialSuspension.lean` — 520: radial_trajectory requires hV; 778: special existential Srad producer; 890: normalizedFamily_chart_formula needs only A/p/y/radius/time |

| model_cell | `141f8dc30cc291ec0990f8d10c1d234f74ba1722294693f56af1163c493a472b` | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Attachment/ModelCell.lean` — 2741: smoothCap_lower; 2831: modelAttachedFunction |

| model_handle | `6f711e655bfdd35c4beacf42916d6e9be6e8bfe797bf07487b4f36228ff128a5` | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Attachment/ModelHandle.lean` — 1561: modelRoundedFunction_eq_attached_of_norm_le; 2589: modelSublevelFamily |


No basis, native handle count, matrix normalization, working-level pi1, smooth belt/role/orientation conclusion, Whitney/DET/Casson step, or full original theorem completion follows from this consumer specification. The next concrete mathematical work is R3/R4/R6/R7 above.
