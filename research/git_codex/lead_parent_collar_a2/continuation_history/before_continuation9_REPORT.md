# LEAD-CX-PCOLL-A2 continuation 8 report

2026-11-16. PARTIAL. This run worked only on fundamental injectivity. The requested theorem fundamentalInjectivityProduced_holds from hJ alone is NOT proved. New common-box cone/outside and full core/local cases are proved. PCA2InjFinal compiles the full finite case assembly with exactly four still-open families supplied as explicit inputs. No collision counterexample to the target was found. Original poincare_4d_topological is INCOMPLETE.

## Official receipts

| Module | Exit-0 probe | Official receipt | Exit |
|---|---:|---|---:|
| PCA2OutsideCase9 | 119 | build/PCA2OutsideCase9-001.json | 0 |
| PCA2CoreCase9 | 120 | build/PCA2CoreCase9-001.json | 0 |
| PCA2OutsideBox9 | 121 | build/PCA2OutsideBox9-001.json | 0 |
| PCA2RadialCase9 | 123 | build/PCA2RadialCase9-001.json | 0 |
| PCA2NearOutside9 | 124 | build/PCA2NearOutside9-001.json | 0 |
| PCA2CasesRemaining9 | 125 | build/PCA2CasesRemaining9-001.json | 0 |
| PCA2InjFinal | 127 | build/PCA2InjFinal-001.json | 0 |
| PCA2Audit9 | 128 | build/PCA2Audit9-001.json | 0 |

Each module passed a probe before its sole official build. No new official failures or watchdog kills. All eight current source hashes match both hashes in their official receipts; all modules are <=300 lines. No accepted/frozen module was edited or rebuilt. PROVENANCE9.json records hashes, sizes and audit counts. The inspection probe of all six cited facts completed at run 115 exit 0.

## Ordered case table

K=closed core, F=left cone, L=local middle, T=right cone, O=outside. D=proved. Z=negative depth excluded; zero-depth extended annulus remains. M=positive zero-weight regime proved; negative/active regime remains. B=common junction box proved; far case remains. G=outside coordinate recovery and same-inverse-domain injection proved; global outside diagonal remains. Every reversed ordered pair follows by symmetry.

| source/target | K | F | L | T | O |
|---|---|---|---|---|---|
| K | D | Z | D | Z | Z |
| F | Z | D | M | D | B |
| L | D | M | D | M | D |
| T | Z | D | M | D | B |
| O | Z | B | D | B | G |

D suppliers: K/K core_inj; F/F and T/T same_cone_inj; L/L actual_local_inj; F/T different_cones_ne; L/O pieceMap_local_ne_outside; new K/L core_ne_local. New B supplier: cone_outside_near_ne, with the exact left-port phase shift. The positive zero-weight part of M uses positive_zero_weight_cone_ne_local. New zero_ne_negative and coreOther_of_zero_annulus discharge the negative-depth part of Z.

## Exact scope of new case proofs

PCA2OutsideCase9: outside_collision_coordinates uses injectivity of outsideInclusion on the entire Outside type and reads off parentCoord and outsideF equality. This works on the extended disk. It does not infer source equality solely from equality of gamma base and normal angle. outside_piece_inj_of_gamma supplies the diagonal under OutsideGammaInjective, a stated sufficient planar strip-injection hypothesis which is NOT proved or assumed as an axiom.

PCA2OutsideBox9: the actual produced eta and compact control give outside base radii near portRadius on BOTH phase sides. gammaY positivity on the outside time interval and the existing normal-angle estimates prove admissible unwrapped angles. outside_box_disk_mem proves the full closed port membership, including depth zero.

PCA2NearOutside9: outside_piece_cdisk identifies the actual outside branch at r+jLift j with cdisk(jDisk(jOut r)). It uses the original Outside membership to choose the outside side of the port chart. common_box_cone_outside_eq then converts a collision to equal polar values and applies the two-sided junction InjOn certificate. cone_outside_near_ne excludes the pair on fundamental phases; allowed shared endpoints are treated exactly before the strict fundamental phase exclusions.

PCA2CoreCase9: core_local_formula and core_outside_formula read the original attaching trace in the corresponding chart on the WHOLE closed normal disk. core_ne_local uses the global corrected local left inverse on the local core half, and strict local/outside exclusion on the outside core half. It handles both signs and every zero-depth annular local point. zero_ne_negative packages the boundary exclusion for all actual pieces.

PCA2RadialCase9: radial_midpoint_ne proves the true-depth radial row is nonaffine at every positive sigma, arbitrarily close to depth zero. The exact instance sigma=1/8, depths 0,1/4096,1/2048 refutes the affinity premise in the suggested depth-replacement shortcut. This is not a pair of equal G values and not a counterexample to an injection case.

FACT_CHECKS9.md records all six fact checks, their valid consequences and the remaining steps. The full source table and proof plan were written in PLAN9.md before new Lean work, then updated with the final case statuses.

## Exact compiled final statement: conditional

```lean
Poincare4D.ParentCollarLead.PCA2.fundamentalInjectivityProduced_of_remaining_cases
    (hJ : junctionSmallTarget)
    (hR : PCA2.RemainingInjectionCases hJ) : PCA2.FundamentalInjectivityProduced hJ
```

RemainingInjectionCases hJ has exactly four fields, each instantiated ONLY at chosenTube(hJ,sign,k,epsilon0,hpositive):

- core_other: core versus a nonlocal noncore point. coreOther_of_zero_annulus reduces this input to the zero-depth extended annulus; boundary supplies negative depth.
- cone_local: cone/local pairs only when sign is negative or the blend weight is nonzero. The positive zero-weight part is supplied internally.
- cone_far: cone/outside pairs with the outside lifted phase outside the common junction box. The near part is supplied internally.
- outside: the full outside diagonal on the extended disk. outsideDiagonal_of_gamma supplies this field if planar strip injection is proved.

These fields are definitions of unproved propositions, not new axioms or producer theorems. Their truth is NOT asserted. They quantify over actual produced preparations, not every arbitrary preparation. The conditional theorem performs every core/phase split and every reversed case; it is not an hJ-only injection result.

## Remaining mathematics

Global outside strip injection is still needed after exact coordinate recovery. The older parentCoord_injOn has transverse radius delta and cannot directly handle delta+epsilon. The common inverse-domain lemma and the cited inclusion embedding do not themselves prove the full diagonal.

Negative-sign and active-blend cone/local pairs need the remaining monotone/image-order argument. The radial row is nonlinear in true depth, and changing only that depth would also affect the retained normal row. The accepted positive zero-weight proof is preserved and called by the assembly.

Far cone/outside pairs and core versus nonlocal zero-depth annulus need their actual image tests. The common-box certificate applies to the open phase/disk box intersected with the closed parent depth half, and excludes the closed core itself. It cannot directly supply these remaining cases. No embedding task or off-tubes/smoothness task was undertaken.

## Throwing audit and provenance

PCA2Audit9 official 001 exit 0: 50 modules, 542 declarations, 386 theorem declarations including generated ones, closure 43921. Exactly propext, Quot.sound, Classical.choice occur as axioms. The audit throws on unknown constants, disallowed owned declarations, unsafe/partial closure declarations, and all other axioms. It rejects superseded UniformAssemblyAvailable from closure. Both statement freezes, earlier input manifests and FROZEN_INPUTS9.sha256 verify. The typed consumer checks the exact new conditional statement.

All writes stayed inside scope. No network, subagents, Git mutation, installs, environment/toolchain/configuration edits or dependency rebuilds. All failed probes and earlier WIP are preserved. HANDOFF.md is the lead takeover point, with the case table and exact remaining fields. No hJ-only producer, collision counterexample, or completed original Poincare theorem is claimed.
