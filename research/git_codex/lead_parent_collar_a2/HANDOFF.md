# HANDOFF — continuation 9 checkpoint (2026-11-16)

Status: PARTIAL. cone_far closed. One core_other subcase remains. Do not claim fundamentalInjectivityProduced_holds, the requested two-outsourced-input producer, or completion of A2/Poincare.

## What is now certified

All source/PCA2*10.lean modules and PCA2InjFinal2.lean listed in REPORT.md have official run 001 exit 0. Audit10 also has run 001 exit 0. Never edit/rebuild them. All sources match their official hashes; PROVENANCE10.json records the results and FROZEN_INPUTS10.sha256 freezes the nine proof modules.

- coneFarOutsideCase_holds T N is proved for every PreparedTube, both signs, without outsourced inputs. It excludes ALL strict outside phases, including points outside the common box.
- core_ne_outside_piece excludes all core/outside pairs under OutsideGammaInjective.
- core_ne_endpoint excludes both cone endpoints under the same hypothesis.
- core_outside_ne_strict_cone excludes strict cones against core phase 0 or >=1/2.
- noncore_fundamental_inj proves all fundamental noncore pairs under OutsideGammaInjective and ConeLocalRemainingCase T N. It reuses the accepted private case assembly through a local elaboration alias; its proof closure was audited.
- coreOther_of_interior reduces CoreOtherCase T N to CoreConeInteriorCase T N under OutsideGammaInjective.

## Exact open subcase

Let T = chosenTube hJ sign k ε₀ hε₀. For j : Bool and q,r in T's parentSide:
q.im=0, norm(q.normal)<=δ, 0<q.re<1/2;
r.im=0, δ<norm(r.normal), 0<jSide j*(r.re-jTau j)<η.
Prove pieceMap T.coordinates N q != pieceMap T.coordinates N r.
This is CoreConeInteriorCase T N, quantified over actual produced T by CoreConeInteriorProduced hJ. No false case or genuine collision was found. The numerical diagnostic has 72 unresolved Newton solves and is not a proof.

Possible remaining route, already reduced abstractly by core_ne_open_annular_image in PCA2CoreBarrier10:
1. Use the proved noncore injection (with the two outsourced inputs).
2. Around an annular strict-cone point, use uniform_junction_ambient_local and isOpenEmbedding_polarBlock to obtain a relative OPEN block image contained in images of nearby noncore annular cone points. The closed normal face must be retained. The ambient inverse alone does not prove this; control its inverse depth and the actual branch neighborhood.
3. Approach the core q by negative-depth points with the same normal coordinate (norm<=δ). At its local-interior phase, the cone blend is eventually zero and the profile is zero, so the local collar continuity should give the required image-closure statement. This actual path/branch argument is NOT formalized here.
4. Noncore injection makes the approaching closed-disk images disjoint from the open annular image; the abstract closure lemma then rules out the supposed collision.

## Final conditional and its full hypothesis list

PCA2.fundamentalInjectivityProduced_of_gamma_coneLocal_coreInterior:
- hJ : junctionSmallTarget;
- hγ : OutsideGammaInjective (outsourced);
- hL : forall n sign k N ε₀ (hε₀ : 0<ε₀), ConeLocalRemainingCase (chosenTube hJ sign k ε₀ hε₀) N (outsourced);
- hC : CoreConeInteriorProduced hJ (STILL OPEN, assigned here).
Conclusion: FundamentalInjectivityProduced hJ.
PCA2.fundamentalInjectivityProduced_iff_coreInterior also proves the exact equivalence under hJ,hγ,hL only. The requested theorem with exactly the two outsourced inputs is unfinished.

## Evidence and boundaries

Audit10: 59 modules, 572 owned declarations, 413 theorems, 43,962 constants in the closure, exactly propext/Quot.sound/Classical.choice. All frozen-input checks passed. No new official failures or kills. All ten new modules <=182 lines. No accepted module, environment, configuration, external scope, Git state, or toolchain was changed; no network or subagents. OutsideGammaInjective and ConeLocalRemainingCase remain the other workers' tasks; their definitions were not changed. Embedding was not worked on.

PLAN10.md records the nonvacuous corridor example and proof plan. REPORT.md contains the case table, exact theorem, receipt table and diagnostic limits. PROVENANCE10.json records hashes. Earlier documents are archived at continuation_history/before_continuation9_REPORT.md and before_continuation9_HANDOFF.md.
