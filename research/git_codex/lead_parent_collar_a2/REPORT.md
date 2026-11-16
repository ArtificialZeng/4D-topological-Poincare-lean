# Continuation 9 report — 2026-11-16

Partial result. `cone_far` is proved, in the stronger form excluding every strict outside phase. `core_other` is reduced to one precise zero-depth annulus subcase. The requested injectivity theorem from exactly the two outsourced statements has NOT been proved. No new ParentCollarR2 existence theorem is claimed; `poincare_4d_topological` remains incomplete.

## Case status

| Case family | Result and supplier |
|---|---|
| cone versus strict outside, including cone_far | Proved for both signs and all actual PreparedTube outputs: PCA2ConeFar10.cone_ne_strict_outside and coneFarOutsideCase_holds. Neither outsourced input is needed. |
| core versus negative depth | Accepted zero_ne_negative / coreOther_of_zero_annulus. |
| core versus local annulus | Accepted core_ne_local. |
| core versus outside annulus | Proved, conditional on OutsideGammaInjective: PCA2CoreOutside10.core_ne_outside_piece. Outside inclusion is injective on the full extended disk. |
| core versus cone endpoints | Proved under OutsideGammaInjective: PCA2CoreReduce10.core_ne_endpoint. |
| outside-half core versus strict cone | Proved: PCA2CoreReduce10.core_outside_ne_strict_cone. |
| local-interior core versus strict cone annulus at depth zero | OPEN: CoreConeInteriorCase / CoreConeInteriorProduced. |
| all noncore versus noncore pairs | Proved under the two outsourced statements: PCA2Noncore10.noncore_fundamental_inj. |

The cone proof bounds the polar base radius by portRadius=1/4, strictly below it for positive local-side cone phase. The outside base is strictly farther than portRadius from every port at strict outside phases. Inside the port disk use cdisk_in_ne_lower; on its boundary use outsideInclusion injectivity. The bound combines the local radial estimate, actual depth-excess bound, cutoff, and a new both-junction gamma estimate on local-side times [-1/64,0]. This does not prove the outsourced OutsideGammaInjective on [0,1].

## Exact final theorem

In `Poincare4D.ParentCollarLead.PCA2`, source/PCA2InjFinal2.lean:

```lean
theorem fundamentalInjectivityProduced_of_gamma_coneLocal_coreInterior
    (hJ : junctionSmallTarget)
    (hγ : OutsideGammaInjective)
    (hL : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
      (ε₀ : ℝ) (hε₀ : 0 < ε₀),
      ConeLocalRemainingCase (chosenTube hJ sign k ε₀ hε₀) N)
    (hC : CoreConeInteriorProduced hJ) : FundamentalInjectivityProduced hJ
```

`CoreConeInteriorProduced hJ` quantifies only over those same actual chosenTube outputs. Its pointwise statement is: core q with 0<q.re<1/2, cone r with r.im=0, δ<norm r.normal, and 0<jSide*(r.re-jTau)<η have distinct images. All points must belong to this preparation's parentSide. It does not quantify over arbitrary preparations or arbitrary profiles.

Also proved, under hJ, hγ and hL only:
`FundamentalInjectivityProduced hJ ↔ CoreConeInteriorProduced hJ`.
This identifies the precise remaining gap, not its proof. A generic topological route is formalized in core_ne_open_annular_image: noncore injection plus an open annular image and core approximation excludes a collision. Its two map-specific topological premises remain unproved. The ambient inverse alone was not substituted for a relative block inverse.

## Validation

| Module | Passing probe | Official run | Exit |
|---|---|---|---|
| PCA2GammaPort10 | 132 | 001 | 0 |
| PCA2LocalBasePort10 | 135 | 001 | 0 |
| PCA2ConeBasePort10 | 139 | 001 | 0 |
| PCA2CoreOutside10 | 141 | 001 | 0 |
| PCA2ConeFar10 | 143 | 001 | 0 |
| PCA2CoreReduce10 | 146 | 001 | 0 |
| PCA2CoreBarrier10 | 147 | 001 | 0 |
| PCA2Noncore10 | 155 | 001 | 0 |
| PCA2InjFinal2 | 157 | 001 | 0 |
| PCA2Audit10 | 158 | 001 | 0 |

All ten modules passed probes before their first official build. No new official failures or watchdog kills. Every new module has at most 182 lines. PCA2Audit10 throws on unknown closure constants or disallowed axioms: 59 modules, 572 owned declarations, 413 theorems, 43,962 closure constants; only propext, Quot.sound, Classical.choice. Frozen input checks passed. PROVENANCE10.json records receipts, source/object hashes and line counts. All latest exit-0 source receipts match current sources. The older 001 receipts for Main and Separation predate their accepted 002 receipts; neither source was changed this run.

FROZEN_INPUTS10.sha256 freezes the nine new proof modules; Audit10 itself has its official source/object hashes. Accepted sources and objects, including the frozen junction statements and outsourced statements, were not edited or rebuilt. Prior report/handoff are preserved in continuation_history/before_continuation9_*.

## Numerical diagnostics (not proofs)

The full port corridor is not contained in the junction box: at outside phase 0.98, lifted phase -0.02, transverse real coordinate 0, port base radius is 0.27895653843564955, while eta<=1/128. This is not a collision. The cone_far proof therefore does not assume corridor containment.

The additional core diagnostic uses a nonsmooth Lipschitz upper-envelope profile solely to search for collisions. Of 6048 samples, 5976 Newton solves converged; reconstructed core-extension radial excess/input excess was >=0.999737103210272. 72 negative/right-junction solves did not meet tolerance (maximum residual about 3.24e-7). They remain numerically unresolved. These results prove neither the residual case nor a counterexample; no genuine collision is claimed. See PLAN10.md and dev/num/.
