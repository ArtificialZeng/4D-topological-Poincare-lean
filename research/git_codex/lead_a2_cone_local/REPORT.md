# CLR REPORT — cone/local remaining case proved

## Exact result

`Poincare4D.ParentCollarLead.coneLocalRemainingCase_holds` in `source/CLRRemaining.lean:72` proves the requested type:

```lean
(hJ : junctionSmallTarget) {n : ℕ}
(sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
  PCA2.ConeLocalRemainingCase (PCA2.chosenTube hJ sign k ε₀ hε₀) N
```

The stronger `CLR.remaining_case_prepared` proves the field for every `PCA2.PreparedTube`, not just the chosen one. All signs, ports, weights, parent depths including zero-depth noncore annulus points, and the whole local interval are covered. No additional coercivity or separation hypothesis is imposed.

This closes only the `cone_local` field of the remaining injection cases. It does not prove the other remaining case families, a complete parent collar, or the full original `poincare_4d_topological`. The original theorem is INCOMPLETE. New independent lead gate acceptance is pending and is not claimed.

## Construction and phase coverage

The arbitrary chosen tube does not expose the p,c,r selected by the old coercivity packet. Calling a different existential packet would not certify that particular tube's profile. The final proof therefore uses direct separation and an actual inverse estimate. `CLRGeometry.local_polar_eq` nevertheless verifies the proposed single-formula premise on the complete adjacent local interval, including its endpoints.

The active cone lies in X<5eta/128 because W<5epsilon/4 and epsilon<=eta/16. A projection estimate gives the outside base radius >=portRadius-4X at either port. For the positive sign, the signed phase readout of the local polar row is X+2*cutGap<eta; in the active regime the outside readout is <=8X<5eta/16. Convex blending excludes every positive-sign cone/local collision.

For negative active weight, the cone radial gap is >gap-eta/2, whereas the entire local middle interval satisfies |sigma|<gap-eta. This is a global local-interval estimate using all three branches of the PL graph, with the regularization error included. It excludes far local phases without assuming that the whole middle piece lies in one port chart.

For negative zero weight, the corrected local formula changes only the base radius by A=cutGap. The collision's outer-cdisk branch is already excluded by `local_point_ne_outside`. In the inner branch, local inclusion injectivity gives equality of realizations; `CLRPolarInverse` checks the exact local disk formula and uses pi-centered argument windows to recover equality of polar coordinates. The radial inverse changes true depth by at most 4A/3. Joint graph, weight and width estimates yield longitudinal-coordinate change <=12A, hence phase change <=3A. Since A<=(eta-X)/16, the phase cannot reach eta. This closes the last regime, without a chart-end or unproved angular-window exclusion.

All of [eta,1/2-eta] is covered. PLAN.md records the exact constants and inequality chain. The original exploratory plan and after-module handoffs are preserved in checkpoints/.

## Official Lean evidence

Every module was probed to exit0 with identical source before its official build. All official attempts are first attempts, exit0, no watchdog kills. All modules are <=300 lines; the largest is 112 lines. The 11 proof modules total 916 lines, plus 79 audit lines.

| Module | Official receipt | Exit | Passing probe | Lines |
|---|---|---:|---|---:|
| CLRGeometry | build/CLRGeometry-001.json | 0 | 003-CLRGeometry | 65 |
| CLRRadius | build/CLRRadius-001.json | 0 | 005-CLRRadius | 77 |
| CLRPositiveOrder | build/CLRPositiveOrder-001.json | 0 | 009-CLRPositiveOrder | 69 |
| CLRPositiveCase | build/CLRPositiveCase-001.json | 0 | 010-CLRPositiveCase | 52 |
| CLRNegativeBase | build/CLRNegativeBase-001.json | 0 | 013-CLRNegativeBase | 65 |
| CLRNegativeOrder | build/CLRNegativeOrder-001.json | 0 | 015-CLRNegativeOrder | 101 |
| CLRActiveCase | build/CLRActiveCase-001.json | 0 | 017-CLRActiveCase | 81 |
| CLRPolarInverse | build/CLRPolarInverse-001.json | 0 | 019-CLRPolarInverse | 112 |
| CLRInverseBounds | build/CLRInverseBounds-001.json | 0 | 023-CLRInverseBounds | 105 |
| CLRLowering | build/CLRLowering-001.json | 0 | 027-CLRLowering | 112 |
| CLRRemaining | build/CLRRemaining-001.json | 0 | 029-CLRRemaining | 77 |
| CLRAudit | build/CLRAudit-001.json | 0 | 030-CLRAudit | 79 |

The throwing audit checks the unchanged definition of `PCA2.ConeLocalRemainingCase`, a literal complete requested theorem type and structural equality of the theorem's kernel type with that expected type. It checks every owned declaration and explicitly walks types, proof values, inductive constructors and recursor rules, throwing on unknown constants, unsafe/partial constants, disallowed owned implementation overrides, and nonstandard axioms.

Audit result: 11 owned mathematical modules, 46 owned constants, 43 theorem constants including auxiliaries, complete closure 39188, exactly `propext`, `Quot.sound`, `Classical.choice`. Official log: build/CLRAudit-001.log. No placeholders or new axioms were introduced.

INPUTS.sha256 binds 525 files. INPUTS.json records 88 module bindings (11 owned and 77 external); all have source/object matching successful official receipts, and their source snapshots and logs were verified. Five historical supplier environment files differ from their compile-time receipt hashes; those changes are recorded, not hidden or repaired. Their source/object/log/snapshot bindings still match. Every new CLR receipt's current environment matches its receipt. No dependency rebuild or fresh independent baseline replay is claimed.

EVIDENCE.json records all twelve official receipt hashes, source/object bindings, exact-type audit result, successful preceding probes and resource measurements. DELIVERY.sha256 additionally binds the completed audit receipt, final report/handoff and corrected numerical files.

## Numerical provenance

Float experiments only guided the search; none enters the Lean proof. The first scan's transition width epsilon made its nominal slope bound 1/2, so the early exploratory handoff's 1/4 slope claim was incorrect. The original scan and checkpoint are preserved. The corrected scan uses transition width 2*epsilon for nominal slope 1/4; dev/num/phase_scan_admissible.json records 144000 points, both signs/ports and three scales, with no recovered-phase crossing. NUMERICS.md explains the correction and floating point limitations. The formal proof uses the exact IsProfile with L=1/4 throughout and is unaffected.

## Delivery boundary

Writes were confined to this new CLR scope. Old junction and active A2 scopes were read-only. No sub-agents, network, state-changing Git, installs or environment edits were used. Failed probes and all source snapshots/receipts remain. No further mathematics is required for this allocated cone/local case; the next step is the lead's review/import of the theorem.
