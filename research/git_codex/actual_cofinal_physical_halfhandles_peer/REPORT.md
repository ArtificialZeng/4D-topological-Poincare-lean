# Independent scoped review: same-Q cofinal physical halfhandles

**PASS:17 assigned obligations; no required MISSING obligation and no mathematical defect found.** This review covers the new cofinal physical assembly and the directly necessary original-stage interfaces. It is not an independent re-acceptance of LF22, every physical-stage corner theorem, or the entire inherited library.

Fixed proof: `1cb323e4af1420e0460fa9f961f2d49fe3cee43b`. Direct physical-stage dependency: `b2baf105a377d3e395aa5183997a275a05007c68`. Root supplied these commit identities; no Git operation was run by the reviewer. Primary [CofinalPhysicalHalfhandles.lean](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_cofinal_physical_halfhandles/source/CofinalPhysicalHalfhandles.lean), current SHA256 `5736543cd12bfe086f6413ac1f86bf134bb04d7d1ee2210d1d9af60084595377`. Exact read scope, hashes, receipt checks and individual obligations are in [REPORT.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_cofinal_physical_halfhandles_peer/REPORT.json).

## Same original stages, same new physical family

The terminal takes ONLY the existing R/context and internally selects the previously proved CofinalFamily. For any such selected F, physicalTail n is the NEW Aphys(F.stage n), with original levels j n/k n/j(n+1). OriginalPhysicalStageRefinement defines one physicalRefinement D and its physicalFamily D; all new tails and collapses use that same definition. No unrelated Q or G is selected for different conclusions.

The new tail is contained in the old F.tail and the original lower retained stage; it is not identified with either. The original middle retained(k n) and deep retained(j(n+1)) lie in the new tail. Hence consecutive nesting is the actual composition

`physicalTail(n+1) ⊆ retained(j(n+1)) ⊆ physicalTail(n)`.

This proves antitonicity without an unproved compatibility of the individual physical shrink factors. Closedness, nonemptiness and cofinality use this same carrier. The compact object is closure of its complement: the retained-middle inclusion reverses under complements. The tail itself is not assumed compact. Escape of EVERY compact K follows by restricting the already reviewed filled-hole escape theorem along physicalTail n ⊆ old tail n, in the valid direction.

## Correct physical traces and component direction

Both literal bottom and top preimages of Aphys D equal those of D.Aplus, from the SAME Q's base preservation. The stage path-control proofs rewrite by these equalities before invoking original finite control. They never infer paths by reversing whole-image inclusion. Top points remain U-valued.

The new trace is exactly e⁻¹(physicalTail n). All maps into the new tail, into the original lower stage, and to the previous new trace are genuine continuous subtype maps. In the critical next_component_to_original proof, equality in CC(physicalTail(n+1)) is pushed COVARIANTLY through the real inclusion into retained(j(n+1)), the true original deep tail for D_n. Equality is never reflected from an old/middle tail into a smaller one.

Both one-step kernel laws quantify over arbitrary connected-component quotient classes. Representatives are removed with surjective_coe, and the already proved path in the previous physical trace implies equality of its connected-component classes. No local path connectedness of the new tail is assumed. This is pro-kernel annihilation after the bonding map, not injectivity or surjectivity at an individual level.

## New H, exact core, and quantitative scope

physicalCollapse n is directly actualCollapse(physicalFamily(F.stage n)), defined on the NEW physical tail. The generic actual proper theorem is instantiated on this exact new family. There is no restriction of the old H to a smaller set and no extension by identity to ambient W.

physicalCore is precisely the original MIDDLE retained tail retained(k n), together with the literal bottom and top traces, inside the new-tail subtype. It is definitionally the generic DS146 RelativeCore for this family. All times fix the core, time0 is identity, and time1 lands in that same core. It is not a lower/deeper-stage core or a substituted parameter face.

The internally produced compact support is the finite union of ALL new whole-branch images, including full normal domains and roof. The old noncompact tail is not part of the compactness assertion. Every time fixes its complement and preserves the support. The result includes properness and compact-preimage control for the FULL joint map I×physicalTail n→physicalTail n; fixed-time properness is an additional conclusion. Actual local compactness and CompactlyCoherentSpace are inherited internally from the closed actual new tail in W.

The quantifiers are forall n, exists a compact K_n, with all-time laws at that n. There is no one compact support for every n, no cross-stage compatibility of H_n, and no claimed N×I joint properness. Empty finite branch types are allowed; the generic support proof then has empty union and introduces no nonempty-branch premise. The original derivative-sign interfaces use R.data smoothness and the actual retained-piece signs; no independent sign, coherence, desired local chart, manifold boundary or exchange certificate is added to the R-only terminal.

## Existing evidence and review boundary

Official Lean4.35 primary001 and the unique Audit001 exit0; the mathematical log is empty and audit has no warning header. Their current source-before/source-after, log and object hashes match. The recorded NEW gate audits ALL45:29 named/noninternal plus16 internal/generated,0 private,12 critical #print axioms reports. Its transitive allowlist is propext/Classical.choice/Quot.sound and it rejects owned axioms, unsafe, partial and implementedBy. No reviewer build or audit was run.

The required direct stage007/Audit001 bindings also match current source/log/object hashes; their environment-stage.json hash is bound and matches `850c3b14ed6391be3f4aecc76799c6b3bde31254189e7ed4429a436d78e2f4da`. That existing ALL66 is recorded separately, not summed into a new audit. New CF receipts do not include an historical environment-file hash; the current official435 environment was read without manufacturing such historical evidence.

The existing independent cofinal3214e2d8 review (16 PASS) and actual proper4a6ba1b6 review are reused. The one cofinal and two proper source hashes remain identical to those frozen reports. The scoped proper195 acceptance is not a new195-declaration audit in this review. The reviewer did not author the new cofinal source or direct original-stage terminal; earlier finite physical producer participation is a reused compiled dependency, not independently re-accepted here.

No new source, compiler, audit, dependency rebuild, Git/index, Engine, UI, other-model call or whole-library scan occurred. Only these two peer-report files were written.

## Remaining real work

This assembly does not supply all-frontier local-flat charts, a uniform relative bicollar, smooth rounding, an ambient W homotopy by identity, actual relative handle exchange, levelwise π₀ isomorphisms, Whitney/DET, geometric cancellation or a global proper product. The current whole-family atlas task must still cover untouched old-frontier points and all free/foot strata, with actual finite-Aphys formulas. Point charts will not themselves prove a global collar. Original Poincaré remains incomplete.
