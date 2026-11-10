# LEAD-CX-H10-PROOFS — proof report

The three reviewed frozen targets are proved in namespace `Poincare4D.IdealWholeModel`, with no changes to their statements:

```lean
idealCompactAssembly_holds : idealCompactAssemblyTarget
idealAmbientRelation_holds : idealAmbientRelationTarget
idealAmbientLocalization_holds : idealAmbientLocalizationTarget
```

Each proof passed its official build in the requested order. `AuditIdealWholeModel` checks exact type equality, frozen module origins and source/object hashes, safety and transitive axioms of all 63 constants in the seven proof modules, and transitive consumption of the first two results by the third through the owned auxiliary declarations. The audit also checks that the compact and localization targets retain the explicit `idealStepThreeTarget` hypothesis. Official receipt status and the complete file hash ledger are in `HANDOFF.md`.

## What is proved

1. **Compact assembly.** Under the explicit Step 3 hypothesis, the same path-design, disk-family, separation and quotient data as the original assembly yield both relative approximation of α₃ and relative approximation of the core composite. The proof supplies the old local star-like chart hypothesis to the proved `idealAssembly_holds`.
2. **Ambient relation.** The equivalence closure of the frozen Wh/disk/closed-hole generators has no nontrivial classes outside `coreU`. Its restriction to `coreK` is exactly the fibre relation of α₃ ∘ α₂ ∘ α₁, for every supplied three-stage quotient. This theorem does not assume Step 3. The proof handles representatives in disks and closed holes explicitly and handles the finite equivalence chains without replacing them by a disjunction.
3. **Ambient localization.** Still under the explicit Step 3 hypothesis, a metric realization of the whole Ambient quotient exists. Ambient is homeomorphic to the canonical topological quotient by a homeomorphism agreeing with its projection off `coreU`. Every genuine metric realization is proper and admits arbitrary positive continuous source-majorant approximations relative to `A ∪ coreUᶜ`, for the exact closed relative sets in the frozen target.

## Topology and approximation construction

`SupportedQuotientTopology` supplies generic noncompact topology lemmas. A compact core kernel and singleton fibres outside the core show that the saturation of any closed set is that closed set union a compact set. The genuine quotient map is therefore closed. Surjectivity gives T₁ separation; the quotient of the normal source by this closed map is normal. Every fibre is compact. Finite unions from a countable source basis and their saturated cores give a countable quotient basis. Urysohn metrization supplies a compatible metric. Thus no compact-source quotient theorem is applied directly to the noncompact Ambient, and properness is not assumed to obtain closedness.

`IdealAmbientCore` chooses the existing Step 1, disk and hole quotient suppliers, yielding a continuous surjective compact-core presentation. Item 2 identifies its kernel with the frozen relation. The compact core kernel in Ambient is the continuous image of the compact equality kernel of that presentation. `QuotientComparison` identifies any two genuine quotient presentations with the same fibres.

The final module uses item 1 on the compact core, transports the estimate through the compact quotient comparison using uniform continuity, and invokes `MajorantLocalization`. That helper glues the core homeomorphism to the original quotient outside the core, with agreement on the frontier and the whole prescribed relative set. A positive continuous majorant has a positive minimum on the compact support; the exterior error is zero. Closedness plus compact fibres gives `IsProperMap` for every metric realization. The canonical quotient's metrization and this universal clause supply its separate homeomorphism conclusion.

## Scope retained

**Step 3 is not proved.** In particular, no proof of (M) is supplied, and neither (E′) nor (C′) is treated as a substitute for it. The first and third results retain Step 3 as an explicit premise; the second does not need it.

These results concern the ideal α-minus model on `Ambient = Real.Angle × ℝ × ℂ` and its technical compact core. They are **not Theorem 8.1**, do not define or recognize a standard handle, do not supply the central type III cell or the actual attaching collar, and do not compare this model with the actual Casson handle or `CH/{gaps⁺}`. The whole-handle statement remains DESIGN-OPEN in the other author's scope. No β-side theorem, framing/reembedding result, §10 threading contract or original Poincaré theorem is claimed.

## Validation limits and provenance

All Lean execution used the supplied unchanged environment and runners, with the 240-second / 8-GiB caps. All official builds passed on their first attempt. There were five failed development probes, all archived: classical/induction setup, quotient-normality coercions, quotient comparison coercions, a missing comparison import object, and final-module API/coercion names. Corrected probes passed; there were no watchdog kills and no strike threshold was reached. Some official proof logs contain only style or unused-binding lints.

The audit prints only `propext`, `Classical.choice`, and `Quot.sound` for the three endpoint proofs, and rejects any nonstandard transitive axiom or unsafe/partial/implementedBy constant among all owned declarations. Probe runs are development records, not official evidence. Official source snapshots, objects, logs and receipts are preserved under `build/` and `objects/`.

All writes stayed inside this new proof scope. The frozen targets, previous review scope, handle-model scope, other authors' work, environment and Git state were not edited. No installation, sub-agent or session control was used.
