# H1 handle assembly report

HA0a and HA0b are assembled from the accepted suppliers. The resulting neat
handle theorem applies to both modes with `handleNormalFormTarget U` as its
sole mathematical hypothesis. The original theorem
`poincare_4d_topological` remains incomplete.

All six declarations are in `Poincare4D.H1.Handle`. Their common ambient
context is the existing smooth four-manifold context from the frozen targets.

```lean
variable {P : Type} [TopologicalSpace P] [T2Space P]
  [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
  {U : Opens P}

handleCollarTarget_holds : handleCollarTarget U
ht_oneCoreTubularTarget_holds : ht_oneCoreTubularTarget U
handleTubularTarget_holds_unconditional : handleTubularTarget U
handleModelExistsTargetR21_of_normalForm :
  handleNormalFormTarget U → handleModelExistsTargetR21 U
handleNeatTargetR2_attach_of_normalForm :
  handleNormalFormTarget U → handleNeatTargetR2 U .attach
handleNeatTargetR2_of_normalForm :
  handleNormalFormTarget U → ∀ mode, handleNeatTargetR2 U mode
```

The requested name `Poincare4D.H1.Handle.handleTubularTarget_holds` is already
declared in imported `HTMain`. Its existing type has the explicit hypothesis
`ht_singleSiteTubularTarget U`. The new closed HA0b proof therefore uses
`handleTubularTarget_holds_unconditional`. The audit checks both exact types
and their owning modules. The frozen target predicate is
`Poincare4D.H1.Handle.handleTubularTarget` from `H1HandleTargetR21`.

The supplier and chain proofs are direct compositions of accepted results.

| New result | Accepted suppliers or reduction |
| --- | --- |
| HA0a | HLFMain.hcCompactLevelCollarsTarget_holds and HCCollar.handleCollarTarget_holds_of_compactLevelCollars |
| One-core tubes | HA4Tube.ht_oneCoreTubularTarget_of_parts with T1, T2a, T2b, T3 and T4 |
| HA0b | HTEquivalence.handleTubularTarget_iff_oneCore |
| HA0 r2.1 | H1HandleReduceR21.handleModelExistsTargetR21_of_split |
| Attaching neat handles | H1HandleReduceR21.handleNeatTargetR2_attach_of_splitR21, HMNeatR21.handleNeatModelTargetR21_holds, HMRetract2.HM.modelRetractTarget_holds and HGMain.handleGlueTarget_holds |
| Both modes | H1HandleReduceR2.handleNeatTargetR2_of_attach |

The table prefixes identify source modules. The declarations themselves have
the namespaces checked by `H1AAudit`. In particular, the accepted retraction
proof is `Poincare4D.H1.Handle.HM.modelRetractTarget_holds`.

The next five-leaf improvement assembly requires the following additional
inputs for an arbitrary `R : OriginalRealization U`.

| Input | Status in the supplied accepted imports |
| --- | --- |
| handleNormalFormTarget U | Explicit remaining handle hypothesis |
| i2GeometryW R | Accepted supplier pending |
| i3GeometryW R | Accepted supplier pending |
| i4GeometryWR21 R | Accepted supplier pending |
| i5GeometryW R | Accepted supplier pending |
| stagesMeetFrontier R | Accepted supplier pending |

I1 is available as `Poincare4D.H1.improveTarget_zero_holds` from `H1I1Target`,
checked in provenance probe 005. That probe also found no `_holds` theorem
for the five geometry/frontier inputs in the inspected environment. The new
chain concludes the neat-handle target with only HA0c as a hypothesis.

`H1AAudit` checks the exact six new theorem types and the closed HA0a/HA0b
types, enforces the expected modules for 27 accepted or assembled constants,
rejects forbidden owned declaration kinds, and walks their transitive
constant closure. Unknown constants and axioms outside `propext`,
`Classical.choice`, and `Quot.sound` cause an error. Probe 006 passed in
91 seconds with all type and provenance checks passing. Its closure walk
checked six owned roots and 54,572 constants and found exactly the three
permitted axioms. Official H1AAudit-001 passed with exit 0.

| Module | Passing probe | Official receipt | Exit |
| --- | --- | --- | --- |
| H1ASuppliers | 003 | [H1ASuppliers-001.json](build/H1ASuppliers-001.json) | 0 |
| H1AChain | 004 | [H1AChain-001.json](build/H1AChain-001.json) | 0 |
| H1AAudit | 006 | [H1AAudit-001.json](build/H1AAudit-001.json) | 0 |

All authored files are in the new assigned scope. The new proof modules
contain only the six assembly theorems and their imports and compiler commands.

Final verification passed for all three current sources, snapshots, logs,
compiled objects and environment hashes against their official receipts.
Each module used one successful official attempt. The maximum module length
is 132 lines.
