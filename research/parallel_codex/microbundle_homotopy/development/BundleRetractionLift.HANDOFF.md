# Bundle retraction lift — stable author result

Frozen source: `BundleRetractionLift.lean`, SHA256 `e9e722f10809b4efed00746e1d715c9456329ce69f95c6ef1f106c0febba9b42`.

Namespace: `PunctureSmoothing.Microbundle.GermEquiv`.

For `g : GermEquiv ξ (trivial E B)` and arbitrary continuous `r : C(B,B)`, `g.liftBaseMap r : BundleMapRepresentative ξ ξ r` has exactly

- source `g.chart.source ∩ {x | (r (ξ.projection x), (g.chart x).2) ∈ g.chart.target}`;
- map `x ↦ g.chart.symm (r (ξ.projection x), (g.chart x).2)`.

The source is proved open using continuity on the original chart source. It contains the complete original section because every `(r b,0)` really belongs to the actual partial-chart target. Continuity, the exact section formula, projection over `r`, and injectivity within each fibre are all proved on this same source. No whole-product target, injectivity of `r`, or retraction equation for `r` is assumed.

Five explicit public declarations: `liftBaseMap`, `liftBaseMap_source`, `liftBaseMap_apply`, `liftBaseMap_mem_source_of_fixed`, `liftBaseMap_eq_self`. The last two show that any point of the old chart source with `r(ξ.projection x)=ξ.projection x` remains in the new source and the actual lifted map fixes it.

Official Lean4.35 whole-source compile is exit0/zero diagnostics. Root-development object: `objects/BundleRetractionLift.olean`. A second empty own-object build and whole defining-module census passed: `development/retraction-lift-final-evidence/verification.json`, session55760 DONE0. All sixteen compiled constants have only the standard three axioms. The compiled public census is **seven**, not just the five explicitly written declarations: the simplifier also emits genuine public `Microbundle.mk.congr_simp` and `Microbundle.GermEquiv.mk.congr_simp`. Both generated public declarations were included in native axiom collection and explicit `#print axioms` checks.

An initial audit metadata assertion expected only five public names and therefore stopped after successful whole-source/axiom runs. That attempt is retained in `development/retraction-lift-evidence/ATTEMPT_STATUS.json`; the final fresh attempt uses the actual seven-name census. The Lean source did not change between those attempts.

The final fresh audit reused frozen same-batch `BundleMapRepresentatives` and `LocallyFiniteGermPasting` objects and the ordinary native/canonical cache read-only. Source, those dependency sources/objects, configuration and official toolchain hashes were unchanged. This is not the later integrated whole-batch independent review, and does not claim a global interval lift or microbundle homotopy invariance.
