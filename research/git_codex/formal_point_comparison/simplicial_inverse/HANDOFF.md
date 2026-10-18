# Actual simplicial point inverse and strict regular-side retraction

New module `SimplicialPointInverse`, namespace `LashofFormalPointSimplicialInverse`:

```lean
pointInverseMap (E) :
  LashofFormalGermSSet.formal (E:=E) E E {0} ⟶
    LashofRegularGermSSet.regular E E {0}

differential_comp_pointInverse (E) :
  LashofFormalGermSSet.differential (E:=E) E E {0} ≫ pointInverseMap E =
    𝟙 (LashofRegularGermSSet.regular E E {0})
```

Assumptions are exactly finite-dimensional real inner-product E. Every degree is the EXISTING formal/regular spatial-germ quotient on the actual coordinate standard simplex; no new carrier is defined. `pointInverseMap_app` is literally the previously proved canonical pointInverse. All simplex-category arrows, including codegeneracies, use its actual continuous-parameter naturality with `parameterMap f.unop`. The natural-transformation equation and its direction are checked by official elaboration, not assumed as a field/input.

The regular-side composition is STRICT equality of the actual SSet maps, by component extensionality and the existing genuine pointInverse_regularDifferential theorem. There is no supplied inverse/naturality/retraction certificate. Source-local realization and final differential source choices are handled in the actual prior proofs, not hidden by this packaging.

Official Lean4.35: `build/simplicial-01.json` / `.log`, first whole-source compile exit0, no elaboration diagnostics, both terminal transitive-axiom queries contain only propext/Classical.choice/Quot.sound. No old source, cache bank or declarations were rebuilt/re-audited. This is author compile/terminal evidence; independent milestone review is separate. INPUTS.json binds the actual canonical inverse source/main/freeze; SOURCE_FREEZE and FINAL_FREEZE bind this new source and its successful output.

Usable prefix: this scope's `build/objects`, then the exact `build/environment.json`. Root owns the FORMAL-side inverse homotopy/contraction assembly; nothing in that disjoint scope was changed. This result alone is not a two-sided homotopy equivalence, global S2/realization, smoothing, DET, actual W product or Poincaré completion. No Git/state or other-scope mutation occurred.
