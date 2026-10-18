Complete enumeration of the 96 target declarations, selected by defining module.

Generated means absent from the 32 explicitly written declarations; internal is Lean’s `Name.isInternalDetail` flag. All 96 are non-private. The successful attempt’s JSON records full elaborated types and per-declaration axiom sets.

Axiom abbreviations: P = propext, C = Classical.choice, Q = Quot.sound; ∅ = no axioms.


TangentMicrobundle — 42 declarations

| Declaration in PunctureSmoothing | Kind | Generated | Internal | Axioms |
| --- | --- | --- | --- | --- |
| `Microbundle` | inductive | false | false | ∅ |
| `Microbundle._sizeOf_1` | definition | true | true | PCQ |
| `Microbundle._sizeOf_inst` | definition | true | true | PCQ |
| `Microbundle.casesOn` | definition | true | false | PCQ |
| `Microbundle.ctorIdx` | definition | true | false | ∅ |
| `Microbundle.localChart` | theorem | true | false | PCQ |
| `Microbundle.mk` | constructor | true | false | PCQ |
| `Microbundle.mk._flat_ctor` | definition | true | true | PCQ |
| `Microbundle.mk.inj` | theorem | true | false | PCQ |
| `Microbundle.mk.injEq` | theorem | true | false | PCQ |
| `Microbundle.mk.noConfusion` | definition | true | false | PCQ |
| `Microbundle.mk.sizeOf_spec` | theorem | true | false | PCQ |
| `Microbundle.noConfusion` | definition | true | false | PCQ |
| `Microbundle.noConfusionType` | definition | true | false | PCQ |
| `Microbundle.projection` | definition | true | false | ∅ |
| `Microbundle.projection_section` | theorem | true | false | ∅ |
| `Microbundle.rec` | recursor | true | false | PCQ |
| `Microbundle.recOn` | definition | true | false | PCQ |
| `Microbundle.sectionMap` | definition | true | false | ∅ |
| `tangentChart` | definition | false | false | PCQ |
| `tangentChart._proof_1` | theorem | true | true | PQ |
| `tangentChart._proof_2` | theorem | true | true | PQ |
| `tangentChart._proof_3` | theorem | true | true | PQ |
| `tangentChart._proof_4` | theorem | true | true | PQ |
| `tangentChart._proof_5` | theorem | true | true | PCQ |
| `tangentChart._proof_6` | theorem | true | true | PCQ |
| `tangentChart._proof_7` | theorem | true | true | PCQ |
| `tangentChart._proof_8` | theorem | true | true | PCQ |
| `tangentChart.congr_simp` | theorem | true | false | PCQ |
| `tangentChart_apply` | theorem | false | false | PCQ |
| `tangentChart_diagonal` | theorem | false | false | PCQ |
| `tangentChart_fst` | theorem | false | false | PCQ |
| `tangentChart_source` | theorem | false | false | PCQ |
| `tangentChart_symm_apply` | theorem | false | false | PCQ |
| `tangentChart_target` | theorem | false | false | PCQ |
| `tangentMicrobundle` | definition | false | false | PCQ |
| `tangentMicrobundle._proof_1` | theorem | true | true | PCQ |
| `tangentMicrobundle._proof_2` | theorem | true | true | PCQ |
| `tangentMicrobundle._proof_3` | theorem | true | true | PCQ |
| `tangentMicrobundle_independent_atlas` | theorem | false | false | PCQ |
| `tangentMicrobundle_projection` | theorem | false | false | PCQ |
| `tangentMicrobundle_section` | theorem | false | false | PCQ |

MicrobundleGerms — 43 declarations

| Declaration in PunctureSmoothing | Kind | Generated | Internal | Axioms |
| --- | --- | --- | --- | --- |
| `Microbundle.GermEquiv` | inductive | false | false | PQ |
| `Microbundle.GermEquiv._sizeOf_1` | definition | true | true | PQ |
| `Microbundle.GermEquiv._sizeOf_inst` | definition | true | true | PQ |
| `Microbundle.GermEquiv.casesOn` | definition | true | false | PQ |
| `Microbundle.GermEquiv.chart` | definition | true | false | PQ |
| `Microbundle.GermEquiv.ctorIdx` | definition | true | false | PQ |
| `Microbundle.GermEquiv.map_section` | theorem | true | false | PQ |
| `Microbundle.GermEquiv.mk` | constructor | true | false | PQ |
| `Microbundle.GermEquiv.mk._flat_ctor` | definition | true | true | PQ |
| `Microbundle.GermEquiv.mk.inj` | theorem | true | false | PQ |
| `Microbundle.GermEquiv.mk.injEq` | theorem | true | false | PQ |
| `Microbundle.GermEquiv.mk.noConfusion` | definition | true | false | PQ |
| `Microbundle.GermEquiv.mk.sizeOf_spec` | theorem | true | false | PQ |
| `Microbundle.GermEquiv.noConfusion` | definition | true | false | PQ |
| `Microbundle.GermEquiv.noConfusionType` | definition | true | false | PQ |
| `Microbundle.GermEquiv.projection_eq` | theorem | true | false | PQ |
| `Microbundle.GermEquiv.rec` | recursor | true | false | PQ |
| `Microbundle.GermEquiv.recOn` | definition | true | false | PQ |
| `Microbundle.GermEquiv.refl` | definition | false | false | PCQ |
| `Microbundle.GermEquiv.refl._proof_1` | theorem | true | true | ∅ |
| `Microbundle.GermEquiv.refl._proof_2` | theorem | true | true | PCQ |
| `Microbundle.GermEquiv.refl._proof_3` | theorem | true | true | PCQ |
| `Microbundle.GermEquiv.section_mem_source` | theorem | true | false | PQ |
| `Microbundle.GermEquiv.section_mem_target` | theorem | false | false | PQ |
| `Microbundle.GermEquiv.symm` | definition | false | false | PQ |
| `Microbundle.GermEquiv.symm._proof_1` | theorem | true | true | PQ |
| `Microbundle.GermEquiv.symm._proof_2` | theorem | true | true | PQ |
| `Microbundle.GermEquiv.trans` | definition | false | false | PCQ |
| `Microbundle.GermEquiv.trans._proof_1` | theorem | true | true | PQ |
| `Microbundle.GermEquiv.trans._proof_2` | theorem | true | true | PCQ |
| `Microbundle.GermEquiv.trans._proof_3` | theorem | true | true | PCQ |
| `Microbundle.IsTrivial` | definition | false | false | PCQ |
| `Microbundle.IsTrivial.of_germEquiv` | theorem | false | false | PCQ |
| `Microbundle.trivial` | definition | false | false | PCQ |
| `Microbundle.trivial._proof_1` | theorem | true | true | PCQ |
| `Microbundle.trivial._proof_2` | theorem | true | true | PCQ |
| `Microbundle.trivial._proof_3` | theorem | true | true | PCQ |
| `Microbundle.trivial_isTrivial` | theorem | false | false | PCQ |
| `modelTangentGermEquiv` | definition | false | false | PCQ |
| `modelTangentGermEquiv._proof_1` | theorem | true | true | PCQ |
| `modelTangentGermEquiv._proof_2` | theorem | true | true | PCQ |
| `modelTangentGermEquiv._proof_3` | theorem | true | true | PCQ |
| `model_tangent_isTrivial` | theorem | false | false | PCQ |

ActualPunctureTangent — 8 declarations

| Declaration in PunctureSmoothing | Kind | Generated | Internal | Axioms |
| --- | --- | --- | --- | --- |
| `actualPunctureTangent` | definition | false | false | PCQ |
| `actualPunctureTangent._proof_1` | theorem | true | true | PCQ |
| `actualPunctureTangent._proof_2` | theorem | true | true | PCQ |
| `actualPunctureTangent_eq_for_any_atlas` | theorem | false | false | PCQ |
| `actualPunctureTangent_projection` | theorem | false | false | PCQ |
| `actualPunctureTangent_section` | theorem | false | false | PCQ |
| `actualPuncture_chartAt` | theorem | false | false | PCQ |
| `euclidean4_tangent_isTrivial` | theorem | false | false | PCQ |

SmoothingDependency — 2 declarations

| Declaration in PunctureSmoothing | Kind | Generated | Internal | Axioms |
| --- | --- | --- | --- | --- |
| `actualPuncture_noncompact` | theorem | false | false | PCQ |
| `exists_actual_puncture_smoothing_of_microbundle_inputs` | theorem | false | false | PCQ |

ActualSmoothingConsumer — 1 declarations

| Declaration in PunctureSmoothing | Kind | Generated | Internal | Axioms |
| --- | --- | --- | --- | --- |
| `poincare_of_actual_tangent_inputs_and_bare_proper_product` | theorem | false | false | PCQ |
