# DS036 concrete elaboration correction and compiled API starters

Original author attempt e7817fe27c730d03e6449862375809d0305b1161 is preserved, unproved. Codex reproduced the actual error in an isolated diagnostic file with the exact inherited official435 environment.

The real first error is `f : A ⟶ Y`, not `[Fibration p]`: Lean chooses the category of subcomplexes from A and expects Y : X.Subcomplex. Write `f : (A : SSet.{u}) ⟶ Y`. The original informal packet also omitted that coercion; this is a signature-elaboration correction, not a new mathematical premise. ContractProbe.lean uses `open scoped SSet.modelCategoryQuillen` explicitly and elaborates the whole unchanged conclusion as a Prop definition. It does NOT prove that proposition. `SemiCartesianMonoidalCategory.fst` is available with the listed imports; no additional import search is needed.

CylinderAPIStarter.lean is actual sorry-free compiled code:
- endpoint_one_union_anodyne for arbitrary A : X.Subcomplex and B=horn1,1;
- exists_union_lift obtains the actual lift against p once a commuting map on the union is given.
Both print only propext/Classical.choice/Quot.sound; one non-mathematical haveI style warning. It is a helper, not the completed requested relative lift (the union map still must be constructed).

The reported standard-simplex-only restriction is false for the general exported `SSet.anodyneExtensions_unionProd_ι`. The restricted theorem lives in `SSet.prodStdSimplex`; do not confuse it with the general SSet theorem. `SSet.Subcomplex.unionProd.isPushout A B` is also general; all exact types are in build/ContractProbe-001.log.

Concrete next proof: B=horn1,1. unionProd.ι₁ has source X⊗B and takes fst X B ≫ u; unionProd.ι₂ has source A⊗Δ1 and takes H.h. Use unionProd.isPushout to glue these maps. Compatibility follows from H.h₁ and B being vertex1. Establish the square with constant-base cylinder using hH and hu by the pushout hom_ext. Consume exists_union_lift. Read time0 as v, time1 as original u, and retain the whole H restriction. Do not replace hH by pointwise or homotopy-class equality. Empty A remains covered.

Exactly three root compiles: OriginalProbe fails at the coercion (the diagnostic snapshot has sorry and is never a proof dependency); ContractProbe succeeds as a definition, two unused-input lints; CylinderAPIStarter succeeds as actual helper theorems, one style lint. Full commands, environment, times, source snapshots and hashes are in numbered build receipts. No original DS worktree was modified; no original/full Poincare theorem or formal milestone acceptance claimed.
