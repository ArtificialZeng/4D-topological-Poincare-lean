# Selected raw-atlas certificate gap

Status: proof-interface blockage for the requested literal-chart reduction. This file does not claim a Lean refutation or non-derivability theorem for CollarResidualTargetR2.

## Exact evidence

1. `source/SBA5AtlasTransport.lean:39`: RawAtlas stores only I, chart, cover, good, compat. The throwing audit confirms exactly these five fields.
2. `source/SBA5AtlasTransport.lean:67`: rawAtlas_of_A1 returns `Nonempty (RawAtlas sign)`. Its proof obtains the A1 family as `I,e,hg,hc,hcover,_`; the literal-shape conjunct is discarded.
3. `source/SBA5BaseR2.lean:180`: rawOfA1 is `Classical.choice (rawAtlas_of_A1 h sign)`. This chooses an inhabitant of the weaker RawAtlas type. There is no specification that it is the particular family constructed inside the opaque theorem proof.
4. `SBA5ResidualR2Choice.rawOfA1_eq_choice` (namespace Poincare4D.SBA5.R2) proves by kernel reflexivity that this selection equals Classical.choice of ANY proof of Nonempty of the same weak type. The companion theorem even accepts Nonempty.intro of an arbitrary RawAtlas. It does not identify the selection with that arbitrary atlas.
5. The frozen residual explicitly refers to BaseR2.baseOfA1. Choosing a different certified atlas cannot silently change this target.

The prior description that this weak choice retained the literal A1 chart family was not justified. The accepted StageBase theorem remains correct at its stated type; the missing assertion concerns compatibility with the specific seam charts.

## Where the requested proof routes stop

Parent-chart smoothness in block coordinates must be compared with the selected raw boundary charts. The exact proved transport reduction is `raw_transition_to_selected_base`; it requires compatibility with every chart of the selected RawAtlas. GoodChart supplies compatibility with canonical INTERIOR block charts, not a literal boundary-coordinate classification or a comparison with the actual A1 family.

The completed `SBase.childChart_normal_compat` requires an explicit `NormalChart` premise for the other chart. `child_normal_transport_compat` proves its transfer to the off-seam Stage. Neither theorem identifies an arbitrary selected raw chart as normal or as one of the other literal A1 shapes.

The canonical/interior route, direct literal classification route, and a certificate-retaining construction were checked. The first two do not supply the missing raw-boundary relation through the current type. The third succeeds but constructs a different certified object.

## Reviewable repair candidate

`source/SBA5ResidualR2Certified.lean` defines CertifiedRawAtlas with the same underlying RawAtlas AND, for every chart, the exact A1BlockFamily shape disjunction or equality with a canonical block chart. `certifiedRawAtlas_of_A1` proves its existence from the SAME frozen A1; no stronger leaf hypothesis or axiom is added. Selecting this stronger type retains its certificate, as `certified_choice_retains_shape` proves.

The certificate must be retained in the selected TYPE before forgetting to RawAtlas, or an actual relation between the current selected family and a literal A1 family must be proved. Updating the base and residual to a certified selection would be an interface revision, not a proof of the current frozen residual. No such update was made in this run; this candidate is left for the lead's review.

## What did close

Part (a) is fully proved: `collarOpenness_holds s H : CollarOpenness s H` for arbitrary Halves. It uses a closed-child-half open embedding, the parent embedding stored in ParentCollarR2, exact block-preimage identities and the finite closed block cover. `collarResidualTargetR2_iff_compatibility` proves that the frozen residual is equivalent to exactly the two remaining compatibility families. It does not inhabit either target.

No collarResidualTargetR2_holds or stageBase_of_leavesR3 is asserted. The original Poincare theorem remains incomplete. Under the non-interactive blocking instruction, the compatibility proof stops here after preserving and auditing the completed modules.
