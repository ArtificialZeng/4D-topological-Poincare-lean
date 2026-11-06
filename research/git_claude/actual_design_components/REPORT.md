# CL-ACTUAL-DESIGN-COMPONENTS: author report (infinite Casson standardness lane, leaf S4)

Claude proof engineer (LEAD-011), branch `agent/claude`, scope `research/git_claude/actual_design_components/`.
The user authorized this leaf in this Desktop session (继续做 S4). Before starting, I checked Codex's live work: it is
Whitney piping, caps and tubes, so nothing here overlaps it.

## Result

All three frozen targets in `source/DesignComponentsTarget.lean` (sha256 in `TARGET_FREEZE.sha256`) are proved with
official Lean 4.35. The axioms are only `propext`, `Classical.choice` and `Quot.sound`.

| frozen target | proof |
|---|---|
| `componentsTarget` (generic) | `components_holds` |
| `parameterWhiteheadStructureTarget` | `parameterWhiteheadStructure_holds` |
| `rootComponentsTarget` | `rootComponents_holds` |

**Freedman 1982, p. 394, now holds literally for the actual design.** In the coattaching solid torus
`Parameters = S¹ × D²` (Freedman's `D² × ∂D²`), take the standard tubes `range (stdPath T D w)` and the ORIGINAL actual
tubes `range (actPath T D w)`. Then:
- every tube is a closed solid torus (homeomorphic to `Parameters`);
- every child tube lies in the INTERIOR of its parent;
- every tube of depth `≥ 1` lies in the open solid torus;
- the S3 end classes are exactly the CONNECTED COMPONENTS of `⋂ X_D` (Freedman's definition of `Wh_Q`).

So the S3 homeomorphism is a homeomorphism `D² × ∂D² / {components}` ≅ `D² × ∂D² / {components}`, actual versus
standard, extending the exterior homeomorphism. The same holds on the ORIGINAL root boundary sphere: the tubes are
embedded closed solid tori, the end classes are components, and the homeomorphism is restated.

**Proof.**
- **Nested intersections are connected.** A new lemma `isPreconnected_iInter_nested`: in a Hausdorff space, a
  decreasing sequence of compact preconnected sets has a preconnected intersection.
- **Classes equal components.** The class of a point is the intersection of the tubes along its path, which is
  preconnected, so it lies in the component. Conversely, at each depth the component lies in one of finitely many
  disjoint closed tubes.
- **Solid tori.** Each tube is an injective continuous image of the compact `Parameters`.
- **Interiors.** These use the proved openness `isOpen_image_interiorP`. Actual tubes are transported by the
  homeomorphism `designMap T (D + 1)`, which carries both depths onto the standard tubes.

**Not claimed.** That the cores of the standard tubes form ramified Whitehead links is a knot-type statement the
library does not define. The S3 report's remark that `WhiteheadModel` "bears on S4" was overstated and is corrected:
`WhiteheadModel` is model infrastructure only. Also not claimed: the 4D `K_Q`, Theorem 5.1 control, the design
`𝒟`/`g`, gaps+, `α`/`β` ABH, Casson standardness, DET and Poincaré. The original theorem remains INCOMPLETE.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt and zero warnings.

| module | receipt | peak RSS |
|---|---|---|
| DesignComponentsTarget | `-001` | 3.68 GB |
| DesignComponents | `-001` | 3.77 GB |
| AuditDesignComponents | `-001` | 4.56 GB |

Six development probe runs are archived in `dev/probe-runs/`. They are not evidence. One failed (002): a binder order
in `components_holds` and the closed-ball bound. Runs 003–005 removed unused-variable warnings.

## Audit (`AuditDesignComponents-001`)

- **Origin of names.** The frozen targets and the consumed originals come from their original modules: S3's `endRel`
  and proofs, `designMap_design`, `isOpen_image_interiorP`, `stdPath_interior`, `stdPattern_interior`, injectivity of
  both paths, `boundaryP_not_mem_actualTubes_one`, `actualPoint` and `standardPoint`.
- **std3 and safety.** All 42 owned declarations pass std3 with no unsafe/partial/implementedBy. 1 of them is
  generated.
- **Exact types.** All three proofs have exactly the frozen target types.
- **Direct consumption.** 14 pairs are checked, including `exists_subset_nhds_of_isCompact'`,
  `SeparatedNhds.of_isCompact_isCompact`, `isOpen_image_interiorP`, `Continuous.isClosedEmbedding` and both S3
  proofs.
- **Owned supplier frontier.** It contains no shrinking, reembedding, nullity or standardness module. As in S3, three
  "Shrink"-named modules are reached only inside the frozen supplied geometry; they are reported.
- **Raw consumer.** `exact_raw_wh_components` states Freedman's p. 394 objects literally: `X_D = ⋃ w,
  range (stdPath T D w)`, closed solid tori, children in interiors, and the quotients by `connectedComponentIn` of
  `⋂ X_D`.

## Next

Per `../actual_design_decomposition/SPEC.md`:
1. S10: Edwards Step 3 and Theorem 8.1 in the model;
2. S5: the 4D `K_Q`;
3. a further structural input that §6 uses: each inclusion `b_k ⊂ b_{k-1}` is null-homotopic (p. 407).
