# CX-ACTUAL-MOVED-WHOLE-THREE-HANDLE-REVIEW

Verdict: **PASS_WITH_SCOPE** for the frozen conditional whole-three-handle assembly. No concrete mathematical defect was found in the inspected statement/proof. This is not acceptance of actual 2/3 cancellation, Whitney/DET, a proper product, or the original theorem.

Proof: `e46436ec3aeccd0a82102f46ccfba6119656cc50`.
Author handoff: `54d79edc015e0af0b4317a795cf4ded95da9918c`.

All short source paths below are relative to `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_moved_whole_three_handle/source/`, unless explicitly qualified.

## Review scope and independence

I read the six owned modules, REPORT/FREEZE/TARGET_FREEZE, the relevant original two-stage/adjunction interfaces, and the exact reference `cp3` consumer. I checked the existing final receipts and their source snapshots, logs and objects against the pinned proof commit. No Lean compilation, supplier rebuild, full-library hash census, new proof or architectural change was performed.

I did not author this Claude proof. I previously reviewed its T1 supplier and authored earlier lower-adjunction/whole-two-handle/closed-gluing specifications. This is a non-author review of the present assembly, with project and interface familiarity; it is not independent review of every upstream proof or a full-project audit.

## Frozen statement and actual producer

`Poincare4D.ActualMovedWholeThreeHandleProof.movedWholeThreeHandleTarget_holds` (`MovedWholeThreeHandleProof.lean:73`) proves exactly `Poincare4D.ActualMovedWholeThreeHandleNext.movedWholeThreeHandleTarget`.

The full literal type is in `MovedWholeThreeHandleTarget.lean:125-349` and repeated in `MovedWholeThreeHandleRaw.lean` as `exactRaw`. The frozen target and raw hashes remain respectively `d7974d589d8d6c1bec10ffb5818182117429a5f26649df6165fabd814d3c83c2` and `19daa13cf41689339e5cd5d0c016309fc187d52f7a9a87ef6702aea85ee253d0`.

The original Morse family, adjacent critical levels, index 2/3 points, radii, smoothness and regular-endpoint premises remain. A transverse kept meeting and a compactly supported homeomorphism `ψ` fixing the ends and an open neighborhood of that meeting remain explicit. The geometric singleton is for **`ψ ∘ Ts` against the original belt sphere**, at Target:175-193. It is not a newly proved singleton or an assumption that the unmoved `Ts` already has only one intersection.

The original choices `C₂,C₃,H₂,B₃,L,Θ₂,Θ₃,ε₃,Φ` are made before these moved inputs. The T1 comparison/cap data, `Dtwo` and `Dthree` may depend on those moved inputs. “Same” means the single chosen tuple in this theorem invocation, not a tuple uniform over all `ψ`. Only after the complete T1/three-handle outputs does the target quantify a **given** isotopy `Ψ`, at Target:293-299. No existence of that isotopy is inferred from `ψ`.

## Assembly checks

| Interface | Verdict | Actual evidence |
|---|---|---|
| Whole original three-cell, not a core/interior replacement | PASS | `OriginalThreeHandleData` Target:54-94 uses literal `cellSpace F c₃ (.inl p₃)`. `ThreeHandleSource`:135-160 uses the canonical index transport, the same `Ehκ.symm`, and the measured normal reflection, preserving both coordinate norms. |
| Every original incoming parameter and entire attaching region | PASS | `ThreeHandleSource`:162-180 proves source/whole-model iff; 196-227 proves the complete `(m,w)` formula and both directions of the attaching image. Main:357-364 obtains its helper premises from the already chosen cone extension and cap laws. Main:491-502 recovers parameters of every incoming point. |
| Same Q / marking / original base square | PASS | Main:365-385 supplies the whole `Dthree`/Q square and the contentful `H₂ ∘ L⁻¹` flow law plus `Φ` lower/cell square. It does not just restate the quotient definition as the whole result. |
| No old unmoved-singleton N5 reused | PASS | Main:191-219 uses `moved_kappa_package` with the moved singleton. Gate:143-171 checks the actual producer closure avoids the listed original-N5 producers and requires the moved suppliers; the T1 theorem itself is replayed rather than assumed. This structural gate supplements the inspected telescope/body. |
| Hc versus supplied Ψ | PASS WITH EXPLICIT INPUT | `Hc` extends the comparison isotopy, not `ψ`. At Main:429-450, the separate same-B₃ extension `Gψ` is obtained from supplied Ψ and `M := (Gψ 1).trans (Hc 1)` realizes `Hc 1 ∘ ψ` on the level. |
| Actual W, height, ends and compact carrier | PASS WITH EXPLICIT INPUT | Main:438-470 proves height preservation, physical-end fixing, and forward/inverse identity outside one compact union inside the actual collar band. This is not a global cancellation theorem or a remote-cell avoidance theorem. |
| Changed adjunction and whole closed union | PASS WITH EXPLICIT INPUT | Main:471-489 builds `Mres`, `Φψ` and the exact moved attaching map. Main:504-531 proves the actual cross-fiber iff in both directions from the whole-cell incidence. Main:534-569 invokes `closed_union_of_adjunction` and proves both model ranges are exactly H2 and H3. |
| Full lower block / relative pair / cp3 transfer | MISSING FROM THIS PACKET | G has codomain `H2 ∪ H3` only (Target:323-334). No model lower slab or relative-neighborhood chart is supplied. |

`MovedUnion.closed_union_of_adjunction` (`MovedUnion.lean:53-102`) takes an exact fiber relation as a generic helper premise. The final theorem does not take that success relation as input: Main:504-531 proves it for the actual chosen maps. Compactness, injectivity and the actual adjunction equality supply the closed-union topology; the result does not assert equality on an open overlap.

## Two placement distinctions that must survive downstream

1. `Dthree.actualCellEquiv` concerns the **raw** chart image `allCellMap`. The G branch concerns the **Φ-realized** three-cell `C₃.homeo (cellCopy ·)`. They share the source and model marking but are not claimed to be the same subset of W. This is stated in Target:40-53 and author REPORT:81-88, and matches the proof.
2. Write `h := H₂.trans (Mres.trans H₂.symm)`. The exact new two-cell parameterization is
   `q ↦ Φ (adjunctionLower _ (h.symm (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)))`.
   Thus its displacement is through the original lower identification, with `h.symm = H₂⁻¹ ∘ Mres⁻¹ ∘ H₂`. It is not generally the literal ambient `M⁻¹`-image of `Φ(lower(cellCopy q))`, since no commutation of Φ's lower realization with M is asserted. It is also not Dtwo's earlier literal `H₂(cellCopy q)` image. The author's detailed REPORT:85-90 respects this distinction; the shorter target comment “displaced by M⁻¹” must be read through the displayed formula. This is a reporting caution, not a failure of the proved type.

## Exact next consumer and missing producers

The existing model terminal is
`Poincare4D.Geometric23Cancellation.ReferencePair.cp3Target_holds`, at `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/reference_23_pair_model/source/ReferencePairModel.lean:687`.
Its precise Prop at `ReferencePairModelTarget.lean:73-83` includes
`h : (slab Base ∪ H2 ∪ H3 : Set Pt) ≃ₜ slab Base`, preserving the base coordinate, fixing the lower face at height -1, and fixing the zero-profile region. The new `G : actualTwoCell ∪ actualThreeCell ≃ₜ H2 ∪ H3` is strictly short of its domain.

The nearest substantive producer is a **selected local actual lower-block footprint** with a map to `slab Base`, compatible with the SAME realized two- and three-cell maps and their original attaching subsets. It cannot be an arbitrary homeomorphism from the entire original lower sublevel to a Euclidean slab. In source notation, let

- `h = H₂.trans (Mres.trans H₂.symm)`,
- `f₂(q) = Φψ(lower(C₂.cellCopy ⟨.inl p₂,q⟩))`,
- `f₃(q) = Φψ(cell ⟨.inl p₃,q⟩)`,
- `b₂(q) = φ2(Ec₂(Dtwo.sourceEquiv q))`,
- `b₃(q) = φ3(Ec₃(Dthree.sourceEquiv q))`.

A valid lower footprint map must agree pointwise with `b₂,b₃` at every actual attaching point of these SAME `f₂,f₃`, and must identify their intersections with its footprint exactly with `H2 ∩ slab Base` and `H3 ∩ slab Base`. For the first handle it must respect the original `C₂` lower attachment; for the second it must respect the real changed map `h ∘ L⁻¹ ∘ C₃.attaching`, including the portion outside the H2 overlap. Full lower-face, vertical-side and corner compatibility, plus extension/support protection for unrelated cells, remain necessary to transfer the model product relatively.

These are actual missing geometric inputs, not consequences of a quotient universal property. The earlier consumer analysis `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_reference_relative_adjunction_next_spec/REPORT.md:59-71` describes the same lower/vertical/base squares; its old unmoved N5 branch is historical, so the next task must use the current moved telescope rather than import that old success premise. Current author REPORT:123-128 likewise leaves the lower block and cp3 transfer open. This review does not freeze or prove that next target.

## Existing verification evidence

Six final author receipts were checked without rerunning Lean: Target-003, Raw-003, ThreeHandleSource-003, MovedUnion-003, Proof-002, Gate-001. All have exit 0 and zero warning lines; current source bytes equal their archived snapshots and the pinned proof-commit bytes, and recorded log/object/environment digests match. Details are in `EVIDENCE.json`.

Gate:68-71 consumes the actual producer at both the frozen target and expanded raw type. Gate:75-86 also proves the exact previous T1 target by projecting the new result. The all-owned gate checks 71 declarations across six modules, including private/generated declarations, with transitive axioms restricted to `propext`, `Classical.choice`, `Quot.sound`; owned axiom/unsafe/partial/implementedBy declarations are rejected. The producer constant closure has 58,996 entries and records 5 inherited core `implemented_by` metadata items; these are counted, not rejected. This is not a claim that every transitive implementation annotation was removed.

The constant-isotopy calibration in Raw validates the Ψ subinterface only. It is not an exhibited inhabitant of every original Morse/meeting hypothesis and is not counted as one.

No full original theorem completion, numerical module-progress increase, model-contribution percentage, or whole-project acceptance follows from this limited review.
