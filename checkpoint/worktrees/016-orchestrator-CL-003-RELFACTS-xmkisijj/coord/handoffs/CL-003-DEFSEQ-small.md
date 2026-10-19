# CL-003-DEFSEQ handoff — "components of ⋂ T_i" ⇒ the quantitative defining-sequence hypothesis

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18.

| item | value |
|---|---|
| proof commit (candidate) | `82adfe5445e8c5b2edac563f7bdbb065f2a6bf43` |
| base | `4a33e95ec5b0cdcd42d18c3aa67963b11a01e437` |
| contract | `coord/tasks/CL-003-DEFSEQ.md` (in the proof commit) |
| inbox envelope | `coord/orchestrator/inbox/CL-003-DEFSEQ.json` (`proof_submission`, dependencies `["CL-003-RELNULL"]`) |
| new source | `research/git_claude/shrinking/DefiningSequenceCompact.lean` sha256 `24d34756d665b1487073c4bc2b8d698b52cc2f03645c85c78233496b3a82553e` |
| unchanged dependencies listed for the gate | `BingShrinking.lean`, `RelativeBing.lean`, `DefiningSequence.lean` |
| audit module | `coord/milestones/CL-003-DEFSEQ/20261018T075358Z/AllOwned.lean` sha256 `eb805f1f8d5ca0ea443698b05e9f386932546985a5513b04f25d605144bcf728` |

## Verification (author gate, not peer acceptance)

`python3 tools/lean_check.py --task CL-003-DEFSEQ` on the four files in dependency order →
`AUTHOR_KERNEL_PASS_PENDING_PEER`, 53 owned declarations, all on subsets of `[propext, Classical.choice, Quot.sound]`,
no `sorry`, zero diagnostics, Lean 4.35.0, pinned read-only caches. Status: **author_verified only**.

## What is proved (namespace `Poincare4D.BingShrinking`)

- `isClosed_sameComponent`: in a compact Hausdorff space the relation "`p.2` lies in the connected component of `p.1`"
  is closed (components are intersections of clopen sets, `connectedComponent_eq_iInter_isClopen`).
- `isClosed_sameComponentIn`: the same for the components of a closed subset `K` (image of the closed relation on the
  compact subtype `K` under the closed map `Subtype.val × Subtype.val`).
- `small_of_nested`: nested closed `T i` in a compact metric space with component-intersections inside fibres of a
  continuous `π` ⇒ the `π`-images of the components of `T i` are uniformly `< ε` for `i` large (sequence argument).
- `definingSequenceData_of_nested`: packages this into `DefiningSequenceData π T` (CL-003-RELNULL), so that
  `nearHomeomorphism_of_definingSequence` applies to any nested closed defining sequence once the geometric
  shrinking input `ShrinksInside` is supplied.

## Faithfulness notes

- This is the standard unstated step behind Freedman's "Now the BSC applies" (p. 424). Connectedness of the nested
  intersections is not needed: the hypothesis `hfib` is stated directly for `⋂ᵢ connectedComponentIn (T i) x`.
- The geometric input (solid tori shrink inside solid tori; "homotopy implies isotopy for 1-complexes in 4-manifolds")
  is **not** proved; Theorem 7.4 and its Addenda remain open modulo that input.

## Next

§8 statement layer against the D6 interface; the solid-torus shrinking input belongs to the Casson-handle geometry
(Codex D5/D6 lane) and is not claimed by Desktop.
