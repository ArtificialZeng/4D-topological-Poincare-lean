# LEAD-R16-AGY-B4B (time box: 90 minutes) — Row 4 leaf B4b: `geometricDualNegligibleTarget`

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding.
Additional rules for the Antigravity CLI: do not use web search, URL reading, browser, image, scheduling, marketplace, plugin or
sub-agent tools; only file reading/writing inside the allowed paths and shell commands. Shell commands must be non-interactive.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row4_b4b_r16_agy` (module prefix `B4A`).
Paired run: another model works on this same brief in the sibling scope `lead_row4_b4b_r16_cx`. Do not read it.

Frozen target (`integration/research/git_claude/lead_row4_design/source/R4DStatements.lean`, l. 141; context l. 98–150):
`def geometricDualNegligibleTarget : Prop := ∀ Q : LevelTree, LowNonterminal Q 2 → ∀ (E : Row3Geometry Q) (M : MovedCores E),
M.Negligible` — Freedman's Lemma 3.1 situation (F:1324–1326): a geometric dual for each moved core makes the union of the moved
cores π₁-negligible (the inclusion of the complement induces an isomorphism of fundamental groups). Consumers:
`lemma31Target`, `R4DAssembly.lean` (l. 230–269), `row4_of_leaves`. Related material: `lead_thm51_rows34/source/R34Row4.lean`
(l. 51–70), the Row 3 packets `lead_thm51_rows34_r2`, the marked van Kampen pushouts and tubular-neighbourhood tools used by the B7
packets (`lead_b7_roof_vankampen_cover`, `lead_b7_actual_restricted_roof_port_pushout`, `lead_b7_topological_graft_paste`), Lemma 4.1
low-spine π₁ theorems (surjectivity and injectivity supplied earlier; find them with `grep -rn "pi1" … | head`).
Targets:
T1 (first 20 minutes). `LANE_STATUS.md`: the exact definitions of `MovedCores`, its `Negligible`, the dual data it carries, and a
    verdict on the frozen statement AS WRITTEN: is it provable for every `M : MovedCores E`, or does the structure admit a
    degenerate `M` for which `Negligible` fails (recent lesson: two universally quantified frozen leaves were refuted by
    degenerate inputs)? Give the argument either way.
T2. If provable: `geometricDualNegligibleTarget_holds`, with NO hypotheses, exact frozen type. Expected route: for each moved core
    a tubular neighbourhood whose boundary meridian is killed in the complement by the punctured dual (the dual meets the core
    once transversally and is otherwise in the complement); van Kampen for complement ∪ tubes; surjectivity from general position
    of loops off a codimension-2 set, injectivity from the meridians being null.
    If NOT provable as written: a compiled refutation `not_geometricDualNegligibleTarget` (or an exact counterargument naming the
    missing field), then the smallest repaired statement `geometricDualNegligibleTargetR2` (frozen in `B4AStatements.lean`) that
    the consumer `lemma31Target`'s proof can still use, the re-proved consumer step, and the proof of the repaired statement.
T3. Throwing audit `B4AAudit` (exact types, closure axioms). If the proof cannot be finished in the box: the compiled reduction
    to named smaller statements (meridian nullity, surjectivity, injectivity), each frozen, with the ones you proved.
Done = T1 and (T2 proved, or refuted-and-repaired with the repaired statement proved or reduced by a compiled theorem), plus T3.
