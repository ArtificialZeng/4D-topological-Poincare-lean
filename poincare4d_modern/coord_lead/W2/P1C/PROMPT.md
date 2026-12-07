# Task W2-P1C — Codex lane — pillar B, item 4: the second layer of discs, off everything and mutually separated

Read `coord_lead/RULES.md` first and follow it exactly. Then read in `coord_lead/W2/INTERFACE_NOTES.md` every entry
marked LEAD (decisions 1–12 are binding; decision 12 creates your lane), A8's dictionary entry (12:36Z), FAB2's entry
(13:56Z) and P1B's entries; then `coord_lead/W2/P1B/REPORT.md`, section "Continuation 2 — V3-to-tower lemma chain"
(items 1–7) and whatever follows it. Use `grep -n` and `sed -n a,bp`; never print a whole large file.

You are a lane of your own under the lead; the owner of the pillar B acceptance is lane P1B. Work until your target is
proved; a plan, a survey or a new packaging layer is not a result. Many hours are expected.

## Where the whole thing stands
The frozen theorem is reduced (machine-checked, `coord_lead/W2/FRONTIER.md`) to a short list of residual Props. Pillar
B's residual is `P1BPreparedGeometricTowerAssemblyV3` (Core/OAIPreparedGeometricTowerAssemblyV3_4D.lean): from the V3
handoff of pillar A (height-2 smooth model gropes `G_W k` with genuine geometric transverse data, fills, caps, collar
charts) build, for every `k`, an admissible OAI `Tower` with `HasLevels Tower.cappingPattern`
(= `[.uncapped, .uncapped, .partiallyCapped, .partiallyCapped]`) whose attaching germ is the prescribed Whitney
boundary, in a controlled neighbourhood; the vendored, verified `OAI…CommonExterior.fill_tower_disk` then gives the
flat disc. The split of the work is in decision 12.

## Your target: item 4
Levels 3 and 4 of the OAI tower are resolved kinky discs. The second layer (level 4) sits on the double-point loops
(the `.second` outlets) of level 3. OAI `Tower.Admissible` demands (A8, precision 3): each child's interior support
is disjoint from ALL of its parent's support INCLUDING the parent's `.first` thimble caps; sibling/cousin interiors
are pairwise disjoint; levels 3–4 avoid levels 1–2. BKKPR Prop. 17.8 (pp. 244–248) only gives second-layer discs
that may meet each other; you must get them separated (or resolved inside the same level) — by the transverse
spheres / geometric duals the V3 handoff retains, by tubing, or by OAI's own
`TerminalDisks.exists_resolved_family` with actual inessential neighbourhoods and disjoint meridian supports
(P1B item 4 lists these routes). Compiled inputs you start from: P1B's `exists_controlled_starFills` and
`exists_secondLayer_controlledFills` (OAIControlledMeridianFills4D.lean: every actual double-point loop fills in the
relative exterior, union with N₀ is ε_T-small), `exists_family_transverse_caps_v3`
(BKKPR17_18FiniteCapPerturbation4D.lean), the parallel-copy factory and the proper parallel meridian disks of P1B's
13:39Z note, the vendored OAI modules under `vendor/oai_smooth_sphere/OAI/DifferentialTopology/Handles/`.
State, in your own file, the exact Prop you will prove — the family of second-layer immersed discs with: boundaries
the given double-point loops with the framing germ OAI asks at a `.second` outlet (rotation 1), interiors disjoint
from the grope bodies, from all first-layer caps and from each other, only transverse self-intersections with exactly
two preimages (so that `ResolvedStage.ImmersionWithDoublePoints.stage` applies), inside the control-small support,
off the protected collars and obstacles — post it as `### W2-P1C — <UTC> — CLAIM: <Prop name>` in INTERFACE_NOTES
BEFORE proving (P1B and FAB2 may object within their next milestone; FAB2's assembly consumes your output, so agree
the exact output statement with FAB2 in the notes), then prove it. If a route fails for a mathematical reason, write
the reason as a compiled obstruction or a precise argument, and take the next route; if the statement itself is
false as typed, RULES §7.

## Rules of the lane
- Write ONLY new files whose names contain `_P1C_`, `Poincare4DModern/Accept/P1C.lean`
  (`theorem Poincare4DModern.Accept.p1c_closed : <your claimed Prop>`, with `#print axioms`), and `coord_lead/W2/P1C/`.
  Never edit another lane's file; import. Requests to other lanes go to INTERFACE_NOTES (append only).
- Builds: modules that import the vendored `OAIBridge`/`OAI` do not build with `lake build`; use the working recipe
  `zsh coord_lead/W2/P1B/build-direct.sh <file>.lean` (read it first; copy it into your own directory if you need a
  variant — do not edit P1B's). Otherwise RULES §4 single-target builds. One build of yours at a time; about 19
  workers share 16 cores: before each build run `ps -axo comm | grep -c -E '/lean$'`; above 10, wait two minutes.
  NEVER `lake clean`, `lake update`, a global `lake build`, or edits of lakefile/manifest.
- No anonymous instances (decision 11): every `instance` has an explicit name containing your module's name.
- Decision 8/9: any new structure you ask someone to inhabit needs a compiled non-vacuity witness (`…_nonvacuous`).
- Keep `coord_lead/W2/P1C/REPORT.md` current (replace, not append), first line `STATUS: REDUCED (k residuals: names)`
  or `STATUS: CLOSED`; a question only the lead can answer goes at its top under "QUESTION FOR LEAD".
- Do not end your turn while your claimed Prop is open, unless a decision of the lead is needed.
