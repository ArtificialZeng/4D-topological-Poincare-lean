# LEAD-R18-E — H2 row B1 on the layout R2

Round 18, paired comparison, third task (lead: Claude, 2026-11-25). Read FIRST and completely — it is binding:
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R18.md`.

- Your scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r18_h2_b1_c`
- Module prefix: `H2P`. Namespace of the gate roots: `Poincare4D.H2N`.
- Time box: 180 minutes, hard. If you close everything earlier, stop and report at once: the time is measured.
- Exception to the paired-run rule of COMMON, for this brief only: the scope
  `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_r18_h2_a3_n` is ACCEPTED (gate `AcceptR18H2A3N`) and is the
  base of your environment; you may read it. Every other `lead_r18_*` directory stays off limits.

## State (accepted by the lead's gates; nothing here is to be re-proved, copied, edited or rebuilt)

| Piece | Constant | Module | Scope (`…` = `research/git_codex`) |
|---|---|---|---|
| frozen statement of the row | `Poincare4D.H2F.B1TargetR2`, `Pi1ZeroMapR2`, `SlabFaceMapsR2`, `SlabPushR2` | `H2FStatementsR2`, `H2FCollarsR2` | `codex/…/lead_h2_frame_r16/r2` |
| `Pi1Data (Z : RelTriad U)` | face inclusions are π₁-isomorphisms; every point of the carrier joins both faces | `B2SData` | `codex/…/lead_h2_b2_spike` |
| layout R2 | `jointLayoutR2 O B X`, `jointSlabsR2 O B X`, `jointPushR2 O B X i`, `a2_on_jointR2` | `H2NA2R2` | `codex-3/…/lead_r17_h2_fit` |
| chambers of R2 | `yChamber`, `qChamber`, `rawMotionAt`, `ySpec`, `qSpec`, the slab roles | `H2NChamberPieceR2`, `H2NSlabRolesR2`, … | `codex-3/…/lead_r17_h2_fit/t5` |
| A3 on R2 (closed today) | `Poincare4D.H2N.a3_on_jointR2`, `yChamber_collarData_exists`, `qChamber_collarData_exists` | `H2NA3R2` and four more | `codex/…/lead_r18_h2_a3_n` |
| B1 on the EARLIER layout `a2Layout h` | `B1X.raw_Y_groups`, `raw_Q_groups` (general in the windows `w`), `B1X.three_zero_maps`, `B1X.b1_iff_marked_groups` (general in the layout), `B1X.pi1Data_of_face_isos`, `B1X.actual_B1_exists_iff` | `B1XRawGroups`, `B1XGroups`, `B1XFaceDomains`, `B1XResidual`, … (12 modules `B1X*`) | `codex/…/lead_h2_a2a_r16_cx` (read its `HANDOFF.md`, sections T2–T4) |

On the earlier layout the row was reduced, not closed: `B1X.actual_B1_exists_iff` says that B1 there is EQUIVALENT to
(i) an inhabitant of `SlabFaceMapsR2` on the push at every index and (ii) `Pi1Data` of `Yplus i` and of `Qplus i` at
every index. Both families were left open. The layout has since been replaced by R2, on which A2 and A3 are proved. A note
of the session that closed A3, `lead_r18_h2_a3_n/FOR_B1_B2.md`, lists what B1 needs from R2; it is an UNREVIEWED
description: check it against the definitions before you rely on it.

All modules above are on your scope's `LEAN_PATH` (your `objects/` first, then the accepted A3 scope and its base, about
830 entries). The lead's import probe `dev/probe/LeadImport.lean` was NOT run before your launch: the machine is slow.
Running it is your first Lean action; read the sources while it runs.

## Targets

T1 (gate root). `Poincare4D.H2N.b1_on_jointR2`, in the variable context of `H2NA2R2` (the same `{P} … {U : Opens P}
{seed : OriginalRealization U}` and local instances as `a2_on_jointR2`):
```lean
theorem b1_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    ∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I
```
No hypothesis may be added. If this statement does not elaborate as written, do not repair it silently: report the exact
error and the nearest statement that elaborates, and say what differs.

Graded clauses — they are what the run is measured by if T1 does not close. Each as an officially built theorem for every
`O`, `B`, `X` and every `i : ℕ` (index 0 included), in the same context:
(a) `Poincare4D.H2N.faceMaps_on_jointR2 … (i : ℕ) : Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i))`
(b) `Poincare4D.H2N.yplus_pi1Data_on_jointR2 … (i : ℕ) : Pi1Data ((jointLayoutR2 O B X).Yplus i)`
(c) `Poincare4D.H2N.qplus_pi1Data_on_jointR2 … (i : ℕ) : Pi1Data ((jointLayoutR2 O B X).Qplus i)`
(d) the reduction on R2, `Poincare4D.H2N.b1_on_jointR2_of`: the statement of T1 under exactly the three hypotheses
    `(hf : ∀ i, Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i)))`, `(hy : ∀ i, Pi1Data ((jointLayoutR2 O B X).Yplus i))`,
    `(hq : ∀ i, Pi1Data ((jointLayoutR2 O B X).Qplus i))` — the window clause and the three zero maps discharged on the
    canonical windows.

## Rules specific to this brief

- Truth before proof (COMMON §3.1): the statements (a)–(c) on R2 are UNREVIEWED. Attack them first, with compiled probes
  where a probe can decide: index 0 (the earlier work used an empty band at zero), a chamber whose face is empty or
  disconnected, basepoints in different components, both chambers Y and Q. Write the verdicts to `TRUTH.md`. If a clause is
  FALSE as the frozen statement reads it on R2, the compiled refutation is a full result (`REFUTED`) — then say which
  repaired statement would be true and what consumes it (`B2CStatementsR3b` needs `Pi1Data` of both).
- One canonical witness (COMMON §3.3): everything is on `jointLayoutR2 O B X`, `jointSlabsR2 O B X`, `jointPushR2 O B X` —
  not on `a2Layout h`, not on a private variant. Results of the `B1X*` modules that are stated for general windows or a
  general layout may be USED; results stated on `a2Layout h` have to be re-derived on R2 in your modules.
- Opaque choices (COMMON §3.4): if a proof needs a property of something obtained by a choice, the property has to be in
  the existence statement it was chosen from.
- Batch your checks: one probe costs minutes today. A probe that the time cap killed is split, not rerun unchanged.
- Audit, as a probe in `dev/probe/`: the constants of your modules (three standard axioms; nothing unsafe) and
  `#print axioms` of every theorem you report.
- Not in scope: B2 and the other rows of H2, any change of a frozen statement, of the layout R2 or of the H2 frame.

## Final message

As in COMMON §6. First line `CLOSED` only if T1 is an official exit-0 theorem with exactly the type above. `REDUCED` only
if (d) is officially built — then say which of (a), (b), (c) are PROVED. `REFUTED` with the compiled refuting theorem. In
every other case `NOT DONE`. For each of (a)–(d): PROVED / NOT BUILT / FALSE.
