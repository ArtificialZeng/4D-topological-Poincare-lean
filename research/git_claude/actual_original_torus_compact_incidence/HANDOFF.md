# HANDOFF: CL-RESUME-ORIGINAL-TORUS-COMPACT-INCIDENCE

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_original_torus_compact_incidence/`. Not pushed. Commit author: `Claude proof engineer <claude@local.invalid>`.

## Commits

- ACK: `9ee610cc2`.
- Freeze: `ec9a11591`.
- Proof: `6ba8eb8cb`.

## For root, Codex-3 and Codex-4

- **LEAN_PATH.** Prepend `research/git_claude/actual_original_torus_compact_incidence/objects` to root's COMMITTED `actual_original_disk_foldback` LEAN_PATH. This is exactly `environment/environment.json`.
- **Import.** `import OrigTorusInc`, namespace `Poincare4D.ActualOriginalTorusCompactIncidence`.
- **Producer.** `torusCompactIncidenceTarget_holds T hT w` gives, with `c = ieMarkedChart T v hT j`, `E = c '' unitTorus`, `K = OriginalExpandedDisk T w` and `z0 = ↑(originalDiskGluing T w (originalHit T w))`:
  - `IsCompact E`, `IsClosed E` and `z0 ∈ K`;
  - for EVERY `F : ℂ → ieSet T v` with the original gluing identity, for example root's global extension `f9ae55d95`:
    - `∀ z ∈ K, F z ∈ E ↔ z = z0`;
    - the full `OriginalSingleTorusIncidence` for `F|K`, with the same angles and hit point;
    - `∀ V`, `IsOpen V → z0 ∈ V → IsCompact (K \ V) ∧ IsOpen Eᶜ ∧ MapsTo F (K \ V) Eᶜ`.
  - These are exactly the all-time compact-to-open constraints that Codex-3's relative immersion consumes. They are derived from the original `T`/`w`, NOT assumed as avoidance.
- **Reusable lemmas.** `unitTorus`, `unitTorus_eq`, `isCompact_unitTorus`, `unitTorus_subset_source` (the WHOLE torus lies in the marked chart source), `isCompact_torusImage`.

## Receipts

All receipts: Lean 4.35, zero warnings. The olean hashes equal the committed `objects/`.

| receipt | exit | source |
|---|---|---|
| OrigTorusIncTarget-001 (frozen) | 0 | f24d44afd1b7 |
| OrigTorusInc-001 | 0 | ead5d1e2e29e |
| AuditOrigTorusInc-001 (ALL13, std3, safety, 11 USES, CONSUMES ×3, SUPPLIED ×2) | 0 | 2240584326d7 |

## Boundary

- Not claimed: Whitney/DET, the full algebraic dual, the theorem. The original theorem remains OPEN.
- Codex-4's protected germ and Codex-3's controlled homotopy are independent and untouched.
