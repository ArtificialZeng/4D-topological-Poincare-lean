# REPORT — LEAD-CL-THM51-R34 (rows 3 and 4 of Theorem 5.1, design)

2026-11-13. Author: Claude, design author under the lead. Status: **DESIGN DELIVERED, AUTHOR-VERIFIED ONLY.**
No independent review has happened. Theorem 5.1, Theorems 4.1–4.4, Lemma 4.2 and the original theorem are NOT proved.

## What exists now

Six modules. Nine official builds, all exit 0, no warning or error in any log. `R34Instances`, `R34Transfer` and
`R34Audit` were built a second time after I added the `DiskFilling` instance; the `-002` receipts are the final ones.

| Module | Lines | Receipt | Role |
|---|---:|---|---|
| `R34Carrier` | 131 | `build/R34Carrier-001.json` | FROZEN. Complement of the corrected low spine; inclusions; stage transport |
| `R34Row3` | 258 | `build/R34Row3-001.json` | FROZEN. Linking circle, distinguished torus, Lemma 4.2 surgery; `Row3Output`; 5 targets |
| `R34Row4` | 165 | `build/R34Row4-001.json` | FROZEN. `InternalTower` and its predicates; relative move; clean collar; 5 targets |
| `R34Instances` | 474 | `build/R34Instances-002.json` | Honest instances on the zero-kink tower |
| `R34Transfer` | 149 | `build/R34Transfer-002.json` | Lemma 4.1 last clause moved to the corrected carrier |
| `R34Audit` | 140 | `build/R34Audit-002.json` | Throwing audit |

## Results that are more than definitions

1. **`secondMeridianFilling`** (`R34Transfer` l. 122). For every tree without terminal vertices and every second-stage
   vertex, the small linking circle to `C₂` bounds a disk in `T₃ − C₁₋₂` on the revision-3 carrier with the accepted
   spines. It is the earlier `lemma41_meridian_filling` transported; the new content is `spine_pullback`: the revision-3 low
   spine is contained in the image of the earlier one, because the accepted cylinder is the reversed retraction track
   (`connecting_track`). It does not prove `secondMeridianNullTarget`, whose hypothesis is weaker (`LowNonterminal T 2`).
2. **`zeroInternal m n`** (`R34Instances` l. 265): a strictly smaller tower inside the zero-kink tower satisfying every field
   of `InternalTower`, including `boundary_meet`; `zeroInternal_proper` shows it is not onto; `zeroInternal_agreement`
   shows `C₁` agrees. The identity map is NOT an `InternalTower` (it violates `boundary_meet`), so the record is not
   trivially inhabited.
3. **`TorusCompression.sphere`** (`R34Row3` l. 201): the surgered sphere of Lemma 4.2 as an actual continuous map,
   defined from torus and cap.

## Honest instances, record by record

| Record | Term | Kind |
|---|---|---|
| `CircleFilling` | `linearFilling`, `linearFillingSix` (one-kink unramified tower; three and six stages) | nondegenerate; noncomputable choice from `secondMeridianFilling` |
| `DiskFilling` | `zeroDiskFilling m` (the cap fills the longitude of `zeroTorus m`) | nondegenerate; the record is generic and no target uses it |
| `TorusCompression` | `zeroCompression m` on `zeroTorus m` in the actual complement `T − C₁` of the zero tower | nondegenerate, but the torus is NOT a distinguished torus (the zero tower has no kink) |
| `Row3Output` | `zeroRow3Output` | DEGENERATE: no second stage, every family empty. For the one-kink tower the blocking fields are `torus`/`torus_eq` (needs `torusOffTarget`), then `compression` and `dualCap` (DAG A4, A6); `filling` is available |
| `InternalTower` | `zeroInternal m n` | nondegenerate in the zero tower. For a one-kink tower every field is open (it is Theorem 4.1) |
| `RelativeCoreMove` | `constantMove` for every tree | trivial move, empty support. A nontrivial term needs DAG B2–B3 |
| `CleanAnnulus`, `CleanCollar` | `zeroCleanCollar` | DEGENERATE: no port. For a one-kink tower blocked by an `InternalTower` (Theorem 4.2) and then by `annulus` |

No term exists for `Negligible`, `Nullity`, `NoLinking`, `IsSmooth` on any instance. `IsSmooth` cannot have one: no
`SmoothStage` exists for any tree. `Negligible` for `zeroInternal` is expected true and is DAG B1.

## Limits of this design (read before relying on it)

- The row-3 targets are pinned to `carriedSpines`; the row-4 targets use the arbitrary `G.spines`. See SPEC §0.1. Unresolved.
- `carriedSpines` duplicates the row-2 wrapper being written elsewhere.
- `torusOffTarget` and `torusMeetsOnceTarget` are unverified statements. If `torusOffTarget` is false, `Row3Output` and
  `row3OutputTarget` are unsatisfiable for towers with second-stage kinks.
- Not represented at all: the dual 3-manifolds and free bases; the algebraic-dual statement; Lemma 3.1; the passage from
  moved cores to a new tower; the chain of `w` reembeddings; the Norman trick and framing formula; the Addendum to
  Theorem 3.2. PROOF_DAG marks these DESIGN-OPEN. Row 4 is therefore a frame (statements 4.1–4.4, the internal-tower
  record, support and collar records), not a proof plan down to leaves.
- `Negligible` adds path-connectedness of `T⁰ − T¹`; `NoLinking` is a free-homotopy form. Both are my readings.
- `CleanAnnulus.clean` is a set-theoretic single point; transversality is absent.

## Audit

`R34Audit` (official, exit 0) throws unless: the three frozen files match `TARGET_FREEZE.sha256`; none of the 396 owned
declarations is an axiom, unsafe, partial or `implemented_by`; the closure of all owned declarations (82,880 constants, walked
through types, bodies, constructors and recursor rules, with a throw on any unknown name) contains exactly `propext`,
`Classical.choice`, `Quot.sound`; the ten targets are `Prop` definitions that no owned declaration mentions in its type; no
other owned name ends in `Target`; the twelve instance terms have their announced types. Probe `017-AuditNeg` shows the same
walk rejecting a `sorry` and an unknown constant. The audit does not check the suppliers' own scopes beyond this closure.

## Counts

Official builds: 9, all exit 0; no failed official build. Probes: 18 runs, 7 exited nonzero: 002, 005, 013, 015 (one each on
four modules), 008 (time-out) and 010 on `R34Instances`, and `004-Scratch1` (a name lookup, not a module). No module
reached a strike limit.
