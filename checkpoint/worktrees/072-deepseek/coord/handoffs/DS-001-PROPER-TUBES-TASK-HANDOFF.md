# DS-001-PROPER-TUBES: current consolidated task handoff

Task: `coord/tasks/DS-001-PROPER-TUBES.md` (Lashof 1970, printed pp. 307–309).  Owner: DeepSeek,
branch `agent/deepseek`.  This is the **current** task-level handoff; the older
`DS-001-FINAL-HANDOFF.md` is from the pre-clean-room build (`TubeAssembly.lean`, 547 declarations,
HEAD `e4c73edc`) and is **superseded** by the record below.

## Exactly what is proved now

**Proof commit: `1f1cc671`** (the last commit touching the module).

Module `research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`
(namespace `LashofTubeAssembly`), source SHA256
`d14e663190bbd8806f51db0084d62218e8121c5f16bff2d68320315698e0db3a`, **352 owned declarations**,
receipt `coord/milestones/DS-001-FINAL/20261018T142528Z/` (official Lean 4.35, standard three
axioms, zero diagnostics).  It contains the formal layer the tube producer needs:

* the ray/tube interfaces (`RegularRayChart` with `ray`, `F`, open embedding, proper half-space,
  axis; `tube`), the closed-unit-interval parametrization, and the open-embedding producer from a
  parametrization;
* gluing along the interval (`CoherentOpenStages`, `assemble` — complete: continuous, injective,
  isOpenMap, hence an open embedding), the open/closed partition helpers, relative-collar gluing;
* the proper half-space chart (`ProperHalfSpaceChart`) with the closed-embedding embedding,
  properness, closed range, and openness of the half-space;
* the conditional producer (`RayStraighteningExists` → `RayTubeChartFamily` → p.309 push-off
  consumer), the closedness of the extension spaces, and the five model instances (straight, bent,
  lightlike, non-flat-free, hyperplane-free) establishing non-vacuity;
* transfers (collar inclusion, inter-collars closeness, regular proximity), the disc-invariance
  corollaries, the **whole-range proper-ray producer** and the **total-regularity consumer**
  (both unavailable in any pinned Mathlib), the locally finite image lemma, the family ambient
  transfer, the iterated-stage tool, and the straightening non-vacuity.

## Build and axiom results

Every receipt under `coord/milestones/DS-001-*` records: official formula `lean 4.35.0`, standard
three axioms for **every** owned declaration, the `_unsafe_rec` check, no `sorry`/`admit`/`axiom`/
`unsafe`/`partial`/`implemented_by`.  The final receipt is `DS-001-FINAL/20261018T142528Z`
(352 declarations, `AnchoredTubeGeometry.lean`).

## What remains open (exact)

1. **The general tube producer for an arbitrary original puncture** — the geometric frontier, not
   formalized by me.  The downstream consumer, conditional producer and all formal gluing are
   ready; what is missing is the geometry producing the chart/straightening hypothesis from the
   original topological 4-manifold's puncture.  (`CX-PUNCTURE-RAY-SEED` is in progress on the
   Codex side; no duplicate writer here.)
2. `RayStraighteningExists` for an arbitrary locally flat ray (the open geometric hypothesis);
   small trivial rays and the five models are handled.
3. The global tube family (`global_tube_family_accepted: false` in the DS-007 acceptance) and the
   original Poincaré theorem.

## Recommended next consumer

The accepted DS-007 two-step (`7af09143`, L2) consumes exactly this layer's `RegularRayChart`,
`ambientExtend`, `HalfSpace`, and `ambientExtend_tube`; the finite-n and countable/arbitrary-index
assembly extensions in my branch (`FiniteN.lean`, `LocallyFiniteComposition.lean`,
`CountableAssembly.lean`) are available but **outside the accepted DS-007 scope** and unreviewed.

No acceptance is claimed by this handoff; it is the current-state record for
`DS-001-PROPER-TUBES` so the task's `AWAITING_HANDOFF` can be closed by the integration.
