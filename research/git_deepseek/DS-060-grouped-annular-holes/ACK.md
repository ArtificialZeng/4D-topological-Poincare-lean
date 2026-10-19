# DS-060 ACK

Task: `coord/dispatch/deepseek-grouped-annular-holes/` (integration `d1bf67df`), exclusive source
`research/git_deepseek/DS-060-grouped-annular-holes/GroupedAnnularHoles.lean`, namespace
`DS060GroupedAnnularHolesContract`.  Owner: existing DeepSeek Desktop / `agent/deepseek`.

One continuous bounded goal with two consecutive checkpoints:
1. `GroupedFamilyCheckpoint` — the genuine layer index `n` with finitely many chart batches
   `Fin (k n)` per layer is preserved (no flattening, no change of `K n`): at every `(n,j)` the actual
   `BufferedShellData`/`OriginalHoleFamily` and their normalized charts are kept, lexicographic
   prior-batch avoidance `Placement` is used, and source2, compact2, all-batch pairwise separation,
   local finiteness (via `LashofTubeAssembly.locallyFinite_of_avoids_exhaustion` on the finite union at
   each genuine layer plus finite-fiber transport, empty batches allowed), finite prefixes, and the
   exact unions of the same closed unit holes are derived.  No separation or local-finiteness
   assumption is added.
2. `GroupedPunctureConsumerCheckpoint` — consuming checkpoint 1 and
   `exists_original_puncture_regular_family_of_whole_old_stages` (Codex `0567ce5c`) with the exact
   finite prefix selector and identities, delivering the original-puncture push-off, regular family and
   evaluation formula; the real infinite `D`/`f`/`H`, their whole-old agreements and stage coverage stay
   explicit inputs.

No reconstruction of the finite/infinite stage producer (Codex owns it), no edit of DS059 or other
authors' files, no reinstall/new CLI, no app/security/account change.  DS058 `86b12a11`, the finite
producer `866bb0fb`, one-step `e1aa0b2b` and the original push-off `2da3633f` remain the geometric
producers.  Checkpoints are compiled and committed one after the other without waiting for review.
