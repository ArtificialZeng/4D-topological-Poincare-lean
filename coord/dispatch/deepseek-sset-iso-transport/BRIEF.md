# DS030 — actual simplicial homotopy equivalence under a chart square

Owner DeepSeek, existing agent/deepseek worktree. DS029 `838f012e` is an immediately usable compiled candidate; no wait for repeated review. DS028 pasting belongs to Codex; do not duplicate it.

## Exact contract (same universe u)

Let A B A' B' : SSet, a : A ≅ A', b : B ≅ B', d : A ⟶ B, d' : A' ⟶ B',
and `hsq : d ≫ b.hom = a.hom ≫ d'`. Given r' : B' ⟶ A',
H0 : SSet.Homotopy (d' ≫ r') (𝟙 A'), H1 : SSet.Homotopy (r' ≫ d') (𝟙 B'),
construct `r := b.hom ≫ r' ≫ a.inv` and actual `SSet.Homotopy (d ≫ r) (𝟙 A)` and
`SSet.Homotopy (r ≫ d) (𝟙 B)`. Package an existence theorem from Nonempty input homotopies.

Do not ask for Kan complexes, new inverse maps, source/target paths, or the desired transferred conclusion.
This is ordinary conjugation of actual interval homotopies. Prove a right-whisker helper if not already in the
named API; use category associativity and iso cancellation. Consumer NOW: Codex has both actual chart isomorphisms
of regular and formal germs, and is proving their differential square; this lemma transports the proved Euclidean
point differential equivalence to arbitrary manifold source points. A proof of this abstract lemma alone is not S2.

## Scope/read/build

Write only `research/git_deepseek/DS-030-sset-iso-transport/`, source `SSetIsoHomotopyTransport.lean`, namespace
`DS030`, own objects/evidence; own handoff/receipt paths. Initial reading only this packet,
Codex `formal_point_comparison/kan_homotopy_join/KanHomotopyJoin.lean` (whiskerLeft), and pinned Mathlib
`Mathlib/AlgebraicTopology/SimplicialSet/Homotopy.lean` plus directly referenced definitions.
Use Codex `formal_point_comparison/manifold_equivalence/environment.json` read-only and prepend your own objects.
No old-library audit/actual-loader census, no copying entire object banks. Compile only new source and print terminal
transitive axioms; record exact SHA/command/exit/result. Official 4.35, permitted standard three axioms.

One ordinary bounded turn, at most six new compile attempts before exact obstruction/handoff; no Goal-limit change,
no duplicate worker, no GUI/model/account/permission changes. Commit code/evidence, then a separate handoff naming
proof SHA. Keep existing background writers disjoint. Ask root in the handoff for exact API problems, do not reread
whole project or declare classical mathematics open.
