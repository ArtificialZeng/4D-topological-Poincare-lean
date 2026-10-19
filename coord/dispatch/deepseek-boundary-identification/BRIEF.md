# DS039 — actual original boundary double-face compatibility

ONE new obligation, fresh context. Old Desktop DS036 formally handed off; DS036–038 are completed/repaired elsewhere. Do not resume them. Worktree /Users/zeng/Lean4D-worktrees/deepseek-4 branch agent/deepseek-4. ONLY edit research/git_deepseek/DS-039-boundary-identification/. No other math edits, agents, GUI or goals.

FIRST tool action run:
```sh
python3 /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-039-boundary-identification/compile.py /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-039-boundary-identification/BoundaryIdentification.lean BoundaryIdentification
```

The source already contains THREE correct identity proofs supplied by Codex. All three produced standard-three axioms on root's actual smoke002. Credit those to Codex; do not redo them. ONE exact fourth theorem has `skip`: `LashofBoundaryIdentification.original_boundary_faces_compatible`. It extracts true double-face compatibility from arbitrary ORIGINAL simplicial boundary f, no new premises. Source full signature has been typechecked; only that proof is unfinished. You may add local helpers, imports, binder names; preserve original statement and all hypotheses.

Bounded source/API route:
1. /Users/zeng/Lean4D-worktrees/codex/research/git_codex/germ_simplicial/RestrictionFibration.lean lines24–43 `compatible_face_germs` is exactly analogous horn version. m=0: `let : IsEmpty (LashofHornFaceCoordinates.DoubleFace 0) := ⟨fun z => by have h := z.property.2; simp at h⟩; exact Subsingleton.elim _ _`.
2. m=succ: change geometric reparams to `(regular M Q K).δ ...`; rewrite twice by `← SSet.stdSimplex.yonedaEquiv_δ_comp`. Prove ordinary categorical equality of two double-face composites into boundary then f. Boundary inclusion is mono; cancel it to reduce to standard simplex coface identity. Original f is arbitrary, so no extra compatibility fields are needed.
3. Actual Mathlib sources in /Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/.lake/packages/mathlib/Mathlib/AlgebraicTopology/SimplicialSet/{Boundary,StdSimplex}.lean and Mathlib/AlgebraicTopology/SimplexCategory/Basic.lean as needed. Read at most two narrow API ranges between actual compile attempts. Avoid broad Functor/category investigation.

Consumer: Codex is assembling strict original regular disk→point boundary RLP in strict_disk_point_rlp. Existing actual compression needs precisely this compatibility and the first3 identities. This task does not prove full S2/smoothing/Poincare. Mathematical source is simplicial face identities in Lashof regular-germ comparison construction, not a new geometric theorem.

Actual official435 compiler/environment already prepared; do not rebuild inherited banks. Build after first substantive edit. Budget1200seconds/40model steps/60000outputtokens/12meaningfulcompiler calls, no automatic retry. Do not stop after only describing a proof. On success final source has no sorry/admit/skip, all four terminal axioms std3. Write HANDOFF.md with exact result, sources and numbered build receipts. Host will commit exact task scope after process exits; no need to expand common Git metadata permissions. On failure preserve exact source and diagnostic. No account/provider/billing or global permission change.
