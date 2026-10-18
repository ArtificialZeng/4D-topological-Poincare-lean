# Frozen handoff

Status: AUTHOR FINAL PASS; nonauthor review pending.
Source order: PolygonalCorner only. Namespace: LashofPolygonalCorner.
Source `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/polygonal_corner_straightening/PolygonalCorner.lean`
SHA `e60223aa2a0ca7b25e590d33a28caafcaf5b17eedf788984a43af25d117d7097`.

Main APIs:
- exists_corner_straightening: arbitrary independent u,v → actual B/H,
  both full axis formulas, exact whole ray-union image, selected-B halfspace.
- exists_translated_corner: original z and exact local pair in every set O.
- exists_corner_arc_chart: original a,z,b and exact complete finite arc image.

Formal environment: evidence/environment.json.
Formal prefix: evidence/objects (one actual newly compiled target).
Runner: verify.py; emptyfresh1/all26, all std3/safe/zero diagnostics.
Verification `9c3f2b0496373a013ee1cef344cac0215d7adb0530ea8e60e55d248cfc13cf57`.
Object `61c0e05ac42147b31d42aa693c616defcc1b8f7618d6fa1afbdfd76e1e437f62`.
Source-main bindings: evidence/fresh-source-object-pairs.json and
inherited-source-object-pairs.json; final actual loader actual-loader.json.
Old 4846 native pairs reused read-only, not rebuilt.

Strict tests: nonidentity e0/e1 witness, arbitrary nonzero original finite vertex.
Native ownership includes generated Homeomorph.mk.congr_simp. No names omitted
by namespace filtering. Failed development attempts retained.

Nonauthor reviewer: build this single source into own empty prefix; exclude all
this directory's target objects from fallback. Existing native bank can be
reused with exact actual source/main binding locks. No old proof rebuild needed.

Keep the limits in REPORT/PROOF_NOTES: relative to selected B, not arbitrary
incoming chart; no compact support/corridor, global rays or tubes. Concurrent
DS elementary-shear overlap disclosed; do not count duplicate sequence work.
No author files may be mutated after FINAL_FREEZE.
