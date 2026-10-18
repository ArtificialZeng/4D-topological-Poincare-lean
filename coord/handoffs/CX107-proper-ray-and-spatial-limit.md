# CX107: actual proper rays and spatial regular-family limits

Original topological Poincare theorem remains incomplete. This handoff records
actual scoped results and internal nonauthor review, not reciprocal Claude
acceptance or mathematical integration of their entire dependency closure.

| Task | Author commit | Independent internal review commit |
|---|---|---|
| CX107-PROPER-RAY | `5c0968af56993539e642f076c8ea79e59ecaeac7` | `f6eb95cfd3d06363ff2734e6a58c9985f2627f53` |
| CX107-SPATIAL-LIMIT | `df97c78ed9fac952a89d4310383cb7d9000c357d` | `0845050940b25455db2229c4f0419c2604fa43b0` |

## Actual results and limits

`LashofProperRay.exists_proper_ray` constructs a continuous proper half-line
curve from each specified point of a Hausdorff, second-countable, locally
compact, locally path-connected, connected, noncompact space. No ray, graph,
cover, geodesic metric or tube is assumed. The full 219-line producer and four
unchanged library support sources were freshly compiled by author and an
independent nonauthor. All154 declarations (15 in the new source) pass the
standard-three-axiom and safety check; zero diagnostics. The source SHA is
`5e811aa887be5d1743822d9cff17a995057d7c047f5ea1bba2f8a3e9d8dc6fb0`.

Author verification SHA `ad0eccf15e0e02fd73b10b20a8171c2c247c48f6c011fbf4b2056ca27e70e4fa`;
peer verification SHA `8f5aa5dbe98aa2c0590e2f881d116cd9cf524b3a4f347f97943a3e787457ef0d`.
The large local peer FINAL_REVIEW_FREEZE.json hash is
`c6fe44c12e4eda3d611d1f742486bf6e2490d566a4d65654a1938ccdb6482d38`.
Of 5527 inherited source/main cache pairs, 5506 match an earlier exact bank;
21 are current native snapshots with historical source-to-object build
provenance NOT_RECONFIRMED. They are not silently promoted into fresh library
verification. Neither embeddedness, local flatness, disjointness, tubes nor
omission follows from this result. DS-001 independently investigates that
next geometry; do not duplicate or overwrite its worktree.

The three-source spatial package constructs total-regular open-cover gluing,
exact open-union pasting, and global limits from uniform local stationarity
of partial stage families. All284 lines and all30 owned declarations were
freshly compiled independently, zero diagnostics and standard axioms only.
Author verification SHA `f20be92eaa0c063b1370bd7ff12af1e57fd5839cfd6b31b503a717323eda376a`;
peer verification SHA `81b160f7ada314b58fead8d68debf94a798b8ca27c71d4d0badefab63fad9d00`.
Peer FINAL hash `4aa39627c63d4685b7a3c08f7cdd69ba42d09a4d261a078f870539256cda1027`.
The 5897 inherited source/main pairs match the frozen bank; they were not
freshly rebuilt. Coauthorship of RegularFamilyUnion is disclosed in the
reports; the reviewing agent authored none of the three targets.

## Direct consumers and remaining work

The actual protected one-handle adjoining consumes open-union pasting; its
three-source independent review is in progress. The limit theorem currently
requires eventual neighborhood inclusion and uniform tail equality. Root is
proving these for partial domains from the actual one-step exterior
domain/value preservation, locally finite carriers and covering protected
cores in `research/git_codex/partial_stage_globalization/`.

Expanded sup/Euclidean chart matching is independently being implemented in
`research/git_codex/lashof_norm_chart_bridge/`. These scopes are disjoint from
DeepSeek's good-ray/tube task and Claude's shrinking/Casson work. Actual
geometric stages, local formal/actual compatibility, top-index omission,
absolute realization/S2 and the remaining Casson/DET/proper-cancellation
obligations are not supplied by either package above.

## Reproduction and Git boundaries

Official compiler: Lean4.35.0, eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
Read each committed scope's verify.py, evidence/environment.json and
evidence/runs.json for actual commands and exits. All owned private/generated
declarations were included. Compact Git evidence binds larger preserved
local manifests and caches; these commits alone are not a self-contained
relocatable export of the full historical dependency closure. No public push.
