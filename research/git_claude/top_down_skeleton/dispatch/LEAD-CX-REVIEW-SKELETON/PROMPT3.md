# LEAD-CX-COLLAR (follow-up from the lead to the author of the threading contract, 2026-11-11)

Your threading contract is committed (`agent/codex-3 9a2fe1edd`) and independently reviewed:
`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_threading/REVIEW.md` (read it completely first; interfaces PASS_WITH_SCOPE, transport PASS, no major or blocking defect). Apply its
documentation corrections in NEW files of the new scope (the frozen files stay byte-identical).
Boundaries (no sandbox, binding): write ONLY inside the scope named below; everything else is read-only; no Git state changes; no installs, config or environment edits, no sub-agents; Lean 4.35.0 through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe), caps 240 s / 8 GiB; no `sorry`/`admit`/new axioms; three strikes per module (three failed official builds or fifteen failed probes, then stop and record). The original theorem stays INCOMPLETE; this package states interfaces and proves only elementary conditional lemmas.
Scope (prepared; your contract's objects are on the path): `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_collar_endpoint`.

Task: the review's bounded task 1, "Freeze the admissible relative-collar endpoint and official elementary consumer":
1. Statement modules (officially compiled, sha256 in `TARGET_FREEZE.sha256`): the exact full-versus-shrunk collar
   statements; the transition-extension / admissibility requirement with its framing meaning
   (`RelativeCollarNormalization`), stated as what a geometric producer must PROVE, never as an assumption of
   arbitrary collar extendability; the common-quotient input record of the review's section (d): the literal handle
   `H`, the actual retained space `X` of one placement `P`, ONE quotient `Y`, maps `qα : H → Y`, `qβ : X → Y`, the
   collar equations `qα x = qβ (P.collar x)`, and relative approximating homeomorphisms agreeing with `qα`, `qβ` on
   the collar images.
2. PROVED, official: `ofCommonQuotient` (from that record: `e := b.trans a.symm` is a `RelativeOpenStandard P`) and
   the normalization adapter (`normalization_iff`, `normalizeByExtension`) that the review compiled in scratch;
   write them yourself in final form.
3. An audit module that THROWS on unsafe constants or nonstandard axioms and prints the proved names; `REPORT.md`
   (what is proved; what remains a named unproved producer) and `HANDOFF.md` (status, hashes, three points for a
   reviewer).
STOP after item 3. Final message: status, exit codes, `HANDOFF.md` path.
