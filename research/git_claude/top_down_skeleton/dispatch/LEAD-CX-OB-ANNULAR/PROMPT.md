# LEAD-CX-OB-ANNULAR (follow-up from the lead, 2026-11-11): replace the general majorant shrinking principle by an
# application-specific statement

Your partial result is committed (the scope `lead_handle_majorant_restriction`): the frozen
`majorantOpenRestrictionTarget` is equivalent to `OrdinaryManifoldMSP`, Freedman's Theorem 7.3 in full generality.
Decision of the lead: the project will NOT formalize the general principle now (its known proofs go through a
deformation theorem for homeomorphisms of manifolds). The reduction to Theorem 8.1 uses it for ONE map and ONE open
set. Your new task is to replace that use by a statement about that one situation, proved from what the project's
constructions actually give.

Boundaries as before (no sandbox, binding): write ONLY inside the NEW scope
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_handle_annular_majorant` (prepared, same environment); your
previous scope and everything else read-only; no Git state changes; no `sorry`/`admit`/axioms; three strikes per
module.

What the constructions give (all proved, on your path or readable):
- `idealCompactAssembly_holds`, `idealAmbientRelation_holds`, `idealAmbientLocalization_holds` and the calculus
  `MajorantLocalization` (`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_whole_model_proofs/`): on
  the compact core the composite quotient map is approximable by homeomorphisms RELATIVE to any closed set that
  misses a stage, the disks and the holes (so the approximating homeomorphisms are equal to the quotient map away
  from the nondegenerate elements: this is strong shrinkability by construction, no deformation theorem), and the
  localization to all of `Ambient` with source majorants.
- `annularSaturation_holds` (`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_handle_saturation`): the
  annular domain is saturated.
Step 3 stays an explicit hypothesis wherever those statements carry it.

Deliver, in this order:
1. `SPEC.md`: where exactly `idealTheorem81ReductionTarget`
   (`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model/source/IdealHandleTargets.lean`) and its
   proof plan (`PROOF_DAG.md` there) use `majorantOpenRestrictionTarget`: the map, the open set, the closed set, the
   conclusion needed. Then the replacement: the statement "the restriction of the Ambient quotient to the annular
   domain is approximable with source majorants relative to the needed closed set" in the exact form the
   reduction consumes, and its proof route by re-running the localization on the annular domain (elements may
   accumulate at the frontier of the domain: a locally finite family of supports inside the domain, errors
   controlled by a majorant vanishing at the frontier). Say precisely why no general restriction principle is
   needed, or where the route fails.
2. Frozen statement modules (officially compiled, sha256 in `TARGET_FREEZE.sha256`): `annularMajorantTarget` (the
   replacement) and `idealTheorem81ReductionR2Target` (the reduction with `majorantOpenRestrictionTarget` replaced by
   `annularMajorantTarget`, every other premise unchanged, same conclusion `idealTheorem81Target`).
3. STOP for an independent review of these two statements (project rule: a target change is reviewed). `HANDOFF.md`:
   status, hashes, three points for the reviewer. Do not prove them in this run.
Final message: status, exit codes, `HANDOFF.md` path.
