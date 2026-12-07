# Wave 2 — common rules for every worker (lead: Claude, 2026-12-05)

You are a proof engineer in the Lean 4.35.0 formalization of Freedman's 4D **topological** Poincaré theorem.
The lead (Claude) sets direction and acceptance conditions and checks results by machine. The lead writes no Lean.
You write the Lean. Your task file is `coord_lead/W2/<TASK>/PROMPT.md`. Work until your acceptance condition is met
or you have a compiled, precisely stated reduction. Do not stop at a plan, a survey or a partial sketch.

## Where things are
- Project: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern`
  (Lake library `Poincare4DModern`, 251 files, about 558k lines). Blueprint `BLUEPRINT.md`; state at takeover
  `docs/CHECKPOINT_20261203.md`; three audits `docs/CLAUDE_OPUS_AUDIT*.md` (open blocker IDs N1–N11, O1, B3′, B6, F1 …).
- The whole remaining theorem is four obligations plus one wiring step:
  `Final/MasterReduction.lean : poincare_4d_topological_of_active_BKKPR20_pipeline (hDET) (hStep1B) (hStep2) (hStep3)`,
  with the obligations defined in `Outer/BKKPR20_ActiveEndToEndBridge5D.lean` and
  `Core/TwoScaleDETInterface4D.lean` (`TwoScaleGenuineSmoothCInfDETStatement`).
- Vendored OpenAI library (Apache 2.0, built, three standard axioms): `vendor/oai_smooth_sphere` (libs `OAI`, `OAIBridge`).
  Key facts: `OAI.DifferentialTopology.Handles.CommonExterior.fill_tower_disk : TowerDiskFilling` (a flat disc, given by an
  ambient homeomorphism of ℂ², inside any open `U ⊆ ℂ²` containing an admissible 4-level tower);
  `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy` needs a COMPACT globally smooth manifold, so it does
  not give the topological case by itself. `OAI/DifferentialTopology/Handles/*` has compact handle-move machinery
  (`HandleSlidePrinciple`, `FingerMovePrinciple`, `WhitneyMovePrinciple`) that may be reused locally.
- Books (read locally only, never copy text into files): `../sources/*.pdf`; extracted text
  `~/.gemini/antigravity/brain/ef53960b-c54e-4b81-84d8-1f3756a7ec86/scratch/refs_txt/*.txt`
  (BKKPR *The Disc Embedding Theorem*, Freedman–Quinn 2013, Meier–Orson–Ray, Powell–Ray–Teichner).

## Hard rules
1. No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque` tricks, no `set_option` that weakens
   checking. Only the axioms `propext`, `Classical.choice`, `Quot.sound` may appear in `#print axioms`.
2. FROZEN files — never edit (the lead compares SHA-256):
   - `Poincare4DModern/Outer/BKKPR20_ActiveEndToEndBridge5D.lean` `b4fb7e00045a4703…`
   - `Poincare4DModern/Core/TwoScaleDETInterface4D.lean` `20ad427b27293a89…`
   - `Poincare4DModern/Core/TwoScaleProp16Interface4D.lean` `6d095d9cd33a939e…`
   - `Poincare4DModern/Final/MasterReduction.lean` `d3df933bac64d736…`
   - everything under `vendor/oai_smooth_sphere/OAI/` and `../sources/`.
3. Write domain: only the paths your PROMPT lists. Prefer NEW files. An existing file that already has a compiled object
   and is imported from outside your lane may be edited only if your PROMPT allows it; otherwise add a new file.
   Never rename or delete existing declarations.
4. Builds: from the project directory,
   `PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.<Module>`
   (single targets only). NEVER `lake clean`, `lake update`, a global `lake build`, or edits of `lakefile.toml` /
   `lake-manifest.json`. At most ONE lean/lake build of yours at a time (six workers share 16 cores). Do not add your
   module to the root file `Poincare4DModern.lean`. zsh has no `timeout` command.
5. No git commands that change anything (the lead snapshots the tree). No network pushes. Do not touch processes you did
   not start. Do not read credential stores. Never write secrets anywhere.
6. Honesty: a module header may only name declarations that exist and compile. A theorem with hypotheses is a reduction,
   not a closure — say so. Never call something "unconditional" if it has a mathematical hypothesis.
7. If you conclude that a frozen statement is FALSE or unprovable as typed: prove it (a compiled counterexample, or a
   precise mathematical argument with page references), then give a repaired statement under a NEW name in a NEW file
   together with a compiled proof that the repaired statement still feeds the consumer (state exactly which consumer
   theorem you re-proved). The lead decides on adoption. Do not silently weaken anything.

## Acceptance (what the lead checks by machine)
- CLOSED: the file `Poincare4DModern/Accept/<TASK>.lean` exists, compiles with the single-target build above, and
  contains only: imports, one theorem with the exact name and exact statement given in your PROMPT, proved by your
  result, and `#print axioms <that theorem>`, whose output lists only the three standard axioms. The lead also walks the
  loaded environment for `sorryAx`/extra axioms and compares the frozen hashes.
- REDUCED: the same file proves the PROMPT's statement from explicitly listed residual hypotheses (as theorem
  arguments, each a named `def … : Prop` in your files), every residual is strictly smaller than the obligation, and you
  give for each residual the reason it is true and what is missing. Credit is given for the part proved, not for the plan.
- Always write `coord_lead/W2/<TASK>/REPORT.md` before you finish: status (CLOSED / REDUCED / BLOCKED), new theorems
  with full statements, residual hypotheses, the exact `#print axioms` output, files touched, build commands and results,
  anything you found false. If another lane must know something (an interface change), append it to
  `coord_lead/W2/INTERFACE_NOTES.md` as well; read that file at start and before finishing.
