# Parallel terminal B: the actual proper-homotopy recognition input

The human explicitly authorized separate Codex CLI terminals coordinated by root. The common final objective is the exact topological four-dimensional Poincare theorem in Lean, sorry/new-axiom-free, compiled and validly submitted. It is not yet complete. Your independent part is the proper-homotopy input on the actual punctured manifold, needed by Freedman's original recognition route. Do not spawn agents, terminals, automations or background workers; root manages concurrency.

Project root: /Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182
Only writable source/output directory: research/parallel_codex/proper_recognition/. All other source/reference/config files are read-only. In particular sources/ is synced read-only material; frozen canonical/research and other workers' directories must remain untouched. No global settings changes, commits, pushes or publication. Create your own proof and compile output here. Maintain concise PROGRESS.json and HANDOFF.md with concrete evidence and remaining obligations.

First read the following targeted files:
- research/recognition_reduction/RecognitionReduction.lean and REPORT.md
- research/core_casson_target/ORIGINAL_SPACE_BRIDGE.md
- stable435/formal/Poincare4D/PunctureContractibility.lean, EndNeighborhoods.lean and relevant actual chart/compact-core interfaces
- research/sources/freedman1982.txt, printed p.366 Corollary1.2 and p.435 Theorem10.3, as needed.
Reuse genuine reference-library and Mathlib APIs; inspect them rather than inferring absence from module names. The reference repo is stable435/differential-geometry; the pinned package lives under stable435/formal/.lake/packages/mathlib.

The exact original input is a Hausdorff topological four-manifold M with h:M≃ₕSphere4. The current outer reduction gives the actual puncture P=M\{p}, its charted structure, contractibility, simple connectivity at infinity and cofinal connected complements. It does NOT prove P≃ₜR4. The original puncture also has a local spherical collar near p, potentially stronger than a general contractible open SCI four-manifold.

Attack the actual construction of a proper homotopy equivalence between this P and R4, without assuming its homeomorphism or smoothing. A promising route to assess is a compact contractible core with collared S3 boundary: construct maps and homotopies relative to that boundary, then attach the same infinite collar and verify uniform properness of the entire homotopies. This route is a candidate, not a supplied theorem. Verify the actual compact core/cofibration/relative extension inputs and derive them; if a precise obstruction appears, state it. Do not substitute ordinary contractibility or ordinary HomotopyEquiv for proper homotopy equivalence. Properness must cover the whole compact time interval uniformly.

The key diagnostic from the existing audit: for the proposed W⊂P×[0,1], projection to P is NOT proper, since (x,1−1/n) for x outside the capped ball escapes W while projecting to a singleton. Do not use that naive retraction. Do not use P×R≃R5 to cancel the R factor. Do not add recognition or proper-hEq as a field and claim the target proved.

Define only the minimal reusable proper-homotopy vocabulary genuinely needed, and immediately consume it in this puncture/core construction. The target must remain visible at the top of your work. No unrelated general topology module production. No sorry/admit/new axioms/unsafe. Explicit conditional reductions may document missing geometric inputs, but do not count as discharging them.

Use official toolchains/lean-4.35.0-darwin_aarch64/bin/lean, pinned Mathlib and an environment copied conceptually from the relevant existing verified branch, with all new outputs in your own folder. Compile complete new sources and query every public declaration's axioms before claiming a result. Only propext/Classical.choice/Quot.sound are permitted. Record precise old cache reuse. Root will independently review.

Work on the concrete proof now. At a meaningful proved checkpoint or rigorous obstruction, report in HANDOFF.md and finish this run for synchronization. Do not stop at a plan or keep cycling through global audits.
