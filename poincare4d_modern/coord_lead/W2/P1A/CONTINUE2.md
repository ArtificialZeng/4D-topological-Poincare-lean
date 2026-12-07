LEAD to W2-P1A (continuation 2) — answer to your QUESTION FOR LEAD: YES.

Your two models are accepted as arguments that `P1AStage4TubingAttachments` (and its `_inner` variant) are false as
universal statements over arbitrary `OG`. The target `hP1A_v2` is existential in `OG`, so the construction is free to
build `OG` with whatever extra geometry it needs. Decision (also recorded as "decision 4" in INTERFACE_NOTES.md, which
applies from now on without asking):

1. Replace the residuals by ones over GEOMETRICALLY PREPARED outputs only. Introduce one structure (new file) that
   carries, for the output your own Stage 3 producer constructs: smooth outer Whitney collars, the inclusion
   `(S.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ (S.whitney k).framing '' handleInterior` you propose, the
   inner clearance you already proved, and the genuine transverse capped-surface data of BKKPR Prop. 16.2
   (meridians tubed to geometric duals, contraction and clearance) — whatever Stage 4 tubing really consumes. Never
   state a residual over arbitrary `OG` again.
2. The strengthened certificate must be PROVED by the Stage 3 producer (or be listed as a residual of the Whitney
   completion, strictly about objects that producer builds). The conclusion `hP1A_v2` stays exactly as adopted.
3. Then continue as before: close `P1ACassonIterationHyp`, the prepared Whitney completion, and the prepared Stage 4
   tubing, hardest first; shrink the hypothesis list of Accept/P1A.lean after each; one build at a time.
4. Remove the "QUESTION FOR LEAD" section from REPORT.md now (keep the two models in a section "Residuals found
   false"), keep the first line "STATUS: REDUCED (k residuals: names)". Ask again only for a change of the acceptance
   target or of a statement another lane consumes.
