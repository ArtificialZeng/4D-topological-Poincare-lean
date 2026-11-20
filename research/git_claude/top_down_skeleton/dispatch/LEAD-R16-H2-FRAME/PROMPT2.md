# LEAD-R16-H2-FRAME, continuation 2 (time box: 80 minutes) — the lead's decisions on the seven questions; revision R2 of the frame

`COMMON_R16.md` stays binding; same scope (`lead_h2_frame_r16`, prefix `H2F`). Run 1 is accepted (gate AcceptH2FrameR16).
Two independent sets of answers: `claude-q/research/git_codex/lead_h2_design_answers_r16_cx/ANSWERS.md` and
`…/lead_h2_design_answers_r16_agy/ANSWERS.md` (read both). The second claims two leaves of `H2FStatements.lean` are PROVABLY FALSE
as frozen: `B1Target`/`FrameData` (from `faces_disjoint` with the literal inclusions) and `B3aTarget`+`B3bTarget` at `Z.side`.
Decisions of the lead:
Q1 ADOPT: `w.select 0 = 0`; parity at every selected index (`∀ i, w.select i % 2 = i % 2`); odd Q width kept; consecutive pieces
   pinned (`w.finish i = w.first (i+1)`) if and only if a consumer needs it (say which).
Q2 DECIDE BY PROOF: compile the claimed refutation of `B1Target`/`FrameData`. If it compiles, replace the literal inclusions by
   the push-off representatives (collar push-off images, push-off composed with the corner retraction); if it does not, keep the
   closed pre-rounding unions with separate face maps and record why the claim fails.
Q3 ADOPT: the product-collar extension before the handle adjunction (`NativeCut.before` normalised to the `-S.V` product collar);
   compile the claimed refutation of `B3aTarget`+`B3bTarget`; add the level-preservation of `opening.push` only if A3's
   `RoundedInput` supplies horizontal faces — otherwise require smoothness of `push (1, ·)` and let the flow export rescale.
Q4 ADOPT: NO CHANGE to `C2Target`; unit slides stay internal to the proof of C2.
Q5 ADOPT: individual-cell isotopies with the support clauses (support in `Z.carrier \ Z.side`; `B ∩ X ⊆ (B.upper ∩ X.lower) ∪
   (B.side ∩ X.side)`); dual trivial disks stay in D2. Check that these clauses suffice for the H3 flow gluing; if not, say what
   is missing.
Q6 ADOPT the closed-difference convention for the base face of `S³`. The vertex labels of Diagram 10.6 cannot be read from the
   local text (the figure is blank in the OCR); leave them as an explicit parameter `Diagram106Labels` with the incidences that
   the text F:3727–3739 does state, and list what the printed figure must settle. Do not invent labels.
Q7 ADOPT: enlarged pair for C3; `COMPARE` gets the characteristic-cell normalisation (zero maps excluded).
Targets: `H2FStatementsR2.lean` (frozen, official compile, new freeze file) implementing exactly these decisions;
`H2FRefutations.lean` with the compiled refutations of the old leaves that were false (or a note why a claim fails);
`h2Target_of_leaves_R2`; `H2FSanityR2`; audit `H2FAuditR2`; `CHANGES_R2.md` (old → new per declaration) and an updated `WAVE.md`.
