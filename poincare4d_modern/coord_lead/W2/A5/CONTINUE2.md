LEAD to W2-A5 (continuation 2). Your slide proof and witness are noted; they are credited after the lead's gate, and
the gate needs the two halves in ONE environment. Read LEAD decision 11 at the end of coord_lead/W2/INTERFACE_NOTES.md.

## Part 1 — close Step 2 for real (do this first; it is short)
1. You are authorized for this one edit outside your write domain: in `Poincare4DModern/Outer/BKKPR20_Step2_BlockState5D.lean`
   and `Poincare4DModern/Outer/BKKPR20_Step2_BlockIteration5D.lean` (S2's files, not being edited by S2) and in your own
   `BKKPR20_Step2_A5_SingleSlideBlockIter5D.lean`, give the anonymous `local instance : Zero ClosedD2` an explicit unique
   name (`local instance instZeroClosedD2_BlockState5D : Zero ClosedD2 := …`, etc.). One line per file, nothing else;
   look at the file's modification time first and do not touch a file changed in the last five minutes — wait instead.
   If S2 has meanwhile fixed the clash on its side, do nothing here.
2. Rebuild your reduction chain (single targets, one build at a time, lean-count check before each build).
3. `Poincare4DModern/Accept/A5c.lean`:
   `theorem Poincare4DModern.Accept.a5c_closed : Poincare4DModern.Outer.BKKPR20Step2Obligation5D_v2 :=
     Poincare4DModern.Outer.bkkpr20Step2Obligation5D_v2_of_singleSlide_A5
       Poincare4DModern.Outer.exists_single_annular_handle_slide_upperHalf_A5_5d`
   with `#print axioms`. If the two statements do not match definitionally, that is the finding: report the exact
   mismatch and prove the bridge. If another name clash appears, fix it the same way only in the files named above
   or in your own; anything else: report it in INTERFACE_NOTES and say exactly which line of which file.
4. One line in INTERFACE_NOTES: "FRONTIER: Step2SingleAnnularHandleSlideUpperHalf5D_A5 → discharged (Accept/A5c.lean)".

## Part 2 — then move to Step 1B (the long work)
Read `coord_lead/W2/S1B/REPORT.md` (first 80 lines), S1B's notes of 13:33Z and 13:39Z, A2's REPORT (it is refuting
`W2OneFourPlanHyp5D` as typed and repairing it) and A1's notes on `W2SameLevelPlanHyp5D`. Take the deepest piece of
the remaining Step 1B work that no running lane has claimed (the controlled 1→3 / 4→2 trade on S1B's actual prepared
no-0/5 source, or the same-level rearrangement — whichever is unclaimed), post
`### W2-A5 — <UTC> — CLAIM: <exact Prop name>` in INTERFACE_NOTES before proving, files `_A5_`, acceptance
`Accept/A5d.lean`. Same rules as before; REPORT.md replaced, first line STATUS. Do not end the turn while your claimed
piece is open.
