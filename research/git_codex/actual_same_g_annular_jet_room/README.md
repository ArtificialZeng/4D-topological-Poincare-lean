# Actual SAME-G annular jet room

Task CX-SAME-G-ANNULAR-JET-ROOM. Read REPORT.md, VERIFICATION.json and the frozen `source/SameGAnnularJetTarget.lean` first.

API: `Poincare4D.ActualSameGAnnularJetRoom.sameGAnnularJetRoomTarget_holds`, imported from `SameGAnnularJetMain`. The same actual old overlap and retained equality `G.jets.free.H=G.H` are inputs; the actual native family, uniform room and full physical formulas are outputs. The generic annular success hypothesis is discharged in Main, not retained as an original-data assumption.

This is a true joint smooth family of whole-product embeddings into the SAME U, fixing the same cap zero section and ending at the actual marked map. It starts at the actual fibre-normal jet, which can send a round disk to an ellipse. No roundness, ambient extension, zero framing, original full-ledger assembly or Poincare completion is claimed.

Verification: `python3 environment/verify_receipts.py` verifies the four final source-bound zero-warning receipts and exact frozen raw. Actual source builds use `python3 environment/build.py ModuleName`, with the inherited finite guards unchanged. No whole-library rebuild is required. Root owns Git handoff/commits and integration. Independent mathematical semantic review remains separately recorded.
