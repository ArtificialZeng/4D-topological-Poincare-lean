# The lead's gate scripts of round 18 (2026-11-25)

Copies of the scripts the lead ran for the acceptance gates of round 18, kept for the record. They were run from the
session's scratch directory (the variable `SP` inside them still names it): to rerun one, set `SP` to this directory.
One script per task, the same script for both models of a pair:

- `gate_A.sh` — task A (H1 assembly): exact and derived types, kernel re-check of the importers of `PlacementGeometry`.
- `gate_B.sh`, `gate_B_recheck.sh`, `prelude_B.lean` — task B (H2 leaf A3).
- `gate_C.sh`, `prelude_C.lean` — task C (H3 model package R5F).
- `gate_D.sh`, `prelude_D.lean` — task D (Row 8 general record).
- `gate_E.sh`, `gates_E.sh`, `prelude_E.lean` — task E (H2 row B1 on R2; the graded clauses that a run claims).
- `gate_F.sh`, `append_F_N.lean`, `append_F_C.lean` — task F (attack of the Row 10 frame R4.5): every finding restated
  by the lead and proved from the worker's constants only.
- `mk_checkpoint_r18.py` — writes the companion files of the checkpoint (`GATES_R18.txt`, `THREADS_R18.txt`, `HEADS.txt`).
