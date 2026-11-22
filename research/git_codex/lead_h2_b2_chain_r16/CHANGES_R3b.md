# B2 R3b changes

The active dispatch uses the standalone [statements](r3b_reviewed/source/B2CStatementsR3b.lean)
and [digest](r3b_reviewed/STATEMENT_FREEZE_R3b.sha256). The prior R3 and R3b
statement files are retained for existing compiled imports and historical receipts.

| Declaration | R3 | R3b |
| --- | --- | --- |
| Geometric input and state | `AdmissibleInputR3` and `AdmissibleState` | Reused verbatim |
| Strip field agreement | `B2CStripBand.fixed` on the whole open fixed set | `B2CActiveStripBand.fixed` on `closure D.N ∩ Z.carrier` at heights in the closed working window |
| Strip window and rate defect | Strict margins inside the middle band, with the closed non-unit defect in the room | Same margins and defect condition |
| Trajectory cutoff | `B2CBandCutoff` with whole-collar alignment | `B2CBandCutoffR3b` with active-window alignment |
| Cancellation | `B2S7R3` consumes the whole-collar strip and `OneCrossing` | `B2S7R3b` consumes the active-window strip and `OneCrossing` |
| Assembly | `b2R3_of_leaves` | `b2R3b_of_leaves`, with the new cancellation leaf threaded through B2S3, B2S6 and B2S8 |

The state still agrees with the reference field on all of `D.N`. Active-window
agreement applies to the *strip* field. B2S1, B2S2, B2S4, B2S5 and the final
output retain their mathematical content. The reviewed R3b file declares its
collar, state and strip interfaces directly and imports only B2CStatementsR2.
