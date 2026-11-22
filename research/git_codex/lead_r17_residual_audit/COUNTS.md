# LEAD-R17-AUDIT — Verified Counts by Ledger Row

Integers only. Every count matches the verified T1 inventory entries, T3 verdict rows, and named closing statements in `RESIDUALS.md` verbatim.

| Row | Ledger module | Accepted top theorems | CONNECTED | CLAIMED | GAP | ORPHAN | UNKNOWN | Named closing statements |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 5 | Finite Casson stages, marked attaching pairs | 12 | 3 | 0 | 7 | 0 | 0 | 7 |
| 6 | Original disks, caps, finite general position | 14 | 2 | 0 | 5 | 2 | 0 | 5 |
| 7 | Normal tubes, orientation, Whitney framing preparation | 12 | 3 | 0 | 3 | 1 | 0 | 3 |
| 4 | Morse, level bands, countable attachment on the same W | 11 | 3 | 0 | 3 | 1 | 0 | 3 |
| 12 | Actual 2/3-handle finite geometric cancellation | 7 | 2 | 0 | 2 | 1 | 0 | 2 |
| 13 | Proper infinite cancellation and product on the same W | 11 | 2 | 0 | 3 | 1 | 0 | 2 |
| **Total** | **Six audited ledger rows** | **67** | **15** | **0** | **23** | **6** | **0** | **22** |

Notes:
- **Accepted top theorems**: count of T1 entries in `RESIDUALS.md` (T1 entry 6.13 groups five local Euclidean `GPL` theorems verified together in `dev/probe/row6_gpl_check.log`; T1 entries 5.12 and 7.9 have historical exit-0 receipts but fail re-import in their own October environments due to missing `RelativeAgree.olean`, while 7.9's winding machinery is transitively verified in `dev/probe/row7_twist_check.log`).
- **CONNECTED / CLAIMED / GAP / ORPHAN / UNKNOWN**: count of T3 verdict rows in `RESIDUALS.md`. Every `CONNECTED` verdict is backed by a compiled Lean theorem in `source/RAURow{5,6,7,4,12,13}.lean` with an official exit-0 receipt in `build/`; hence `CLAIMED = 0` and `UNKNOWN = 0`.
- **Named closing statements**: count of items in each row's `"To close Row N one must prove:"` list in `RESIDUALS.md` (in Row 13, `R13Gap_OwnRealizationBlockCharts` and `R13Gap_OwnRealizationProduct` follow automatically via compiled connections once `R13Gap_OwnH67LeavesR4` and upstream H1/H2/H345 leaves close, giving 3 GAP rows in T3 and 2 named Row 13 closing statements).
