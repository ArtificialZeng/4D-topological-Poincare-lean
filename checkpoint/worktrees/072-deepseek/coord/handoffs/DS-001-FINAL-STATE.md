# Final formal state of the DeepSeek lanes (integrity recheck)

Date 2026-10-18.  Author-side recheck (not an acceptance claim).

| scope | file(s) | declarations | status | receipt |
|---|---|---|---|---|
| DS-001 normal-tube layer | `AnchoredTubeGeometry.lean` | **352** | `AUTHOR_KERNEL_PASS_PENDING_PEER`, standard three axioms | `coord/milestones/DS-001-FINAL/20261018T142528Z/` |
| DS-005 (accepted L2) | `Assembly.lean`, `Calibration.lean`, `DS005.lean`, `Concrete.lean`, `TubeBridge.lean`, `ModelEquiv.lean` | 26 in the combined body | **L2 accepted** (integration task text; peer `11aa9a15`, integration fresh4/all40) | `DS-005-ACCEPT-READY/20261018T141451Z`, `DS-005-*` |
| DS-006 | `Growth.lean`, `Nonvac.lean`, `Twostep.lean`, `Stages.lean` | **27** | `AUTHOR_KERNEL_PASS_PENDING_PEER`, standard three axioms | `coord/milestones/DS-006-FULL/20261018T142449Z/` |

Independent reviews filed (all PASS): DS-003 corridors, Codex corner geometry, CL-003-MOVETOOLS
(merged), CL-003-UNCLASP (merged), CL-003-CONTRACT (verified), CL-003-STAGEWISE (peer-reviewed),
CX contractible core, CL-003-RELUNCLASP, CL-003-RELSTAGES.  Plus independent checks of Codex's
Newman build (sources byte-verbatim; `relative_newman_at` axioms exactly the standard three).

The DS-006 countable limit, the initial arbitrary-manifold tube, the general
`RayStraighteningExists`, Freedman §§7–9 / DET and the original topological Poincaré theorem
remain open.  Nothing here is a new acceptance claim.
