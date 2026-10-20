# Ambient two-sided feet ready for root handoff

Task: CX-ACTUAL-WHOLE-HALFHANDLE-AMBIENT-FEET.
Status: author compiled; ONE all-owned STD3/safety audit passed; no independent acceptance or parent-completion claim.

Import `ActualWholeHalfhandleAmbientFeet` with this folder's `objects` first in LEAN_PATH. Namespace `Poincare4D.ActualWholeHalfhandleAmbientFeet`; APIs `Bottom.exists_ambient_foot S hd0 hd1 c hc` and `Top.exists_ambient_foot S hd0 hd1 c hc`.

For ANY existing S, the SAME S.chart now has uniform source and exact actual retained halfspace on real |t−c|≤η, over the entire old normal disk and all inward clocks, including roof/lateral labels. η>0<1/4 is constructed internally. Initial foot: retained iff t≤0; terminal foot: retained iff 1≤t. No new chart/germ/retention/derivative certificate is assumed.

Six math modules and terminal -002 pass official Lean 4.35 warning-free. ONE Audit-001 checks all 20 owned declarations, including two generated, with only the standard three axioms and safety restrictions. Failed receipts are preserved; dependencies were not rebuilt.

Exact root-staging file list: `host-files.txt`. Hash/command/log bindings: `source-manifest.json`, `successful-receipts.json`, `PROVENANCE.json`. Root owns Git/Engine and may pin the actual full SHA on commit. Rounding/exchange/global π₀/DET/product are not claimed.
