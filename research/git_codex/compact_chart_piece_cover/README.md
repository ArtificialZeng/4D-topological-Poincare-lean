# Actual finite compact chart-piece cover

Three proved terminals in namespace LashofCompactChartPieces. The final
exists_annular_chart_pieces constructs a finite Fin k list of actual inverse
atlas charts and compact coordinate pieces covering K(n+2), all lying in
interior K(n+3). No chart covering premise is assumed.

Proof uses the actual chart source, compact coordinate neighborhoods from
Mathlib exists_compact_subset, and the finite subcover theorem. Partial charts
are only used continuously/injectively on their source. No manifold smoothness
is assumed. This supplies the chart list for finite iteration of the actual
DS058/DS059 annular extension before advancing the exhaustion index.

Official Lean 4.35.0: final compile exit0, zero warnings, three public axiom
queries use propext/Classical.choice/Quot.sound only. The final receipt/source
snapshot is retained in evidence. Earlier failed/linter-warning attempts are
preserved, not counted as the successful gate. Only this scope was built.

This is a cover producer, not the recursive representative/holes sequence,
global smoothing, DET or the original Poincare theorem.
