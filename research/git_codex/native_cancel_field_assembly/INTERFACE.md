Import NativeCancelFieldAssembly from objects/. Namespace: Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssembly.

Build Parameters D F hp hq using only raw fields middle, epsilon, tau, e1, hg, hkp, hepsilon, hchart, hgap, h4delta, htau, htau2, he1 (exact Lean unicode names are in source). No S property is a field. The original q-index and sign/regular-domain/nu/width data live in middle.

For k : Parameters D F hp hq:

- k.field is the actual same V+pPush+qPush+localizedMiddle.
- k.pullback_field_p hy / k.pullback_field_q hy use hy : morseNorm 5 y < D.rm p hp / q hq.
- k.pullback_field_p_of_sq_lt hy / q_of_sq_lt hy use morseNorm 5 y^2 < 3*k.epsilon.
- k.pChartZ and k.qChartZ are literal mfderiv fiveModel Euclidean chart.symm (chart y) (nativeTransverseField F hq middle.c2 middle.nu (chart y)).
- k.contMDiff_field, k.field_eq_old_of_notMem, k.field_eq_old_on_ends, k.carrier_interior, k.support_modification_subset, k.tsupport_modification_subset and k.support_field_subset use no hslab.
- k.isCompact_carrier hslab / k.isCompact_tsupport_field hslab require only IsCompact(g^-1 Icc (middle.c1-middle.eta/2) (middle.c2+middle.eta/2)).

All exact exported types, including the raw record constructor and full pullback formulas, are in ExportedTypes.txt. The q formula retains (D.chart q hq).k. Numerical fields k.eta etc are the canonical p/q formulas; k.middle.eta etc remain independent raw parameters. No full-S nonzero theorem is included.
