# CX-ACTUAL-COMPENSATED-RETAINED-FOOT — author ready

The actual original-R closed-foot retention consumer is proved for both physical ends and both original arc feet (`c = 0` and `c = 1`). Import `ActualCompensatedRetainedFootLaws`; namespace `Poincare4D.ActualCompensatedRetainedFoot`.

The public producers are `exists_original_bottom_retained_compensated_foot` and `exists_original_top_retained_compensated_foot`. Beyond original `R` and the already produced actual `C` and `H`, their only geometric inputs are the signed original scalar derivatives at `0` and `1`. They internally construct the original compensated foot and a positive smaller width. The output stores that original foot, the smaller width, and actual retained membership of its literal coordinate restriction on the entire closed normal disk and closed inward interval:

- At `c = 0`, actual retained membership iff `t ≤ 0`.
- At `c = 1`, actual retained membership iff `1 ≤ t`.

The original `h(c) = a` is proved from the actual closed foot disk at normal coordinate zero and the original axis. The retained anchor is proved from `H.initial`/`terminal` and the produced physical foot's zero-inward-coordinate law. Original smoothness and the signed derivatives produce an open monotone window, then a smaller closed interval; the old compensated width is never assumed to lie in that window. Retention on the full five-dimensional box uses the previously proved genuine preconnected retained-side subbox and actual component saturation.

`BottomRetainedCompensatedFoot` and `TopRetainedCompensatedFoot` expose `map`, `closed_embedding`, `retained_iff`, `native_base`, `native_time`, `height`, `axis`, `scalar_source`, `chart_source`, `in_neighborhood` and opposite-end exclusion. The map is exactly the original produced map composed with the inclusion preserving `t`, all three sup-norm normal coordinates, and the inward coordinate. The radius is unchanged. Bottom native time is `ν`; top native time is `1 − ν`, with the top chart genuinely valued in the original open set.

All four math source modules compile warning-free using official Lean 4.35.0. One complete audit checks all **84** owned declarations, including generated/private declarations: only `propext`, `Classical.choice`, `Quot.sound`; no unsafe, partial, implemented-by or owned axiom. Source/object bindings match both frozen predecessor author receipts. A separate read-only semantic review found no substantive defect. No older dependency rebuild and no Git or Engine writes.

This freezes the actual closed-foot retention chain. Native smooth partial-chart construction and any later global splice remain separate consumers; this scope makes no native smoothness or full-parent-theorem claim.
