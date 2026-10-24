# CX-RESUME-C3-CHART-TRANSITION — AUTHOR VERIFIED

The TWO existing actual original-disk chart producers are instantiated, every old/new output property is retained, their descended original maps are proved equal, and both actual transitions are proved smooth on their true domains.

## Exact producer

`Poincare4D.ActualC3CornerChartTransition.chartTransitionTarget_holds : chartTransitionTarget`.

`chartTransition_exact` applies this producer to the unchanged frozen raw consumer. Freeze commit `43324cc33`, receipt `TransitionTarget-001`, before Core. Import `TransitionMain` using environment/environment.json with own objects first.

For original T, hT : NoTerminalVertices T, w and positive sign, Main directly obtains:
- new f and ψ from actual `sourceChartTarget_holds`;
- old f and ψ from actual `originalDiskNativeTarget_holds`.

`NewChartData` repeats EVERY new-source output field: continuous f, all-source gluing equation, exact source, center, original source collar formula and original cylinder readout. `OldChartData` repeats EVERY old-source output field: continuous f, all-source gluing equation, retained point/image, original parameter/collar formula, positive determinant, native germ, native differentiability/transversality and original single-torus incidence. These fields are supplied by the existing proofs, never assumptions of the terminal theorem.

`maps_eq_of_original_gluing` proves f_new=f_old from genuine originalDiskGluing surjectivity and both equations f(q z)=truncC3Map z. It uses all original source points, not equality of images.

## Actual transition equalities and smoothness

For EVERY x in the old ψ.source, derive x∈radiusSource and r>1/8 from its original form field. Then:

- cornerRadii x∈new ψ.source;
- new ψ(cornerRadii x)=old ψ x, by the actual complex disk values, radiusInverse_cornerRadii and Subtype.ext;
- new ψ.symm(old ψ x)=cornerRadii x, by the genuine partial homeomorphism inverse law.

On this actual old domain cornerRadii is the polynomial `((1-t)/8,(1+t)*r-t/4)`. Therefore the ACTUAL transition new ψ.symm ∘ old ψ is ContDiffOn ℝ ∞.

For A=new ψ.source ∩ new ψ⁻¹(old ψ.target), set x=old ψ.symm(new ψ y). Its old-source membership is obtained from the actual target membership. Forward equality and new-chart injectivity give cornerRadii x=y. Therefore:

- old ψ.symm(new ψ y)=radiusInverse y;
- min a b=a;
- 2-8*a≠0;
- a<b (strict).

The reverse transition equals `(1-8*a,1/8+(b-a)/(2-8*a))` on A; the proved denominator condition gives ContDiffOn ℝ ∞. No assumed transition equality/smoothness or abstract replacement source is used.

The actual overlap is nonempty: `actual_reverseOverlap_nonempty` uses the original retained old point (1/8,7/36), not a hypothesized overlap.

## Verification

Pinned official Lean 4.35.0. All four Target/Core/Main/Audit `-001` receipts are successful with ZERO warnings; no failed proof build in this packet. All 25 owned declarations (private 0, generated 8) pass standard-three-axiom and owned safety checks; transitive producer closure 83,764 has no unsafe declaration. Exact terminal types and actual supplier use checked by AuditTransition. Current source, frozen snapshots, logs, objects and environment hashes match their receipts; see VERIFICATION.json. No upstream whole-library rebuild or repeated review.

## Scope and remaining work

Source: Freedman 1982 pp.385/388 for original C3; this is a compatibility certificate for the project's explicit original charts. This packet establishes compatibility of the positive corner chart with the ACTUAL retained-positive chart, while keeping its previous native/transverse/incidence payload.

It does not prove compatibility with every child or seam chart, a global smooth source atlas, negative-sign corner geometry, a globally immersed disk, prescribed framing, Whitney/DET/Casson standardness, or the final same-W product. Those remain separate actual obligations. AUTHOR_VERIFIED only; independent mathematical review not claimed. No public push; unrelated WIP preserved.
