# Literal cap endpoint source charts

Task `CX-NATIVE-PIPING-ENDPOINT-SOURCE-CHARTS-20261107`. Raw target and fully expanded literal frozen at author `1147f778e40d7dfae48f2ba436b02fdf315bc1e8` and integration `dfe3b8f1e8de648380669116698dae23d5c69dcf`, with coordinator freeze `cc538ebfb`.

`nativePipingEndpointSourceChartsTarget_holds` builds the actual global affine diffeomorphism `z ↦ y₀ + L z`, then inverts its restriction over `U₀`. It also inverts the actual restriction of `Ψ` over `U₁`. Each restricted chart contains the origin in its target. The sources lie in the prescribed disjoint open rooms, with the exit source also lying in `Ψ.target`. The four coordinate formulas hold on all of `ℂ`. The centers are `y₀` and `Ψ 0`, and the two source inverse laws are `y₀ + L (a x) = x` and `Ψ (b x) = x`.

The consumer is `nativePipingCompactCapChartsTarget` at integration `a176e8afe`. For the start cap map `f₀ z = g (y₀ + z)`, the inverse law supplies `f₀ (L (a x)) = g x` throughout `a.source`. At the exit, `x ∈ b.source` yields `b x = Ψ.symm x ∈ Ψ.source`. With the existing exit formula `Ψ = ψ` on this source, the inverse law gives `(g ∘ ψ) (b x) = g x`. The consumer still takes the caller’s room placement in the original ball and the separate physical-axis and whole-cap clearance inputs.

The task supplies the literal endpoint source charts. A whole-cap move and the original theorem remain separate obligations.

## Author verification

The author gate accepted four zero-warning modules and supplied the exact target and expanded literal. It audited all five owned declarations, including two generated arithmetic declarations, the actual 27,334-constant closure and two actual providers. The supplier uses `propext`, `Classical.choice` and `Quot.sound`. Its source, official build snapshots, logs, first objects, inherited environment, aliases and input bindings are recorded in `VERIFICATION.json`. Core001 encountered two ordinary beta-reduction tactic mismatches. Core002 corrected them with explicit goal shapes. No finite guard triggered. The gate records author compilation and dependency checks.
