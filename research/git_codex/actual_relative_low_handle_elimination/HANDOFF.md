# Native index-zero basin tube: root handoff

The math source is frozen at successful main003; the sole successful all-owned/full-type/axiom audit is Audit002. No further compilation is needed for its four retained style/deprecation warnings. Audit001 already printed all16 std3 but exited 1 because of an invalid `pp.width` display option in the audit source; only that display option was removed for Audit002. Both original audit logs and all original failed math logs are retained. No mathematical source changed after main003.

Public namespace: `Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow`.
The real new outputs are `index_zero_uniform_attraction` and `exists_index_zero_basin_tube`; `indexZeroBasin`, its openness and its actual flow-invariance expose the basin used by the forthcoming reference-shaped native bridge. The inherited function g may be the exact sorted R′.function; no replacement W/physical-end/index model is introduced.

An entry orbit is STILL AN INPUT. This scope does not produce an actual index-one partner/arm entering p's basin, nor prove compactstrip connectedness, lower-level connectedness/SC, a goodPair, isolation, cancellation, or any working-level SC. The reference chain is genuinely `exists_bridge → exists_isolated_pair → exists_cancel_pair_strip`, before the later index-one 2/3-birth/trade chain. The parent thread may continue directly at its real remaining geometry.

## Next direct reference consumer, with full target

The next smallest Bridge declaration now approachable without any new wrapper layer is `GradientLikeStrip.disjoint_basin_captured`, reference `Cancellation/Setup/Bridge.lean:180`. Its existing header in the section `[IsManifold I ∞ M] [T2Space M] [I.Boundaryless] {D : GradientLikeStrip I f a b crit}` is:

```lean
theorem disjoint_basin_captured {p r : M} {hp : p ∈ crit} {hr : r ∈ crit}
    (hk : (D.chart p hp).k = 0) (hpr : p ≠ r) :
    Disjoint (D.basin p hp) (D.captured r hr)
```

The exact native target, expanding the actual captured set to avoid assuming a desired classification certificate, is the following proposed proof obligation. It is NOT declared as a theorem in this package:

```lean
-- Context and imports are exactly NativeIndexZeroBasinTube.lean.
-- All geometric parameters are shown here, including the original physical W.
{P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
[IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
{U : TopologicalSpace.Opens P}
{g : CappedCylinder (U : Set P) → ℝ} {a b : ℝ}
{crit : Finset (CappedCylinder (U : Set P))}
{D : GradientLikeStrip fiveModel g a b crit}
(F : RelativeGradientFlow D)
{p r : CappedCylinder (U : Set P)} {hp : p ∈ crit} {hr : r ∈ crit}
(hk : (D.chart p hp).k = 0) (hpr : p ≠ r) ⊢
Disjoint (F.indexZeroBasin p hp)
  {x | ∃ T : ℝ, F.flow T x ∈ (D.chart r hr).χ ''
    {y | morseNorm 5 y < D.rm r hr ∧ negPart (D.chart r hr).hk y = 0}}
```

The direct proof chooses a time s at which x enters p's model ball and a time T at which x enters r's stable slice; at `max s T` the original index-zero model contraction and the original general stable-slice confinement put the SAME actual orbit in two disjoint original chart images. Use this package's `flow_mem_indexZeroBasin_iff`, existing `F.flow_mem_of_negPart_eq_zero`, and existing `D.disjoint`. Both coordinate balls lie strictly in their supplied original chart domains. No strip SC, cancellingPair, desired disjointness, or successful trace is needed as an input. This is a direct replacement for the reference `D.flow` step; the native F already exists.

Together with the directly analogous native `disjoint_bottom_basin` and real basin openness/invariance, it supplies the component classifier in `Bridge.exists_isClassFun_base`, not a separate abstract success bundle. To reach the full bridge, real terminal classification and the reference `armsAgree_of_not_goodPair` finite critical-height induction still need native proofs. In that final consumer, `ConnectedSpace (g ⁻¹′ Icc a b)` and actual lower-level nonemptiness are honest geometric inputs, not supplied by W contractibility or this tube theorem.

See TARGET.md for the complete current terminal Lean statement, actual fixed supplier commits, and verified primary-source page locators. See TerminalTypes.txt and the original successful Audit002 log for the elaborated terminal type. Root owns the only Git commit/registry/integration actions.
