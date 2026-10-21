# Native bottom/basin separation and the exact classifier consumer

Math source: `NativeBottomBasinSeparation.lean`, 136 lines. Official435 main001 and unique Audit001 PASS; ALL17 owned declarations/std3, seven public full types and axioms. One private unused-T2 style lint is retained; no repeated compile is needed. The direct actual basin supplier is fixed author commit `48c3b96468e27f69cbe67cf44f53d1a40f7f71fe`; its source matches that Git blob. No DS170 module is imported or claimed as compiled by this package.

## Actual mathematical output

`F.bottom = {x | ∃t≥0, g (F.flow t x)<a}` is the native reference-shaped bottom on SAME `CappedCylinder (U:Set P)`. The core `critical_le_flow_of_mem_indexZeroBasin` proves `g p ≤ g (F.flow t x)` for EVERY REAL time t, from one actual entry of x into p's index-zero model ball. At entry, `negPart=0` because the negative coordinate index is zero; the genuine model ODE gives the local critical-height lower bound. Before the entry time use the proved actual `F.f_flow_antitone`; after entry use that model lower bound again. There is no assumed barrier or no-return property.

`D.f_mem_Ioo p hp` then supplies the actual strict height inequality `a<g p`. It follows that `F.bottom` and the literal closed lower sublevel `g ⁻¹' Iic a` are disjoint from `F.indexZeroBasin p hp`. The actual a-level is included in this closed-sublevel result. Separately `mem_bottom_of_le` shows that every point with `g x≤a` really belongs to F.bottom: at equality, `D.inStrip` excludes every smallBall and `D.unit` gives dfV=-1. `F.hasDerivAt_f_flow` proves strict descent at positive times. This is stronger than simply naming a bottom predicate.

The same file proves openness of F.bottom and invariance under ALL real-time native flow maps. The inherited basin package already proves basin openness and all-real-time invariance. These facts are exactly the inputs used in the body of reference `Cancellation/Setup/Bridge.lean:261`, `exists_isClassFun_base`.

For the actual sorted `R′.function`, g's five-model smoothness is an existing coordinate change of `R′.data.smooth`, exactly as in `native_relative_critical_swap/NativeRelativeGradientStrip.lean:42–44`:

```lean
have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g :=
  (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
    (I:=nativeModel) fiveCoordinates).mpr D₀.smooth
```

## Exact next real function producer

After DS170's actual source is compiled and committed, the next producer should directly construct the reference-shaped native classifier; it must not take a successful classifier/disjointness bundle as a new input. Below is its full intended type in the SAME context as the current source. This is a PROPOSED next obligation, not a theorem declared or proved in this package.

```lean
{P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
[IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
{U : TopologicalSpace.Opens P}
{g : CappedCylinder (U : Set P) → ℝ} {a b : ℝ}
{crit : Finset (CappedCylinder (U : Set P))}
{D : GradientLikeStrip fiveModel g a b crit}
(F : RelativeGradientFlow D)
(hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
{c : ℝ}
(hc : ∀ r hr, 1 ≤ (D.chart r hr).k → ¬ g r < c) ⊢
∃ cls : CappedCylinder (U : Set P) → Option (CappedCylinder (U : Set P)),
  (∀ x ∈ F.bottom, cls x = none) ∧
  (∀ p hp, (D.chart p hp).k = 0 →
    ∀ x ∈ F.indexZeroBasin p hp, cls x = some p) ∧
  (∀ x t, cls (F.flow t x) = cls x) ∧
  ∀ x,
    (x ∈ F.bottom ∨
      (∃ p hp, (D.chart p hp).k = 0 ∧ x ∈ F.indexZeroBasin p hp) ∨
      ∃ r hr, 1 ≤ (D.chart r hr).k ∧ g r < c ∧
        ∃ T : ℝ, F.flow T x ∈ (D.chart r hr).χ ''
          {y | morseNorm 5 y < D.rm r hr ∧ negPart (D.chart r hr).hk y = 0}) →
    ∀ᶠ y in 𝓝 x, cls y = cls x
```

Use the reference's explicit choice construction, with native F throughout: `none` on actual bottom, otherwise `some p` for an entered actual zero-index basin, otherwise `none`. The current `F.disjoint_bottom_basin hg hk` proves that a real zero basin never takes the first branch. For uniqueness of p, DS170's genuine basin/captured separation applies directly: if x is in another zero basin q, unpack its ACTUAL entry time and normal coordinate, and derive `negPart=0` from q.k=0. That single entry witnesses DS170's stable-slice captured set. No new “distinct basins are disjoint” assumption or abstract adapter is needed. This inline conversion is not DS170's proof and is not separately exported here.

Flow invariance of cls then uses current `F.flow_mem_bottom_iff hg` and inherited `F.flow_mem_indexZeroBasin_iff`. Local constancy uses the actual open bottom and actual open zero basins; the positive-index captured alternative is impossible by hc at this base height. In later `IsClassFun.extend` steps, DS170's general captured separation is used directly again. This is the actual flow/component-classification proof used to find a bridge, not an SC certificate wrapper.

## A shorter final bridge contradiction

Reference Bridge:539 eventually calls `Terminal.exists_bottom_point` to obtain a bottom point in the strip. No new native resident module is needed. Given real `ha : (g ⁻¹' {a}).Nonempty`, choose x with g x=a. The current `F.mem_bottom_of_le hg hab.le` puts x in F.bottom, and x ALREADY lies in `g ⁻¹' Icc a b`. Thus the eventual constant-on-connected-strip classifier contradicts cls(p₀)=some p₀ versus cls(x)=none directly. Real compactstrip connectedness and actual lower-level nonemptiness remain honest inputs; ambient original W SC cannot replace them.

## Still open

Neither this package nor the basin tube package produces a real index-one arm entering a zero basin, terminal classification, native armsAgree induction, a bridge, isolated pair, cancellation, a connected/SC working FullLevel, or relative0/1 elimination. DS170's independent actual basin/captured lemma is being supplied by root and is not duplicated here. The full Freedman/Casson/DET/Whitney/2–3-cancellation objective remains unchanged.
