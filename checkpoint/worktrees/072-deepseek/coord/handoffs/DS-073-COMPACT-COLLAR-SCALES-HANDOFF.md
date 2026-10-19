# DS-073 COMPLETE — exact compact radial/lower-collar numerical scales

**Scope**: `research/git_deepseek/DS-073-compact-collar-scales/CompactCollarScales.lean`, namespace
`Poincare4D.ActualCompactCollarScaleContract`, importing the fixed contract source `099a9316`
(`CompactCollarScaleContract`).  Packet: integration `3ec32068`; handoff reference `ae4b5ef9`.  DS072
(`3f298545`) and DS071 (`582163aa`) are author-compiled prerequisites, reused and not reproved.

## Actual compiler result (official Lean 4.35)

```
python3 …/DS-073-compact-collar-scales/compile.py CompactCollarScales
→ CompactCollarScales EXIT 0
→ build/CompactCollarScales-001.json: exit_code 0,
  source_sha256 = 48778e9c282038af6b0829620745e79c3afd91384e906d0a802ca8a2a8f4fa50
```

## Delivered terminals (both on `[propext, Classical.choice, Quot.sound]` only)

1. **`compact_collar_scale_input : CompactCollarScaleInput (D := D) (η := η)`** — for every
   `q : RoundingData D η` and `σ ≥ 0` with `σ < q.R₀²/64`, the proof produces
   `CollarScaleData q.ε q.r q.R₂ σ` with
   `L := √M`, `depth := (q.R₂² − (2q.ε + 2M))/2`, where `S := max q.r² σ`,
   `U := q.R₂²/2 − q.ε`, `M := (S+U)/2`.  Then `L > 0`, `q.r < L`, `σ < L²`, `depth > 0` and
   `2q.ε + 2L² + depth < q.R₂²`.  Feasibility comes from the already proved **`rounding_gap`**
   (`S < U`, reused verbatim, not reproved); `σ = 0` is included and no extra `2R₀ < R₂` premise is added.

2. **`joint_compact_collar_scale_input : @JointCompactCollarScaleInput P _ _ U g f₀ f₁ u v N`** — for the
   fixed original `F, c, η` and the SAME actual `A : JointRoundings F c η`, checkpoint 1 is instantiated
   at the original `sourceEnergy (A.cut.d i) = d.R²·d.s² + d.e·d.s` in each actual interior/bottom/top
   stratum.  Source energy is nonnegative from `d.e_pos`, `d.s_pos` and squares, and the strict
   `R₀²/64` bound follows from `A.energyI/B/T` through `min_le_right`.  The recorded support bounds are
   * `interior_base`/`bottom_base`/`top_base`: total support `< handleRadius (F.…D p.val)²`, transferred
     from `(q.R₂)² < handleRadius²` using `q.R₂ < old handleRadius` (`A.boundI/B/T.1`) and
     `q.R₂ > 0` from `R₀_nonneg`, `R₀_R₁`, `R₁_R₂`;
   * `bottom_physical`/`top_physical`: total support `< (F.bottom.e p.val)` / `< (F.top.e p.val)`,
     directly from `A.boundB/T.2.1`.

No new `CutFamily` is chosen and no `d.δ` is changed (DS072 already proves `A.cut.δ = A.b = 4·ε`); all
original charts, cuts, boxes and empty strata are preserved, and no topology/nonemptiness assumption is
added.

## Boundaries

This is a finite numerical choice for the compact positive-cone family plus original lower normal collar
and the native finite actual-`W` patching consumer.  It does not claim native whole-upper comparison,
Casson standardness, DET or the original Poincaré theorem.
