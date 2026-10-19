# DS073: exact compact radial/lower-collar numerical scales

## Scope and prerequisites

Implement this bounded scalar producer in an isolated DeepSeek scope, proposed `research/git_deepseek/DS-073-compact-collar-scales/`. Do not edit this frozen contract or another active mathematics scope. This packet is prepared by Codex; root handles delivery/claim.

Import `CompactCollarScaleContract`. It imports the accepted actual `JointRoundings` interface. DS072 `3f298545` has actually proved `joint_roundings_input`, so the actual family A exists and uses one common physical cut. DS071 `582163aa` supplied its original chart/extent bounds. Consumer is the compact positive-cone family plus original lower normal collar, then native finite actual-W patching. This is a finite numerical choice task, not Casson/DET or a new topology problem.

## CP1

Prove, with generic original MorseChart D and q:RoundingData D η:

```lean
theorem compact_collar_scale_input : CompactCollarScaleInput (D:=D) (η:=η)
```

For `σ≥0` and `σ<q.R₀²/64`, output `CollarScaleData q.ε q.r q.R₂ σ`:

* L>0, q.r<L, σ<L²;
* depth>0;
* `2*q.ε+2*L²+depth<q.R₂²`.

The difficult consistency inequality has **already been proved by Codex** as `rounding_gap q σ hσ hbound`:
`S=max(q.r²,σ) < U=q.R₂²/2-q.ε`. Reuse it; do not reprove it. One possible construction is `M=(S+U)/2`, `L=sqrt M`, then a positive depth smaller than `q.R₂²-2*q.ε-2*M`. q.r_pos makes S>0 and L>0. σ=0 is explicitly included. No extra 2R₀<R₂ premise, no nonempty-index premise and no strengthening of original geometric hypotheses.

## CP2

Prove the generic actual-family terminal:

```lean
theorem joint_compact_collar_scale_input :
  @JointCompactCollarScaleInput P _ _ U g f₀ f₁ u v N
```

For fixed original F,c,η and `A:JointRoundings F c η`, instantiate CP1 at the ORIGINAL `sourceEnergy (A.cut.d i)=d.R²*d.s²+d.e*d.s` in each of the actual interior/bottom/top strata. Source energy is nonnegative from d.e_pos/d.s_pos and squares. The strict bound comes directly from A.energyI/B/T and min_le_right. Do not choose a new CutFamily or change d.δ: DS072 already proves `A.cut.δ=A.b/4=(A.qI/B/T p).ε`.

`JointCompactCollarScales A` additionally records:

* total support bound < original handleRadius² in each stratum;
* total support bound < original end extent e for bottom/top.

Transfer the former via q.R₂<old handleRadius in A.boundI/B/T, with q.R₂>0 from q.R₀_nonneg and q.R₀_R₁/q.R₁_R₂. Transfer the latter directly via q.R₂²<e in A.boundB/T. Keep actual original charts and boxes unchanged. Empty strata are quantified normally.

## Acceptance and handoff

Use official Lean 4.35.0 with this environment as import bank, prepending your own object directory and this contract's objects. Compile the exact two terminals, audit all owned declarations to standard propext/Classical.choice/Quot.sound, no sorry/admit/custom axioms/unsafe shortcuts. Preserve drafts and logs. Commit only your assigned scope, record receipt/source SHA and terminal names. Do not claim native whole-upper comparison or the original Poincaré theorem completed.

Avoid broad scans, repeated old builds, triangle-clearance or any work already done by another agent. The contract and NativeRoundingData field names are sufficient. Formal task dispatch and active ACK belong to root.

## Fixed source and execution pointers

Specification commit: `099a9316`; handoff `ae4b5ef9`. Import the object bank at `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_compact_collar_scale_contract/objects` using its actual environment.json and compile.py; copy only the tiny runner/config into your own scope as needed. Dependencies DS072 `3f298545`, DS071 `582163aa`; these are author-compiled candidates available for development, not a final acceptance of the whole theorem. Reuse `rounding_gap`. Write only `research/git_deepseek/DS-073-compact-collar-scales/` and a task handoff. Start CP1 and continue CP2 immediately after its own actual build; no review wait. No topology or account/model change.
