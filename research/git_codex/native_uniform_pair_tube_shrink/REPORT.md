# Actual uniform pair-tube shrink — compiled author handoff

PASS: two mathematical modules compiled with official Lean 4.35.0; the single full owned-declaration audit passed ALL6/std3 and rejects owned axioms, unsafe, partial and implementedBy. Root owns independent semantic integration and Git.

The terminal is
`Poincare4D.NativeRelativeCriticalSwap.UniformPairTubeShrink.exists_gradientLikeStrip_disjoint_tubes`.
It takes exactly the fixed `NativeStageSetup D₀ crit₁ ε` and
`NativeStageInv D₀ F₀ D F crit₁ crit₁ ε` on the unchanged actual W/g/crit.
It internally returns E, actual FE, rho>0 and delta0>0≤epsilon, with:

- `4*rho^2 < epsilon` and `(2*rho)^4 ≤ 2*epsilon*delta0`;
- original D0 chi/k/R/Rprime, every new r0=rho/2, selected rm²=32epsilon, and unselected rm=D0.rm;
- actual FE whole right/left tubes disjoint at gq+33epsilon for every ordered selected pair;
- full new-chart-ball native interiority, end tangency, both original end fields (five-coordinate and native) and actual FE.endflow=F0.endflow for every real time;
- E.V=D.V outside the union of the OLD current D closed half-balls.

Reference credit: a faithful actual-flow port/assembly of reference EqualIndexPosition.lean:1224–1326, with the structural right-tube height calculation from1199–1209. This is not a new mathematical discovery. Root PairTubeControl supplies the genuine pair geometry and compact-time closed-half-ball avoidance; DeepSeek DS176 supplies finite uniformization over selected pairs; DS172 supplies the actual finite re-shrink and native complete flow; Claude's completed stage supplies the original sphere/arm invariant. Those producers are consumed, not reproved.

`NativePairTubeShrinkTransfer.pair_tube_images_eq_of_shrink` proves the two actual image equalities used by the final theorem. On the right, F's short negative interval [-32epsilon,0] lies between gq+epsilon and gq+33epsilon and misses all old half-balls by the 40epsilon gap and actual small-ball height bound. On the left, F's full compact travel interval uses the genuine pair-tube avoidance. Field equality outside the OLD CLOSED half-balls and the native `relative_flow_eq_of_agree(_neg)` then compare F and FE. No boundaryless flow accessor is used.

For radius selection, the positive requested DS172 bound is
`min (epsilon/4) (sqrt (2*epsilon*delta0/16))`.
DS172 chooses rho internally below every original r0 with rho² below that bound; the private audited numerical lemma squares the nonnegative second bound and proves both required inequalities. Empty selected/critical sets are handled by the existing DS176/DS172 producers; no nonempty-set assumption was added.

On physical ends, the old closed half-balls miss the endpoints because the actual full original chart balls lie in the native interior. Raw field equality is therefore transferred to D0; existing `EqualIndex.flow_eq_on_ends_of_V_eq` uses genuine ODE uniqueness to give all-real-time end-flow equality. Tangency alone is not used as a substitute.

Builds: Transfer-001 PASS; Main-001 failed only because Unicode lambda was used as an identifier (Lean reserves it); Main-002 PASS after renaming; Audit-001 PASS. Failures and warnings are retained. Transfer-001 has an unused hq'₁ binder warning and Main-002 has an unused positive-radius proof binder warning in the private numerical lemma; no mathematical claim depends on those unused binders. No lint-only rebuild was made after the successful mathematics.

All6 comprises three public mathematical declarations and three private declarations (two local manifold instances and the numeric bound lemma), over two modules. TerminalTypes.txt is copied directly from the one audit log, including exact elaborated parameters and axiom output. No Boundaryless, desired E/FE certificate, or terminal global-avoidance hypothesis occurs.

The build environment prepends only this scope, DS176, root pair-tube, Claude stage/finite-twist/equal-index, DS173 to the already working DS174 environment. Existing dependencies are read-only reuse; no dependency rebuild or global source/object census is claimed.

Scope ends at simultaneous common-level thick-tube separation after actual uniform re-shrink. This package does not itself prove the later no_ball, arbitrary-time near-critical all-pairs conclusion, the native bridge, admissible whole-window relative Morse data, cancellation, product or original Freedman target. Those remain separate consumers.

