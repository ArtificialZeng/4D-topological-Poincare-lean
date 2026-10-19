# CX-NATIVE-TOP-REGION-FRONTIER: actual top CP1

The actual original top-region strict-energy interior-of-range theorem is proved. No DeepSeek author directory or pre-existing mathematical source was modified.

## Precise theorem

`Poincare4D.NativeTopRegionFrontier.nativeTopPoint_mem_interior_range A p z hz` uses the SAME original F/A and native `ActualBoundedEndPair.nativeTopPoint A p`. For `z : EndLocalRounding.endRegion 4 (A.qT p).R₂`, its sole new point condition is the intended strict inequality

`morseNorm 4 z.val.1 ^ 2 + 2 * z.val.2 < (A.qT p).R₂ ^ 2`.

It concludes

`nativeTopPoint A p z ∈ interior (range (nativeTopPoint A p))`

in the original actual capped W topology. No new T2, smoothness, nonempty U, open-map certificate, model alteration or desired range-interior assumption is introduced. In particular, the entire original closed endRegion is never asserted to map openly.

## The actual P-versus-U bridge

Mathlib already provides the exact API in `Mathlib/Topology/OpenPartialHomeomorph/Basic.lean`:

`TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe (U : Opens P) (hs : Nonempty U)`.

The original top critical point p supplies hs, with no extra assumption. `ambientTopChart` is precisely the composition of the original `(F.top.D p.val).χ : OpenPartialHomeomorph (MorseModel 4) U` and this genuine open inclusion U→P. Its source is proved equal to the original χ.source and its value is proved equal to `(χ y).val`. This chart is a topological auxiliary; no new smooth atlas on W is chosen.

The full-W open neighborhood requires the ambient base to lie in the chart target and the original inward energy

`morseNorm 4 (ambientTopChart.symm w.val.1)^2 + 2*(1-(w.val.2:ℝ))`

to be strictly less than the original radius squared. Openness is proved by continuity on the original inverse-chart target and an actual open sublevel, not assumed.

The original top point belongs to this neighborhood by the original `topRegion_source`, chart inverse law, and literal physical height `1-z.val.2`. Every point w of the neighborhood is reconstructed as an original top model point with coordinates

`(ambientTopChart.symm w.val.1, 1-(w.val.2:ℝ))`.

The original interval bound gives nonnegative inward height, the strict original energy gives membership in the original closed endRegion, and the inverse-chart law plus `1-(1-t)=t` proves equality with the original nativeTopPoint. This establishes neighborhood inclusion in the original range and hence interior membership.

## Attribution and task boundary

- DeepSeek authored the original bottom neighborhood proof at `85543b0a4`, subsequently repaired/author-compiled at `de1abf59035e072f5593c24320786cbaf8a1b312` with root/Codex type assistance. That bottom proof remains DeepSeek's work.
- Root specified and reserved the top bridge/CP1 scope and keeps overall integration.
- Codex subagent `/root/progress_deepseek` implemented this new top open-inclusion/physical-inward-height proof. The historical subagent name does not mean external DeepSeek authored it.
- The elementary private norm-continuity helper is the existing two-line proof from the reference continuous_morseNorm/DS bottom pattern. Its larger Strip object was absent from the current sparse bank, so the tiny proof is reused locally rather than rebuilding old infrastructure. It is **not** counted as a new mathematical contribution.

Only top CP1 is closed here. DeepSeek retains independent ownership of bottom frontier and kernel/cap consumers and may now consume this top theorem for its own top frontier consequences. This package itself does not claim DS078 as a whole, complete region frontier/cap identities, global pair pasting, handle cancellation, product structure, DET or original Poincaré completion.

## Reproduction and verification

Add this package's `objects/` and the unchanged predecessor paths from environment.json to LEAN_PATH, then import `TopNativeRegionFrontier`. Official Lean 4.35.0 compiles the saved mathematical source and Audit. Audit covers every owned declaration including private/generated items, rejects unsafe/partial/implementedBy/owned axioms, and permits only propext/Classical.choice/Quot.sound transitively. It prints the exact terminal type and principal #print axioms results.

Failed source attempts and the successful final saved-byte receipts remain under build/. Exact source hashes, final receipts and declaration count are recorded in verification.json. No shared C/I Git index was used until the explicitly assigned final short submission window.
