# DS072 — one actual three-stratum rounding/cut assembly

Owner DeepSeek; new exclusive author scope `research/git_deepseek/DS-072-actual-joint-roundings/`.
Predecessor DS071 `582163aa`; contract source is the neighboring `ActualJointRoundingContract.lean`, actually typechecked by official Lean 4.35.

Prove `Poincare4D.ActualJointRoundingContract.JointRoundingsInput`. This is not the generic finite-minimum theorem again. Supply its data for the literal original `JointFamily F` on the unchanged actual `W=CappedCylinder U`, original critical-fiber `Index F c`, all three strata together (5D interior, 4D bottom P, 4D top U). Empty individual strata and the entirely empty fiber must be allowed.

CP1: instantiate your DS071 heterogeneous family ONCE with the actual `Index F c`, original charts, and extents (1 for interior, original F.bottom.e/F.top.e otherwise). Return the actual refined DI/DB/DT with literal original χ/p/smoothRadius and their actual rounding data, one common b and all five fixed ratios. Record physical support and original-height bounds from DS071 without reproving its estimates. Heterogeneous family definitions may be local to the proof or exposed if useful. No new smoothing/manifold/critical nonemptiness or regularity premise.

CP2: use that SAME epsilon = b/4 to construct `CutFamily F c η`. Do not use `exists_cutFamily` as-is: it independently chooses a random δ and cannot justify δ=rounding epsilon. Pointwise `exists_cutData` on each ORIGINAL chart allows any positive clearance. Choose clearance `min η (q.R₀^2/64)` for the corresponding actual rounder, then preserve all original E/R/e fields and exact d.δ=epsilon. `q.R₀^2>0` follows from q.big and q.ε_pos. The resulting energy is strictly below this min, hence below η; this is the extra local radial-collar consumer bound required by the current HC author.

Real consumers: original all-strata adjunctions in `AllStrataCells` / `AllStrataAdjunction`, actual native rounders in `CappedEndRounding`, original rectangular-cap comparison and physical support patch. The generic DS071 result alone did not connect the common rounder epsilon to the original CutFamily δ; this assembly closes precisely that mismatch. It does NOT prove whole-upper comparison, handle cancellation, Casson/DET or Poincaré.

Narrow read list:
1. This contract; DS071 source+objects from `/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-071-actual-end-rounding-scales/`.
2. C `research/git_codex/all_strata_common_cut_attachment/AllStrataCutFamily.lean`: Index/indexFintype, oldHeight/oldRadius/oldExtent, CutFamily and exists_cutFamily.
3. C `research/git_codex/common_end_cut_producer/LocalCommonCut.lean`: original `exists_cutData` arbitrary η.
4. Historical `JointHandleSeparation.lean` only for the three actual chart field types; the relevant definitions are already in the imported contract.
5. C `actual_end_rounding_scales_contract/PhysicalCutAdapter.lean` only if useful. Do not reread whole project or reprove prior common-cut geometry.

Environment and compile driver in this contract directory are usable; prepend your own objects and retain the immutable contract bank plus DS071 objects. Official 4.35 build and terminal/all-owned standard-three-axiom audit; proof and handoff commits. Continue both checkpoints without waiting for ordinary review; stop at the exact registered module until a precise successor exists.
