# DS073 ready exact contract / real gap lemma

Codex scope `research/git_codex/actual_compact_collar_scale_contract/` frozen at **099a9316**. Root handles actual DeepSeek dispatch/claim. Full two-checkpoint brief: DS073.md; exact Lean interface: CompactCollarScaleContract.lean. Official Lean 4.35.0: contract, Probe and Audit exit0, zero warnings. Audit checks all 50 owned declarations, generated/private included, only standard propext/Classical.choice/Quot.sound, no mathematical axiom/unsafe/partial/implementedBy. Source hashes/receipts in verification.json.

Codex genuinely proved `rounding_gap`: q.big and existing scale inequalities imply max(q.r²,σ)<q.R₂²/2-q.ε whenever 0≤σ<q.R₀²/64. No extra 2R₀<R₂ premise. Credit this lemma to Codex; DS should reuse it, not repeat it.

**CP1** left for DS073: prove CompactCollarScaleInput, construct L/depth from that open gap, including σ=0.
**CP2** left for DS073: prove JointCompactCollarScaleInput on the original DS072 JointRoundings A, using exact original cut sourceEnergy. Record all original handleRadius² support bounds and bottom/top original physical extent bounds. DS072 predecessor 3f298545 is author-compiled and usable immediately; no ordinary review wait is required. No charts/cuts/maps may be changed and no whole-upper/Poincaré theorem is claimed.

Mathematical producer contracts are still UNPROVED here; only their exact statements typecheck. Preparing/committing this packet is not a task start, and no DeepSeek ACK or execution is asserted.
