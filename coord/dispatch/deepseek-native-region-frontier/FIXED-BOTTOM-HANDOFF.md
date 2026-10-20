# Bounded bottom candidate repair

Author mathematical body: DeepSeek, baseline commit `85543b0a4`. Root had copied the original proof body and repaired three preceding type errors. Codex subagent `/root/progress_deepseek` repaired only the remaining candidate `ContinuousOn.isOpen_inter_preimage` set endpoint and explicit intersection-predicate unfolding.

Actual final compilation: official Lean 4.35.0, exit 0, zero warnings. Printed transitive axioms for `Poincare4D.ActualBoundedEndPair.nativeBottomPoint_mem_interior_range`: propext, Classical.choice, Quot.sound. No new premise or changed theorem/object was introduced. Exact source SHA-256 and command/environment are in fixed-bottom-repair-002.json; both failed and successful attempt logs remain.

No DeepSeek author directory was edited. No shared C/I Git index was staged or committed. This validates this copied/repaired bottom strict-energy interior-of-range candidate only; top/frontier and DS078 completion are not claimed. Root can return this concrete type repair to the original DeepSeek owner.
