import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

/- Import and contract syntax smoke only. No target theorem is proved here. -/
namespace DS045ContractSmoke

noncomputable def wordMap : List Bool → ℝ → ℝ
  | [], x => x
  | b :: w, x => ((if b then (2 : ℝ) else 0) + wordMap w x) / 3

noncomputable def leftEndpoint (w : List Bool) : ℝ := wordMap w (1 / 3)
noncomputable def rightEndpoint (w : List Bool) : ℝ := wordMap w (2 / 3)
noncomputable def openGap (w : List Bool) : Set ℝ :=
  Set.Ioo (leftEndpoint w) (rightEndpoint w)
noncomputable def closedGap (w : List Bool) : Set ℝ :=
  Set.Icc (leftEndpoint w) (rightEndpoint w)

#check (∀ w : List Bool, leftEndpoint w < rightEndpoint w)
#check (∀ w : List Bool,
  rightEndpoint w - leftEndpoint w = (1 / 3 : ℝ) ^ (w.length + 1))
#check (∀ w : List Bool, leftEndpoint w ∈ cantorSet)
#check (∀ w : List Bool, rightEndpoint w ∈ cantorSet)
#check (Pairwise fun w v : List Bool => Disjoint (closedGap w) (closedGap v))
#check ((⋃ w : List Bool, openGap w) = Set.Icc (0 : ℝ) 1 \ cantorSet)
#check (∀ ε : ℝ, 0 < ε → {w : List Bool | ε ≤ Metric.diam (closedGap w)}.Finite)

#check cantorSet_eq_union_halves
#check ofDigits_zero_two_sequence_mem_cantorSet
#check Real.ofDigits_eq_sum_add_ofDigits
#check Real.abs_ofDigits_sub_ofDigits_le
#check tendsto_pow_atTop_nhds_zero_of_lt_one

end DS045ContractSmoke
