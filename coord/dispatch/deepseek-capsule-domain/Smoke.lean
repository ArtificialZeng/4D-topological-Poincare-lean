import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/- Exact definition and target-type smoke. No target proof is supplied. -/
namespace DS047ContractSmoke

open Set

noncomputable def mid (a b : ℝ) : ℝ := (a + b) / 2
noncomputable def radius (a b d t : ℝ) : ℝ :=
  (b - a) / 2 + d * Real.sqrt (1 - t ^ 2)
noncomputable def capsule (a b d : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.2| ≤ 1 ∧ a - d * Real.sqrt (1 - p.2 ^ 2) ≤ p.1 ∧
    p.1 ≤ b + d * Real.sqrt (1 - p.2 ^ 2)}
def unitSquare : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1
noncomputable def topSide (a b : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ {1}
noncomputable def bottomSide (a b : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ {-1}
noncomputable def leftCap (a d : ℝ) : Set (ℝ × ℝ) :=
  (fun t : ℝ => (a - d * Real.sqrt (1 - t ^ 2), t)) '' Icc (-1) 1
noncomputable def rightCap (b d : ℝ) : Set (ℝ × ℝ) :=
  (fun t : ℝ => (b + d * Real.sqrt (1 - t ^ 2), t)) '' Icc (-1) 1

variable (a b d : ℝ) (hab : a < b) (hd : 0 < d)
#check (∃ H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
  (∀ p, H p = (mid a b + p.1 * radius a b d p.2, p.2)) ∧
  (∀ p, H.symm p = ((p.1 - mid a b) / radius a b d p.2, p.2)))
#check (∀ H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), H '' unitSquare = capsule a b d)
#check IsCompact (capsule a b d)
#check (interior (capsule a b d) =
  {p : ℝ × ℝ | |p.2| < 1 ∧ a - d * Real.sqrt (1 - p.2 ^ 2) < p.1 ∧
    p.1 < b + d * Real.sqrt (1 - p.2 ^ 2)})
#check (frontier (capsule a b d) =
  topSide a b ∪ bottomSide a b ∪ leftCap a d ∪ rightCap b d)
#check Equiv.prodShear
#check Homeomorph.image_interior
#check Homeomorph.image_frontier
#check interior_prod_eq
#check frontier_prod_eq
#check interior_Icc
#check frontier_Icc
#check Real.continuous_sqrt
#check Real.sqrt_nonneg

end DS047ContractSmoke
