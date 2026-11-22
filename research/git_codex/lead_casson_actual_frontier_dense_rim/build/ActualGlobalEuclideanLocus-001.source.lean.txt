import ActualFrontierDenseRim
import ActualOffLimitIntrinsicBoundary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Metric Topology
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open PlacementContractR3 (FullHandle RootTorus standardMark)
open CassonDesignRealization.ArbitraryTree (actualRegions rootOuter_not_mem_limit)
open ActualStableStage (definingData region_eq)
open CorrectedPresentation (definingData_limitSet_eq limitSet_eq)
open ActualOffLimitStage
open FiniteKinkPorts (outerRadius)

variable {T : LevelTree} (hT : NoTerminalVertices T)

/-- The whole actual positive frontier misses the open Euclidean locus.
This includes every collapsed end. The assertion concerns Euclidean charts. -/
theorem positiveFrontier_subset_nonEuclidean :
    (definingData T hT).positiveFrontier ⊆ (actualEuclideanLocus hT)ᶜ := by
  rw [← closure_q_strictOffLimitRim hT]
  apply closure_minimal ?_ (isOpen_actualEuclideanLocus hT).isClosed_compl
  rintro _ ⟨x,hx,rfl⟩ he
  exact (q_euclidean_requires_strict hT hx.2 he).2.ne hx.1.1

/-- The exact non-Euclidean locus in the original compact quotient is its
positive frontier together with the original complete closed attaching torus. -/
theorem compl_actualEuclideanLocus :
    (actualEuclideanLocus hT)ᶜ =
      (definingData T hT).positiveFrontier ∪ range (definingData T hT).closedAttaching := by
  let D := definingData T hT
  apply Subset.antisymm
  · intro y hy
    obtain ⟨x,rfl⟩ := Quot.exists_rep y
    change D.q x ∉ actualEuclideanLocus hT at hy
    by_cases hx : x ∈ D.limitSet
    · exact Or.inl ⟨x,Or.inr hx,rfl⟩
    · obtain hb | hn := (q_offLimit_boundary_iff hT hx).mp hy
      · let a : RootTorus T := (⟨x.1.val,mem_sphere_zero_iff_norm.mpr hb⟩,x.2)
        exact Or.inr ⟨a,rfl⟩
      · exact Or.inl ⟨x,Or.inl hn,rfl⟩
  · intro y hy
    rcases hy with h | ⟨a,rfl⟩
    · exact positiveFrontier_subset_nonEuclidean hT h
    · intro h
      let x : FullHandle T := standardMark (rootKinks T) a
      have hx : x ∉ D.limitSet := by
        rw [definingData_limitSet_eq _ (region_eq hT), limitSet_eq]
        exact rootOuter_not_mem_limit T a
      have hb : ‖(x.1 : ℂ)‖ = outerRadius (rootKinks T) :=
        mem_sphere_zero_iff_norm.mp a.1.property
      exact (q_euclidean_requires_strict hT hx h).1.ne hb

end Poincare4D.ActualFrontier
