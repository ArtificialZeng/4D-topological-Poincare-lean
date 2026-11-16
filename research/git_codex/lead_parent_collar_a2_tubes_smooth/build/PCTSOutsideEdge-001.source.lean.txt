import PCTSEdgeFormula
import PCTSInteger

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient)

/-- Actual two-sided outside-edge compatibility, transported by the exact integer
periodicity at the left port and restricted without a shift at the right port. -/
theorem outside_edge_canonical_compat (hJ : junctionSmallTarget)
    (hI : FundamentalInjectivityProduced hJ) {n : ℕ} (sign : Fin n → Bool)
    (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) (τ₀ : ℝ) (j : Bool)
    (i : Option (FiniteKinkPorts.Label n)) :
    let T := chosenTube hJ sign k ε₀ hε₀
    let S := outsideEdge j (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀
    compatOn (fun q : S => producedMap hJ sign k N ε₀ hε₀ q)
      (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign)) ∧
    compatOn (fun p : blockSrc i => (blockMap sign i p : FiniteKinkPlumbing.Space sign))
      (fun q : S => producedMap hJ sign k N ε₀ hε₀ q) := by
  let T := chosenTube hJ sign k ε₀ hε₀
  let S := outsideEdge j (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε T.coordinates.η τ₀
  let z : ℤ := if j then 0 else 1
  let U := outsideNeg (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε (τ₀+(z:ℝ))
  have hmem : ∀ q ∈ S, phaseShift (z:ℝ) q ∈ U := by
    intro q hq
    refine ⟨(phaseShift_window _ _ _ _ _).mpr hq.1,?_⟩
    have hlo := hq.2.1
    have hhi := hq.2.2
    have hη := T.coordinates.η_pos
    have hcap : T.coordinates.η ≤ 1/128 := T.small.eta_cap
    cases j <;> simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,sub_zero] at hlo hhi
    all_goals
      simp only [z,Bool.false_eq_true,↓reduceIte,phaseShift,mem_ofPred_eq,Complex.add_re,Complex.ofReal_re,
        Int.cast_one,Int.cast_zero,add_zero]
      constructor <;> linarith
  apply compatOn_phaseShift (z:ℝ) (fun q : S => producedMap hJ sign k N ε₀ hε₀ q)
    (fun q : U => producedMap hJ sign k N ε₀ hε₀ q) _ hmem ?_
    (outside_canonical_compat hJ hI sign k N ε₀ hε₀ (τ₀+(z:ℝ)) i)
  intro q
  exact (pieceMap_int_shift T.coordinates N z q).symm

end PCTS
end Poincare4D.ParentCollarLead
