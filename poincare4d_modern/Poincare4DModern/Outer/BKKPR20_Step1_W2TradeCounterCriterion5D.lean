import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeWallObstruction5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeCounterSource5D
import Poincare4DModern.Outer.BKKPR20_Step1_A2_Euc4ModelBase5D

/-! Exact Euclidean end paths for any radius close to the norm control,
and a criterion reducing refutation of the strict trade to its radial
chamber geometry on an actual prepared source. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

/-- Project a path in the product cylinder horizontally to either end.
The radius need not be horizontal: its two norm errors total less than 1/4. -/
theorem w2_tradeCounter_euc4_controlledEndPaths
    (S : BoundedSpreadMorseStructure5D (isOpen_univ : IsOpen (Set.univ : Set Euc4))
      a2Euc4EndData a2Euc4Equiv a2Euc4Delta) (hW : S.Wctrl = a2Euc4Wctrl) :
    HasControlledEndPaths5D S 1 := by
  have hclose (w : CappedCylinder (Set.univ : Set Euc4)) :
      |S.r_sm w-‖w.1.1‖| < 1/8 := by
    have h := S.r_sm_close w
    rw [hW] at h
    exact h
  refine ⟨zero_lt_one,?_,?_⟩
  · intro x₁ x₂ a b γ hγ
    refine ⟨{ toFun := fun t => (γ t).1.1
              continuous_toFun := continuous_fst.comp (continuous_subtype_val.comp γ.continuous)
              source' := by rw [γ.source]; rfl
              target' := by rw [γ.target]; rfl },fun t => ?_⟩
    have h₁ := abs_lt.mp (hclose (γ t))
    have h₂ := abs_lt.mp (hclose (cappedBottom (Set.univ : Set Euc4) (γ t).1.1))
    change a-1 ≤ S.r_sm (cappedBottom (Set.univ : Set Euc4) (γ t).1.1) ∧
      S.r_sm (cappedBottom (Set.univ : Set Euc4) (γ t).1.1) ≤ b+1
    change -(1/8:ℝ) < S.r_sm (cappedBottom (Set.univ : Set Euc4) (γ t).1.1)-‖(γ t).1.1‖ ∧
      S.r_sm (cappedBottom (Set.univ : Set Euc4) (γ t).1.1)-‖(γ t).1.1‖ < 1/8 at h₂
    constructor <;> linarith [(hγ t).1,(hγ t).2,h₁.1,h₁.2,h₂.1,h₂.2]
  · intro u₁ u₂ a b γ hγ
    refine ⟨{ toFun := fun t => ⟨(γ t).1.1,trivial⟩
              continuous_toFun := (continuous_fst.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _
              source' := by apply Subtype.ext; rw [γ.source]; rfl
              target' := by apply Subtype.ext; rw [γ.target]; rfl },fun t => ?_⟩
    have h₁ := abs_lt.mp (hclose (γ t))
    have h₂ := abs_lt.mp (hclose (cappedTop (Set.univ : Set Euc4) ⟨(γ t).1.1,trivial⟩))
    change a-1 ≤ S.r_sm (cappedTop (Set.univ : Set Euc4) ⟨(γ t).1.1,trivial⟩) ∧
      S.r_sm (cappedTop (Set.univ : Set Euc4) ⟨(γ t).1.1,trivial⟩) ≤ b+1
    change -(1/8:ℝ) < S.r_sm (cappedTop (Set.univ : Set Euc4) ⟨(γ t).1.1,trivial⟩)-‖(γ t).1.1‖ ∧
      S.r_sm (cappedTop (Set.univ : Set Euc4) ⟨(γ t).1.1,trivial⟩)-‖(γ t).1.1‖ < 1/8 at h₂
    constructor <;> linarith [(hγ t).1,(hγ t).2,h₁.1,h₁.2,h₂.1,h₂.2]

/-- The actual prepared Euclidean model, when its chamber joins two
bottom colors, contradicts the whole strict fixed-wall trade. -/
theorem w2_not_wallTrappedOneFourTrade_of_euc4_model
    (S : WallTrappedSelfIndexedStructure (isOpen_univ : IsOpen (Set.univ : Set Euc4))
      a2Euc4EndData a2Euc4Equiv a2Euc4Delta) (C : CappedBoundaryCollarData5D S)
    (hW : S.Wctrl = a2Euc4Wctrl)
    (hNo05 : W2No05 S.toBoundedSpread) (hcap : W2CapFreeSlabs5D S)
    (hd : W2LocalDistinctCriticalHeights5D S)
    (p : CappedInterior (Set.univ : Set Euc4)) (hp : p.1 ∈ slabWindow S 0 0)
    (Q : Set {x : Euc4 // cappedBottom (Set.univ : Set Euc4) x ∈ slabWindow S 0 0})
    (hQ : IsClopen Q)
    (x y : {x : Euc4 // cappedBottom (Set.univ : Set Euc4) x ∈ slabWindow S 0 0})
    (hx : x ∈ Q) (hy : y ∉ Q)
    (hjoin : (⟨cappedBottom (Set.univ : Set Euc4) y.1,y.2⟩ : slabWindow S 0 0) ∈
      connectedComponent (⟨cappedBottom (Set.univ : Set Euc4) x.1,x.2⟩ : slabWindow S 0 0)) :
    ¬ W2WallTrappedOneFourTrade5D := by
  intro hTrade
  have hδ : ∀ t : HalfLine, a2Euc4Delta t ≤ 1/8 := by intro t; rfl
  obtain ⟨T,C',_,hr,hcut,_,hPure⟩ := hTrade S C hδ hNo05 hcap hd
    (w2_tradeCounter_euc4_controlledEndPaths S.toBoundedSpread hW)
  exact w2_no_pure23_same_walls_of_merging_bottom_colors S (by simp) p hp Q hQ x y hx hy hjoin
    ⟨T,C',hr,hcut,hPure⟩

#print axioms w2_tradeCounter_euc4_controlledEndPaths
#print axioms w2_not_wallTrappedOneFourTrade_of_euc4_model
end Poincare4DModern.Outer
