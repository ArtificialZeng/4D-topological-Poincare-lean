import SameGPushOffCellsTarget
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGPushOffCells
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualGlobalPlumbingCompatibility ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket cap S}

/-- Four actual branch operators, only for the genuine finite radius choice. -/
def branchLinear (G : CompatiblePlumbingData cap S P) (j : P.representatives × Bool × Bool) :
    ℂ →L[ℝ] ℂ :=
  if j.2.1 then
    if j.2.2 then (G.jets.right j.1).change.B.toContinuousLinearMap else (G.jets.right j.1).change.A
  else
    if j.2.2 then (G.jets.left j.1).change.B.toContinuousLinearMap else (G.jets.left j.1).change.A

structure PushOffRadii (G : CompatiblePlumbingData cap S P) where
  s : ℝ
  epsilon : ℝ
  s_pos : 0<s
  s_lt_delta : s<G.delta
  twice_s_lt_room : 2*s<G.jets.rooms.radius
  epsilon_pos : 0<epsilon
  epsilon_lt_rho : epsilon<G.rho
  small : ∀ (j : P.representatives × Bool × Bool) (delta : ℂ),
    delta∈ball (0:ℂ) epsilon → ‖branchLinear G j delta‖<s

/-- Genuine finite uniform choice from the actual A/B norms. The finite
common-radius supplier handles empty representative families without a premise. -/
theorem actual_push_off_radii (G : CompatiblePlumbingData cap S P) : Nonempty (PushOffRadii G) := by
  let : Fintype P.representatives := P.representatives_finite.fintype
  let s := G.delta/4
  have hs : 0<s := div_pos G.delta_pos (by norm_num)
  have hsD : s<G.delta := div_lt_self G.delta_pos (by norm_num)
  have hsR : 2*s<G.jets.rooms.radius := by
    have hh : 2*s<G.delta := by dsimp [s]; linarith [G.delta_pos]
    exact hh.trans_le G.delta_room
  let bound : (P.representatives × Bool × Bool) → ℝ := fun j => s/(‖branchLinear G j‖+1)
  have hb : ∀ j,0<bound j := fun j => div_pos hs (by positivity)
  obtain ⟨e,he,hE⟩ := finite_common_positive_radius bound hb
  let epsilon := min G.rho e/2
  have hEps : 0<epsilon := half_pos (lt_min G.rho_pos he)
  have hEpsMin : epsilon<min G.rho e := half_lt_self (lt_min G.rho_pos he)
  refine ⟨{
    s := s
    epsilon := epsilon
    s_pos := hs
    s_lt_delta := hsD
    twice_s_lt_room := hsR
    epsilon_pos := hEps
    epsilon_lt_rho := hEpsMin.trans_le (min_le_left _ _)
    small := ?_
  }⟩
  intro j delta hd
  have hnorm : ‖delta‖<bound j :=
    (mem_ball_zero_iff.mp hd).trans
      ((hEpsMin.trans_le (min_le_right _ _)).trans (hE j))
  have hp : 0<‖branchLinear G j‖+1 := by positivity
  calc
    ‖branchLinear G j delta‖ ≤ ‖branchLinear G j‖*‖delta‖ := (branchLinear G j).le_opNorm delta
    _ ≤ (‖branchLinear G j‖+1)*‖delta‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg delta)
    _ < (‖branchLinear G j‖+1)*(s/(‖branchLinear G j‖+1)) :=
      mul_lt_mul_of_pos_left hnorm hp
    _ = s := mul_div_cancel₀ s (ne_of_gt hp)

/-- This is a chosen ACTUAL producer output, never a successful caller input. -/
def radii (G : CompatiblePlumbingData cap S P) : PushOffRadii G :=
  Classical.choice (actual_push_off_radii G)

theorem left_A_small (G : CompatiblePlumbingData cap S P) (i : P.representatives)
    (delta : ℂ) (hd : delta∈ball (0:ℂ) (radii G).epsilon) :
    ‖(G.jets.left i).change.A delta‖<(radii G).s := by
  simpa [branchLinear] using (radii G).small (i,false,false) delta hd
theorem right_A_small (G : CompatiblePlumbingData cap S P) (i : P.representatives)
    (delta : ℂ) (hd : delta∈ball (0:ℂ) (radii G).epsilon) :
    ‖(G.jets.right i).change.A delta‖<(radii G).s := by
  simpa [branchLinear] using (radii G).small (i,true,false) delta hd
theorem left_B_small (G : CompatiblePlumbingData cap S P) (i : P.representatives)
    (delta : ℂ) (hd : delta∈ball (0:ℂ) (radii G).epsilon) :
    ‖(G.jets.left i).change.B delta‖<(radii G).s := by
  simpa [branchLinear] using (radii G).small (i,false,true) delta hd
theorem right_B_small (G : CompatiblePlumbingData cap S P) (i : P.representatives)
    (delta : ℂ) (hd : delta∈ball (0:ℂ) (radii G).epsilon) :
    ‖(G.jets.right i).change.B delta‖<(radii G).s := by
  simpa [branchLinear] using (radii G).small (i,true,true) delta hd

end Poincare4D.ActualSameGPushOffCells
#print axioms Poincare4D.ActualSameGPushOffCells.actual_push_off_radii
