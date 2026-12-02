import ActualWhiteheadAnnularBranches

noncomputable section
set_option autoImplicit false
open Set Function Topology Filter Real

namespace Poincare4D.ActualDesignDatum
open BingShrinking.Whitehead

theorem original_annular_core_exact_cross_fiber (b : Bool) {u : ℝ} (hu : u = 1 ∨ u = -1)
    (s : Real.Angle) :
    annularProjectedCore b s = annularCrossPoint u ↔
      s = (annularStraightPhase u annularCrossPhase : Real.Angle) ∨
      s = (annularHookPhase (u*(π/6)) : Real.Angle) := by
  obtain ⟨hl,_⟩ := annular_cross_source_mem hu
  obtain ⟨hSL,hSH⟩ := annular_original_cross_sources b hu
  have hL : annularProjectedCore b (annularStraightPhase u annularCrossPhase : Real.Angle) =
      annularCrossPoint u := by
    change annularSignedProjection b (annularSignedCore b _) = annularCrossPoint u
    rw [hSL,annular_signedEdge_projection]
    exact (annular_cross_point_read u).1
  have hH : annularProjectedCore b (annularHookPhase (u*(π/6)) : Real.Angle) =
      annularCrossPoint u := by
    change annularSignedProjection b (annularSignedCore b _) = annularCrossPoint u
    rw [hSH,annular_signedEdge_projection]
    exact (annular_cross_point_read u).2
  constructor
  · intro h
    obtain ⟨p,hp,hP⟩ := (annular_signedEdge_range b).symm ▸
      (show annularSignedCore b s ∈ range (annularSignedCore b) from mem_range_self s)
    have hpR : annularEdgeRead p = annularEdgeRead (annularLowSource u) := by
      rw [← annular_signedEdge_projection b p,hP]
      exact h.trans (annular_cross_point_read u).1.symm
    rcases (original_annular_edge_eq_iff hp hl).mp hpR with he | ⟨v,_,hPair⟩
    · exact Or.inl (annularSignedCore_injective b (hP.symm.trans
        ((congrArg (annularSignedEdge b) he).trans hSL.symm)))
    · rcases hPair with ⟨_,hlH⟩ | ⟨hlL,hpH⟩
      · have hphase := congrArg Prod.fst hlH
        change annularCrossPhase = annularCrossPhase+2*π at hphase
        exfalso
        linarith [pi_gt']
      · have he := congrArg Prod.snd hlL
        change u = v at he
        subst v
        exact Or.inr (annularSignedCore_injective b (hP.symm.trans
          ((congrArg (annularSignedEdge b) hpH).trans hSH.symm)))
  · rintro (rfl | rfl)
    · exact hL
    · exact hH

theorem original_annular_core_exact_cross_depths (b : Bool) {u : ℝ} (hu : u = 1 ∨ u = -1) :
    ((annularSignedCore b (annularStraightPhase u annularCrossPhase : Real.Angle)).2).im =
      (if b then -u else u)/4 ∧
    ((annularSignedCore b (annularHookPhase (u*(π/6)) : Real.Angle)).2).im = 0 := by
  rw [(annular_original_cross_sources b hu).1,(annular_original_cross_sources b hu).2]
  exact annular_cross_depth_read b u

/-- Literal conversion back to the shared real interval, away from the
angular branch cut. -/
def annularReadToReal (x : Real.Angle × ℝ) : ℝ × ℝ := (x.1.toReal,x.2)

private theorem annular_readToReal_eq {x : ℝ × ℝ} (hl : -π < x.1) (hh : x.1 ≤ π) :
    annularReadToReal (annularChartRead x) = x := by
  exact Prod.ext ((Real.Angle.toReal_coe_eq_self_iff).mpr ⟨hl,hh⟩) rfl

theorem original_annular_straight_real_read (b : Bool) {u r : ℝ} (hu : u = 1 ∨ u = -1)
    (hr : r ∈ Ioo (15/128 : ℝ) (1/8)) :
    annularReadToReal (annularProjectedCore b (annularStraightPhase u r : Real.Angle)) =
      annularStraightChart u r := by
  rw [original_annular_straight_chart b hu hr]
  apply annular_readToReal_eq
  · change -π < r
    linarith [hr.1,pi_gt']
  · change r ≤ π
    linarith [hr.2,pi_gt']

theorem original_annular_hook_real_read (b : Bool) {w : ℝ} (hw : w ∈ Ioo (-(π/2)) (π/2)) :
    annularReadToReal (annularProjectedCore b (annularHookPhase w : Real.Angle)) =
      annularHookChart w := by
  rw [original_annular_hook_chart b hw]
  apply annular_readToReal_eq
  · change -π < 15/128+spanD*Real.cos w
    have h := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hw.1.le hw.2.le
    unfold spanD
    linarith [pi_gt']
  · change 15/128+spanD*Real.cos w ≤ π
    unfold spanD
    linarith [Real.cos_le_one w,pi_gt']

/-- Both derivatives are of the *actual signed source* after the displayed
local phase parametrizations and common angular read. -/
theorem original_annular_real_cross_derivatives (b : Bool) {u : ℝ} (hu : u = 1 ∨ u = -1) :
    let w := u*(π/6)
    HasDerivAt (fun r => annularReadToReal
      (annularProjectedCore b (annularStraightPhase u r : Real.Angle))) (1,0) annularCrossPhase ∧
    HasDerivAt (fun w => annularReadToReal
      (annularProjectedCore b (annularHookPhase w : Real.Angle)))
      (-spanD*Real.sin w,Real.cos w/4) w ∧
    0 < (1 : ℝ)*(Real.cos w/4) - 0*(-spanD*Real.sin w) := by
  obtain ⟨hs,hh,hpos⟩ := original_annular_cross_transverse hu
  obtain ⟨hw,_⟩ := annular_cross_hook_argument hu
  refine ⟨hs.congr_of_eventuallyEq ?_,hh.congr_of_eventuallyEq ?_,hpos⟩
  · filter_upwards [isOpen_Ioo.mem_nhds annularCrossPhase_mem_open] with r hr
    exact original_annular_straight_real_read b hu hr
  · filter_upwards [isOpen_Ioo.mem_nhds hw] with w hw
    exact original_annular_hook_real_read b hw

/-- The four crossing preimages in increasing original tube phase,
with the two ordered hook phases strictly between the original walls. -/
theorem original_annular_cross_preimage_order :
    let r := annularCrossPhase
    sW4 < annularStraightPhase 1 r ∧
    annularStraightPhase 1 r < sW1 ∧
    sW1 < annularHookPhase (π/6) ∧
    annularHookPhase (π/6) < annularHookPhase (-(π/6)) ∧
    annularHookPhase (-(π/6)) < sW2 ∧
    sW2 < annularStraightPhase (-1) r ∧
    annularStraightPhase (-1) r < sW3 ∧
    sW3 < sW4+2*π := by
  obtain ⟨hl,hh⟩ := annularCrossPhase_mem_open
  have hL : π/6/κH < LH/2 := (div_lt_iff₀ κH_pos).mpr (by
    calc π/6 < π/2 := by linarith [pi_gt']
      _ = LH/2*κH := by rw [show LH/2*κH = κH*LH/2 by ring,κH_mul_LH])
  have hP : 0 < π/6/κH := div_pos (by linarith [pi_gt']) κH_pos
  have hn : (-1 : ℝ) ≠ 1 := by norm_num
  dsimp only
  simp only [annularStraightPhase,ite_true,ite_eq_right hn,annularHookPhase,neg_div]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold sW4
    linarith
  · unfold sW1
    linarith [pi_gt']
  · unfold cA
    linarith
  · linarith
  · rw [sW2_eq]
    unfold cA
    linarith
  · unfold sW2
    linarith [pi_gt']
  · unfold sW3
    linarith
  · unfold sW3 sW4
    linarith [pi_gt']

end Poincare4D.ActualDesignDatum
