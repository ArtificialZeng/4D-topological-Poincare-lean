import R11FExitPatchR3
import R11FDeltaModels

noncomputable section

namespace Poincare4D.R11F.R3.Reference

open Set Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
open Section10Skeleton

/-- Nonempty compact neighborhoods in the actual reference active sphere. -/
def localReferencePatch (i : ℕ) (v : Sphere2) :
    ExitPatch world (plusSource world () i ()) obstacles commonLevel 1 1 v := by
  let K := closedBall v (1/4 : ℝ)
  let P := modelBand i
  let f : C(unitInterval × K, unitInterval × Sphere2) :=
    ⟨fun q => (q.1,q.2.val),continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
  have hi : v ∈ interior (ball v (1/4 : ℝ)) := by
    rw [isOpen_ball.interior_eq]
    exact mem_ball_self (by norm_num)
  have hn : v ∈ interior K := interior_mono ball_subset_closedBall hi
  exact
    { carrier := K
      compact := isCompact_closedBall _ _
      near := hn
      band :=
        { duration := P.band.duration.comp ⟨Subtype.val,continuous_subtype_val⟩
          in_domain := fun t x => P.band.in_domain t x.val
          trace := P.band.trace.comp f
          trace_eq := fun t x => P.band.trace_eq t x.val
          score := P.band.score.comp f
          section_read := fun t x => P.band.section_read t x.val
          bracket := fun x => P.band.bracket x.val }
      direction := fun x => P.direction x.val
      score_read := fun t x => P.score_read t x.val }

theorem reference_local_windows_assemble (i : ℕ) :
    ∃ a : C(Sphere2,State), Nonempty (TransportSegment world.flow (plusSource world () i ()) a) ∧
      range a ⊆ commonLevel := by
  let patch := localReferencePatch i
  let clear := plusSource_clear world () i ()
  exact ⟨gluedExitBelt clear patch,⟨gluedExitTransport clear patch⟩,gluedExitBelt_level clear patch⟩

private def shiftThree : State ≃ₜ State := ((move 1).trans (move 1)).trans (move 1)

private def badMinusWorld : BeltWorld State Sphere2 :=
  { world with
    endpoint := fun _ _ => shiftThree
    clearing := by
      intro _ _ _
      apply Set.disjoint_left.mpr
      rintro _ ⟨p,hp,rfl⟩ ⟨s,he⟩
      have h := congrArg (fun p : State => p.2.1) he
      change (0 : ℝ) = p.2.1 - 1 - 1 - 1 at h
      linarith [obstacle_tag_le p hp] }

private theorem badMinusStart (i : ℕ) (s : Sphere2) :
    minusSource badMinusWorld () i () s = initial 0 (-3*rate) s := by
  change (half,(3 : ℝ)-1-1-1,-3*rate,s) = (half,0,-3*rate,s)
  norm_num

private theorem badMinus_cleared (i : ℕ) (s : Sphere2) :
    minusSource badMinusWorld () i () s ∉ range (badMinusWorld.rawA (i+1) ()) := by
  rw [badMinusStart]
  rintro ⟨q,hq⟩
  have he := congrArg (fun p : State => p.2.2.1) hq
  change (0 : ℝ) = -3*rate at he
  linarith [rate_pos]

private theorem badMinus_misses (i : ℕ) (s : Sphere2) (t : ℝ) :
    badMinusWorld.flow.map t (minusSource badMinusWorld () i () s) ∉ badMinusWorld.level i := by
  rw [badMinusStart]
  intro h
  change (clock t half).val + (-3*rate+t*0^2*rate)=1 at h
  have hlt := clock_half_lt_one t
  nlinarith [rate_pos]

private theorem badMinus_plus_hits (i : ℕ) (s : Sphere2) :
    ∃ t : ℝ, badMinusWorld.flow.map t (plusSource badMinusWorld () i () s) ∈
      badMinusWorld.level i := by
  have hv : plusSource badMinusWorld () i () s = initial 3 0 s := by
    change (half,(0 : ℝ)+1+1+1,0,s) = (half,3,0,s)
    norm_num
  let H := fun t => height (modelMap t (initial 3 0 s))
  have hc : Continuous H := height_continuous.comp
    (modelMap_continuous.comp (continuous_id.prodMk continuous_const))
  have h0 : H 0 ≤ 1 := by
    change (clock 0 half).val + (0+0*3^2*rate) ≤ 1
    rw [clock_zero]
    norm_num [half]
  have h1 : 1 ≤ H 1 := by
    change 1 ≤ (clock 1 half).val + (0+1*3^2*rate)
    have he : (clock 1 half).val + rate = 1 := by unfold rate; ring
    nlinarith [rate_pos]
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show (1 : ℝ) ∈ Icc (H 0) (H 1) from ⟨h0,h1⟩)
  exact ⟨t,by rw [hv]; exact ht⟩

/-- In the shared belt-world fields, the original minus sphere clears
the ascending carrier, the plus source can reach the section, and the
full final complex delta holds. The minus source still misses the cut. -/
theorem model_delta_and_clearance_do_not_give_minus :
    ∃ G : BeltWorld State Sphere2, ∃ b : G.BAction, ∃ x : G.XAction b,
      ComplexDeltaR3 G x ∧ ∃ a : G.P 0, ∃ c : G.M 0,
        (∀ s, ∃ t : ℝ, G.flow.map t (plusSource G b 0 a s) ∈ G.level 0) ∧
        (∀ s, ∀ a' : G.P 1, minusSource G b 0 c s ∉ range (G.rawA 1 a')) ∧
        ∀ s (t : ℝ), G.flow.map t (minusSource G b 0 c s) ∉ G.level 0 := by
  refine ⟨badMinusWorld,(),(),model_complex_delta,(),(),badMinus_plus_hits 0,?_,badMinus_misses 0⟩
  intro s a
  cases a
  exact badMinus_cleared 0 s

end Poincare4D.R11F.R3.Reference
