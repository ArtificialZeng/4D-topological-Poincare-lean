import R10FBetaWitnessR42
import R10FBetaSepR42
import Lean

noncomputable section
set_option autoImplicit false
open Set Metric Topology Function

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 ActualStableStage ActualBetaDesignR4 CorrectedPresentation
open CoreCassonTarget (NoTerminalVertices rootKinks)
open GlobalSelfPlumbing (normalRadius)
open FiniteKinkPorts (outerRadius)
open R42

open Lean in
private def frozenWitnessName (field : String) : Name :=
  ((Name.num `_private.RGCActualBetaWitness 0) ++ `Poincare4D.ActualBetaDesignR4).str field

open Lean in
local elab "explicit_betacut_bounds" : term => pure (mkConst (frozenWitnessName "betaCut_bounds"))

open Lean in
local elab "explicit_innercut_spec" : term => pure (mkConst (frozenWitnessName "cut₀_spec"))

/-- The radial slab of the accepted standalone beta model has a bare gap
that escapes along its open normal disk. -/
theorem explicit_bareGap_not_compact (T : LevelTree) (hT : NoTerminalVertices T) :
    ∃ j : (actualBetaPresentationR4 T hT).Unexplored,
      ¬ IsCompact ((actualBetaPresentationR4 T hT).bareGap j) := by
  let D := definingData T hT
  let B := actualBetaPresentationR4 T hT
  let e := actualRetainedHomeomorph D rfl
  obtain ⟨ha,hab,hbR⟩ := explicit_betacut_bounds T hT
  obtain ⟨r,har,hrb⟩ := exists_between hab
  have hr : 0 < r := ha.trans har
  have hnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  let base : closedBall (0 : ℂ) (outerRadius (rootKinks T)) :=
    ⟨(r : ℂ),mem_closedBall_zero_iff.mpr (by rw [hnorm]; exact (hrb.trans hbR).le)⟩
  let raw (v : ball (0 : ℂ) normalRadius) : rawRetained D :=
    ⟨(base,⟨v.val,ball_subset_closedBall v.2⟩), by
      rintro (h | h)
      · exact (mem_ball_zero_iff.mp v.2).ne h
      · exact (explicit_innercut_spec T hT).2.2 _ (by
          change _ ≤ ‖(r : ℂ)‖
          rw [hnorm]
          exact har.le) h⟩
  let k : ball (0 : ℂ) normalRadius → D.Retained := e ∘ raw
  have hk : Continuous k := e.continuous.comp
    ((continuous_const.prodMk (continuous_subtype_val.subtype_mk _)).subtype_mk _)
  have hu (v : ball (0 : ℂ) normalRadius) : k v ∈ B.Unexplored := by
    intro h
    exact h ⟨k v,⟨raw v,⟨by change _ < ‖(r : ℂ)‖; rwa [hnorm],
      by change ‖(r : ℂ)‖ < _; rwa [hnorm]⟩,rfl⟩,rfl⟩
  let zero : ball (0 : ℂ) normalRadius := ⟨0,mem_ball_self (by norm_num [normalRadius])⟩
  let j : B.Unexplored := ⟨k zero,hu zero⟩
  have hkG : range k ⊆ B.bareGap j := by
    haveI : PreconnectedSpace (ball (0 : ℂ) normalRadius) :=
      isPreconnected_iff_preconnectedSpace.mp (convex_ball _ _).isPreconnected
    exact ((isPreconnected_range hk).subset_connectedComponentIn (mem_range_self zero)
      (by rintro _ ⟨v,rfl⟩; exact hu v)).trans subset_closure
  refine ⟨j,?_⟩
  intro hC
  let ρ : D.Retained → ℝ := fun x => ‖(e.symm x).val.2.val‖
  have hρ : Continuous ρ :=
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp e.symm.continuous))).norm
  obtain ⟨x,hx,hm⟩ := hC.exists_isMaxOn ⟨k zero,hkG (mem_range_self _)⟩ hρ.continuousOn
  have hxR : ρ x < normalRadius :=
    lt_of_le_of_ne (mem_closedBall_zero_iff.mp (e.symm x).val.2.2)
      (fun h => (e.symm x).2 (Or.inl h))
  let b := (ρ x + normalRadius) / 2
  have hxb : ρ x < b := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    simpa only [mul_two] using add_lt_add_right hxR (ρ x)
  have hb : 0 < b := lt_of_le_of_lt (norm_nonneg _) hxb
  have hbR : b < normalRadius := by
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    simpa only [mul_two] using add_lt_add_left hxR normalRadius
  have hbN : ‖(b : ℂ)‖ = b := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
  let v : ball (0 : ℂ) normalRadius := ⟨(b : ℂ),mem_ball_zero_iff.mpr (by rwa [hbN])⟩
  have hm' := hm (hkG (mem_range_self v))
  have hv : ρ (k v) = b := by
    change ‖(e.symm (e (raw v))).val.2.val‖ = b
    rw [e.symm_apply_apply]
    exact hbN
  change ρ (k v) ≤ ρ x at hm'
  rw [hv] at hm'
  exact hxb.not_ge hm'

theorem explicit_beta_not_proper (T : LevelTree) (hT : NoTerminalVertices T) :
    ¬ IsProperMap (actualBetaPresentationR4 T hT).q := by
  intro hp
  obtain ⟨j,hj⟩ := explicit_bareGap_not_compact T hT
  let B := actualBetaPresentationR4 T hT
  have hmem : j.val ∈ B.bareGap j := subset_closure (mem_connectedComponentIn j.2)
  exact hj ((hp.isCompact_preimage (isCompact_singleton (x := B.q j.val))).of_isClosed_subset
    isClosed_closure (fun _ hz => bareGap_q_constant B j hz hmem))

end Poincare4D.R10F.R43
