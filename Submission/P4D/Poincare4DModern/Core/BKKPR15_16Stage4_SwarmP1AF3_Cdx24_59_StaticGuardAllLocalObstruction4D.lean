import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_58_StaticGuardConnectedObstruction4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The actual Whitney core is covered by the unguarded Step-C obstacle
when all its punctures are local fills. -/
theorem cdx24_whitney_sub_emptyObs_of_allLocal
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (hLocal : ∀ j, ¬ S1.isParTorus l j) :
    Set.range (Qv.Q.S.whitney l).core ⊆ s24cStage1Obs Qv hLift S1 ∅ := by
  rintro y ⟨u,rfl⟩
  let p : StandardHandle := (u,⟨0,mem_closedBall_self zero_le_one⟩)
  have he : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) = (Qv.Q.S.whitney l).core u :=
    S1.B.swarmF_core_eq S1.ρ l u
  rw [← he]
  by_cases hr : ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖(u : Euc 2) - (S1.C l).u j‖
  · refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l,?_⟩))
    rw [S1.stage1_thickening_eq l]
    exact Or.inl ⟨_,⟨p,hr,rfl⟩,rfl⟩
  · push Not at hr
    obtain ⟨j,hj⟩ := hr
    refine Or.inr (Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr ⟨j,?_⟩⟩)
    cases hk : S1.kind l j with
    | parallelTorus => exact False.elim (hLocal j (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk]))
    | localFill => exact ⟨_,⟨p,hj.le,rfl⟩,rfl⟩

/-- On the all-local-fill branch, a full-protecting static disjoint guard
cannot exist at a nonempty corner label when the native extra obstacle
includes the punctured parallel family. The genuine exact cap output on
this branch is already available via the hit-free route, so this result
rules out only the static-guard strategy. -/
theorem cdx24_no_staticFullGuard_allLocal
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hLocal : ∀ l j, ¬ S1.isParTorus l j) (l : Qv.Q.S.κ)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra Z_punc : Set M}
    (hClear : V0Stage1ClearV3 ε Z_extra S1)
    (hPunc : Cdx24PuncturedShellCover Qv hLift Z_punc)
    (hPunc_sub : Z_punc ⊆ Z_extra) :
    ¬ ∃ K_par : Set M, Cdx24P2PostGuard S1 K_par ∧ Cdx24FullTorProtected S1 K_par := by
  let α : ℝ := 1 / 200
  let ρ : ℝ := α / 8
  have hα0 : 0 < α := by norm_num [α]
  have hα : α ≤ 1 / 200 := le_rfl
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρ : ρ ≤ α/8 := le_rfl
  let T := SwarmV5.swarmLiftParTorus Qv hLift l false
    (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)
  let z : ℝ → Euc4 := fun t => torusThickMap (rotAngle2D t torusBaseE0) torusBaseE0 0
  have hz (t : ℝ) : z t ∈ swarmFullThickTorus4D :=
    ⟨_,_,_,by rw [norm_rotAngle2D,norm_torusBaseE0],norm_torusBaseE0,by simp,rfl⟩
  have hrot : Continuous (fun t => rotAngle2D t torusBaseE0) := by
    simp only [rotAngle2D_torusBaseE0]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  have hzc : Continuous z := by
    have heq : z = fun t => euc2ProdToEuc4 (rotAngle2D t torusBaseE0,torusBaseE0) := by
      funext t; simp [z,torusThickMap]
    rw [heq]
    exact euc2ProdToEuc4CLM.continuous.comp (hrot.prodMk continuous_const)
  let γ : ℝ → M := T.torusMap ∘ z
  have hγc : Continuous γ := by
    rw [← continuousOn_univ]
    exact T.htor_cd.continuousOn.comp hzc.continuousOn fun t _ => T.htor_dom_full (hz t)
  have hE : cdx24ParallelExteriorUnion S1 = ∅ := by
    ext y; constructor
    · intro hy
      obtain ⟨c,_⟩ := Set.mem_iUnion.mp hy
      exact False.elim (hLocal c.1 c.2.1 c.2.2)
    · exact False.elim
  have hNeck : cdx24Neck516Union S1 = ∅ := by
    ext y; constructor
    · intro hy
      obtain ⟨c,_⟩ := Set.mem_iUnion.mp hy
      exact False.elim (hLocal c.1 c.2.1 c.2.2)
    · exact False.elim
  have havoid (t : ℝ) : γ t ∉ s24cBaseObs Qv ∅ :=
    s24c_06c4_zeroV_parTorus_avoid_baseObs_empty Qv hLift hFull l false hα0 hα hρ0 hρ
      (by rw [norm_rotAngle2D,norm_torusBaseE0]) norm_torusBaseE0
  have hγ0 : γ 0 ∈ Set.range (Qv.Q.S.whitney l).core := by
    have hsh := s24c_parTorus_subset_modelParTorusShell false hα0 hα hρ0 hρ ⟨z 0,hz 0,rfl⟩
    have hq : swarmParTorusMap false α ρ (z 0) ∈ DiffTop.ModelWhitneyQuarter := by
      simp only [z,rotAngle2D_zero]
      exact (swarmParTorusMap_mem_whitneyQuarter_iff false (extra05_abs_le_16_of_le hα0 hα)
        hρ0 (extra05_rho_le_32_of_le hα hρ) norm_torusBaseE0 norm_torusBaseE0
        (show ‖(0 : Euc 2)‖ ≤ 1 by simp)).2 ⟨rfl,rfl⟩
    change T.torusMap (z 0) ∈ _
    rw [T.torusMap_eq]
    exact v5geom_whitney_covers_modelQuarter_in_thickening Qv hLift l hsh.1 hq
  have hz1 : z 1 ∈ modelPuncturedTorus4D := by
    refine ⟨((⟨rotAngle2D 1 torusBaseE0,by rw [mem_sphere_zero_iff_norm,norm_rotAngle2D,norm_torusBaseE0]⟩,
      ⟨torusBaseE0,mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩),
      ⟨0,mem_closedBall_self zero_le_one⟩),⟨?_,Set.mem_univ _⟩,rfl⟩
    change (1/16:ℝ) ≤ ‖rotAngle2D 1 torusBaseE0-torusBaseE0‖^2 + ‖torusBaseE0-torusBaseE0‖^2
    have hsin : (1/2:ℝ) < Real.sin 1 := by linarith [Real.sin_gt_sub_cube (by norm_num : (0:ℝ)<1)]
    have hc : |(rotAngle2D 1 torusBaseE0-torusBaseE0) 1| = Real.sin 1 := by
      rw [rotAngle2D_torusBaseE0]; simp [torusBaseE0,abs_of_pos (by linarith : 0 < Real.sin 1)]
    have hl : Real.sin 1 ≤ ‖rotAngle2D 1 torusBaseE0-torusBaseE0‖ := by
      rw [← hc]; exact Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1
    nlinarith [sq_nonneg ‖torusBaseE0-torusBaseE0‖]
  have hγ1p : γ 1 ∈ Z_punc := hPunc l false hα0 hα hρ0 hρ ⟨z 1,hz1,rfl⟩
  have hγ1 : γ 1 ∉ s24cStage1Obs Qv hLift S1 ∅ := by
    intro h
    rw [cdx24_emptyObs_eq_base_residual_exterior,hE] at h
    rcases h with (hb | hr) | he
    · exact havoid 1 hb
    · rcases hr with (hl | hR) | hn
      · obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hl
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
        cases hk : S1.kind m j with
        | parallelTorus => simp [hk] at hj
        | localFill =>
          simp only [hk] at hj
          exact Set.disjoint_left.mp ((cdx24_native_clear_punctured_shell S1 hPunc_sub hClear).2 m j (hLocal m j)) hj hγ1p
      · obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hR
        exact Set.disjoint_left.mp ((cdx24_native_clear_punctured_shell S1 hPunc_sub hClear).1 m) hm hγ1p
      · rw [hNeck] at hn; exact hn.elim
    · exact he.elim
  apply cdx24_no_staticPostGuard_of_connected_crossing hFull S1
    ((isPreconnected_Icc : IsPreconnected (Icc (0:ℝ) 1)).image γ hγc.continuousOn)
  · rintro _ ⟨t,_,rfl⟩
    apply cdx24_fullParUnion_sub_exactClosed
    refine Set.mem_iUnion.mpr ⟨l,swarmParTorusMap false α ρ (z t),⟨false,α,ρ,hα0,hα,hρ0,hρ,z t,hz t,rfl⟩,?_⟩
    change _ = T.torusMap (z t)
    rw [T.torusMap_eq]
  · rw [hE,Set.union_empty,Set.disjoint_left]
    rintro _ ⟨t,_,rfl⟩ ht
    exact havoid t ht
  · exact ⟨γ 0,⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩,cdx24_whitney_sub_emptyObs_of_allLocal S1 l (hLocal l) hγ0⟩
  · exact ⟨γ 1,⟨1,⟨zero_le_one,le_rfl⟩,rfl⟩,hγ1⟩

end
#print axioms cdx24_whitney_sub_emptyObs_of_allLocal
#print axioms cdx24_no_staticFullGuard_allLocal
end Poincare4DModern.Core
