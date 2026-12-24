import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_11_PostGuardNeckSweep4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- The retained-base clearer also preserves a postselected guard, provided that
the guard misses the current retained base. -/
theorem cdx24P2_hBase_step_of_postGuard
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra K_par : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hS1_own : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (l : Qv.Q.S.κ)
    (hParRet : Disjoint (S1.B.swarmRetainedBase S1.ρ l) K_par)
    (hLoc_disj_ret : ∀ (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
      Disjoint
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j}))
        (S1.B.swarmRetainedBase S1.ρ l))
    (p₀ : M) {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    (hSph_shell : Set.range (sph l).sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    {K_cur : Set M} (hK_cl : IsClosed K_cur)
    (hBase_sub_K : s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ⊆ K_cur)
    (hK_sub_obs : K_cur ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv))
    (hSph_avoid : Disjoint K_cur (Set.range (sph l).sphere.core))
    (hK_inter_ret : K_cur ∩ S1.B.swarmRetainedBase S1.ρ l ⊆ s24cBaseObs Qv K_par ∪ s24cLocalFillAt S1 l)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj_K : Disjoint (f '' parabLens2D) K_cur)
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D) (K_cur ∪ S1.B.swarmRetainedBase S1.ρ l) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f' p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  have hBase0 : s24cBaseObs Qv ∅ ∪ s24cLocalFillUnion S1 ⊆ K_cur :=
    (Set.union_subset_union_left _ (Set.union_subset_union_right _ (Set.empty_subset K_par))).trans hBase_sub_K
  have hK_ret0 : K_cur ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
      s24cBaseObs Qv ∅ ∪ s24cLocalFillAt S1 l := by
    intro y hy
    rcases hK_inter_ret hy with ((hV | hCr) | hPar) | hLoc
    · exact Or.inl (Or.inl (Or.inl hV))
    · exact Or.inl (Or.inl (Or.inr hCr))
    · exact False.elim (Set.disjoint_left.mp hParRet hy.2 hPar)
    · exact Or.inr hLoc
  exact sub24_stepC_hBase_step_empty Qv hLift outCaps probe ownProbe hCar_sub hProbe_sub hCresc_sub
    S1 hClear hS1_own sph l hLoc_disj_ret p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
    hS1_shell hSph_shell hK_cl hBase0 hK_sub_obs hSph_avoid hK_ret0 hf_cont hf_bdry hf_disj_K hf_shell

end
#print axioms cdx24P2_hBase_step_of_postGuard
end Poincare4DModern.Core
