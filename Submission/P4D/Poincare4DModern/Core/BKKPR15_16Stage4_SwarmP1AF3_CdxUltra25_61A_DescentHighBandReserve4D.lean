import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60A_RadialDescentCorridor4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellWideGlobalGNInterface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The angularly moved portion of the new radial descent actually
uses the existing high-band reserve on the selected glued neck family.
Thus it avoids all glued necks, not merely all torus shell images. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdxUltra25_descent_changed_mem_highBand
    {τ φ δ a b lo hi e margin : ℝ}
    (htlo : 0 ≤ lo) (ht : lo < hi)
    (hτ : |τ|+δ ≤ 1/16)
    (ha : 1 < a) (halo : a ≤ lo) (hb : b ≤ 1+2*e)
    (he : 0 ≤ e) (he' : e ≤ 1/64) (heMargin : e ≤ margin)
    {z : Euc4} (hz : z ∈ cdxUltra25_radialDescentBand τ φ δ a b)
    (hchanged : cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi z ≠ z) :
    cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi z ∈
      Metric.cthickening margin cdxUltra25_highBandTorus := by
  obtain ⟨α,ψ,v,hα,hψ,hva,hvb,rfl⟩ := hz
  let R := ‖v‖
  let u : Euc 2 := R⁻¹ • v
  have hR : 0 < R := ha.trans_le hva |>.trans' zero_lt_one
  have hu : ‖u‖ = 1 := by
    dsimp [u,R]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (ne_of_gt hR)]
  have hRu : R • u = v := by
    dsimp [u]
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
  have hα' : |α| ≤ 1/16 := by
    have h := abs_add_le (α-τ) τ
    rw [sub_add_cancel] at h
    linarith
  have hPath :
      torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v ∈
        s31cMerTubeModelPath false α ψ R a a := by
    refine ⟨α,ψ,R,u,hu,?_,Or.inl ⟨⟨le_rfl,?_⟩,⟨min_le_left _ _,le_max_left _ _⟩,rfl⟩⟩
    · simp only [s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte,hRu]
    · linarith [(abs_le.mp hα').2]
  exact cdxUltra25_radialTaper_changed_merTube_mem_highBand htlo ht hα'
    ha le_rfl hva halo (hvb.trans hb) he he' heMargin hPath hchanged

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor η_branch η_arm : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}

/-- The exact moved part of a radial descent belongs to the actual
closed high-band reserve, and hence avoids the selected neck family,
even if its radial height differs from that of other shells. -/
theorem cdxUltra25_descent_moved_clear_actual_necks
    (GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W)
    (p : S2BPuncIdx Sel) {δ a b lo hi : ℝ}
    (htlo : 0 ≤ lo) (ht : lo < hi)
    (hτ : |W.old.τ_star p|+δ ≤ 1/16)
    (ha : 1 < a) (halo : a ≤ lo) (hb : b ≤ 1+2*W.old.ε_s p) :
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let tw := cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi
    let E := (S1.t t.1).torusMap t.2.1 ''
      (tw '' (cdxUltra25_radialDescentBand (W.old.τ_star p) (W.old.φ_star p) δ a b ∩
        {z | tw z ≠ z}))
    E ⊆ W.Z ∧
    Disjoint E (⋃ q, (GN.glued q).K_neck) ∧
    Disjoint E (cdxUltra25_genericCoreSeamUnion G) := by
  intro t tw E
  have hp := W.old.hp_params p
  have hsub : E ⊆ W.Z := by
    rintro _ ⟨_,⟨z,⟨hz,hchg⟩,rfl⟩,rfl⟩
    exact W.band_sub p ⟨_,cdxUltra25_descent_changed_mem_highBand htlo ht hτ ha halo hb
      hp.hεs0.le hp.hεs_le le_rfl hz hchg,rfl⟩
  exact ⟨hsub,disjoint_iUnion_right.mpr fun q =>
    (GN.hKneck_disj_highBand q).symm.mono_left hsub,W.hZclear.mono_left hsub⟩

end Actual

#print axioms cdxUltra25_descent_changed_mem_highBand
#print axioms cdxUltra25_descent_moved_clear_actual_necks
end Poincare4DModern.Core
