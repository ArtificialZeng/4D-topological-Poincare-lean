import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_23_PrefixCutoff4D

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
/-- One actual Pass-2B neck removal, preserving the inner guard under the
two-guard monotonicity premise. The cutoff and both positive endpoint margins
are constructed after the continuous filling; no uniform angular cutoff is needed. -/
theorem cdx24P2_narrowShell_monotone_neck_step
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift) (probe : Sub24ForeignBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {ε₀ : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra K_par : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe : probe.Z_probe ⊆ Z_extra)
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε₀ Z_extra S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (hp : S1.isParTorus l j)
    (hParRet : Disjoint (S1.B.swarmRetainedBase S1.ρ l) K_par)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hKpar_cl : IsClosed K_par)
    (hMono : ∀ (a b : BoundaryS1 × BoundaryS1) (v w : ClosedD2),
      a ∈ torusPunctured2D → b ∈ torusPunctured2D →
      (S1.t l).torusMap j (torusThickMap a.1.1 a.2.1 v.1) ∈ K_par →
      cdx24P2AngularEnergy a ≤ cdx24P2AngularEnergy b →
      (S1.t l).torusMap j (torusThickMap b.1.1 b.2.1 w.1) ∈ sub24NarrowClosedShellUnion Qv)
    (sph_l : S24CRound1SphereOne Qv hLift S1 l ∅)
    (p₀ : M)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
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
    (hSph_shell : Set.range sph_l.sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    {K_ext : Set M} (hK_ext_cl : IsClosed K_ext)
    (hKext_sub_obs : K_ext ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv))
    (hSph_avoid : Disjoint (Set.range sph_l.sphere.core) K_ext)
    (hK_ret : K_ext ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
      s24cBaseObs Qv K_par ∪ s24cLocalFillAt S1 l ∪
        ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D)
    (hK_tor : K_ext ∩ ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆ s24cBaseObs Qv K_par)
    {fw : Euc 2 → M}
    (hfw_c : ContinuousOn fw parabLens2D)
    (hfw_b' : ∀ p ∈ parabLensBdry2D, fw p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hfw_d0 : Disjoint (fw '' parabLens2D) (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l))
    (hfw_s : fw '' parabLens2D ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    (hOuter : Disjoint (fw '' parabLens2D) (sub24NarrowClosedShellUnion Qv)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D) (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l ∪
        (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
      f' '' parabLens2D ⊆ {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  classical
  by_cases hNoHit : Disjoint (fw '' parabLens2D) ((S1.t l).torusMap j '' modelPuncturedTorus4D)
  · exact ⟨fw,hfw_c,hfw_b',hfw_d0.union_right hNoHit,hfw_s⟩
  obtain ⟨y,hyX,hyTor⟩ := Set.not_disjoint_iff.mp hNoHit
  obtain ⟨z,⟨⟨⟨θ,φ⟩,v⟩,⟨hq,_⟩,rfl⟩,rfl⟩ := hyTor
  obtain ⟨β,hβ,hPrefix,hContacts⟩ := cdx24P2_narrowShell_prefix_cutoff S1 hKind
    hClear.1.2.2.1 (isCompact_parabLens2D.image_of_continuousOn hfw_c).isClosed
    hKpar_cl hOuter l j hp hMono
  have hβmin : (1 / 16 : ℝ) < β := hq.trans_lt (hContacts θ φ v hq hyX)
  exact cdx24P2_postGuard_parTor_prefix Qv hLift hFull oc probe S1 hCar hProbe hCr
    hClear l j hp hParRet hβmin hβ hPrefix sph_l p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
    hΦ_disj hΦ_shell hS1_shell hSph_shell hK_ext_cl hKext_sub_obs hSph_avoid
    hK_ret hK_tor hfw_c hfw_b' hfw_d0 hfw_s hContacts

end
#print axioms cdx24P2_narrowShell_monotone_neck_step
end Poincare4DModern.Core
