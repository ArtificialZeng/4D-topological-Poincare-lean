import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_10_FrozenInterfaceAudit4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Two-wall preclear specification. It is intentionally a premise of the conditional assembly. -/
def Cdx24TwoWallPreclear : Prop :=
  ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (_hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (_hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (_hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (m : Qv.Q.S.κ) (sgn : Bool) (α_par ρ : ℝ)
    (hα : |α_par| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hA hB)
    (_hkind_eq : S1.kind k j = .parallelTorus m sgn α_par ρ hα hρ0 hρ hA hB)
    {η_r2W : ControlRadius} {c L : ℝ}
    (_hc : 0 < c) (_hL : 0 ≤ L) (_hcL : 2 * c + c * L ≤ 1)
    (_hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M} {K_avoid : Set M} (_hK_cl : IsClosed K_avoid)
    {ρ_c : ℝ} (_hρc0 : 0 < ρ_c) (_hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (_hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (_hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (_hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (_hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_avoid ∪ v0AllCapBdy Qv))
    (_hΦ_disj_tor : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      ((S1.t k).torusMap j '' modelPuncturedTorus4D))
    (_hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {f : Euc 2 → M} (_hf_cont : ContinuousOn f parabLens2D)
    (_hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (_hf_avoid : Disjoint (f '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv))
    (_hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀))
    (_hBand_avoid : ∀ θ φ : BoundaryS1, ∀ v : ClosedD2,
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ K_avoid ∧
      dist (r p₀) (r ((S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1))) < c * η_r2W (r p₀)),
    ∃ (α₁ α_s ε_w : ℝ),
      0 < α₁ ∧ α₁ < α_s ∧ α_s < 1 / 4 ∧ 0 < ε_w ∧ ε_w ≤ 1 / 32 ∧
      (∀ θ φ : BoundaryS1, α₁ ≤ r2bThetaAbsAlphaClamped θ.1 → α₁ ≤ r2bThetaAbsAlphaClamped φ.1 →
        (θ, φ) ∈ torusPunctured2D → ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_w →
          torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
          (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉ v0AllCapBdy Qv) ∧
      ∃ f' : Euc 2 → M,
        ContinuousOn f' parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f' '' parabLens2D) (K_avoid ∪ v0AllCapBdy Qv) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < c * η_r2W (r p₀)) ∧
        (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
          (r2bThetaAbsAlphaClamped θ.1 < α_s ∨ r2bThetaAbsAlphaClamped φ.1 < α_s) →
          ‖v‖ ≤ 1 + ε_w → f' p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v))

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1800000 in
/-- Single actual-sweep parallel torus step follows from the geometric two-wall preclear. -/
theorem cdx24_parTorSweepStep_of_wallPreclear
    (hWallClear : Cdx24TwoWallPreclear)
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅) :
    Cdx24ParTorSweepStepEmpty η_fill Qv hLift S1 sph := by
  classical
  intro l j hpar p₀ ρ_c Φ_col hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell hS1_shell hSph_shell
    K_ext hK_cl hBase_sub hK_sub hK_sph hK_ret hK_tor f hf_cont hf_bdry hf_disj hf_shell
  have hClear := hClearV3.1.1
  obtain ⟨ownProbe, hS1_own⟩ := hClearV3.1.2.2.2
  have hCL := hClearV3.2
  obtain ⟨K_avoid, hKavoid_cl, hKavoid_tor, hKext_eq⟩ :=
    cdx24_exact_sweep_obstacle_split Qv hLift hFull hCr_sub S1 hClear hCL l j hpar
      hK_cl hBase_sub hK_sub hK_ret hK_tor
  let K_pref := K_avoid ∪ S1.B.swarmRetainedBase S1.ρ l
  have hKpref_eq : K_ext ∪ S1.B.swarmRetainedBase S1.ρ l = K_pref ∪ v0AllCapBdy Qv := by
    rw [hKext_eq]
    ext y
    simp only [K_pref, Set.mem_union]
    tauto
  have hKpref_cl : IsClosed K_pref :=
    hKavoid_cl.union (s31c_retainedBase_isCompact Qv hLift S1 l).isClosed
  have hKext_sub_big : K_ext ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
    intro y hy
    rcases hK_sub hy with (hb | ht) | hl
    · exact Or.inl (Or.inl (hb.imp_right fun h => h.elim))
    · exact Or.inl (Or.inr ht)
    · exact Or.inr hl
  have hRet_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
  have hTor_S1 : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆
      (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]
    exact fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  have hΦ_disj_S1 : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (S1.T l).stage.toThickened.thickening :=
    hΦ_disj.mono_right (fun y hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩)))
  have hΦ_disj_pref : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (K_pref ∪ v0AllCapBdy Qv) :=
    hKpref_eq ▸ ((hΦ_disj.mono_right hKext_sub_big).union_right (hΦ_disj_S1.mono_right hRet_S1))
  have hKext_base := cdx24_round1_strict_base_avoid_noOwn Qv hLift outCaps probe
    hCar_sub hProbe_sub hCr_sub S1 hClear hCL l j hK_ret
  cases hk : S1.kind l j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
    obtain ⟨α₁, α_s, ε_w, hα₁0, hα₁lt, hαs_lt, hεw0, _, hWallFree,
      fw, hfw_c, hfw_b, hfw_d, hfw_s, hfw_noWall⟩ :=
      hWallClear Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint S1 hClear.2.2.1
        hClearV3.1.2.1 l j m sgn α ρ hα hρ0 hρ hA hB hk
        (c := 2 / 5) (L := 1 / 12) (by norm_num) (by norm_num) (by norm_num)
        (s24c_r1SlabClear_lipschitz η_fill) hKpref_cl hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
        hΦ_disj_pref (hΦ_disj_S1.mono_right hTor_S1) hΦ_shell hf_cont hf_bdry
        (hKpref_eq ▸ hf_disj) hf_shell
        (fun θ φ v hQ => by
          have hQ' : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by linarith
          have hmem : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈
              (S1.t l).torusMap j '' modelPuncturedTorus4D :=
            ⟨_, ⟨((θ, φ), v), ⟨hQ'.le, Set.mem_univ _⟩, rfl⟩, rfl⟩
          refine ⟨?_, hS1_shell (hTor_S1 hmem)⟩
          rintro (hK | hR)
          · exact Set.disjoint_left.mp hKavoid_tor hmem hK
          · exact cdx24_torus_strictQ_disj_retainedBase Qv hLift S1 l j hQ' v hR)
    have hfw_s' : fw '' parabLens2D ⊆
        {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
      rintro y ⟨p, hp, hEq⟩
      change dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)
      rw [← hEq]
      exact hfw_s p hp
    obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ :=
      cdx24_round1_torus_finish_after_walls Qv hLift ownProbe S1 hS1_own l j (sph l) p₀
        hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell hS1_shell hSph_shell
        hKavoid_cl hKext_eq hKavoid_tor hKext_sub_big hK_sph.symm hKext_base
        hα₁0 hα₁lt hαs_lt hεw0 hWallFree (fw := fw) hfw_c hfw_b (hKpref_eq.symm ▸ hfw_d)
        hfw_s' hfw_noWall
    exact ⟨f', hf'_c, hf'_b, hf'_d, fun p hp => hf'_s ⟨p, hp, rfl⟩⟩
end

/-- The geometric two-wall preclear suffices for the full ClosedLoc/NoPar assembly.
The target here intentionally is not the frozen V3 leaf. -/
theorem cdx24_closedLoc_noPar_of_wallPreclear (hW : Cdx24TwoWallPreclear) :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar := by
  apply cdx24_v3_closedLoc_noPar_of_parTorSweepStep
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClearV3 sph
  exact cdx24_parTorSweepStep_of_wallPreclear hW Qv hLift hFull oc probe
    (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
    (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left))
    (Set.subset_union_right.trans Set.subset_union_left)
    S1 hClearV3 sph

#print axioms cdx24_parTorSweepStep_of_wallPreclear
#print axioms cdx24_closedLoc_noPar_of_wallPreclear
end Poincare4DModern.Core
