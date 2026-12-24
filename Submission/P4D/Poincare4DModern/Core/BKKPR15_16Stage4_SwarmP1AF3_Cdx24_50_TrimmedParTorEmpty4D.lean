import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_49_TrimmedStrictBase4D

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
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- The sweep obstacle with smooth local trims. It still contains every
actual Stage-1 thickening, but not the unnecessary closed normal faces. -/
def cdx24Stage1ObsTrim (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (T : Cdx24TrimmedLocalFamily S1) (K_par : Set M) : Set M :=
  s24cBaseObs Qv K_par ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪ T.union

lemma cdx24_stage1ObsTrim_sub (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (T : Cdx24TrimmedLocalFamily S1) (K_par : Set M) :
    cdx24Stage1ObsTrim S1 T K_par ⊆ s24cStage1Obs Qv hLift S1 K_par :=
  Set.union_subset_union_right _ T.union_sub

/-- Any actual accumulated obstacle in the empty-shell sweep splits into a closed set
disjoint from the current torus and the two cap-boundary walls. The retained-base and
current-torus intersection conditions eliminate those two components from the cover. -/
theorem cdx24_trimmed_sweep_obstacle_split
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (T : Cdx24TrimmedLocalFamily S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hpar : S1.isParTorus l j)
    {K_ext : Set M} (hK_cl : IsClosed K_ext)
    (hBase_sub : s24cBaseObs Qv ∅ ∪ T.union ⊆ K_ext)
    (hK_sub : K_ext ⊆ cdx24Stage1ObsTrim S1 T ∅)
    (hK_ret : K_ext ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
      s24cBaseObs Qv ∅ ∪ T.atLabel l ∪
        ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D)
    (hK_tor : K_ext ∩ ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆ s24cBaseObs Qv ∅) :
    ∃ K_avoid : Set M, IsClosed K_avoid ∧
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_avoid ∧
      K_ext = K_avoid ∪ v0AllCapBdy Qv := by
  let K_for : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ l}, (S1.T m.1).stage.toThickened.thickening
  let K_prev : Set M := ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D
  let Z_other := T.union ∪ K_for ∪ K_prev
  have hKfor_cl : IsClosed K_for :=
    ((s24c_stage1_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
      (S1.T m.1).stage.toThickened.isCompact_thickening.isClosed
  have hKprev_cl : IsClosed K_prev :=
    isClosed_iUnion_of_finite fun j' =>
      (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t l).htor_cd j'.1).continuousOn.mono ((S1.t l).htor_dom j'.1))).isClosed
  have hZcl : IsClosed Z_other := (T.union_closed.union hKfor_cl).union hKprev_cl
  have hZdisj : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) Z_other :=
    Disjoint.union_right (Disjoint.union_right (T.union_disj_parallel l j hpar).symm
      (disjoint_iUnion_right.mpr fun m => (S1.stage1_pw (Ne.symm m.2)).mono_left (by
        intro y hy
        change y ∈ (S1.T l).stage.toThickened.thickening
        rw [S1.stage1_thickening_eq l]
        exact Or.inr (Set.mem_iUnion.mpr ⟨j,hy⟩))))
      (disjoint_iUnion_right.mpr fun i => (S1.t l).htor_pw (Ne.symm i.2))
  obtain ⟨K_avoid₀, hAcl, hAdisj, hEq⟩ :=
    cdx24_accumulated_obstacle_split Qv hLift hFull hCr_sub S1 hClear l j hZcl hZdisj
  have hSub : K_ext ⊆ s24cBaseObs Qv ∅ ∪ Z_other := by
    intro y hy
    rcases hK_sub hy with (hb | hT) | hloc
    · exact Or.inl hb
    · rcases Set.mem_iUnion.mp hT with ⟨m, hm⟩
      by_cases hml : m = l
      · subst m
        rw [S1.stage1_thickening_eq l] at hm
        rcases hm with hr | htor
        · rcases hK_ret ⟨hy, hr⟩ with (hb | hlf) | hp
          · exact Or.inl hb
          · exact Or.inr (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hlf⟩)))
          · exact Or.inr (Or.inr hp)
        · rcases Set.mem_iUnion.mp htor with ⟨j', hj'⟩
          by_cases hj : j' = j
          · subst j'; exact Or.inl (hK_tor ⟨hy, hj'⟩)
          · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨j', hj⟩, hj'⟩))
      · exact Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, hm⟩)))
    · exact Or.inr (Or.inl (Or.inl hloc))
  have hBdy_sub : v0AllCapBdy Qv ⊆ K_ext := by
    intro y hy
    apply hBase_sub
    left
    rw [cdx24_baseObs_empty_split]
    exact Or.inr hy
  refine ⟨K_ext ∩ K_avoid₀, hK_cl.inter hAcl,
    hAdisj.mono_right Set.inter_subset_right, ?_⟩
  ext y
  constructor
  · intro hy
    have hy' := hSub hy
    rw [hEq] at hy'
    exact hy'.elim (fun h => Or.inl ⟨hy, h⟩) Or.inr
  · rintro (h | h)
    · exact h.1
    · exact hBdy_sub h

end
#print axioms cdx24_stage1ObsTrim_sub
#print axioms cdx24_trimmed_sweep_obstacle_split
section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

def Cdx24ParTorSweepStepTrimmedEmpty
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (T : Cdx24TrimmedLocalFamily S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅) : Prop :=
  ∀ (l : Qv.Q.S.κ) (j : Fin (S1.C l).g), S1.isParTorus l j →
    ∀ (p₀ : M) {ρ_c : ℝ} {Φ_col : Euc4 → M},
    0 < ρ_c → ρ_c < 1 / 4 →
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) →
    Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)) →
    (∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) →
    (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} →
    Set.range (sph l).sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} →
    ∀ {K_ext : Set M}, IsClosed K_ext →
      s24cBaseObs Qv ∅ ∪ T.union ⊆ K_ext →
      K_ext ⊆ cdx24Stage1ObsTrim S1 T ∅ →
      Disjoint K_ext (Set.range (sph l).sphere.core) →
      K_ext ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
        s24cBaseObs Qv ∅ ∪ T.atLabel l ∪
          ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D →
      K_ext ∩ ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆ s24cBaseObs Qv ∅ →
      ∀ {f : Euc 2 → M}, ContinuousOn f parabLens2D →
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
        Disjoint (f '' parabLens2D) (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l) →
        (∀ p ∈ parabLens2D,
          dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) →
        ∃ f' : Euc 2 → M,
          ContinuousOn f' parabLens2D ∧
          (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
          Disjoint (f' '' parabLens2D)
            (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l ∪ (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
          (∀ p ∈ parabLens2D,
            dist (r p₀) (r (f' p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))

set_option maxHeartbeats 1800000 in
/-- Single actual-sweep parallel torus step follows from the geometric two-wall preclear. -/
theorem cdx24_parTorSweepStep_trimmed_empty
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
    (hClearV3 : V0Stage1ClearV3 ε Z_extra S1)
    (T : Cdx24TrimmedLocalFamily S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅) :
    Cdx24ParTorSweepStepTrimmedEmpty η_fill Qv hLift S1 T sph := by
  classical
  intro l j hpar p₀ ρ_c Φ_col hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell hS1_shell hSph_shell
    K_ext hK_cl hBase_sub hK_sub hK_sph hK_ret hK_tor f hf_cont hf_bdry hf_disj hf_shell
  have hClear := hClearV3.1
  obtain ⟨ownProbe, hS1_own⟩ := hClearV3.2.2.2
  obtain ⟨K_avoid, hKavoid_cl, hKavoid_tor, hKext_eq⟩ :=
    cdx24_trimmed_sweep_obstacle_split Qv hLift hFull hCr_sub S1 hClear T l j hpar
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
    · exact Or.inr (T.union_sub hl)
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
  have hKext_base := cdx24_round1_strict_base_avoid_trimmed Qv hLift outCaps probe
    (Set.empty_subset Z_extra) hCar_sub hProbe_sub hCr_sub S1 hClear T l j hK_ret
  cases hk : S1.kind l j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
    obtain ⟨α₁, α_s, ε_w, hα₁0, hα₁lt, hαs_lt, hεw0, _, hWallFree,
      fw, hfw_c, hfw_b, hfw_d, hfw_s, hfw_noWall⟩ :=
      cdx24_twoWallPreclear_uncond Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint S1 hClear.2.2.1
        hClearV3.2.1 l j m sgn α ρ hα hρ0 hρ hA hB hk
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
#print axioms cdx24_parTorSweepStep_trimmed_empty
end Poincare4DModern.Core
