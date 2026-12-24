import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61A_DescentCoreMargin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Reserve the *whole compact* tapered descent before choosing the
body. A single pre-shell-size ceiling controls the fixed obstacles,
the actual generic cores and every full attaching seam. This is the
additional compact obstacle admissible for the existing wide-plan
and retained-body reservation constructions. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdxUltra25_radialDescentBand_compact (τ φ δ a b : ℝ) :
    IsCompact (cdxUltra25_radialDescentBand τ φ δ a b) := by
  let K := (Icc (τ-δ) (τ+δ) ×ˢ Icc (φ-δ) (φ+δ)) ×ˢ
    (Metric.closedBall (0:Euc 2) b ∩ {v : Euc 2 | a ≤ ‖v‖})
  have hv : IsCompact (Metric.closedBall (0:Euc 2) b ∩ {v : Euc 2 | a ≤ ‖v‖}) :=
    (isCompact_closedBall _ _).of_isClosed_subset
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm)) inter_subset_left
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod hv
  let F (p : (ℝ × ℝ) × Euc 2) := torusThickMap (rotAngle2D p.1.1 torusAntiE0)
    (rotAngle2D p.1.2 torusBaseE0) p.2
  have hF : Continuous F :=
    s32c_torusThickMap_continuous.comp
      (((contDiff_rotAngle2D.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const)).prodMk
        (contDiff_rotAngle2D.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const))).prodMk
        continuous_snd)
  have heq : F '' K = cdxUltra25_radialDescentBand τ φ δ a b := by
    ext z
    constructor
    · rintro ⟨⟨⟨α,ψ⟩,v⟩,⟨⟨hα,hψ⟩,hv₁,hv₂⟩,rfl⟩
      exact ⟨α,ψ,v,abs_le.mpr ⟨by linarith [hα.1],by linarith [hα.2]⟩,
        abs_le.mpr ⟨by linarith [hψ.1],by linarith [hψ.2]⟩,hv₂,
        mem_closedBall_zero_iff.mp hv₁,rfl⟩
    · rintro ⟨α,ψ,v,hα,hψ,ha,hb,rfl⟩
      exact ⟨((α,ψ),v),⟨⟨⟨by linarith [(abs_le.mp hα).1],by linarith [(abs_le.mp hα).2]⟩,
        ⟨by linarith [(abs_le.mp hψ).1],by linarith [(abs_le.mp hψ).2]⟩⟩,
        mem_closedBall_zero_iff.mpr hb,ha⟩,rfl⟩
  rw [←heq]
  exact hK.image hF

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))

theorem cdxUltra25_exists_descent_reserve_margin
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    {thetaMin : ℝ} (htMin : 0 < thetaMin) (htMinhi : thetaMin ≤ 1/16) :
    ∃ lim : ℝ, 0 < lim ∧
      ∀ {τ φ δ a b lo hi e : ℝ},
        thetaMin ≤ τ-δ → |τ|+δ ≤ 1/16 → |φ|+δ ≤ 1/8 →
        1 < a → a ≤ lo → 0 ≤ lo → lo < hi → b ≤ 1+2*e → 0 ≤ e → e < lim →
        let E := cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi ''
          cdxUltra25_radialDescentBand τ φ δ a b
        let L := (S1.t t.1).torusMap t.2.1 '' E
        E ⊆ V.V_inj t ∧ L ⊆ V.U_tor t ∧ IsCompact L ∧
        Disjoint L (cdxUltra25_genericCoreSeamUnion G) ∧
        Disjoint L (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
        Disjoint L (⋃ l, (S1.T l).stage.toThickened.thickening) ∧
        HasControlDiameter r η_tor L := by
  obtain ⟨a_fixed,hfixed,HF⟩ := cdxUltra25_exists_descent_ambient_margin (sep:=sep) hFull hCr hClear V t
  obtain ⟨a_core,hcore,HC⟩ := cdxUltra25_lowDescent_core_margin G t.1 t.2.1 htMin htMinhi
  obtain ⟨a_high,hhigh,HH⟩ := cdxUltra25_highBand_uniform_core_margin G t.1 t.2.1
  let lim := min (min a_fixed a_core) (min a_high (1/64))
  refine ⟨lim,lt_min (lt_min hfixed hcore) (lt_min hhigh (by norm_num)),?_⟩
  intro τ φ δ a b lo hi e hτlo hτhi hφ ha halo htlo ht hb he heLim E L
  have heF : e < a_fixed := heLim.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have heC : e < a_core := heLim.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have heH : e < a_high := heLim.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have he64 : e ≤ 1/64 := heLim.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hb54 : b < 5/4 := by linarith
  obtain ⟨hEV,hLU,hFix,hStage,hSmall⟩ := HF (τ:=τ) (φ:=φ) (δ:=δ) (a:=a) (b:=b) (lo:=lo) (hi:=hi) (e:=e) hτhi ha hb he heF
  have hBandDom : cdxUltra25_radialDescentBand τ φ δ a b ⊆ torusThickOpenDom :=
    fun z hz => (cdxUltra25_radialDescentBand_coordinates ha hb54 hz).1.1
  have hEcpt : IsCompact E := (cdxUltra25_radialDescentBand_compact τ φ δ a b).image_of_continuousOn
    ((cdxUltra25_radialTaperTwist_smooth (Real.pi/2+1/8) lo hi).continuousOn.mono hBandDom)
  have hLcpt : IsCompact L := hEcpt.image_of_continuousOn
    (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (hEV.trans (V.hVinj_dom t)))
  have hDisj : Disjoint L (cdxUltra25_genericCoreSeamUnion G) := by
    rw [Set.disjoint_left]
    rintro y hy hbad
    obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := hy
    let tw := cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi
    by_cases hm : tw z = z
    · have hy' : (S1.t t.1).torusMap t.2.1 z ∈ L := by
        exact ⟨tw z,⟨z,hz,rfl⟩,congrArg ((S1.t t.1).torusMap t.2.1) hm⟩
      change (S1.t t.1).torusMap t.2.1 (tw z) ∈ _ at hbad
      rw [hm] at hbad
      obtain ⟨x,hx⟩ := mem_iUnion.mp hbad
      rcases hx with hx | hx
      · obtain ⟨α,ψ,v,hα,hψ,hva,hvb,rfl⟩ := hz
        have hαlo : thetaMin ≤ α := by linarith [(abs_le.mp hα).1]
        have hαhi : α ≤ 1/16 := by linarith [(abs_le.mp hα).2,le_abs_self τ]
        have hψhi : |ψ| ≤ 1/8 := by
          have h := abs_add_le (ψ-φ) φ
          rw [sub_add_cancel] at h
          linarith
        exact HC v e hαlo hαhi hψhi he heC (hvb.trans hb) (mem_iUnion.mpr ⟨x,hx⟩)
      · have hTor := cdxUltra25_parallel_seam_subset_own_torus x hx
        have hST : (S1.t t.1).torusMap t.2.1 z ∈ (S1.T x.1).stage.toThickened.thickening :=
          S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨(s2bParBranchTorusIdx x).2.1,hTor⟩)
        exact Set.disjoint_left.mp hStage hy' (mem_iUnion.mpr ⟨x.1,hST⟩)
    · have hHigh := cdxUltra25_descent_changed_mem_highBand htlo ht hτhi ha halo hb he he64
        (le_refl e) hz hm
      exact (HH (Metric.cthickening_subset_thickening' hhigh heH _ hHigh)).2 hbad
  exact ⟨hEV,hLU,hLcpt,hDisj,hFix,hStage,hSmall⟩

end Actual
#print axioms cdxUltra25_radialDescentBand_compact
#print axioms cdxUltra25_exists_descent_reserve_margin
end Poincare4DModern.Core
