import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60A_RadialDescentCorridor4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_13_ExteriorFixedClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A preselectable normal-radius ceiling on each actual Stage-1
torus ensures the entire new tapered descent band is in its Voronoi
chart, clears all fixed carrier obstacles and every Stage-1
thickening, and preserves the chart's control diameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdxUltra25_taperedDescentBand_exposed_repr
    {τ φ δ a b lo hi : ℝ}
    (hτ : |τ|+δ ≤ 1/16) (ha : 1 < a) (hb : b < 5/4)
    {z : Euc4} (hz : z ∈
      cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi ''
        cdxUltra25_radialDescentBand τ φ δ a b) :
    ∃ (Θ Φ : BoundaryS1) (v : Euc 2),
      a ≤ ‖v‖ ∧ ‖v‖ ≤ b ∧
      (7/16 : ℝ)^2 ≤ ‖Θ.1-torusBaseE0‖^2+‖Φ.1-torusBaseE0‖^2 ∧
      z = torusThickMap Θ.1 Φ.1 v := by
  obtain ⟨w,⟨α,ψ,v,hα,hψ,hva,hvb,rfl⟩,rfl⟩ := hz
  let θ := rotAngle2D α torusAntiE0
  let ϕ := rotAngle2D ψ torusBaseE0
  have hθ : ‖θ‖ = 1 := by dsimp [θ]; rw [norm_rotAngle2D,norm_torusAntiE0]
  have hϕ : ‖ϕ‖ = 1 := by dsimp [ϕ]; rw [norm_rotAngle2D,norm_torusBaseE0]
  have hv (i : Fin 2) : |v i| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt
      (hvb.trans_lt (hb.trans (by norm_num)))
  have hI := (torusThickInv_leftInverse_open hθ hϕ (hv 0) (hv 1)).2.2.1
  let c := cdxUltra25_meridianTaper lo hi v
  let d := cdxUltra25_wideAngleBump (v 1)
  let β := (Real.pi/2+1/8)*c*d
  have hc : 0 ≤ c ∧ c ≤ 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hd : 0 ≤ d ∧ d ≤ 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hb0 : 0 ≤ β := mul_nonneg (mul_nonneg (by linarith [Real.pi_pos]) hc.1) hd.1
  have hb1 : β ≤ Real.pi/2+1/8 :=
    (mul_le_of_le_one_right (mul_nonneg (by linarith [Real.pi_pos]) hc.1) hd.2).trans
      (mul_le_of_le_one_right (by linarith [Real.pi_pos]) hc.2)
  have hAsmall : |α| ≤ 1/8 := by
    have h := abs_add_le (α-τ) τ
    rw [sub_add_cancel] at h
    linarith
  let Θ : BoundaryS1 := ⟨rotAngle2D (β+α) torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusAntiE0])⟩
  let Φ : BoundaryS1 := ⟨ϕ,mem_sphere_zero_iff_norm.mpr hϕ⟩
  have hQ := cdxUltra25_taper_angle_exposed hAsmall hb0 hb1
  refine ⟨Θ,Φ,v,hva,hvb,?_,?_⟩
  · change _ ≤ ‖rotAngle2D (β+α) torusAntiE0-torusBaseE0‖^2 + ‖ϕ-torusBaseE0‖^2
    linarith [sq_nonneg ‖ϕ-torusBaseE0‖]
  · unfold cdxUltra25_radialTaperTwist
    rw [show torusThickInvV (torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v) = v from hI,
      cdxUltra25_wideAngularTwist_on_thick _ hθ hϕ (hv 0) (hv 1)]
    change torusThickMap (rotAngle2D β (rotAngle2D α torusAntiE0)) ϕ v =
      torusThickMap (rotAngle2D (β+α) torusAntiE0) ϕ v
    rw [← rotAngle2D_add]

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

/-- All the required fixed obstacles, including all actual retained
base pieces, are avoided by the whole tapered descent band, subject
only to a positive shell-size ceiling set before any shells or body
are chosen. This theorem does not assume that a curve avoiding the
obstacles already exists. -/
theorem cdxUltra25_exists_descent_ambient_margin
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
    ∃ lim : ℝ, 0 < lim ∧
      ∀ {τ φ δ a b lo hi e : ℝ},
        |τ|+δ ≤ 1/16 → 1 < a → b ≤ 1+2*e → 0 ≤ e → e < lim →
        let E := cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi ''
          cdxUltra25_radialDescentBand τ φ δ a b
        let L := (S1.t t.1).torusMap t.2.1 '' E
        E ⊆ V.V_inj t ∧ L ⊆ V.U_tor t ∧
        Disjoint L (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
        Disjoint L (⋃ l, (S1.T l).stage.toThickened.thickening) ∧
        HasControlDiameter r η_tor L := by
  obtain ⟨lim₁,hl₁,hFixed⟩ := cdxUltra25_exists_exterior_fixed_clear hFull hCr hClear sep
    t.1 t.2.1 t.2.2
  obtain ⟨lim₂,hl₂,hVin⟩ := v0_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open
    (V.hVinj_open t) (V.hMod_Vinj t)
  let lim := min (min lim₁ lim₂) (1/64)
  refine ⟨lim,lt_min (lt_min hl₁ hl₂) (by norm_num),?_⟩
  intro τ φ δ a b lo hi e hτ ha hb he heLim E L
  have hel₁ : e < lim₁ := heLim.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hel₂ : e < lim₂ := heLim.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have he64 : e < 1/64 := heLim.trans_le (min_le_right _ _)
  have hb54 : b < 5/4 := by linarith
  have hData (z : Euc4) (hz : z ∈ E) :
      z ∈ V.V_inj t ∧ z ∉ modelPuncturedTorus4D ∧
      (S1.t t.1).torusMap t.2.1 z ∉ cdxUltra25_fixedShellObs sep t.1 t.2.1 := by
    obtain ⟨Θ,Φ,v,hva,hvb,hQ,rfl⟩ :=
      cdxUltra25_taperedDescentBand_exposed_repr hτ ha hb54 hz
    obtain ⟨v₀,hv₀,hd⟩ := r2b_torusThickMap_dist_v_proj (θ:=Θ) (φ:=Φ) he (hvb.trans hb)
    refine ⟨hVin (Metric.mem_thickening_iff.mpr ⟨_,
      (cdxUltra25_thickMap_mem_exposedTorus Θ Φ ⟨v₀,mem_closedBall_zero_iff.mpr hv₀⟩ hQ).1,
      hd.trans_lt hel₂⟩),?_,(hFixed Θ Φ v e he hel₁ hQ (hvb.trans hb)).2⟩
    rintro ⟨⟨⟨θ₀,φ₀⟩,w⟩,_,heq⟩
    have hlim (i : Fin 2) : |v i| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt
        (hvb.trans_lt (hb54.trans (by norm_num)))
    have hInv := (torusThickInv_leftInverse_open (norm_eq_one_of_boundaryS1 Θ)
      (norm_eq_one_of_boundaryS1 Φ) (hlim 0) (hlim 1)).2.2.1
    have hInv' := (torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ₀)
      (norm_eq_one_of_boundaryS1 φ₀) (mem_closedBall_zero_iff.mp w.2)).2.2
    change torusThickMap θ₀.1 φ₀.1 w.1 = torusThickMap Θ.1 Φ.1 v at heq
    rw [heq,hInv] at hInv'
    have hw := mem_closedBall_zero_iff.mp w.2
    rw [← hInv'] at hw
    linarith
  have hEV : E ⊆ V.V_inj t := fun z hz => (hData z hz).1
  have hL : L ⊆ V.U_tor t := (image_mono hEV).trans (V.hVinj_Utor t)
  have hFX : Disjoint L (cdxUltra25_fixedShellObs sep t.1 t.2.1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hbad
    exact (hData z hz).2.2 hbad
  refine ⟨hEV,hL,hFX,disjoint_iUnion_right.mpr fun l => ?_,(V.hUtor_small t).mono hL⟩
  by_cases hl : l = t.1
  · subst l
    rw [S1.stage1_thickening_eq t.1]
    refine Disjoint.union_right (hFX.mono_right ?_) (disjoint_iUnion_right.mpr fun i => ?_)
    · exact fun _ hx => Or.inl (Or.inl (Or.inl (Or.inr hx)))
    · by_cases hi : i = t.2.1
      · subst i
        rw [Set.disjoint_left]
        rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,hEq⟩
        exact (hData z hz).2.1 (V.hVinj_inj t (V.hMod_Vinj t hw) (hEV hz) hEq ▸ hw)
      · exact hFX.mono_right fun x hx =>
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩)))))
  · exact hFX.mono_right fun x hx =>
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l,hl⟩,hx⟩)))))))

end Actual
#print axioms cdxUltra25_taperedDescentBand_exposed_repr
#print axioms cdxUltra25_exists_descent_ambient_margin
end Poincare4DModern.Core
