import CappedBoundaryLocalFlow

/-! Interior-point version of the reference Manifold.local_flow producer.
The reference proof only used I.Boundaryless to obtain an ambient chart ball.
Here that ball is DERIVED from the specified point's native interior status.
All remaining reference producers are reused unchanged. This supplies the
interior branch for the same-W finite-support uniform-time consumer. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Bundle Manifold
open scoped Topology NNReal ContDiff Manifold
namespace Poincare4D.NativeBoundaryFlow
open DifferentialGeometry.Analysis.ODE DifferentialGeometry.Analysis.ODE.Flow
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H:Type*} [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
variable {M:Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem local_flow_at_interior_point [CompleteSpace E]
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)))
    (t₀ : ℝ) (p₀ : M) (hp₀ : I.IsInteriorPoint p₀) :
    ∃ (U : Set M) (_hU : IsOpen U) (_hp₀ : p₀ ∈ U) (T : ℝ) (_hT : 0 < T)
      (Φ : M → ℝ → M),
      (∀ p ∈ U, Φ p t₀ = p) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.2 q.1)
        (Set.Ioo (t₀ - T) (t₀ + T) ×ˢ U) ∧
      (∀ p ∈ U, ∀ t ∈ Set.Ioo (t₀ - T) (t₀ + T),
        HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ p s) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ p t)))) := by
  set x₀ : E := extChartAt I p₀ p₀ with hx₀
  have hx₀_target : x₀ ∈ (extChartAt I p₀).target := by
    rw [hx₀]; exact (extChartAt I p₀).map_source (mem_extChartAt_source p₀)
  have hnbhd : (extChartAt I p₀).target ∈ 𝓝 x₀ :=
    mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hp₀)
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hnbhd
  obtain ⟨G, ρ', hρ'_pos, hρ'_le, hG_smooth, hGF⟩ :=
    chart_pushforward_field_cutoff_globalContDiff X hX p₀ hρ_pos hρ_sub
  obtain ⟨r, ε, hr_pos, hε_pos, ΦE, hflow, ρ_E, T_E, hρE_pos, hTE_pos, hρE_le_r, hTE_le_ε,
      hΦE_smooth⟩ :=
    exists_isLocalFlow_contDiffOn_top (f := G) (t₀ := t₀) (x₀ := x₀) hG_smooth
  set ρ'ₒₚ : ℝ := min ρ' ρ_E with hρ'ₒₚ
  have hρ'ₒₚ_pos : 0 < ρ'ₒₚ := lt_min hρ'_pos hρE_pos
  have hρ'ₒₚ_le_ρ' : ρ'ₒₚ ≤ ρ' := min_le_left _ _
  have hρ'ₒₚ_le_ρE : ρ'ₒₚ ≤ ρ_E := min_le_right _ _
  have hρ'ₒₚ_le_r : ρ'ₒₚ ≤ (r : ℝ) := le_trans hρ'ₒₚ_le_ρE hρE_le_r
  have hΦE_cont : ContinuousOn ΦE
      (Metric.ball x₀ ρ_E ×ˢ Set.Ioo (t₀ - T_E) (t₀ + T_E)) :=
    hΦE_smooth.continuousOn
  have hinit_ρE : ∀ c ∈ Metric.ball x₀ ρ_E, ΦE (c, t₀) = c := by
    intro c hc
    have hc_cb : c ∈ Metric.closedBall x₀ (r : ℝ) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball hρE_le_r hc)
    exact hflow.apply_initial c hc_cb
  obtain ⟨ρ'', T', hρ''_pos, hT'_pos, hρ''_le, hT'_le, hconf⟩ :=
    chartflow_confined_to_agreementBall (I := I) p₀ ΦE
      (ρ := ρ_E) (ρ' := ρ'ₒₚ) (T := T_E) (t₀ := t₀)
      hρ'ₒₚ_pos hρ'ₒₚ_le_ρE hTE_pos hΦE_cont hinit_ρE
  have hρ''_le_r : ρ'' ≤ (r : ℝ) := le_trans hρ''_le hρ'ₒₚ_le_r
  set F : ℝ → E → E := fun (s : ℝ) (c : E) =>
    ((trivializationAt E (TangentSpace I) p₀)
      (TotalSpace.mk' E ((extChartAt I p₀).symm c) (X s ((extChartAt I p₀).symm c)))).2 with hF
  have hGF_op : ∀ (s : ℝ), ∀ y ∈ Metric.ball x₀ ρ'ₒₚ, G s y = F s y := by
    intro s y hy
    have hy' : y ∈ Metric.ball x₀ ρ' := Metric.ball_subset_ball hρ'ₒₚ_le_ρ' hy
    exact hGF s y hy'
  have hball_sub : Metric.ball x₀ ρ'ₒₚ ⊆ Metric.closedBall x₀ (r : ℝ) := by
    intro y hy
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball hρ'ₒₚ_le_r hy)
  have hT'_le_ε : T' ≤ ε := le_trans hT'_le hTE_le_ε
  have hIoo_sub : Set.Ioo (t₀ - T') (t₀ + T') ⊆ Set.Icc (t₀ - ε) (t₀ + ε) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hchartODE_raw :
      ∀ c ∈ Metric.ball x₀ ρ'', ∀ t ∈ Set.Ioo (t₀ - T') (t₀ + T'),
        HasDerivWithinAt (fun s => ΦE (c, s)) (F t (ΦE (c, t)))
          (Set.Ioo (t₀ - T') (t₀ + T')) t :=
    chartODE_genuineF_on_Ioo (I := I) p₀ G F ΦE r
      (hρ''_le := hρ''_le) (hflow := hflow) (hIoo_sub := hIoo_sub)
      (hball_sub := hball_sub) (hGF := hGF_op) (hconf := hconf)
  set U : Set M := (extChartAt I p₀).source ∩ (extChartAt I p₀) ⁻¹' (Metric.ball x₀ ρ'') with hU
  set Φ : M → ℝ → M := fun p s => (extChartAt I p₀).symm (ΦE (extChartAt I p₀ p, s)) with hΦ
  have hU_open : IsOpen U :=
    (continuousOn_extChartAt p₀).isOpen_inter_preimage
      (isOpen_extChartAt_source p₀) Metric.isOpen_ball
  have hp₀_U : p₀ ∈ U := by
    refine ⟨mem_extChartAt_source p₀, ?_⟩
    rw [Set.mem_preimage, ← hx₀]
    exact Metric.mem_ball_self hρ''_pos
  have hU_source : U ⊆ (extChartAt I p₀).source := Set.inter_subset_left
  have hU_ball : ∀ p ∈ U, extChartAt I p₀ p ∈ Metric.ball x₀ ρ'' := fun p hp => hp.2
  have hchartODE :
      ∀ (p : M), p ∈ U → ∀ t ∈ Set.Ioo (t₀ - T') (t₀ + T'),
        HasDerivWithinAt (fun s => ΦE (extChartAt I p₀ p, s))
          (F t (ΦE (extChartAt I p₀ p, t))) (Set.Ioo (t₀ - T') (t₀ + T')) t :=
    fun p hp t ht => hchartODE_raw (extChartAt I p₀ p) (hU_ball p hp) t ht
  have hconf_target :
      ∀ (p : M), p ∈ U → ∀ t ∈ Set.Ioo (t₀ - T') (t₀ + T'),
        ΦE (extChartAt I p₀ p, t) ∈ (extChartAt I p₀).target := by
    intro p hp t ht
    have hmem : ΦE (extChartAt I p₀ p, t) ∈ Metric.ball x₀ ρ'ₒₚ :=
      hconf (extChartAt I p₀ p) (hU_ball p hp) t ht
    have hsub_ρ : Metric.ball x₀ ρ'ₒₚ ⊆ Metric.ball x₀ ρ :=
      Metric.ball_subset_ball (le_trans hρ'ₒₚ_le_ρ' hρ'_le)
    exact hρ_sub (hsub_ρ hmem)
  have hF_id : ∀ (s : ℝ) (c : E), F s c =
      tangentCoordChange I ((extChartAt I p₀).symm c) p₀
        ((extChartAt I p₀).symm c) (X s ((extChartAt I p₀).symm c)) := by
    intro s c
    rw [hF]
    exact field_form_identity_trivreading_eq_chartvelocity X p₀ s c
  have hcoe : ∀ p : M, I ((chartAt H p₀) p) = extChartAt I p₀ p := by
    intro p; rw [extChartAt_coe]; rfl
  have hcoe₀ : I ((chartAt H p₀) p₀) = x₀ := by rw [hcoe, hx₀]
  have hContMDiffOn :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
        (fun q : ℝ × M => (extChartAt I p₀).symm (ΦE (I ((chartAt H p₀) q.2), q.1)))
        (Set.Ioo (t₀ - T') (t₀ + T') ×ˢ U) := by
    refine manifoldFlow_contMDiffOn_of_jointContDiffOn (I := I) p₀ ΦE
      (ρ := ρ'ₒₚ) (T := T') (t₀ := t₀) U ?_ ?_ ?_ ?_
    · rw [← extChartAt_source (I := I)]; exact hU_source
    · intro p hp
      rw [hcoe p, hcoe₀]
      exact Metric.ball_subset_ball hρ''_le (hU_ball p hp)
    · rw [hcoe₀]
      refine hΦE_smooth.mono (Set.prod_mono ?_ ?_)
      · exact Metric.ball_subset_ball hρ'ₒₚ_le_ρE
      · exact Set.Ioo_subset_Ioo (by linarith [hT'_le]) (by linarith [hT'_le])
    · intro p hp s hs
      rw [hcoe p]
      exact hconf_target p hp s hs
  have hContMDiffOn' :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.2 q.1)
        (Set.Ioo (t₀ - T') (t₀ + T') ×ˢ U) := by
    refine hContMDiffOn.congr ?_
    intro q _
    rw [hΦ, hcoe q.2]
  have hbare_within :
      ∀ (p : M), p ∈ U → ∀ t ∈ Set.Ioo (t₀ - T') (t₀ + T'),
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
          (fun s => (extChartAt I p₀).symm (ΦE (extChartAt I p₀ p, s)))
          (Set.Ioo (t₀ - T') (t₀ + T')) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (X t ((extChartAt I p₀).symm (ΦE (extChartAt I p₀ p, t))))) :=
    chartFlow_eq_integralCurve_on (I := I) X p₀ F ΦE U hchartODE hF_id hconf_target
  have hbare :
      ∀ (p : M), p ∈ U → ∀ t ∈ Set.Ioo (t₀ - T') (t₀ + T'),
        HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ p s) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (Φ p t))) := by
    intro p hp t ht
    have hnhds : Set.Ioo (t₀ - T') (t₀ + T') ∈ 𝓝 t :=
      isOpen_Ioo.mem_nhds ht
    have := (hbare_within p hp t ht).hasMFDerivAt hnhds
    rw [hΦ]; exact this
  have hΦinitial : ∀ p ∈ U, Φ p t₀ = p := by
    intro p hp
    have hcb : extChartAt I p₀ p ∈ Metric.closedBall x₀ (r : ℝ) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball hρ''_le_r (hU_ball p hp))
    change (extChartAt I p₀).symm (ΦE (extChartAt I p₀ p, t₀)) = p
    rw [hflow.apply_initial (extChartAt I p₀ p) hcb]
    exact (extChartAt I p₀).left_inv (hU_source hp)
  exact ⟨U, hU_open, hp₀_U, T', hT'_pos, Φ, hΦinitial, hContMDiffOn', hbare⟩
end Poincare4D.NativeBoundaryFlow
