import Submission.P4D.Port436
import Mathlib.Topology.MetricSpace.Thickening
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckCoordinatePush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Direct compactly supported smooth point push along a guiding arc and first
intersection on the north normal ray. The ray is defined on all of ℝ, avoiding
a dependent subtype construction from unavailable conjuncts in the earlier
statement. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local instance : Zero ClosedD2 := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩

set_option maxHeartbeats 1200000 in
/-- A smooth ambient time-one diffeomorphism moving one point to another along
a guiding arc disjoint from a prescribed closed two-dimensional trace. Its
compact support stays in the complement of that trace. -/
theorem exists_smooth_point_move_avoiding_trace_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U Z : Set M} (hU_open : IsOpen U) (hU_path : IsPathConnected U)
    (hZ_cl : IsClosed Z) (hZ_tr : IsSmooth2DTrace Z)
    {p q : M} (hp_U : p ∈ U) (hq_U : q ∈ U)
    (hp_Z : p ∉ Z) (hq_Z : q ∉ Z) (hpq : p ≠ q) :
    ∃ (Ψ : ManifoldSmoothIsotopy4D M) (K : Set M),
      IsCompact K ∧ K ⊆ U \ Z ∧
      (∀ t x, x ∉ K → Ψ.toGlobal.homeo t x = x) ∧ Ψ.toGlobal.homeo 1 p = q := by
  classical
  obtain ⟨α, hα_U⟩ := hU_path.joinedIn p hp_U q hq_U
  obtain ⟨C, γ, hC_UZ, hγ0, hγ1, hC_arc⟩ :=
    exists_smoothChart4D_joining_points_avoiding_2d_trace_4d (K := (∅ : Set M))
      hU_open hZ_cl hZ_tr (Set.disjoint_empty _) hpq hp_Z hq_Z α hα_U
  let W : Set Euc4 := C.e.target ∩ C.e.symm ⁻¹' (U \ Z)
  have hW_open : IsOpen W :=
    C.e.continuousOn_symm.isOpen_inter_preimage C.e.open_target (hU_open.sdiff hZ_cl)
  let seg : Set Euc4 := (fun t : ℝ => WithLp.toLp 2 ![t, (0 : ℝ), 0, 0]) '' Set.Icc 0 1
  have hseg_cpt : IsCompact seg :=
    isCompact_Icc.image ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun i => by fin_cases i <;>
        [exact continuous_id; exact continuous_const; exact continuous_const; exact continuous_const]))
  have hseg_sub : seg ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    have hb := (hC_arc t ht).1
    exact ⟨C.closedBall_subset_target hb, hC_UZ ⟨_, hb, rfl⟩⟩
  obtain ⟨ε, hε, hεsub⟩ := hseg_cpt.exists_thickening_subset_open hW_open hseg_sub
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hbox : {x : Euc4 | x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ δ ^ 2 ∧
      -δ ≤ x 0 ∧ x 0 ≤ 1 + δ} ⊆ W := fun x hx => by
    let t₀ : ℝ := max 0 (min 1 (x 0))
    have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    let y : Euc4 := WithLp.toLp 2 ![t₀, 0, 0, 0]
    have hy : y ∈ seg := ⟨t₀, ht₀, rfl⟩
    apply hεsub (Metric.mem_thickening_iff.mpr ⟨y, hy, ?_⟩)
    rw [dist_eq_norm]
    have h0 : |x 0 - t₀| ≤ δ := by
      dsimp only [t₀]
      by_cases h1 : x 0 < 0
      · rw [min_eq_right (by linarith), max_eq_left h1.le, sub_zero, abs_of_neg h1]
        linarith [hx.2.1]
      · push Not at h1
        by_cases h2 : 1 < x 0
        · rw [min_eq_left h2.le, max_eq_right zero_le_one, abs_of_pos (by linarith)]
          linarith [hx.2.2]
        · push Not at h2
          rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]
          exact hδ.le
    have hsq : ‖x - y‖ ^ 2 = (x 0 - t₀) ^ 2 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [y, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] <;> ring
    have h0sq : (x 0 - t₀) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]
      nlinarith [mul_nonneg (sub_nonneg.mpr h0) (show 0 ≤ δ + |x 0 - t₀| by positivity)]
    have hxδ : ‖x - y‖ ^ 2 ≤ 2 * δ ^ 2 := by linarith [hx.1, hsq, h0sq]
    dsimp only [δ] at hxδ
    by_contra h
    push Not at h
    have hs : ε ^ 2 ≤ ‖x - y‖ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ ‖x - y‖ + ε by positivity)]
    nlinarith
  obtain ⟨Φ, _, hpush, _⟩ :=
    exists_smoothBoxPush4D_verified (U := W) (0 : Euc4) (0 : Fin 4)
      (d := 1) (a_lo := -δ) (a_min := -(δ / 2)) (a_max := 1 + δ / 2)
      (a_hi := 1 + δ) (R_tr := δ)
      (by linarith) (by linarith) (by linarith) hδ
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (fun x hx => hbox (by
        have heq : (∑ i : Fin 4, if i = (0 : Fin 4) then (0 : ℝ) else (x i - (0 : Euc4) i) ^ 2) =
            x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by rw [Fin.sum_univ_four]; simp <;> ring
        change (∑ i : Fin 4, if i = (0 : Fin 4) then (0 : ℝ) else (x i - (0 : Euc4) i) ^ 2) ≤ δ ^ 2 ∧
          -δ ≤ x 0 ∧ x 0 ≤ 1 + δ at hx
        rw [heq] at hx
        exact hx))
  let Ψ : ManifoldSmoothIsotopy4D M := Φ.liftToManifold C.e C.e_mem_atlas Set.inter_subset_left
  obtain ⟨L, hL_W, hL_cpt, hL_fix⟩ := Φ.toAmbient.exists_compact_support
  let K : Set M := C.e.symm '' L
  have hL_tgt : L ⊆ C.e.target := hL_W.trans inter_subset_left
  have hK_cpt : IsCompact K := hL_cpt.image_of_continuousOn (C.e.continuousOn_symm.mono hL_tgt)
  have hK_sub : K ⊆ U \ Z := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hL_W hx).2
  have hfix : ∀ t x, x ∉ K → Ψ.toGlobal.homeo t x = x := fun t x hx => by
    change (DiffTop.extendIsotopyOfChart C.e Set.inter_subset_left Φ.toAmbient).homeo t x = x
    by_cases hxs : x ∈ C.e.source
    · rw [DiffTop.extendIsotopyOfChart_apply_source C.e Set.inter_subset_left Φ.toAmbient t hxs]
      have hnotL : C.e x ∉ L := fun hL => hx ⟨C.e x, hL, C.e.left_inv hxs⟩
      rw [hL_fix t (C.e x) hnotL, C.e.left_inv hxs]
    · exact DiffTop.extendIsotopyOfChart_apply_outside C.e Set.inter_subset_left Φ.toAmbient t
        fun ⟨z, hz, hzx⟩ => hxs (hzx ▸ C.e.map_target hz.1)
  have hp₀ : C.e.symm (0 : Euc4) = p := by
    have h0 := (hC_arc 0 ⟨le_rfl, zero_le_one⟩).2
    rw [hγ0] at h0
    have hz : (0 : Euc4) = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 0] := by ext i; fin_cases i <;> rfl
    rw [hz]
    exact h0
  have h0_tgt : (0 : Euc4) ∈ C.e.target := by
    have hz : (0 : Euc4) = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 0] := by ext i; fin_cases i <;> rfl
    rw [hz]
    exact C.closedBall_subset_target (hC_arc 0 ⟨le_rfl, zero_le_one⟩).1
  refine ⟨Ψ, K, hK_cpt, hK_sub, hfix, ?_⟩
  rw [← hp₀]
  change (DiffTop.extendIsotopyOfChart C.e Set.inter_subset_left Φ.toAmbient).homeo 1 (C.e.symm 0) = q
  rw [DiffTop.extendIsotopyOfChart_apply_chart C.e Set.inter_subset_left Φ.toAmbient 1 h0_tgt]
  change C.e.symm (Φ.toAmbient.homeo (1 : ℝ) (0 : Euc4)) = q
  rw [hpush 0 (by simp; positivity) rfl]
  have h1_eq : (0 : Euc4) + (1 : ℝ) • EuclideanSpace.single (0 : Fin 4) 1 =
      WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single, Pi.single_apply]
  rw [h1_eq, (hC_arc 1 ⟨zero_le_one, le_rfl⟩).2, hγ1]

section Ray
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- The north normal ray, using the annular extension to define it on all reals. -/
def annularNorthRayStep2 (g : AnnularCInfFramedSphere M ∅) (t : ℝ) : M :=
  g.extMap (northPoleS2.1, WithLp.toLp 2 ![t, 0])

theorem annularNorthRayStep2_eq_framing
    (g : AnnularCInfFramedSphere M ∅) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    annularNorthRayStep2 g t = g.framing
      (northPoleS2, ⟨WithLp.toLp 2 ![t, 0], by
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simpa [abs_of_nonneg ht0] using ht1⟩) := by
  unfold annularNorthRayStep2
  exact g.extMap_eq northPoleS2 ⟨WithLp.toLp 2 ![t, 0], by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simpa [abs_of_nonneg ht0] using ht1⟩

theorem annularNorthRayStep2_zero (g : AnnularCInfFramedSphere M ∅) :
    annularNorthRayStep2 g 0 = g.core northPoleS2 := by
  unfold annularNorthRayStep2
  have hz : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) = 0 := by ext i; fin_cases i <;> rfl
  rw [hz]
  exact g.extMap_eq northPoleS2 0

theorem continuous_annularNorthRayStep2 (g : AnnularCInfFramedSphere M ∅) :
    Continuous (annularNorthRayStep2 g) :=
  g.contMDiffOn_extMap.continuousOn.comp_continuous
    (continuous_const.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const)))
    fun t => mem_annularSphereDomain_of_sphere northPoleS2 _

set_option maxHeartbeats 1200000 in
/-- North-ray push with the intended first-hit and full normal-clearance
conclusions. The regularity and injectivity arguments of the original theorem
are not needed here: only core compactness, the trace, and disjointness are
used. -/
theorem exists_push_to_north_ray_v2_4d
    (att_a att_b : AnnularCInfFramedSphere M ∅)
    (_ha_inj : Function.Injective att_a.framing) (_ha_reg : att_a.IsRegular)
    (_hb_inj : Function.Injective att_b.framing)
    (hdisj_ab : Disjoint (Set.range att_a.core) (Set.range att_b.core))
    {U Z_extra : Set M} (hU_open : IsOpen U) (hU_path : IsPathConnected U)
    (hZ_cl : IsClosed Z_extra) (hZ_tr : IsSmooth2DTrace Z_extra)
    (ha_U : Set.range att_a.core ⊆ U)
    {F_bad_a : Set SphereS2} (hF_fin : F_bad_a.Finite)
    (hF_cov : ∀ θ : SphereS2, att_a.core θ ∈ Z_extra → θ ∈ F_bad_a)
    {r_q : ℝ} (hrq_pos : 0 < r_q) (hrq_le : r_q ≤ 1 / 2)
    (hq_good : let q₀ := att_b.framing (northPoleS2, ⟨WithLp.toLp 2 ![r_q, 0], by
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [abs_of_pos hrq_pos]; linarith⟩)
      q₀ ∈ U ∧ q₀ ∉ Z_extra ∧ q₀ ∉ Set.range att_a.core ∧ q₀ ∉ Set.range att_b.core) :
    ∃ (Ψ : ManifoldSmoothIsotopy4D M) (K : Set M) (t_min r_clear : ℝ),
      IsCompact K ∧ K ⊆ U ∧
      Disjoint K Z_extra ∧ Disjoint K (Set.range att_b.core) ∧
      (∀ t p, p ∉ K → Ψ.toGlobal.homeo t p = p) ∧
      0 < r_clear ∧ r_clear < t_min ∧ t_min ≤ r_q ∧
      annularNorthRayStep2 att_b t_min ∈ Ψ.toGlobal.homeo 1 '' Set.range att_a.core ∧
      (∀ (t : ℝ), 0 ≤ t → t < t_min →
        annularNorthRayStep2 att_b t ∉ Ψ.toGlobal.homeo 1 '' Set.range att_a.core) ∧
      Disjoint (Ψ.toGlobal.homeo 1 '' Set.range att_a.core)
        (att_b.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ r_clear})) := by
  classical
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let q₀ := annularNorthRayStep2 att_b r_q
  have hqgood' : q₀ ∈ U ∧ q₀ ∉ Z_extra ∧ q₀ ∉ Set.range att_a.core ∧ q₀ ∉ Set.range att_b.core := by
    dsimp only [q₀]
    rw [annularNorthRayStep2_eq_framing att_b r_q hrq_pos.le (by linarith)]
    exact hq_good
  obtain ⟨hq_U, hq_Z, hq_a, hq_b⟩ := hqgood'
  obtain ⟨θ_a, hθa_notF⟩ := exists_sphereS2_not_mem_finite hF_fin
  let p₀ : M := att_a.core θ_a
  have hp_U : p₀ ∈ U := ha_U ⟨θ_a, rfl⟩
  have hp_Z : p₀ ∉ Z_extra := fun h => hθa_notF (hF_cov θ_a h)
  have hp_b : p₀ ∉ Set.range att_b.core := Set.disjoint_left.mp hdisj_ab ⟨θ_a, rfl⟩
  have hpq : p₀ ≠ q₀ := fun h => hq_a ⟨θ_a, h⟩
  let Z := Z_extra ∪ Set.range att_b.core
  have hZc : IsClosed Z := hZ_cl.union (isCompact_range att_b.core.continuous).isClosed
  have hZtr : IsSmooth2DTrace Z := hZ_tr.union att_b.isSmooth2DTrace_core
  obtain ⟨Ψ, K, hK_cpt, hK_sub, hfix, hmove⟩ :=
    exists_smooth_point_move_avoiding_trace_4d hU_open hU_path hZc hZtr hp_U hq_U
      (fun h => h.elim hp_Z hp_b) (fun h => h.elim hq_Z hq_b) hpq
  have hK_U : K ⊆ U := fun x hx => (hK_sub hx).1
  have hK_Z : Disjoint K Z_extra := Set.disjoint_left.mpr
    (fun x hx hz => (hK_sub hx).2 (Or.inl hz))
  have hK_b : Disjoint K (Set.range att_b.core) := Set.disjoint_left.mpr
    (fun x hx hz => (hK_sub hx).2 (Or.inr hz))
  let A : Set M := Ψ.toGlobal.homeo 1 '' Set.range att_a.core
  have hA_cpt : IsCompact A :=
    (isCompact_range att_a.core.continuous).image (Ψ.toGlobal.homeo 1).continuous
  have hA_b : Disjoint A (Set.range att_b.core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hb
    have hbfix := hfix 1 (Ψ.toGlobal.homeo 1 x) (fun hk => Set.disjoint_left.mp hK_b hk hb)
    have heq : Ψ.toGlobal.homeo 1 x = x := (Ψ.toGlobal.homeo 1).injective hbfix
    exact Set.disjoint_left.mp hdisj_ab hx (heq ▸ hb)
  let S_t : Set ℝ := Set.Icc 0 r_q ∩ annularNorthRayStep2 att_b ⁻¹' A
  have hS_cpt : IsCompact S_t :=
    isCompact_Icc.inter_right (hA_cpt.isClosed.preimage (continuous_annularNorthRayStep2 att_b))
  have hS_ne : S_t.Nonempty := ⟨r_q, ⟨⟨hrq_pos.le, le_rfl⟩, ⟨p₀, ⟨θ_a, rfl⟩, hmove⟩⟩⟩
  obtain ⟨t_min, htmin_mem, htmin_le⟩ := hS_cpt.exists_isMinOn hS_ne continuousOn_id
  have htmin_pos : 0 < t_min := by
    by_contra h
    have h0 : t_min = 0 := le_antisymm (not_lt.mp h) htmin_mem.1.1
    have hh : annularNorthRayStep2 att_b t_min ∈ A := htmin_mem.2
    rw [h0, annularNorthRayStep2_zero] at hh
    exact Set.disjoint_left.mp hA_b hh ⟨northPoleS2, rfl⟩
  let O : Set (SphereS2 × ClosedD2) := att_b.framing ⁻¹' Aᶜ
  have hO_open : IsOpen O := hA_cpt.isClosed.isOpen_compl.preimage att_b.framing.continuous
  let S₀ : Set (SphereS2 × ClosedD2) := Set.range (fun θ : SphereS2 => (θ, (0 : ClosedD2)))
  have hS₀_cpt : IsCompact S₀ := isCompact_range (continuous_id.prodMk continuous_const)
  have hS₀_sub : S₀ ⊆ O := by
    rintro _ ⟨θ, rfl⟩ h
    exact Set.disjoint_left.mp hA_b h ⟨θ, rfl⟩
  obtain ⟨ε, hε, hεsub⟩ := hS₀_cpt.exists_thickening_subset_open hO_open hS₀_sub
  let r_clear := min (t_min / 2) (ε / 2)
  have hr_pos : 0 < r_clear := lt_min (half_pos htmin_pos) (half_pos hε)
  have hr_lt : r_clear < t_min := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hclear : Disjoint A
      (att_b.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ r_clear})) := by
    rw [Set.disjoint_left]
    rintro _ ha ⟨⟨θ, v⟩, ⟨_, hv⟩, rfl⟩
    have hO : (θ, v) ∈ O := hεsub (Metric.mem_thickening_iff.mpr ⟨(θ, 0), ⟨θ, rfl⟩, by
      rw [Prod.dist_eq, dist_self, Subtype.dist_eq]
      change max 0 (dist v.1 (0 : Euc 2)) < ε
      rw [dist_zero_right, max_eq_right (norm_nonneg _)]
      have hle : r_clear ≤ ε / 2 := min_le_right _ _
      change ‖v.1‖ ≤ r_clear at hv
      linarith⟩)
    exact hO ha
  refine ⟨Ψ, K, t_min, r_clear, hK_cpt, hK_U, hK_Z, hK_b, hfix, hr_pos, hr_lt,
    htmin_mem.1.2, htmin_mem.2, ?_, hclear⟩
  intro t ht0 htlt hhit
  have ht : t ∈ S_t := ⟨⟨ht0, le_trans htlt.le htmin_mem.1.2⟩, hhit⟩
  have hle : t_min ≤ t := htmin_le ht
  linarith

end Ray

#print axioms exists_smooth_point_move_avoiding_trace_4d
#print axioms annularNorthRayStep2_eq_framing
#print axioms exists_push_to_north_ray_v2_4d

end Poincare4DModern.Outer
