import GPLVectorPasting

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2 ActualSupportedTranslation

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}
  {P : Problem D S T} {x : M.Space}

-- The radius estimate is the one in GPLOneCommonMove, before choosing a vector.
private theorem exists_chart_move_radius (C : CommonCapture P x)
    (hx : x ∈ P.region \ P.fixedSet) :
    ∃ r : ℝ, 0 < r ∧ closedBall (C.chart x) (4 * r) ⊆ C.chart.target ∧
      C.moveSupport r ⊆ (P.region \ P.fixedSet) ∩ {y | D.metric.dist y x < C.η} := by
  let e := C.chart
  let V : Set M.Space := {y | D.metric.dist y x < C.η}
  have hxV : x ∈ V := by
    let : MetricSpace M.Space := D.metric
    exact mem_ball_self C.positive
  have hV : IsOpen V := by
    have h : @IsOpen M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace V := by
      let : MetricSpace M.Space := D.metric
      exact isOpen_ball
    rwa [D.compatible] at h
  have hxe : x ∈ e.source := C.ball_chart (by
    let : MetricSpace M.Space := D.metric
    exact mem_closedBall_self (by linarith [C.positive] : 0 ≤ 2 * C.η))
  have ht := e.map_source hxe
  let U : Set M.Space := (P.region \ P.fixedSet) ∩ V
  have hU : IsOpen U := (P.open_region.sdiff P.closed_fixedSet).inter hV
  have hU' : U ∈ nhds (e.symm (e x)) := by
    rw [e.left_inv hxe]
    exact hU.mem_nhds ⟨hx, hxV⟩
  have hpre : e.symm ⁻¹' U ∈ nhds (e x) := e.symm.continuousAt ht hU'
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (e.open_target.mem_nhds ht) hpre)
  have hsub : closedBall (e x) (4 * (δ / 8)) ⊆ e.target ∩ e.symm ⁻¹' U := by
    intro z hz
    apply hδW
    exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith))
  refine ⟨δ / 8, by linarith, fun z hz => (hsub hz).1, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  exact (hsub hz).2

/-- Realize a family on the fixed chart support before examining any
prepared-tile stability radius. -/
theorem fixedSardFamily_holds (P : Problem D S T) (x : M.Space) (C : CommonCapture P x) :
    fixedSardFamilyTarget P x C := by
  intro hx
  obtain ⟨r, hr, ht, hR⟩ := exists_chart_move_radius C hx
  let e := C.chart
  let K := closedBall (e x) (4 * r)
  let : T2Space M.Space := D.ambient_t2
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨ρ, L, hρ, hL, _⟩ := exists_neighbourhood_cutoff (e x) (2 * r) (4 * r)
    (by linarith) (by linarith)
  let b := (1 / ((L : ℝ) + 1)) / 2
  have hB : 0 < 1 / ((L : ℝ) + 1) := by positivity
  have hb : 0 < b := half_pos hB
  have hbB : b < 1 / ((L : ℝ) + 1) := by dsimp [b]; linarith
  -- The parameter cutoff only gives a smooth extension to the whole vector
  -- space as required by SupportedVariation.joint.
  obtain ⟨χ, _, hχ, _, _⟩ := exists_neighbourhood_cutoff (0 : E) (b / 2) b
    (half_pos hb) (by linarith)
  let σ : E → E := fun v => χ v • v
  have hσ : ContDiff ℝ ∞ σ := hχ.1.smul contDiff_id
  have hσeq (v : E) (hv : v ∈ ball (0 : E) (b / 2)) : σ v = v := by
    change χ v • v = v
    rw [hχ.2.2.2.1 (ball_subset_closedBall hv), one_smul]
  have hσsmall (v : E) : ‖σ v‖ < 1 / ((L : ℝ) + 1) := by
    by_cases hv : v ∈ ball (0 : E) b
    · have h := mem_ball_zero_iff.mp hv
      change ‖χ v • v‖ < _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ.2.2.1 v).1]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (hχ.2.2.1 v).2).trans_lt h).trans hbB
    · have he : χ v = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hv (hχ.2.2.2.2 h))
      change ‖χ v • v‖ < _
      simpa only [he, zero_smul, norm_zero] using hB
  choose h hform hsm hsi h0 h1 hfix hsmall using fun v =>
    native_supported_isotopy hρ L hL (σ v) (hσsmall v)
  have hfixK (v : E) (t : ℝ) (z : E) (hz : z ∉ K) : h v t z = z :=
    (hfix v t z (fun h => hz (ball_subset_closedBall h))).1
  let B (v : E) := Classical.choice
    (exists_pasted_family M (D.atlas.anchor C.slot) hK ht (h v)
      (hsm v) (hsi v) (hfixK v))
  have hRrange : C.moveSupport r ⊆ range M.into := fun _ hy => P.region_in_range (hR hy).1.1
  choose k hk hkj hkji using fun v =>
    exists_joint_native_lift M (B v).H hRrange
      (fun t y hy => ((B v).fixed t y hy).1) (B v).joint (B v).joint_inverse
  have hformula (v z : E) : h v 1 z = z + ρ z • σ v := by
    rw [hform, Real.smoothTransition.one_of_one_le le_rfl, one_smul]
  have hparamSmooth : ContDiff ℝ ∞ (fun p : E × E => h p.1 1 p.2) := by
    have hf : ContDiff ℝ ∞ (fun p : E × E => p.2 + ρ p.2 • σ p.1) :=
      contDiff_snd.add ((hρ.1.comp contDiff_snd).smul (hσ.comp contDiff_fst))
    simpa only [hformula] using hf
  have hz0 : h 0 1 = Homeomorph.refl E := by
    apply Homeomorph.ext
    intro z
    rw [hformula, hσeq 0 (mem_ball_self (half_pos hb)), smul_zero, add_zero, Homeomorph.refl_apply, id_eq]
  let V : SupportedVariation P := {
    parameters := ball 0 (b / 2)
    parameters_open := isOpen_ball
    zero_mem := mem_ball_self (half_pos hb)
    H := fun v => (B v).H 1
    lift := fun v => k v 1
    marking := fun v => hk v 1
    initial := (B 0).identity_of_local 1 hz0
    support := C.moveSupport r
    compact_support := (B 0).compact
    support_region := fun _ hy => (hR hy).1
    fixed := fun v y hy => ((B v).fixed 1 y hy).1
    joint := vector_joint_of_chart_marking e hK ht (fun v => h v 1)
      hparamSmooth.continuous (fun v => hfixK v 1) (fun v => (B v).H 1)
      (fun v => (B v).marking 1) (fun v y hy => ((B v).fixed 1 y hy).1)
    smooth_chart := fun v _ j y => vector_smooth_of_chart_marking M (D.atlas.anchor C.slot)
      hK ht (fun v => h v 1) hparamSmooth (fun v => hfixK v 1) (fun v => (B v).H 1)
      (fun v => (B v).marking 1) (fun v y hy => ((B v).fixed 1 y hy).1) v j j y
  }
  exact ⟨{
    r := r
    r_pos := hr
    support_region := hR
    ρ := ρ
    cutoff := hρ
    variation := V
    support_eq := rfl
    parameter_radius := b / 2
    parameter_pos := half_pos hb
    parameters_eq := rfl
    vector := σ
    vector_smooth := hσ
    vector_eq := hσeq
    localMove := h
    formula := hform
    local_initial := h0
    local_terminal := h1
    local_small := hsmall
    pasted := B
    lift := k
    marking := hk
    lift_joint := hkj
    lift_inverse := hkji
    ambient_terminal := fun _ => rfl
    lift_terminal := fun _ => rfl
  }⟩

/-- Literal native fixation for every point outside the single support, including
all protected points. -/
theorem FixedSardFamily.native_fixed {C : CommonCapture P x} (F : FixedSardFamily C)
    (v : E) (y : X) (hy : M.into y ∉ C.moveSupport F.r) : F.variation.lift v y = y := by
  apply M.embedding.injective
  rw [F.variation.marking, F.variation.fixed v _ (by rwa [F.support_eq])]

theorem FixedSardFamily.native_zero {C : CommonCapture P x} (F : FixedSardFamily C) :
    moved (F.variation.lift 0) f = f := by
  ext a
  apply M.embedding.injective
  change M.into (F.variation.lift 0 (f a)) = M.into (f a)
  rw [F.variation.marking, F.variation.initial, Homeomorph.refl_apply, id_eq]

/-- In the true open parameter ball the native lift has the original chart
cutoff formula on the whole chart source. -/
theorem FixedSardFamily.native_chart_formula {C : CommonCapture P x} (F : FixedSardFamily C)
    (v : E) (hv : v ∈ F.variation.parameters) (y : X) (hy : M.into y ∈ C.chart.source) :
    M.into (F.variation.lift v y) = C.chart.symm (C.chart (M.into y) + F.ρ (C.chart (M.into y)) • v) := by
  rw [F.variation.marking, F.ambient_terminal, (F.pasted v).marking 1 _ hy,
    F.formula, F.vector_eq v hv, Real.smoothTransition.one_of_one_le le_rfl, one_smul]
  rfl

theorem FixedSardFamily.protected {C : CommonCapture P x} (F : FixedSardFamily C)
    (v : E) (y : X) (hy : M.into y ∈ P.fixedSet) : F.variation.lift v y = y :=
  F.native_fixed v y (fun h => (F.support_region h).1.2 hy)

theorem FixedSardFamily.movable {C : CommonCapture P x} (F : FixedSardFamily C)
    (v : E) (a : A) : M.into (moved (F.variation.lift v) f a) ∈ P.fixedSet ∪ P.region := by
  change M.into (F.variation.lift v (f a)) ∈ _
  rw [F.variation.marking]
  exact (invariant_of_fixed_compl (F.variation.H v)
    (fun y hy => Or.inr (F.variation.support_region hy).1)
    (F.variation.fixed v) (M.into (f a))).mp (P.movable a)

end Poincare4D.GPL.Global
