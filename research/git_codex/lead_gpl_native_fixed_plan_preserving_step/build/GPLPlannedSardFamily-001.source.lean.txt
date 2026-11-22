import GPLFixedPlanStepStatements

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2 ActualSupportedTranslation

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f f' : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {S' : ImmersedSurface M f'} {T : ImmersedSurface M g}
  {P : Problem D S T} {Q : Problem D S' T} {x : M.Space} {C : CommonCapture P x}

/-- The vector-family construction on the given plan. Its chart data are read
directly from the original plan. -/
theorem plannedSardFamily_holds (P : Problem D S T) (x : M.Space) (C : CommonCapture P x)
    (L : FixedChartPlan C) (Q : Problem D S' T) : plannedSardFamilyTarget P x C L Q := by
  intro hGeometry
  let r := L.r
  have hr : 0 < r := L.positive
  have ht := L.target
  have hR : C.moveSupport r ⊆ Q.region \ Q.fixedSet := by
    rw [hGeometry.region, hGeometry.fixed]
    exact L.outer_region
  let e := C.chart
  let K := closedBall (e x) (4 * r)
  let : T2Space M.Space := D.ambient_t2
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨ρ, lip, hρ, hL, _⟩ := exists_neighbourhood_cutoff (e x) (2 * r) (4 * r)
    (by linarith) (by linarith)
  let b := (1 / ((lip : ℝ) + 1)) / 2
  have hB : 0 < 1 / ((lip : ℝ) + 1) := by positivity
  have hb : 0 < b := half_pos hB
  have hbB : b < 1 / ((lip : ℝ) + 1) := by dsimp [b]; linarith
  -- The parameter cutoff only gives a smooth extension to the whole vector
  -- space as required by SupportedVariation.joint.
  obtain ⟨χ, _, hχ, _, _⟩ := exists_neighbourhood_cutoff (0 : E) (b / 2) b
    (half_pos hb) (by linarith)
  let σ : E → E := fun v => χ v • v
  have hσ : ContDiff ℝ ∞ σ := hχ.1.smul contDiff_id
  have hσeq (v : E) (hv : v ∈ ball (0 : E) (b / 2)) : σ v = v := by
    change χ v • v = v
    rw [hχ.2.2.2.1 (ball_subset_closedBall hv), one_smul]
  have hσbound (v : E) : ‖σ v‖ ≤ b := by
    by_cases hv : v ∈ ball (0 : E) b
    · have h := mem_ball_zero_iff.mp hv
      change ‖χ v • v‖ ≤ b
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ.2.2.1 v).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.2.2.1 v).2).trans h.le
    · have he : χ v = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hv (hχ.2.2.2.2 h))
      change ‖χ v • v‖ ≤ b
      simpa only [he, zero_smul, norm_zero] using hb.le
  choose h hform hsm hsi h0 h1 hfix hsmall using fun v =>
    native_supported_isotopy hρ lip hL (σ v) ((hσbound v).trans_lt hbB)
  have hfixK (v : E) (t : ℝ) (z : E) (hz : z ∉ K) : h v t z = z :=
    (hfix v t z (fun h => hz (ball_subset_closedBall h))).1
  let B (v : E) := Classical.choice
    (exists_pasted_family M (D.atlas.anchor C.slot) hK ht (h v)
      (hsm v) (hsi v) (hfixK v))
  have hRrange : C.moveSupport r ⊆ range M.into := fun _ hy => Q.region_in_range (hR hy).1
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
  let V : SupportedVariation Q := {
    parameters := ball 0 (b / 2)
    parameters_open := isOpen_ball
    zero_mem := mem_ball_self (half_pos hb)
    H := fun v => (B v).H 1
    lift := fun v => k v 1
    marking := fun v => hk v 1
    initial := (B 0).identity_of_local 1 hz0
    support := C.moveSupport r
    compact_support := (B 0).compact
    support_region := hR
    fixed := fun v y hy => ((B v).fixed 1 y hy).1
    joint := vector_joint_of_chart_marking e hK ht (fun v => h v 1)
      hparamSmooth.continuous (fun v => hfixK v 1) (fun v => (B v).H 1)
      (fun v => (B v).marking 1) (fun v y hy => ((B v).fixed 1 y hy).1)
    smooth_chart := fun v _ j y => vector_smooth_of_chart_marking M (D.atlas.anchor C.slot)
      hK ht (fun v => h v 1) hparamSmooth (fun v => hfixK v 1) (fun v => (B v).H 1)
      (fun v => (B v).marking 1) (fun v y hy => ((B v).fixed 1 y hy).1) v j j y
  }
  exact ⟨{
    ρ := ρ
    cutoff := hρ
    variation := V
    support_eq := rfl
    parameter_radius := b / 2
    parameter_pos := half_pos hb
    parameters_eq := rfl
    vector := σ
    vector_smooth := hσ
    vector_bound := ⟨b, hb, hσbound⟩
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

/-- A single classical seed gives a compatible realization for all vectors
and all times, before the shared vector is selected. -/
def plannedSardSeed (L : FixedChartPlan C) (Q : Problem D S' T)
    (hGeometry : SameWindowGeometry P Q) : PlannedSardFamily L Q :=
  Classical.choice (plannedSardFamily_holds P x C L Q hGeometry)

theorem PlannedSardFamily.lift_fixed {L : FixedChartPlan C} (F : PlannedSardFamily L Q)
    (v : E) (t : ℝ) (y : X) (hy : M.into y ∉ L.outer) : F.lift v t y = y := by
  apply M.embedding.injective
  exact (F.marking v t y).trans (((F.pasted v).fixed t (M.into y) hy).1)

theorem PlannedSardFamily.native_zero {L : FixedChartPlan C} (F : PlannedSardFamily L Q) :
    moved (F.variation.lift 0) f' = f' := by
  ext a
  apply M.embedding.injective
  change M.into (F.variation.lift 0 (f' a)) = M.into (f' a)
  rw [F.variation.marking, F.variation.initial, Homeomorph.refl_apply, id_eq]

end Poincare4D.GPL.Global
