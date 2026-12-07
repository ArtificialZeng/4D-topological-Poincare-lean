import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_01A_SlipShieldAndEnv4D

/-!
# Swarm V5 Seal (Part 1B) — Flat Symmetric Meridians in `B.slipChart` & Strip-Box Clearances

Constructs the globally `C^∞`, embedded, regular raw flat symmetric meridians
`swarmV5SlipMerB` and `swarmV5SlipMerA` matching `symFlatMeridian{B,A} (1/16)` inside
`(B.slipChart k).chart`, and proves:
- Global injectivity (`_inj`), bijective `fderiv` (`_bij`), and obstacle clearance off `u = 0` (`_off_zero_clear`).
- Exact unique transverse hit at `u = 0` with `B.S3.S.F' firstDisc / secondDisc`, strictly inside
  `OpenD2`, off `swarmW07SheetDP B.S3.S`, and strictly outside EVERY strip box `B.B0.δ_s` (`_unique_hit`).
- Strip-box avoidance (`swarmV5_corMer_stripBox_clear`) for canonical `B.S3.pkg.lift k`'s `meridianB/A`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section SlipRawMeridians

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Unified clamped global `C^∞` extension of `symFlatMeridianB (1/16)` (`sideB = true`) or
`symFlatMeridianA (1/16)` (`sideB = false`) mapping all of `Euc4` into `ball 0 2`. -/
def swarmV5FlatMeridianExt (sideB : Bool) (z : Euc4) : Euc4 :=
  let u := swarmClamp2D (euc4FstCLM z)
  let v := swarmClamp2D (euc4SndCLM z)
  if sideB then
    WithLp.toLp 2 ![-1 + swarmV5SymEtaM * v 0, swarmV5SymEtaM * v 1, (1 / 8 : ℝ) * u 0, (1 / 8 : ℝ) * u 1]
  else
    WithLp.toLp 2 ![(1 / 8 : ℝ) * u 0, (1 / 8 : ℝ) * u 1, -1 + swarmV5SymEtaM * v 0, swarmV5SymEtaM * v 1]

private def swarmV5FlatMeridianModel (sideB : Bool) (p : StandardHandle) : Euc4 :=
  if sideB then symFlatMeridianB swarmV5SymEtaM p else symFlatMeridianA swarmV5SymEtaM p

lemma contDiff_swarmV5FlatMeridianExt (sideB : Bool) : ContDiff ℝ ∞ (swarmV5FlatMeridianExt sideB) := by
  have hu := contDiff_swarmClamp2D.comp euc4FstCLM.contDiff
  have hv := contDiff_swarmClamp2D.comp euc4SndCLM.contDiff
  cases sideB
  · change ContDiff ℝ ∞ (fun z : Euc4 => WithLp.toLp 2
      ![(1 / 8 : ℝ) * (swarmClamp2D (euc4FstCLM z)) 0, (1 / 8 : ℝ) * (swarmClamp2D (euc4FstCLM z)) 1,
        -1 + swarmV5SymEtaM * (swarmClamp2D (euc4SndCLM z)) 0, swarmV5SymEtaM * (swarmClamp2D (euc4SndCLM z)) 1])
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hu)
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hu)
    · exact contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hv))
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hv)
  · change ContDiff ℝ ∞ (fun z : Euc4 => WithLp.toLp 2
      ![-1 + swarmV5SymEtaM * (swarmClamp2D (euc4SndCLM z)) 0, swarmV5SymEtaM * (swarmClamp2D (euc4SndCLM z)) 1,
        (1 / 8 : ℝ) * (swarmClamp2D (euc4FstCLM z)) 0, (1 / 8 : ℝ) * (swarmClamp2D (euc4FstCLM z)) 1])
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hv))
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hv)
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hu)
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hu)

lemma swarmV5FlatMeridianExt_mem_ball2 (sideB : Bool) (z : Euc4) :
    swarmV5FlatMeridianExt sideB z ∈ Metric.ball (0 : Euc4) 2 := by
  rw [mem_ball_zero_iff]
  have hu := swarmClamp2D_norm_lt_two (euc4FstCLM z)
  have hv := swarmClamp2D_norm_lt_two (euc4SndCLM z)
  have hu0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmClamp2D (euc4FstCLM z)) (0 : Fin 2)).trans hu.le)
  have hu1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmClamp2D (euc4FstCLM z)) (1 : Fin 2)).trans hu.le)
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmClamp2D (euc4SndCLM z)) (0 : Fin 2)).trans hv.le)
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmClamp2D (euc4SndCLM z)) (1 : Fin 2)).trans hv.le)
  have hsq : ‖swarmV5FlatMeridianExt sideB z‖ ^ 2 < 4 := by
    cases sideB <;> simp only [swarmV5FlatMeridianExt, Bool.false_eq_true, ↓reduceIte] <;>
      rw [norm_sq_toLp4] <;> unfold swarmV5SymEtaM <;>
      nlinarith [hu0.1, hu0.2, hu1.1, hu1.2, hv0.1, hv0.2, hv1.1, hv1.2]
  nlinarith [norm_nonneg (swarmV5FlatMeridianExt sideB z)]

lemma swarmV5FlatMeridianExt_handle (sideB : Bool) (p : StandardHandle) :
    swarmV5FlatMeridianExt sideB (handleToEuc4 p) = swarmV5FlatMeridianModel sideB p := by
  have h1 : euc4FstCLM (handleToEuc4 p) = p.1.1 := by ext i; fin_cases i <;> rfl
  have h2 : euc4SndCLM (handleToEuc4 p) = p.2.1 := by ext i; fin_cases i <;> rfl
  cases sideB <;> simp only [swarmV5FlatMeridianExt, swarmV5FlatMeridianModel,
    symFlatMeridianA, symFlatMeridianB, Bool.false_eq_true, ↓reduceIte] <;>
    rw [h1, h2, swarmClamp2D_eq_self (mem_closedBall_zero_iff.mp p.1.2),
      swarmClamp2D_eq_self (mem_closedBall_zero_iff.mp p.2.2)]

lemma swarmV5FlatMeridianModel_inj (sideB : Bool) :
    Function.Injective (swarmV5FlatMeridianModel sideB) := by
  intro p q hEq
  cases sideB <;> simp only [swarmV5FlatMeridianModel, symFlatMeridianA, symFlatMeridianB,
    Bool.false_eq_true, ↓reduceIte] at hEq
  · have h0 : (1 / 8 : ℝ) * p.1.1 0 = (1 / 8 : ℝ) * q.1.1 0 := congrArg (fun z : Euc4 => z 0) hEq
    have h1 : (1 / 8 : ℝ) * p.1.1 1 = (1 / 8 : ℝ) * q.1.1 1 := congrArg (fun z : Euc4 => z 1) hEq
    have h2 : -1 + (1 / 16 : ℝ) * p.2.1 0 = -1 + (1 / 16 : ℝ) * q.2.1 0 := congrArg (fun z : Euc4 => z 2) hEq
    have h3 : (1 / 16 : ℝ) * p.2.1 1 = (1 / 16 : ℝ) * q.2.1 1 := congrArg (fun z : Euc4 => z 3) hEq
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext i; fin_cases i
      · change p.1.1 0 = q.1.1 0; linarith
      · change p.1.1 1 = q.1.1 1; linarith
    · ext i; fin_cases i
      · change p.2.1 0 = q.2.1 0; linarith
      · change p.2.1 1 = q.2.1 1; linarith
  · have h0 : -1 + (1 / 16 : ℝ) * p.2.1 0 = -1 + (1 / 16 : ℝ) * q.2.1 0 := congrArg (fun z : Euc4 => z 0) hEq
    have h1 : (1 / 16 : ℝ) * p.2.1 1 = (1 / 16 : ℝ) * q.2.1 1 := congrArg (fun z : Euc4 => z 1) hEq
    have h2 : (1 / 8 : ℝ) * p.1.1 0 = (1 / 8 : ℝ) * q.1.1 0 := congrArg (fun z : Euc4 => z 2) hEq
    have h3 : (1 / 8 : ℝ) * p.1.1 1 = (1 / 8 : ℝ) * q.1.1 1 := congrArg (fun z : Euc4 => z 3) hEq
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext i; fin_cases i
      · change p.1.1 0 = q.1.1 0; linarith
      · change p.1.1 1 = q.1.1 1; linarith
    · ext i; fin_cases i
      · change p.2.1 0 = q.2.1 0; linarith
      · change p.2.1 1 = q.2.1 1; linarith

private lemma swarmV5FlatMeridianExt_bij (sideB : Bool) (p : StandardHandle) :
    Function.Bijective (fderiv ℝ (swarmV5FlatMeridianExt sideB) (handleToEuc4 p)) := by
  let z₀ : Euc4 := handleToEuc4 p
  let c0 : Euc4 := if sideB then WithLp.toLp 2 ![-1, 0, 0, 0] else WithLp.toLp 2 ![0, 0, -1, 0]
  let L : Euc4 →L[ℝ] Euc4 :=
    if sideB then
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![swarmV5SymEtaM • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM),
            swarmV5SymEtaM • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM),
            (1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4FstCLM),
            (1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4FstCLM)])
    else
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![(1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4FstCLM),
            (1 / 8 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4FstCLM),
            swarmV5SymEtaM • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM),
            swarmV5SymEtaM • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)])
  have hev : swarmV5FlatMeridianExt sideB =ᶠ[𝓝 z₀] fun z => c0 + L z := by
    have hopen : IsOpen {z : Euc4 | ‖euc4FstCLM z‖ ^ 2 < 2 ∧ ‖euc4SndCLM z‖ ^ 2 < 2} :=
      (isOpen_lt (euc4FstCLM.continuous.norm.pow 2) continuous_const).inter
        (isOpen_lt (euc4SndCLM.continuous.norm.pow 2) continuous_const)
    have hz0 : z₀ ∈ {z : Euc4 | ‖euc4FstCLM z‖ ^ 2 < 2 ∧ ‖euc4SndCLM z‖ ^ 2 < 2} := by
      have h1 : ‖euc4FstCLM z₀‖ ≤ 1 := by simpa [z₀, handleToEuc4, euc4FstCLM] using mem_closedBall_zero_iff.mp p.1.2
      have h2 : ‖euc4SndCLM z₀‖ ≤ 1 := by simpa [z₀, handleToEuc4, euc4SndCLM] using mem_closedBall_zero_iff.mp p.2.2
      exact ⟨by nlinarith [norm_nonneg (euc4FstCLM z₀)], by nlinarith [norm_nonneg (euc4SndCLM z₀)]⟩
    filter_upwards [hopen.mem_nhds hz0] with z ⟨hz1, hz2⟩
    cases sideB <;> dsimp only [swarmV5FlatMeridianExt, c0, L, Bool.false_eq_true, ↓reduceIte] <;>
      rw [swarmClamp2D_eq_self_of_sq_le hz1.le, swarmClamp2D_eq_self_of_sq_le hz2.le] <;>
      (ext i; fin_cases i <;> simp [swarmV5SymEtaM])
  have hfd : fderiv ℝ (swarmV5FlatMeridianExt sideB) z₀ = L := by
    rw [hev.fderiv_eq]
    have h1 : HasFDerivAt (fun z => c0 + L z) L z₀ := by
      simpa [zero_add] using (hasFDerivAt_const c0 z₀).fun_add L.hasFDerivAt
    exact h1.fderiv
  rw [hfd]
  suffices hinj : Function.Injective L.toLinearMap by
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  intro v₁ v₂ hEq
  cases sideB <;> dsimp only [L, Bool.false_eq_true, ↓reduceIte] at hEq
  · have h0 : (1 / 8 : ℝ) * v₁ 0 = (1 / 8 : ℝ) * v₂ 0 := congrArg (fun z : Euc4 => z 0) hEq
    have h1 : (1 / 8 : ℝ) * v₁ 1 = (1 / 8 : ℝ) * v₂ 1 := congrArg (fun z : Euc4 => z 1) hEq
    have h2 : (1 / 16 : ℝ) * v₁ 2 = (1 / 16 : ℝ) * v₂ 2 := congrArg (fun z : Euc4 => z 2) hEq
    have h3 : (1 / 16 : ℝ) * v₁ 3 = (1 / 16 : ℝ) * v₂ 3 := congrArg (fun z : Euc4 => z 3) hEq
    ext i; fin_cases i
    · change v₁ 0 = v₂ 0; linarith
    · change v₁ 1 = v₂ 1; linarith
    · change v₁ 2 = v₂ 2; linarith
    · change v₁ 3 = v₂ 3; linarith
  · have h0 : (1 / 16 : ℝ) * v₁ 2 = (1 / 16 : ℝ) * v₂ 2 := congrArg (fun z : Euc4 => z 0) hEq
    have h1 : (1 / 16 : ℝ) * v₁ 3 = (1 / 16 : ℝ) * v₂ 3 := congrArg (fun z : Euc4 => z 1) hEq
    have h2 : (1 / 8 : ℝ) * v₁ 0 = (1 / 8 : ℝ) * v₂ 0 := congrArg (fun z : Euc4 => z 2) hEq
    have h3 : (1 / 8 : ℝ) * v₁ 1 = (1 / 8 : ℝ) * v₂ 1 := congrArg (fun z : Euc4 => z 3) hEq
    ext i; fin_cases i
    · change v₁ 0 = v₂ 0; linarith
    · change v₁ 1 = v₂ 1; linarith
    · change v₁ 2 = v₂ 2; linarith
    · change v₁ 3 = v₂ 3; linarith

/-- Framed boundary of raw flat symmetric meridian (`sideB = true` for B, `false` for A) in `C`. -/
def swarmV5SlipMerBdy (sideB : Bool) (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    FramedDiskBoundary M K where
  map := fun p => C.scaledEmbed (swarmV5FlatMeridianModel sideB p.1)
  isEmbedding := by
    have : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp
        ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
          (continuous_subtype_val.comp continuous_fst)).isCompact
    have hcont : Continuous (fun p : attachingRegion => C.scaledEmbed (swarmV5FlatMeridianModel sideB p.1)) := by
      have hsm := (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.comp_contMDiff
        (contDiff_swarmV5FlatMeridianExt sideB).contMDiff fun z =>
          Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmV5FlatMeridianExt_mem_ball2 sideB z)
      have heq : (fun p : attachingRegion => C.scaledEmbed (swarmV5FlatMeridianModel sideB p.1)) =
          fun p => C.scaledEmbed (swarmV5FlatMeridianExt sideB (handleToEuc4 p.1)) := by
        funext p; rw [swarmV5FlatMeridianExt_handle]
      rw [heq]; exact hsm.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
    refine (hcont.isClosedEmbedding fun p q hEq => Subtype.ext ?_).isEmbedding
    have h4 : ∀ x : StandardHandle, swarmV5FlatMeridianModel sideB x ∈ Metric.closedBall (0 : Euc4) 4 := fun x => by
      rw [← swarmV5FlatMeridianExt_handle]
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmV5FlatMeridianExt_mem_ball2 sideB _))
    exact swarmV5FlatMeridianModel_inj sideB (C.scaledEmbed_injOn hR.le (h4 p.1) (h4 q.1) hEq)
  disjoint_obstacle := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
    have h4 : swarmV5FlatMeridianModel sideB p.1 ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [← swarmV5FlatMeridianExt_handle]
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmV5FlatMeridianExt_mem_ball2 sideB _))
    exact Set.disjoint_left.mp C.imgBall_disjoint_K (C.scaledEmbed_subset_imgBall hR.le ⟨_, h4, rfl⟩) hK

/-- Raw flat symmetric meridian (`CInfFramedDisc`) inside `C` (`sideB = true` for B, `false` for A). -/
def swarmV5SlipMer (sideB : Bool) (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    CInfFramedDisc (swarmV5SlipMerBdy sideB C hR) where
  framing := ⟨fun p => C.scaledEmbed (swarmV5FlatMeridianModel sideB p), by
    have hsm := (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.comp_contMDiff
      (contDiff_swarmV5FlatMeridianExt sideB).contMDiff fun z =>
        Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmV5FlatMeridianExt_mem_ball2 sideB z)
    have heq : (fun p : StandardHandle => C.scaledEmbed (swarmV5FlatMeridianModel sideB p)) =
        fun p => C.scaledEmbed (swarmV5FlatMeridianExt sideB (handleToEuc4 p)) := by
      funext p; rw [swarmV5FlatMeridianExt_handle]
    rw [heq]; exact hsm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  agrees_boundary := fun _ => rfl
  disjoint_K := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
    have h4 : swarmV5FlatMeridianModel sideB p ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [← swarmV5FlatMeridianExt_handle]
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmV5FlatMeridianExt_mem_ball2 sideB _))
    exact Set.disjoint_left.mp C.imgBall_disjoint_K (C.scaledEmbed_subset_imgBall hR.le ⟨_, h4, rfl⟩) hK
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun p _ q _ hEq => by
    have h4 : ∀ x : StandardHandle, swarmV5FlatMeridianModel sideB x ∈ Metric.closedBall (0 : Euc4) 4 := fun x => by
      rw [← swarmV5FlatMeridianExt_handle]
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmV5FlatMeridianExt_mem_ball2 sideB _))
    exact swarmV5FlatMeridianModel_inj sideB (C.scaledEmbed_injOn hR.le (h4 p) (h4 q) hEq)⟩
  extMap := C.scaledEmbed ∘ swarmV5FlatMeridianExt sideB
  contMDiff_extMap := (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.comp_contMDiff
    (contDiff_swarmV5FlatMeridianExt sideB).contMDiff fun z =>
      Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmV5FlatMeridianExt_mem_ball2 sideB z)
  extMap_eq := fun p => congrArg C.scaledEmbed (swarmV5FlatMeridianExt_handle sideB p)

abbrev swarmV5SlipMerB (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :=
  swarmV5SlipMer true C hR

abbrev swarmV5SlipMerA (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :=
  swarmV5SlipMer false C hR

omit [SecondCountableTopology M] in
lemma swarmV5SlipMer_inj (sideB : Bool) (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    Function.Injective (swarmV5SlipMer sideB C hR).framing := fun p q hEq => by
  have h4 : ∀ x : StandardHandle, swarmV5FlatMeridianModel sideB x ∈ Metric.closedBall (0 : Euc4) 4 := fun x => by
    rw [← swarmV5FlatMeridianExt_handle]
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmV5FlatMeridianExt_mem_ball2 sideB _))
  exact swarmV5FlatMeridianModel_inj sideB (C.scaledEmbed_injOn hR.le (h4 p) (h4 q) hEq)

omit [SecondCountableTopology M] in
lemma swarmV5SlipMer_bij (sideB : Bool) (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) (p : StandardHandle) :
    Function.Bijective (fderiv ℝ
      (chartAt Euc4 ((swarmV5SlipMer sideB C hR).extMap (handleToEuc4 p)) ∘ (swarmV5SlipMer sideB C hR).extMap)
      (handleToEuc4 p)) := by
  have hmem : swarmV5FlatMeridianExt sideB (handleToEuc4 p) ∈ Metric.ball (0 : Euc4) 4 :=
    Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmV5FlatMeridianExt_mem_ball2 sideB _)
  have hC_cd : ContDiffAt ℝ ∞
      (chartAt Euc4 (C.scaledEmbed (swarmV5FlatMeridianExt sideB (handleToEuc4 p))) ∘ C.scaledEmbed)
      (swarmV5FlatMeridianExt sideB (handleToEuc4 p)) :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp _
      ((OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hmem)))
  change Function.Bijective (fderiv ℝ
    ((chartAt Euc4 (C.scaledEmbed (swarmV5FlatMeridianExt sideB (handleToEuc4 p))) ∘ C.scaledEmbed) ∘
      swarmV5FlatMeridianExt sideB) (handleToEuc4 p))
  rw [fderiv_comp _ (hC_cd.differentiableAt (by simp))
    ((contDiff_swarmV5FlatMeridianExt sideB).differentiable (by simp) _)]
  exact ((OpenChart4D_A4.ofSmoothChart4D C hR).regular _ hmem).comp (swarmV5FlatMeridianExt_bij sideB p)

omit [SecondCountableTopology M] in
lemma swarmV5SlipMer_mem_shield (sideB : Bool) (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (p : StandardHandle) :
    (swarmV5SlipMer sideB C hR).framing p ∈ C.scaledEmbed '' swarmW14SymShieldSet := by
  refine ⟨swarmV5FlatMeridianModel sideB p, ?_, rfl⟩
  cases sideB
  · exact swarmV5_symFlatMeridianA_mem_shield p
  · exact swarmV5_symFlatMeridianB_mem_shield p

lemma swarmV5SlipMer_off_zero_clear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k : B.S3.S.κ) (sideB : Bool)
    (p : StandardHandle) (hp : (p.1 : Euc 2) ≠ 0) :
    (swarmV5SlipMer sideB (B.slipChart k).chart (B.slipChart k).scale_four).framing p ∉
      stage3WhitneyObstacle P B.S3.S.F' := by
  intro hobs
  have hv0 : |p.2.1 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
  cases sideB
  · have h4 : symFlatMeridianA swarmV5SymEtaM p ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.closedBall_subset_closedBall (by norm_num) (swarmV5_symFlatMeridianA_mem_shield p).1
    rcases B.hslip_clean k _ h4 hobs with ⟨h2, _⟩ | ⟨h0, h1⟩
    · simp only [symFlatMeridianA, swarmV5SymEtaM, WithLp.ofLp_toLp, Matrix.cons_val] at h2
      linarith [(abs_le.mp hv0).2]
    · simp only [symFlatMeridianA, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact hp (by
        ext i; fin_cases i
        · change p.1.1 0 = 0; linarith
        · change p.1.1 1 = 0; linarith)
  · have h4 : symFlatMeridianB swarmV5SymEtaM p ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.closedBall_subset_closedBall (by norm_num) (swarmV5_symFlatMeridianB_mem_shield p).1
    rcases B.hslip_clean k _ h4 hobs with ⟨h2, h3⟩ | ⟨h0, _⟩
    · simp only [symFlatMeridianB, WithLp.ofLp_toLp, Matrix.cons_val] at h2 h3
      exact hp (by
        ext i; fin_cases i
        · change p.1.1 0 = 0; linarith
        · change p.1.1 1 = 0; linarith)
    · simp only [symFlatMeridianB, swarmV5SymEtaM, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
      linarith [(abs_le.mp hv0).2]

/-- Shared transversality helper for a flat plane inside `B.slipChart k` vs `B.S3.S.F' i`. -/
private lemma swarmV5_slip_plane_transverse
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k : B.S3.S.κ) (i : ι)
    {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    {z₀ : Euc4} (hz₀_b4 : z₀ ∈ Metric.ball (0 : Euc4) 4)
    {y : ClosedD2} (hy_open : y.1 ∈ OpenD2)
    (hD0 : D.core ⟨0, mem_closedBall_self zero_le_one⟩ = (B.slipChart k).chart.scaledEmbed z₀)
    (hyF : (B.S3.S.F' i).core y = (B.slipChart k).chart.scaledEmbed z₀)
    {α_euc : Euc 2 → Euc4} {L_α : Euc 2 →L[ℝ] Euc4}
    (hα_eq : discCoreMap4D D = (B.slipChart k).chart.scaledEmbed ∘ α_euc)
    (hα_0 : α_euc 0 = z₀) (hα_fd : HasFDerivAt α_euc L_α 0)
    (hL_inj : Function.Injective L_α.toLinearMap) {sideB : Bool}
    (hz₀_neg : if sideB then z₀ 0 < 0 else z₀ 2 < 0)
    (hL_disj : ∀ u : Euc 2, (if sideB then L_α u ∈ PlaneA else L_α u ∈ PlaneB) → u = 0) :
    IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D (B.S3.S.F' i)) 0 y.1 := by
  intro _
  let C := (B.slipChart k).chart; have hR := (B.slipChart k).scale_four
  let oc := OpenChart4D_A4.ofSmoothChart4D C hR
  have hz₀4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 := Metric.ball_subset_closedBall hz₀_b4
  have hpt_eq : discCoreMap4D D 0 = C.scaledEmbed z₀ := by
    rw [discCoreMap4D_eq_core D ⟨0, mem_closedBall_self zero_le_one⟩, hD0]
  let e := chartAt Euc4 (C.scaledEmbed z₀)
  have hC_bij : Function.Bijective (fderiv ℝ (e ∘ C.scaledEmbed) z₀) := oc.regular z₀ hz₀_b4
  have hC_cd : ContDiffAt ℝ ∞ (e ∘ C.scaledEmbed) z₀ :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
      (mem_chart_source Euc4 _)).comp _ (oc.smooth_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hz₀_b4)))
  have hcomp_α : fderiv ℝ (e ∘ discCoreMap4D D) 0 = (fderiv ℝ (e ∘ C.scaledEmbed) z₀).comp L_α := by
    rw [hα_eq, ← Function.comp_assoc]
    have hC' : HasFDerivAt (e ∘ C.scaledEmbed) (fderiv ℝ (e ∘ C.scaledEmbed) z₀) (α_euc 0) := by
      rw [hα_0]; exact (hC_cd.differentiableAt (by simp)).hasFDerivAt
    exact (hC'.comp (0 : Euc 2) hα_fd).fderiv
  have hF_imm : Function.Injective (fderiv ℝ (e ∘ discCoreMap4D (B.S3.S.F' i)) y.1).toLinearMap := by
    have hbijF := B.S3.S.F'_bij i (y, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hsrcF : (B.S3.S.F' i).extMap (handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩)) = C.scaledEmbed z₀ := by
      rw [(B.S3.S.F' i).extMap_eq]; exact hyF
    rw [hsrcF] at hbijF
    have hF_cd : ContDiffAt ℝ ∞ (e ∘ (B.S3.S.F' i).extMap) (handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
      contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
        (hsrcF.symm ▸ mem_chart_source Euc4 _)).comp _ (B.S3.S.F' i).contMDiff_extMap.contMDiffAt)
    have hcompF : fderiv ℝ (e ∘ discCoreMap4D (B.S3.S.F' i)) y.1 =
        (fderiv ℝ (e ∘ (B.S3.S.F' i).extMap) (handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩))).comp
          (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) := by
      have h1 : (e ∘ discCoreMap4D (B.S3.S.F' i)) =
          (e ∘ (B.S3.S.F' i).extMap) ∘ (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) := rfl
      rw [h1]
      exact ((hF_cd.differentiableAt (by simp)).hasFDerivAt.comp y.1
        (euc2ProdToEuc4CLM.hasFDerivAt.comp y.1 ((hasFDerivAt_id y.1).prodMk (hasFDerivAt_const _ y.1)))).fderiv
    intro v₁ v₂ hEq
    have h1 : fderiv ℝ (e ∘ discCoreMap4D (B.S3.S.F' i)) y.1 v₁ =
        fderiv ℝ (e ∘ discCoreMap4D (B.S3.S.F' i)) y.1 v₂ := hEq
    rw [hcompF] at h1
    simpa [euc2ProdToEuc4CLM, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4FstCLM (hbijF.1 h1)
  let eqC : Euc4 ≃ₗ[ℝ] Euc4 := LinearEquiv.ofBijective (fderiv ℝ (e ∘ C.scaledEmbed) z₀).toLinearMap hC_bij
  have hF_in_plane : ∀ v : Euc 2,
      (if sideB then eqC.symm (fderiv ℝ (e ∘ discCoreMap4D (B.S3.S.F' i)) y.1 v) ∈ PlaneA
       else eqC.symm (fderiv ℝ (e ∘ discCoreMap4D (B.S3.S.F' i)) y.1 v) ∈ PlaneB) := by
    have hC_img_open : IsOpen (C.e.symm '' Metric.ball C.center (4 * C.scale)) :=
      (C.e.symm.isOpen_image_iff_of_subset_source (by
        simpa using (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR.le)).trans
          C.closedBall_subset_target)).mpr Metric.isOpen_ball
    have hF_in_open : discCoreMap4D (B.S3.S.F' i) y.1 ∈ C.e.symm '' Metric.ball C.center (4 * C.scale) := by
      rw [discCoreMap4D_eq_core, hyF]; refine ⟨C.scaledAffine z₀, ?_, rfl⟩
      rw [Metric.mem_ball, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg C.scale_pos.le]
      have := mem_ball_zero_iff.mp hz₀_b4; nlinarith [C.scale_pos]
    have hcontF : Continuous (discCoreMap4D (B.S3.S.F' i)) :=
      ((B.S3.S.F' i).contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous
    let pull : Euc 2 → Euc4 := fun u => C.scale⁻¹ • (C.e (discCoreMap4D (B.S3.S.F' i) u) - C.center)
    have hsc_in_tgt : C.scaledAffine z₀ ∈ C.e.target := C.closedBall_subset_target (Metric.mem_closedBall.mpr (by
      rw [SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg C.scale_pos.le]
      have := mem_closedBall_zero_iff.mp hz₀4; nlinarith [C.scale_pos]))
    have hpull_y : pull y.1 = z₀ := by
      dsimp only [pull]; rw [discCoreMap4D_eq_core, hyF]; unfold SmoothChart4D.scaledEmbed
      rw [C.e.right_inv hsc_in_tgt, SmoothChart4D.scaledAffine, add_sub_cancel_left,
        smul_smul, inv_mul_cancel₀ C.scale_pos.ne', one_smul]
    have hpull_cont : ContinuousAt pull y.1 := by
      have he_at : ContinuousAt C.e (discCoreMap4D (B.S3.S.F' i) y.1) :=
        C.e.continuousOn.continuousAt (C.e.open_source.mem_nhds (by
          rw [discCoreMap4D_eq_core, hyF]; exact C.e.map_target hsc_in_tgt))
      exact ((he_at.comp hcontF.continuousAt).sub_const C.center).const_smul C.scale⁻¹
    have hpull_eq : ∀ᶠ u in 𝓝 y.1, C.scaledEmbed (pull u) = discCoreMap4D (B.S3.S.F' i) u ∧
        pull u ∈ Metric.ball (0 : Euc4) 4 ∧ (if sideB then pull u ∈ PlaneA else pull u ∈ PlaneB) := by
      let coord : Fin 4 := if sideB then 0 else 2
      have hopen1 : IsOpen (OpenD2 ∩ discCoreMap4D (B.S3.S.F' i) ⁻¹'
          (C.e.symm '' Metric.ball C.center (4 * C.scale))) :=
        Metric.isOpen_ball.inter (hC_img_open.preimage hcontF)
      have hopen2 : IsOpen {z : Euc4 | z coord < 0} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) coord).continuous continuous_const
      filter_upwards [Filter.inter_mem (hopen1.mem_nhds ⟨hy_open, hF_in_open⟩)
          (hpull_cont.preimage_mem_nhds (hopen2.mem_nhds (by rw [hpull_y]; cases sideB <;> simpa [coord] using hz₀_neg)))]
        with u ⟨⟨huO, y', hy'b, hy'eq⟩, huNeg⟩
      have hy't : y' ∈ C.e.target := C.closedBall_subset_target
        ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR.le)) hy'b)
      have hpu : pull u = C.scale⁻¹ • (y' - C.center) := by dsimp only [pull]; rw [← hy'eq, C.e.right_inv hy't]
      have hpu_b4 : pull u ∈ Metric.ball (0 : Euc4) 4 := by
        rw [hpu, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr C.scale_pos.le),
          inv_mul_lt_iff₀ C.scale_pos]
        have : ‖y' - C.center‖ < 4 * C.scale := by simpa [Metric.mem_ball, dist_eq_norm] using hy'b
        linarith
      have hsc : C.scaledEmbed (pull u) = discCoreMap4D (B.S3.S.F' i) u := by
        rw [hpu]; unfold SmoothChart4D.scaledEmbed SmoothChart4D.scaledAffine
        rw [smul_smul, mul_inv_cancel₀ C.scale_pos.ne', one_smul, add_sub_cancel, hy'eq]
      have hpl := B.hslip_clean k (pull u) (Metric.ball_subset_closedBall hpu_b4) (by
        rw [hsc]; exact Or.inr (mem_iUnion.mpr ⟨i, ⟨u, Metric.ball_subset_closedBall huO⟩,
          (discCoreMap4D_eq_core (B.S3.S.F' i) ⟨u, Metric.ball_subset_closedBall huO⟩).symm⟩))
      refine ⟨hsc, hpu_b4, ?_⟩
      cases sideB
      · simp only [Bool.false_eq_true, ↓reduceIte] at huNeg ⊢
        exact hpl.resolve_left fun hA => by have := hA.1; change pull u 2 < 0 at huNeg; linarith
      · simp only [↓reduceIte] at huNeg ⊢
        exact hpl.resolve_right fun hB => by have := hB.1; change pull u 0 < 0 at huNeg; linarith
    have hpull_cd : ContDiffAt ℝ ∞ pull y.1 := by
      have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (discCoreMap4D (B.S3.S.F' i) y.1) :=
        contMDiffAt_of_mem_maximalAtlas C.e_mem_atlas (by
          rw [discCoreMap4D_eq_core, hyF]; exact C.e.map_target hsc_in_tgt)
      have hF_md : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (B.S3.S.F' i)) y.1 :=
        ((B.S3.S.F' i).contMDiff_extMap.comp
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt
      exact ((contMDiffAt_iff_contDiffAt.mp (he_sm.comp y.1 hF_md)).sub contDiffAt_const).const_smul C.scale⁻¹
    have hfd_comp : fderiv ℝ (e ∘ discCoreMap4D (B.S3.S.F' i)) y.1 =
        (fderiv ℝ (e ∘ C.scaledEmbed) z₀).comp (fderiv ℝ pull y.1) := by
      have hev : (e ∘ discCoreMap4D (B.S3.S.F' i)) =ᶠ[𝓝 y.1] (e ∘ C.scaledEmbed) ∘ pull :=
        hpull_eq.mono fun u hu => congrArg e hu.1.symm
      rw [hev.fderiv_eq]
      have hC' : HasFDerivAt (e ∘ C.scaledEmbed) (fderiv ℝ (e ∘ C.scaledEmbed) z₀) (pull y.1) := by
        rw [hpull_y]; exact (hC_cd.differentiableAt (by simp)).hasFDerivAt
      exact (hC'.comp y.1 (hpull_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    intro v
    have hpre : eqC.symm (fderiv ℝ (e ∘ discCoreMap4D (B.S3.S.F' i)) y.1 v) = fderiv ℝ pull y.1 v := by
      apply hC_bij.1; change eqC (eqC.symm _) = _; rw [LinearEquiv.apply_symm_apply, hfd_comp]; rfl
    rw [hpre]
    have hzero_coord : ∀ j : Fin 4, ((fun u => pull u j) =ᶠ[𝓝 y.1] fun _ => (0 : ℝ)) →
        (fderiv ℝ pull y.1 v) j = 0 := fun j hj => by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp y.1
        (hpull_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      have h2 : fderiv ℝ (fun u => pull u j) y.1 = 0 := by rw [hj.fderiv_eq]; exact (hasFDerivAt_const _ _).fderiv
      simpa [Function.comp_def, h2] using congrArg (fun T : Euc 2 →L[ℝ] ℝ => T v) h1.symm
    cases sideB
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hzero_coord 0 (hpull_eq.mono fun u hu => hu.2.2.1), hzero_coord 1 (hpull_eq.mono fun u hu => hu.2.2.2)⟩
    · simp only [↓reduceIte]
      exact ⟨hzero_coord 2 (hpull_eq.mono fun u hu => hu.2.2.1), hzero_coord 3 (hpull_eq.mono fun u hu => hu.2.2.2)⟩
  rw [hpt_eq]
  let S₁ := LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D D) 0).toLinearMap
  let S₂ := LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D (B.S3.S.F' i)) y.1).toLinearMap
  have hdisj : Disjoint S₁ S₂ := by
    rw [Submodule.disjoint_def]; rintro x ⟨u, rfl⟩ ⟨v, hv⟩
    have hx1 : eqC.symm (fderiv ℝ (e ∘ discCoreMap4D D) 0 u) = L_α u := by
      apply hC_bij.1; change eqC (eqC.symm _) = _; rw [LinearEquiv.apply_symm_apply, hcomp_α]; rfl
    have hx2 := hF_in_plane v
    change (fderiv ℝ (e ∘ discCoreMap4D (B.S3.S.F' i)) y.1) v = (fderiv ℝ (e ∘ discCoreMap4D D) 0) u at hv
    rw [hv, hx1] at hx2; simp [hL_disj u hx2]
  have hdim1 : Module.finrank ℝ S₁ = 2 := by
    rw [LinearMap.finrank_range_of_inj (fun u₁ u₂ h => by
      have h' : fderiv ℝ (e ∘ discCoreMap4D D) 0 u₁ = fderiv ℝ (e ∘ discCoreMap4D D) 0 u₂ := h
      rw [hcomp_α] at h'; exact hL_inj (hC_bij.1 h')), finrank_euclideanSpace_fin]
  have hdim2 : Module.finrank ℝ S₂ = 2 := by rw [LinearMap.finrank_range_of_inj hF_imm, finrank_euclideanSpace_fin]
  have hdim_sup : Module.finrank ℝ (S₁ ⊔ S₂ : Submodule ℝ Euc4) = 4 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
    rw [hdisj.eq_bot, finrank_bot, add_zero, hdim1, hdim2] at h; exact h
  exact Submodule.eq_top_of_finrank_eq (by rw [hdim_sup, finrank_euclideanSpace_fin])

private lemma swarmV5_cast_D_apply
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {α : Type*} (f : ∀ D : Stage3DiscWhitneyArcs_A4 A, D.κ → α)
    {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A} (hD : D₁ = D₂) (x : D₁.κ) :
    f D₁ x = f D₂ (hD ▸ x) := by
  cases hD; rfl

/-- **Unified Strip-Box Avoidance** for ANY hit point `y : ClosedD2` on `A.F (pairArcIndex (k, sideB))`
matching `(B.B0.B11.cornerChart kF).chart.scaledEmbed ((c_scale * s_c kF) • z₀)`. -/
theorem swarmV5_stripBox_disj_chart_hit
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k : B.S3.S.κ) (sideB : Bool)
    {c_scale : ℝ} (hc_pos : 0 < c_scale) (hc_le : c_scale ≤ 2)
    {z₀ : Euc4} (hz₀_n : ‖z₀‖ ≤ 2) (hz₀_ne : z₀ ≠ 0)
    (hz₀_pl : if sideB then z₀ ∈ PlaneA else z₀ ∈ PlaneB)
    {y : ClosedD2}
    (hy_eq : (A.F (pairArcIndex A B.B0.col.D.pair (B.hκ_eq ▸ k, sideB))).core y =
      (B.B0.B11.cornerChart (swarmV5ToF B k)).chart.scaledEmbed
        ((c_scale * B.B0.s_c (swarmV5ToF B k)) • z₀))
    (hsep : let ε := c_scale * B.B0.ε_c (swarmV5ToF B k)
            let s := Real.sqrt (1 - ε * (if sideB then z₀ 0 else z₀ 2))
            let t := ε * (if sideB then z₀ 1 else z₀ 3)
            1 / 4 + B.B0.δ_s (B.hκ_eq ▸ k) sideB < s / 4 ∨
            B.B0.δ_s (B.hκ_eq ▸ k) sideB < |t|) :
    ∀ (l : B.B0.col.D.κ) (side : Bool),
      pairArcIndex A B.B0.col.D.pair (l, side) =
        pairArcIndex A B.B0.col.D.pair (B.hκ_eq ▸ k, sideB) →
      y.1 ∉ swarmW04HStripDiffeo B.B0.col l side ''
        {w : Euc 2 | |w 0| ≤ 1 / 4 + B.B0.δ_s l side ∧ |w 1| ≤ B.B0.δ_s l side} := by
  intro l side hidx
  set kC : B.B0.col.D.κ := B.hκ_eq ▸ k
  set kF : B.B0.B11.F.D.κ := swarmV5ToF B k
  have hkC_eq : (B.B0.hcol_D ▸ kF : B.B0.col.D.κ) = kC := swarmV5_cast_D_bwd_fwd B.B0.hcol_D kC
  set ε : ℝ := c_scale * B.B0.ε_c kF
  have hεc_pos : 0 < B.B0.ε_c kF := by
    rw [B.B0.hε_c_eq kF]; exact mul_pos (B.B0.hs_c_pos kF) (B.B0.B11.hε_c_pos kF)
  have hεc_le : B.B0.ε_c kF ≤ 1 / 1024 := by
    rw [B.B0.hε_c_eq kF]
    nlinarith [B.B0.hs_c_le kF, B.B0.B11.hε_c_le kF, B.B0.hs_c_pos kF, B.B0.B11.hε_c_pos kF]
  have hε_pos : 0 < ε := mul_pos hc_pos hεc_pos
  have hε_le : ε ≤ 1 / 512 := by dsimp only [ε]; nlinarith
  have hz_coord : ∀ j : Fin 4, |z₀ j| ≤ 2 := fun j =>
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z₀ j).trans hz₀_n
  set c0 : ℝ := if sideB then z₀ 0 else z₀ 2
  set c1 : ℝ := if sideB then z₀ 1 else z₀ 3
  have hc0_abs : |c0| ≤ 2 := by cases sideB <;> simpa [c0] using hz_coord _
  have hc1_abs : |c1| ≤ 2 := by cases sideB <;> simpa [c1] using hz_coord _
  have hrad_nn : 0 ≤ 1 - ε * c0 := by nlinarith [(abs_le.mp hc0_abs).2]
  set s : ℝ := Real.sqrt (1 - ε * c0)
  set t : ℝ := ε * c1
  have hs_le : s ≤ 1 + 2 * ε := by
    have hsq : s ^ 2 ≤ (1 + 2 * ε) ^ 2 := by
      rw [Real.sq_sqrt hrad_nn]; nlinarith [(abs_le.mp hc0_abs).1]
    nlinarith [Real.sqrt_nonneg (1 - ε * c0)]
  have ht_abs : |t| ≤ 2 * ε := by
    dsimp only [t]; rw [abs_mul, abs_of_pos hε_pos]; nlinarith
  have hρc : 64 * B.B0.ε_c kF < B.B0.B11.F.ρ_c kF := B.B0.hε_c_ρc kF
  have hmar : 64 * B.B0.ε_c kF < B.B0.col.D.stripMargin kC sideB := by
    have h1 := B.B0.hε_c_margin kF sideB
    have h2 : B.B0.col.D.stripMargin kC sideB = B.B0.B11.F.D.stripMargin kF sideB :=
      swarmV5_cast_D_apply (fun D x => D.stripMargin x sideB) B.B0.hcol_D kC
    linarith
  have hε_le2 : ε ≤ 2 * B.B0.ε_c kF := by dsimp only [ε]; nlinarith
  let w0 : Euc 2 := mkEuc2 (s / 4) (if sideB && B.B0.col.orient kC then -t else t)
  have hw0_1_abs : |w0 1| = |t| := by
    change |if sideB && B.B0.col.orient kC then -t else t| = |t|
    split_ifs <;> simp [abs_neg]
  have hw0_box : swarmW04HStripDiffeo B.B0.col kC sideB w0 ∈ swarmW04HStripOpenBox B.B0.col kC sideB := by
    refine ⟨w0, ⟨?_, ?_⟩, rfl⟩
    · change |s / 4| < 1 / 4 + B.B0.col.D.stripMargin kC sideB / 2
      rw [abs_of_nonneg (by positivity)]; linarith
    · rw [hw0_1_abs]; linarith
  let u0 : ClosedD2 := ⟨swarmW04HStripDiffeo B.B0.col kC sideB w0,
    Metric.ball_subset_closedBall (swarmW04HStripOpenBox_subset_openD2 B.B0.col kC sideB hw0_box)⟩
  have hzb11_4 : (c_scale * B.B0.s_c kF) • z₀ ∈ Metric.closedBall (0 : Euc4) 4 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (mul_pos hc_pos (B.B0.hs_c_pos kF)).le]
    have hcs : c_scale * B.B0.s_c kF ≤ 1 / 8 := by nlinarith [B.B0.hs_c_le kF, B.B0.hs_c_pos kF]
    nlinarith [norm_nonneg z₀]
  have hε_prod : B.B0.B11.ε_c kF • ((c_scale * B.B0.s_c kF) • z₀) = ε • z₀ := by
    rw [smul_smul]; congr 1; dsimp only [ε]; rw [B.B0.hε_c_eq kF]; ring
  have hor_eq : B.B0.col.orient kC = B.B0.B11.F.orient kF := by rw [← hkC_eq, B.B0.hcol_orient kF]
  have hu0_eq : (A.F (pairArcIndex A B.B0.col.D.pair (kC, sideB))).core u0 =
      (B.B0.B11.cornerChart kF).chart.scaledEmbed ((c_scale * B.B0.s_c kF) • z₀) := by
    rw [B.B0.B11.corner_scaledEmbed_eq kF _ hzb11_4, hε_prod]
    have hcore_u0 : (A.F (pairArcIndex A B.B0.col.D.pair (kC, sideB))).core u0 =
        (A.F (pairArcIndex A B.B0.col.D.pair (kC, sideB))).extMap
          (euc2ProdToEuc4 (swarmW04HStripDiffeo B.B0.col kC sideB w0, 0)) :=
      ((A.F _).extMap_eq (u0, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have hstrip_eq : ∀ u : Euc 2,
        B.B0.col.D.stripMap kC sideB u = B.B0.B11.F.D.stripMap kF sideB u := fun u =>
      swarmV5_cast_D_apply (fun D x => D.stripMap x sideB u) B.B0.hcol_D kC
    have hstripY_eq : B.B0.col.D.stripY kC sideB = B.B0.B11.F.D.stripY kF sideB :=
      swarmV5_cast_D_apply (fun D x => D.stripY x sideB) B.B0.hcol_D kC
    have hpair_eq : pairArcIndex A B.B0.col.D.pair (kC, sideB) =
        pairArcIndex A B.B0.B11.F.D.pair (kF, sideB) :=
      swarmV5_cast_D_apply (fun D x => pairArcIndex A D.pair (x, sideB)) B.B0.hcol_D kC
    rw [hcore_u0]
    cases sideB
    · simp only [Bool.false_eq_true, ↓reduceIte] at hz₀_pl ⊢
      have hG := B.B0.B11.F.Φ_G kF t s
        (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith) (by linarith)
      have hpar : close2CornerEmbedUnit true (ε • z₀) = parabSheetG (WithLp.toLp 2 ![t, s]) := by
        apply euc4_ext
        · change ε * z₀ 3 = t; simp [t, c1]
        · change (1 : ℝ) * Real.sqrt (1 - (ε * z₀ 0 + ε * z₀ 2)) = s
          rw [hz₀_pl.1]; simp [s, c0]
        · change ε * z₀ 2 - ε * z₀ 0 = 1 - s ^ 2
          rw [hz₀_pl.1, Real.sq_sqrt hrad_nn]; simp [c0]
        · change ε * z₀ 1 = 0; rw [hz₀_pl.2]; ring
      rw [hpar, hG]
      simp only [pairArcIndex] at hpair_eq ⊢
      rw [hpair_eq]
      unfold Stage3DiscWhitneyArcs_A4.secondStripMap Stage3DiscWhitneyArcs_A4.secondStripBase stage3StripBaseLift
      simp only [Function.comp_apply]
      have harg : mkEuc2 (w0 0) (B.B0.B11.F.D.stripY kF false + w0 1) =
          stage3ArcAffine (B.B0.B11.F.D.stripY kF false) true (WithLp.toLp 2 ![t, s]) := by
        ext j; fin_cases j <;> simp [stage3ArcAffine, w0, mkEuc2]
      congr 1; apply euc4_ext
      · change swarmW04HStripDiffeo B.B0.col kC false w0 0 = _
        rw [swarmW04HStripDiffeo_apply, hstrip_eq, hstripY_eq]; exact congrArg (fun p : Euc 2 => (B.B0.B11.F.D.stripMap kF false p) 0) harg
      · change swarmW04HStripDiffeo B.B0.col kC false w0 1 = _
        rw [swarmW04HStripDiffeo_apply, hstrip_eq, hstripY_eq]; exact congrArg (fun p : Euc 2 => (B.B0.B11.F.D.stripMap kF false p) 1) harg
      · rfl
      · rfl
    · simp only [↓reduceIte] at hz₀_pl ⊢
      have hF := B.B0.B11.F.Φ_F kF s t
        (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith) (by linarith)
      have hpar : close2CornerEmbedUnit true (ε • z₀) = parabSheetF (WithLp.toLp 2 ![s, t]) := by
        apply euc4_ext
        · change ε * z₀ 3 = 0; rw [hz₀_pl.2]; ring
        · change (1 : ℝ) * Real.sqrt (1 - (ε * z₀ 0 + ε * z₀ 2)) = s
          rw [hz₀_pl.1]; simp [s, c0]
        · change ε * z₀ 2 - ε * z₀ 0 = s ^ 2 - 1
          rw [hz₀_pl.1, Real.sq_sqrt hrad_nn]; simp [c0]
        · change ε * z₀ 1 = t; simp [t, c1]
      rw [hpar, hF]
      simp only [pairArcIndex] at hpair_eq ⊢
      rw [hpair_eq]
      unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap
        Stage3DiscWhitneyArcs_A4.firstStripBase stage3StripBaseLift
      simp only [Function.comp_apply]
      have harg : mkEuc2 (w0 0) (B.B0.B11.F.D.stripY kF true + w0 1) =
          stage3ArcAffine (B.B0.B11.F.D.stripY kF true) false
            (flipEuc2 (B.B0.B11.F.orient kF) (WithLp.toLp 2 ![s, t])) := by
        ext j; fin_cases j
        · cases B.B0.B11.F.orient kF <;> simp [stage3ArcAffine, flipEuc2, w0, mkEuc2]
        · rw [← hor_eq]; cases h : B.B0.col.orient kC <;> simp [stage3ArcAffine, flipEuc2, w0, mkEuc2, h]
      congr 1; apply euc4_ext
      · change swarmW04HStripDiffeo B.B0.col kC true w0 0 = _
        rw [swarmW04HStripDiffeo_apply, hstrip_eq, hstripY_eq]; exact congrArg (fun p : Euc 2 => (B.B0.B11.F.D.stripMap kF true p) 0) harg
      · change swarmW04HStripDiffeo B.B0.col kC true w0 1 = _
        rw [swarmW04HStripDiffeo_apply, hstrip_eq, hstripY_eq]; exact congrArg (fun p : Euc 2 => (B.B0.B11.F.D.stripMap kF true p) 1) harg
      · rfl
      · rfl
  have hy_eq_u0 : y = u0 := by
    by_contra hne
    have hne_z : (c_scale * B.B0.s_c kF) • z₀ ≠ 0 :=
      smul_ne_zero (mul_pos hc_pos (B.B0.hs_c_pos kF)).ne' hz₀_ne
    exact B.B0.B11.corner_no_other_dp kF _ hzb11_4 hne_z _ _ y u0
      (fun h => hne (congrArg Prod.snd h)) hy_eq hu0_eq
  rw [hy_eq_u0]
  rintro ⟨w, ⟨hw0, hw1⟩, hEq⟩
  by_cases hls : (l, side) = (kC, sideB)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hls
    have hw_eq : w = w0 := (swarmW04HStripDiffeo B.B0.col kC side).injective hEq
    have h0 : w 0 = s / 4 := congrArg (fun p : Euc 2 => p 0) hw_eq
    have h1 : |w 1| = |t| := by rw [hw_eq]; exact hw0_1_abs
    rw [h0, abs_of_nonneg (by positivity)] at hw0
    rw [h1] at hw1
    rcases hsep with hs_sep | ht_sep <;> linarith
  · have hδlt : B.B0.δ_s l side < B.B0.col.D.stripMargin l side / 2 := B.B0.hδ_s_lt l side
    have hmem_ls : u0.1 ∈ swarmW04HStripOpenBox B.B0.col l side :=
      ⟨w, ⟨lt_of_le_of_lt hw0 (by linarith only [hδlt]), lt_of_le_of_lt hw1 hδlt⟩, hEq⟩
    exact Set.disjoint_left.mp (swarmW04HStripOpenBox_disjoint B.B0.col hls hidx) hmem_ls hw0_box

/-- Unified unique transverse hit of `swarmV5SlipMer sideB` (`true` = B hitting `firstDisc`,
`false` = A hitting `secondDisc`) at `u = 0`, in `OpenD2`, off `swarmW07SheetDP`, and outside every strip box! -/
theorem swarmV5SlipMer_unique_hit
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k : B.S3.S.κ) (sideB : Bool) :
    let i := if sideB then (B.S3.S.whitneyPair k).firstDisc else (B.S3.S.whitneyPair k).secondDisc
    let D := swarmV5SlipMer sideB (B.slipChart k).chart (B.slipChart k).scale_four
    ∃ y : ClosedD2,
      D.core ⟨0, mem_closedBall_self zero_le_one⟩ = (B.S3.S.F' i).core y ∧
      IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D (B.S3.S.F' i)) 0 y.1 ∧
      y.1 ∈ OpenD2 ∧
      y.1 ∉ swarmW07SheetDP B.S3.S i ∧
      (∀ (l : B.B0.col.D.κ) (side : Bool),
        pairArcIndex A B.B0.col.D.pair (l, side) = i →
        y.1 ∉ swarmW04HStripDiffeo B.B0.col l side ''
          {w : Euc 2 | |w 0| ≤ 1 / 4 + B.B0.δ_s l side ∧ |w 1| ≤ B.B0.δ_s l side}) := by
  intro i D
  let z₀ : Euc4 := if sideB then WithLp.toLp 2 ![-1, 0, 0, 0] else WithLp.toLp 2 ![0, 0, -1, 0]
  have hcore0 : D.core ⟨0, mem_closedBall_self zero_le_one⟩ = (B.slipChart k).chart.scaledEmbed z₀ := by
    change (B.slipChart k).chart.scaledEmbed (swarmV5FlatMeridianModel sideB _) = _
    congr 1; cases sideB <;> ext j <;> fin_cases j <;>
      simp [swarmV5FlatMeridianModel, symFlatMeridianA, symFlatMeridianB, z₀]
  have hz₀_b4 : z₀ ∈ Metric.ball (0 : Euc4) 4 := by
    rw [mem_ball_zero_iff]
    have : ‖z₀‖ ^ 2 < 16 := by cases sideB <;> simp only [z₀, Bool.false_eq_true, ↓reduceIte] <;> rw [norm_sq_toLp4] <;> norm_num
    nlinarith [norm_nonneg z₀]
  have hz₀4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 := Metric.ball_subset_closedBall hz₀_b4
  have hz₀_ne : z₀ ≠ 0 := by
    cases sideB <;> intro h
    · have := congrArg (fun v : Euc4 => v 2) h; simp [z₀] at this
    · have := congrArg (fun v : Euc4 => v 0) h; simp [z₀] at this
  have hget_y : ∃ y : ClosedD2, (B.S3.S.F' i).core y = (B.slipChart k).chart.scaledEmbed z₀ := by
    cases sideB
    · exact B.hslip_planeB k z₀ hz₀4 ⟨rfl, rfl⟩
    · exact B.hslip_planeA k z₀ hz₀4 ⟨rfl, rfl⟩
  obtain ⟨y, hy⟩ := hget_y
  have hy_open : y.1 ∈ OpenD2 := by
    by_contra hnot
    have hbdy : (B.S3.S.F' i).core y ∈ K ∪ ⋃ j, Set.range (P.boundary j).map :=
      Or.inr (mem_iUnion.mpr ⟨i, swarmW03_core_mem_boundary_of_not_open (B.S3.S.F' i) y hnot⟩)
    rw [hy] at hbdy
    exact Set.disjoint_left.mp (B.hslip_avoids_K_bdy k)
      ((B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le ⟨z₀, hz₀4, rfl⟩) hbdy
  have hy_notDP : y.1 ∉ swarmW07SheetDP B.S3.S i := by
    rintro ⟨hcl, j, u, hne, hEq⟩
    have hsub : (⟨y.1, hcl⟩ : ClosedD2) = y := rfl
    rw [hsub, hy] at hEq
    exact B.hslip_no_other_dp k z₀ hz₀4 hz₀_ne i j y u (fun h => hne h.symm) hy hEq.symm
  let L_α : Euc 2 →L[ℝ] Euc4 :=
    if sideB then
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![0, 0, (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
            (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)])
    else
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![(1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
            (1 / 8 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2), 0, 0])
  have hTr : IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D (B.S3.S.F' i)) 0 y.1 := by
    refine swarmV5_slip_plane_transverse B k i D hz₀_b4 hy_open hcore0 hy
      (α_euc := fun u => swarmV5FlatMeridianExt sideB (euc2ProdToEuc4 (u, 0))) (L_α := L_α) (sideB := sideB)
      rfl ?_ ?_ ?_ (by cases sideB <;> (change (-1 : ℝ) < 0; norm_num)) ?_
    · have h0 : euc4FstCLM (euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2))) = 0 := by
        change (euc4ToEuc2Prod _).1 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h1 : euc4SndCLM (euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2))) = 0 := by
        change (euc4ToEuc2Prod _).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      cases sideB <;> ext j <;> fin_cases j <;>
        simp [swarmV5FlatMeridianExt, z₀, h0, h1, swarmClamp2D_eq_self (by norm_num : ‖(0 : Euc 2)‖ ≤ 1)]
    · have hα_ev : (fun u => swarmV5FlatMeridianExt sideB (euc2ProdToEuc4 (u, 0))) =ᶠ[𝓝 (0 : Euc 2)] fun u => z₀ + L_α u := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with u hu
        have hu1 : ‖u‖ ≤ 1 := (mem_ball_zero_iff.mp hu).le
        have h0 : euc4FstCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = u := by
          change (euc4ToEuc2Prod _).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h1 : euc4SndCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = 0 := by
          change (euc4ToEuc2Prod _).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        cases sideB <;> ext j <;> fin_cases j <;>
          simp [L_α, swarmV5FlatMeridianExt, z₀, h0, h1,
            swarmClamp2D_eq_self hu1, swarmClamp2D_eq_self (by norm_num : ‖(0 : Euc 2)‖ ≤ 1)]
      have hfd1 : HasFDerivAt (fun u => z₀ + L_α u) L_α (0 : Euc 2) := by
        simpa [zero_add] using (hasFDerivAt_const z₀ (0 : Euc 2)).fun_add L_α.hasFDerivAt
      exact hfd1.congr_of_eventuallyEq hα_ev
    · intro u₁ u₂ hEq
      cases sideB <;> simp only [L_α, Bool.false_eq_true, ↓reduceIte] at hEq
      · have h0 : (1 / 8 : ℝ) * u₁ 0 = (1 / 8 : ℝ) * u₂ 0 := congrArg (fun z : Euc4 => z 0) hEq
        have h1 : (1 / 8 : ℝ) * u₁ 1 = (1 / 8 : ℝ) * u₂ 1 := congrArg (fun z : Euc4 => z 1) hEq
        ext j; fin_cases j
        · change u₁ 0 = u₂ 0; linarith
        · change u₁ 1 = u₂ 1; linarith
      · have h2 : (1 / 8 : ℝ) * u₁ 0 = (1 / 8 : ℝ) * u₂ 0 := congrArg (fun z : Euc4 => z 2) hEq
        have h3 : (1 / 8 : ℝ) * u₁ 1 = (1 / 8 : ℝ) * u₂ 1 := congrArg (fun z : Euc4 => z 3) hEq
        ext j; fin_cases j
        · change u₁ 0 = u₂ 0; linarith
        · change u₁ 1 = u₂ 1; linarith
    · intro u hu
      cases sideB <;> simp only [L_α, Bool.false_eq_true, ↓reduceIte] at hu
      · have h0 : (1 / 8 : ℝ) * u 0 = 0 := hu.1; have h1 : (1 / 8 : ℝ) * u 1 = 0 := hu.2
        ext j; fin_cases j
        · change u 0 = 0; linarith
        · change u 1 = 0; linarith
      · have h2 : (1 / 8 : ℝ) * u 0 = 0 := hu.1; have h3 : (1 / 8 : ℝ) * u 1 = 0 := hu.2
        ext j; fin_cases j
        · change u 0 = 0; linarith
        · change u 1 = 0; linarith
  have hi_eq : pairArcIndex A B.B0.col.D.pair (B.hκ_eq ▸ k, sideB) = i := by
    have h2 : pairArcIndex A B.B0.col.D.pair (B.hκ_eq ▸ k, sideB) =
        pairArcIndex A B.B0.B11.F.D.pair (swarmV5ToF B k, sideB) :=
      swarmV5_cast_D_apply (fun D x => pairArcIndex A D.pair (x, sideB)) B.B0.hcol_D (B.hκ_eq ▸ k)
    rw [h2]; cases sideB
    · exact (B.hpair_snd k).symm
    · exact (B.hpair_fst k).symm
  refine ⟨y, hcore0.trans hy.symm, hTr, hy_open, hy_notDP, fun l side hidx => ?_⟩
  refine swarmV5_stripBox_disj_chart_hit B k sideB (c_scale := 7 / 4) (by norm_num) (by norm_num)
    (z₀ := z₀) (by have : ‖z₀‖ ^ 2 ≤ 4 := by
                     cases sideB <;> simp only [z₀, Bool.false_eq_true, ↓reduceIte] <;> rw [norm_sq_toLp4] <;> norm_num
                   nlinarith [norm_nonneg z₀]) hz₀_ne (by cases sideB <;> exact ⟨rfl, rfl⟩)
    ?_ ?_ l side (hidx.trans hi_eq.symm)
  · rw [hi_eq, ← B.hF'_core_eq i, hy, B.hslip_chart_eq k, B.B0.slip_scaledEmbed_eq]; rfl
  · left
    set kF := swarmV5ToF B k
    have hkC_back : (B.B0.hcol_D ▸ kF : B.B0.col.D.κ) = B.hκ_eq ▸ k :=
      swarmV5_cast_D_bwd_fwd B.B0.hcol_D (B.hκ_eq ▸ k)
    have hε0 : 0 < B.B0.ε_c kF := by rw [B.B0.hε_c_eq]; exact mul_pos (B.B0.hs_c_pos _) (B.B0.B11.hε_c_pos _)
    have hεle : B.B0.ε_c kF ≤ 1 / 1024 := by
      rw [B.B0.hε_c_eq]; nlinarith [B.B0.hs_c_le kF, B.B0.B11.hε_c_le kF, B.B0.hs_c_pos kF, B.B0.B11.hε_c_pos kF]
    have hsin : Real.sin (1 / 16 : ℝ) ≤ 1 / 16 := (abs_le.mp (Real.abs_sin_le_abs.trans (by norm_num))).2
    have hδ_lt : B.B0.δ_s (B.hκ_eq ▸ k) sideB < B.B0.ε_c kF * (65 / 1024) := by
      cases sideB
      · have h1 := B.B0.hδ_s_lt_merA kF; rw [hkC_back] at h1
        have h2 : swarmMeridianNormalA 1 = (1 + 1 / 64 : ℝ) * Real.sin (1 / 16) := by
          simp [swarmMeridianNormalA, rotAngle2D, torusBaseE0]
        rw [h2] at h1; nlinarith
      · have h1 := B.B0.hδ_s_lt_merB kF; rw [hkC_back] at h1
        have h2 : swarmMeridianNormalB 1 = (1 - 1 / 64 : ℝ) * Real.sin (1 / 16) := by
          simp [swarmMeridianNormalB, rotAngle2D, torusBaseE0]
        rw [h2] at h1; nlinarith
    have hcz : (if sideB then z₀ 0 else z₀ 2) = -1 := by cases sideB <;> rfl
    rw [hcz]
    have hsq_gt : (1 + (3 / 4 : ℝ) * B.B0.ε_c kF) ^ 2 < (Real.sqrt (1 - (7 / 4 : ℝ) * B.B0.ε_c kF * -1)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; nlinarith
    have hs_gt : 1 + (3 / 4 : ℝ) * B.B0.ε_c kF < Real.sqrt (1 - (7 / 4 : ℝ) * B.B0.ε_c kF * -1) := by
      nlinarith [Real.sqrt_nonneg (1 - (7 / 4 : ℝ) * B.B0.ε_c kF * -1)]
    linarith

/-- Strip-box avoidance for the canonical `B.S3.pkg.lift k`'s `meridianB` / `meridianA` hits on `B.S3.S.F'`. -/
theorem swarmV5_corMer_stripBox_clear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k : B.S3.S.κ) (sideB : Bool)
    {y : ClosedD2}
    (hy : (if sideB then (B.S3.pkg.lift k).meridianB.core else (B.S3.pkg.lift k).meridianA.core)
            ⟨0, mem_closedBall_self zero_le_one⟩ =
          (B.S3.S.F' (if sideB then (B.S3.S.whitneyPair k).firstDisc else (B.S3.S.whitneyPair k).secondDisc)).core y) :
    ∀ (l : B.B0.col.D.κ) (side : Bool),
      pairArcIndex A B.B0.col.D.pair (l, side) =
        (if sideB then (B.S3.S.whitneyPair k).firstDisc else (B.S3.S.whitneyPair k).secondDisc) →
      y.1 ∉ swarmW04HStripDiffeo B.B0.col l side ''
        {w : Euc 2 | |w 0| ≤ 1 / 4 + B.B0.δ_s l side ∧ |w 1| ≤ B.B0.δ_s l side} := by
  intro l side hidx
  set kF := swarmV5ToF B k
  have hkC_back : (B.B0.hcol_D ▸ kF : B.B0.col.D.κ) = B.hκ_eq ▸ k :=
    swarmV5_cast_D_bwd_fwd B.B0.hcol_D (B.hκ_eq ▸ k)
  have hε0 : 0 < B.B0.ε_c kF := by rw [B.B0.hε_c_eq]; exact mul_pos (B.B0.hs_c_pos _) (B.B0.B11.hε_c_pos _)
  have hsin_pos : 0 < Real.sin (1 / 16 : ℝ) := by
    have := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 16); linarith
  have hi_eq : pairArcIndex A B.B0.col.D.pair (B.hκ_eq ▸ k, sideB) =
      (if sideB then (B.S3.S.whitneyPair k).firstDisc else (B.S3.S.whitneyPair k).secondDisc) := by
    have h2 : pairArcIndex A B.B0.col.D.pair (B.hκ_eq ▸ k, sideB) =
        pairArcIndex A B.B0.B11.F.D.pair (kF, sideB) :=
      swarmV5_cast_D_apply (fun D x => pairArcIndex A D.pair (x, sideB)) B.B0.hcol_D (B.hκ_eq ▸ k)
    rw [h2]; cases sideB
    · exact (B.hpair_snd k).symm
    · exact (B.hpair_fst k).symm
  cases sideB
  · let zA : Euc4 := euc2ProdToEuc4 (0, swarmMeridianNormalA)
    have hnormA1 : 0 < swarmMeridianNormalA 1 := by
      have : swarmMeridianNormalA 1 = (1 + 1 / 64 : ℝ) * Real.sin (1 / 16) := by
        simp [swarmMeridianNormalA, rotAngle2D, torusBaseE0]
      rw [this]; positivity
    have hzA_n : ‖zA‖ ≤ 2 := by
      have hcore : swarmModelMeridianA.core ⟨0, mem_closedBall_self zero_le_one⟩ = zA := by
        rw [swarmModelMeridianA_core_apply]; simp [zA, swarmDiskShift2D]
      exact (mem_ball_zero_iff.mp (hcore ▸ swarmModelMeridianA_framing_subset_ball2
        ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)).le
    have hzA_ne : zA ≠ 0 := fun h => by
      have : zA 3 = swarmMeridianNormalA 1 := rfl; rw [h] at this; simp at this; linarith
    refine swarmV5_stripBox_disj_chart_hit B k false (c_scale := 1 / 8) (by norm_num) (by norm_num)
      (z₀ := zA) hzA_n hzA_ne ⟨rfl, rfl⟩ ?_ ?_ l side (hidx.trans hi_eq.symm)
    · rw [hi_eq]; simp only [Bool.false_eq_true, ↓reduceIte] at hy ⊢
      rw [← B.hF'_core_eq, ← hy, B.S3.pkg.lift_eq_canonical k]
      change (B.S3.pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianA.core ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [B.hcorner_chart_eq k]; change (B.B0.cornerChart kF).chart.scaledEmbed _ = _
      rw [B.B0.corner_scaledEmbed_eq kF, swarmModelMeridianA_core_apply]; simp [zA, swarmDiskShift2D]; rfl
    · right
      have h1 := B.B0.hδ_s_lt_merA_cor kF; rw [hkC_back] at h1
      change B.B0.δ_s (B.hκ_eq ▸ k) false < |((1 / 8 : ℝ) * B.B0.ε_c kF) * zA 3|
      rw [show |((1 / 8 : ℝ) * B.B0.ε_c kF) * zA 3| = ((1 / 8 : ℝ) * B.B0.ε_c kF) * swarmMeridianNormalA 1 from
        abs_of_pos (mul_pos (by positivity) hnormA1)]
      exact h1
  · let zB : Euc4 := euc2ProdToEuc4 (swarmMeridianNormalB, 0)
    have hnormB1 : 0 < swarmMeridianNormalB 1 := by
      have : swarmMeridianNormalB 1 = (1 - 1 / 64 : ℝ) * Real.sin (1 / 16) := by
        simp [swarmMeridianNormalB, rotAngle2D, torusBaseE0]
      rw [this]; positivity
    have hzB_n : ‖zB‖ ≤ 2 := by
      have hcore : swarmModelMeridianB.core ⟨0, mem_closedBall_self zero_le_one⟩ = zB := by
        rw [swarmModelMeridianB_core_apply]; simp [zB, swarmDiskShift2D]
      exact (mem_ball_zero_iff.mp (hcore ▸ swarmModelMeridianB_framing_subset_ball2
        ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)).le
    have hzB_ne : zB ≠ 0 := fun h => by
      have : zB 1 = swarmMeridianNormalB 1 := rfl; rw [h] at this; simp at this; linarith
    refine swarmV5_stripBox_disj_chart_hit B k true (c_scale := 1 / 8) (by norm_num) (by norm_num)
      (z₀ := zB) hzB_n hzB_ne ⟨rfl, rfl⟩ ?_ ?_ l side (hidx.trans hi_eq.symm)
    · rw [hi_eq]; simp only [↓reduceIte] at hy ⊢
      rw [← B.hF'_core_eq, ← hy, B.S3.pkg.lift_eq_canonical k]
      change (B.S3.pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianB.core ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [B.hcorner_chart_eq k]; change (B.B0.cornerChart kF).chart.scaledEmbed _ = _
      rw [B.B0.corner_scaledEmbed_eq kF, swarmModelMeridianB_core_apply]; simp [zB, swarmDiskShift2D]; rfl
    · right
      have h1 := B.B0.hδ_s_lt_merB_cor kF; rw [hkC_back] at h1
      change B.B0.δ_s (B.hκ_eq ▸ k) true < |((1 / 8 : ℝ) * B.B0.ε_c kF) * zB 1|
      rw [show |((1 / 8 : ℝ) * B.B0.ε_c kF) * zB 1| = ((1 / 8 : ℝ) * B.B0.ε_c kF) * swarmMeridianNormalB 1 from
        abs_of_pos (mul_pos (by positivity) hnormB1)]
      exact h1

end SlipRawMeridians

end Poincare4DModern.Core
