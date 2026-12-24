import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_03A1_TorusPushPrimitives4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_02B_CapBdyClearSecondSpheres4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B0_ScaleBudget4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` — Module S2B_03B: Own-Base Probe & 2D Graph-Shear Straightening
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_03B_OwnProbeAndGraphShear4D`)

Resolves **Obstruction 14** (arbitrary `S1.ρ k` trapping a knotted ribbon pocket of
`v0ModelExactNeck` outside `S1.B.swarmRetainedBase S1.ρ k`) cleanly and unconditionally via a
1-point-per-`k` closed Whitney/collar-clear probe `S2BOwnBaseProbe.Z_own_probe` plus an explicit
normal-preserving global `SmoothEucDiffeo 4` graph shear:

1. **`s2b_exists_2d_graph_shear4D`**: composes two `S2B_03A1.s2b_exists_flat_graph_shear4D` shears
   (conjugating one by the `0 ↔ 1` isometric swap) to realize ANY small `C^∞` 2D shift
   `(u, v) ↦ (u + Δ v, v)` on a base box `[x₀ 0 - δ, x₀ 0 + δ] × [x₀ 1 - δ, x₀ 1 + δ] × closedBall 0 R_mid`
   while preserving `euc4SndCLM` identically everywhere and fixing everything outside the `3 δ` box.
2. **`s2b_exactNeck_local_graph_in_whitney`**: proves via IFT at the unique transverse hit
   `x₀` (`Qv.Q.private_hit_room k`) that on `{‖u‖ ≤ 1, ‖v‖ ≤ ρ_graph}`,
   `(Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (u, v)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k`
   holds **if and only if** `u = a_k v` for a globally `C^∞` map `a_k : Euc 2 → Euc 2` with
   `a_k 0 = x₀.1`!
3. **`S2BOwnBaseProbe` & `s2b_exists_ownBaseProbe` & `S2BOwnBaseProbe.exists_straightened_baseChart`**:
   constructs the closed Whitney/collar-clear 1-point-per-`k` probe `Z_own_probe`, proves that any
   `S1` clearing `Z_own_probe` admits a global `SmoothEucDiffeo 4` `Φ` preserving `euc4SndCLM`
   identically (hence fixing `S1.B.swarmRetainedBase S1.ρ k` setwise) and straightening
   `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k` in `(S1.B.base k).F (S1.ρ k) ∘ Φ` coordinates
   to the EXACT vertical fiber `{u = x₀.1}` on `A_ret × closedBall 0 (1 + 2 * ε_max)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff

/-! ## Section 1: Normal-Preserving 2D Graph Shear in `Euc4` -/

section GraphShear2D

/-- Isometric coordinate swap `(z 0, z 1, z 2, z 3) ↦ (z 1, z 0, z 2, z 3)` as a `SmoothEucDiffeo 4`. -/
def s2bSwap01 : SmoothEucDiffeo 4 where
  toEquiv :=
    { toFun := fun z => WithLp.toLp 2 ![z 1, z 0, z 2, z 3]
      invFun := fun z => WithLp.toLp 2 ![z 1, z 0, z 2, z 3]
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun z => by ext i; fin_cases i <;> rfl }
  contDiff_toFun := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  contDiff_invFun := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff

private lemma s2bSwap01_snd (z : Euc4) : euc4SndCLM (s2bSwap01.toEquiv z) = euc4SndCLM z := by
  ext i; fin_cases i <;> rfl

/-- **Normal-Preserving 2D Graph Shear (`s2b_exists_2d_graph_shear4D`)**:
Given `x₀ : Euc 2`, `δ > 0`, and `0 < R_mid < R_out`, produces `c_max > 0` such that for ANY
`ContDiff ℝ ∞` shift `Δ : Euc 2 → Euc 2` bounded by `‖Δ v‖ ≤ c_max` on `‖v‖ ≤ R_out`, there exists
a global `SmoothEucDiffeo 4` `Φ` that:
1. preserves `euc4SndCLM z` identically everywhere (`‖v‖` unchanged!),
2. equals the identity outside `Ioo (x₀ 0 - 3*δ) (x₀ 0 + 3*δ) × Ioo (x₀ 1 - 3*δ) (x₀ 1 + 3*δ) × ball 0 R_out`,
3. maps `(u, v) ↦ (u + Δ v, v)` identically on `[x₀ 0 - δ/2, x₀ 0 + δ/2] × [x₀ 1 - δ/2, x₀ 1 + δ/2] × closedBall 0 R_mid`! -/
theorem s2b_exists_2d_graph_shear4D
    (x₀ : Euc 2) {δ R_mid R_out : ℝ} (hδ : 0 < δ) (hRmid : 0 < R_mid) (hRout : R_mid < R_out) :
    ∃ c_max : ℝ, 0 < c_max ∧
      ∀ {Δ : Euc 2 → Euc 2}, ContDiff ℝ ∞ Δ →
        (∀ v : Euc 2, ‖v‖ ≤ R_out → ‖Δ v‖ ≤ c_max) →
        ∃ Φ : SmoothEucDiffeo 4,
          (∀ z : Euc4, euc4SndCLM (Φ.toEquiv z) = euc4SndCLM z) ∧
          (∀ z : Euc4, ¬ (z 0 ∈ Set.Ioo (x₀ 0 - 3 * δ) (x₀ 0 + 3 * δ) ∧
            z 1 ∈ Set.Ioo (x₀ 1 - 3 * δ) (x₀ 1 + 3 * δ) ∧ ‖euc4SndCLM z‖ < R_out) →
            Φ.toEquiv z = z) ∧
          (∀ u v : Euc 2, u 0 ∈ Set.Icc (x₀ 0 - δ / 2) (x₀ 0 + δ / 2) →
            u 1 ∈ Set.Icc (x₀ 1 - δ / 2) (x₀ 1 + δ / 2) → ‖v‖ ≤ R_mid →
            Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u + Δ v, v)) := by
  obtain ⟨c₁, hc₁0, hSh₁⟩ := s2b_exists_flat_graph_shear4D (a₀ := x₀ 0) (b₀ := x₀ 1) hδ hRmid hRout
  obtain ⟨c₀, hc₀0, hSh₀⟩ := s2b_exists_flat_graph_shear4D (a₀ := x₀ 1) (b₀ := x₀ 0) hδ hRmid hRout
  let c_max : ℝ := min (min c₀ c₁) (δ / 2)
  refine ⟨c_max, lt_min (lt_min hc₀0 hc₁0) (half_pos hδ), fun {Δ} hΔ_cd hΔ_bd => ?_⟩
  have hΔ0_cd : ContDiff ℝ ∞ (fun v : Euc 2 => Δ v 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hΔ_cd
  have hΔ1_cd : ContDiff ℝ ∞ (fun v : Euc 2 => Δ v 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hΔ_cd
  have hΔ0_bd : ∀ v : Euc 2, ‖v‖ ≤ R_out → |Δ v 0| ≤ c₀ := fun v hv =>
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (Δ v) 0).trans (hΔ_bd v hv)).trans
      ((min_le_left _ _).trans (min_le_left _ _))
  have hΔ1_bd : ∀ v : Euc 2, ‖v‖ ≤ R_out → |Δ v 1| ≤ c₁ := fun v hv =>
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (Δ v) 1).trans (hΔ_bd v hv)).trans
      ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨Sh₁, hSh1_fix, hSh1_out, hSh1_in⟩ := hSh₁ hΔ1_cd hΔ1_bd
  obtain ⟨Sh₀_sw, hSh0_fix, hSh0_out, hSh0_in⟩ := hSh₀ hΔ0_cd hΔ0_bd
  let Sh₀ : SmoothEucDiffeo 4 := (s2bSwap01.trans Sh₀_sw).trans s2bSwap01
  let Φ : SmoothEucDiffeo 4 := Sh₁.trans Sh₀
  have hSh0_snd (z : Euc4) : euc4SndCLM (Sh₀.toEquiv z) = euc4SndCLM z := by
    change euc4SndCLM (s2bSwap01.toEquiv (Sh₀_sw.toEquiv (s2bSwap01.toEquiv z))) = _
    rw [s2bSwap01_snd, (hSh0_fix _).2, s2bSwap01_snd]
  have hSh0_coord1 (z : Euc4) : Sh₀.toEquiv z 1 = z 1 := by
    change s2bSwap01.toEquiv (Sh₀_sw.toEquiv (s2bSwap01.toEquiv z)) 1 = z 1
    change Sh₀_sw.toEquiv (s2bSwap01.toEquiv z) 0 = z 1
    rw [(hSh0_fix _).1]; rfl
  refine ⟨Φ, fun z => ?_, fun z hz => ?_, fun u v hu0 hu1 hv => ?_⟩
  · change euc4SndCLM (Sh₀.toEquiv (Sh₁.toEquiv z)) = euc4SndCLM z
    rw [hSh0_snd, (hSh1_fix z).2]
  · have h1 : Sh₁.toEquiv z = z := hSh1_out z hz
    change Sh₀.toEquiv (Sh₁.toEquiv z) = z
    rw [h1]
    change s2bSwap01.toEquiv (Sh₀_sw.toEquiv (s2bSwap01.toEquiv z)) = z
    have hsw : Sh₀_sw.toEquiv (s2bSwap01.toEquiv z) = s2bSwap01.toEquiv z := by
      apply hSh0_out
      intro ⟨h0, h1', hv'⟩
      apply hz
      refine ⟨h1', h0, ?_⟩
      rwa [s2bSwap01_snd] at hv'
    rw [hsw]; exact s2bSwap01.toEquiv.left_inv z
  · let z := euc2ProdToEuc4 (u, v)
    have hz0 : z 0 = u 0 := rfl
    have hz1 : z 1 = u 1 := rfl
    have hzsnd : euc4SndCLM z = v := by ext i; fin_cases i <;> rfl
    have h1_eq : Sh₁.toEquiv z 1 = u 1 + Δ v 1 := by
      have h := hSh1_in z ⟨by linarith [hu0.1], by linarith [hu0.2]⟩
        ⟨by linarith [hu1.1], by linarith [hu1.2]⟩ (by rw [hzsnd]; exact hv)
      rwa [hz1, hzsnd] at h
    have h1_c0 : Sh₁.toEquiv z 0 = u 0 := (hSh1_fix z).1.trans hz0
    have h1_snd : euc4SndCLM (Sh₁.toEquiv z) = v := (hSh1_fix z).2.trans hzsnd
    have hΔ1_half : |Δ v 1| ≤ δ / 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (Δ v) 1).trans
        (hΔ_bd v (hv.trans hRout.le))).trans (min_le_right _ _)
    have h1_in1 : Sh₁.toEquiv z 1 ∈ Set.Icc (x₀ 1 - δ) (x₀ 1 + δ) := by
      rw [h1_eq]; have := abs_le.mp hΔ1_half
      exact ⟨by linarith [hu1.1], by linarith [hu1.2]⟩
    have h0_eq : Sh₀.toEquiv (Sh₁.toEquiv z) 0 = u 0 + Δ v 0 := by
      change Sh₀_sw.toEquiv (s2bSwap01.toEquiv (Sh₁.toEquiv z)) 1 = u 0 + Δ v 0
      have h := hSh0_in (s2bSwap01.toEquiv (Sh₁.toEquiv z)) h1_in1
        ⟨by change Sh₁.toEquiv z 0 ≥ _; linarith [h1_c0, hu0.1],
         by change Sh₁.toEquiv z 0 ≤ _; linarith [h1_c0, hu0.2]⟩
        (by rw [s2bSwap01_snd, h1_snd]; exact hv)
      rw [s2bSwap01_snd, h1_snd] at h
      exact h.trans (by change Sh₁.toEquiv z 0 + Δ v 0 = _; rw [h1_c0])
    have h0_c1 : Sh₀.toEquiv (Sh₁.toEquiv z) 1 = u 1 + Δ v 1 :=
      (hSh0_coord1 (Sh₁.toEquiv z)).trans h1_eq
    have h0_snd : euc4SndCLM (Sh₀.toEquiv (Sh₁.toEquiv z)) = v :=
      (hSh0_snd (Sh₁.toEquiv z)).trans h1_snd
    change Sh₀.toEquiv (Sh₁.toEquiv z) = euc2ProdToEuc4 (u + Δ v, v)
    ext i; fin_cases i
    · exact h0_eq
    · exact h0_c1
    · exact congrArg (fun w : Euc 2 => w 0) h0_snd
    · exact congrArg (fun w : Euc 2 => w 1) h0_snd

end GraphShear2D

/-! ## Section 2: Local `C^∞` Graph Representation of `exactNeckAndSlab Qv k` in `(Qv.Q.S.whitney k)` -/

section ExactNeckLocalGraph

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
private lemma s2b_scaledEmbed_image_isOpen
    {K_c : Set M} (C : SmoothChart4D M K_c) (hR4 : 4 * C.scale < C.radius)
    {V : Set Euc4} (hV_open : IsOpen V) (hV_sub : V ⊆ Metric.ball (0 : Euc4) 4) :
    IsOpen (C.scaledEmbed '' V) := by
  have hIm_eq : C.scaledEmbed '' V = C.e.source ∩ (fun x => C.scale⁻¹ • (C.e x - C.center)) ⁻¹' V := by
    ext x; constructor
    · rintro ⟨z, hzV, rfl⟩
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := Metric.ball_subset_closedBall (hV_sub hzV)
      have hyt : C.scaledAffine z ∈ C.e.target := by
        refine C.closedBall_subset_target ?_
        rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg C.scale_pos.le]
        nlinarith [mem_closedBall_zero_iff.mp hz4, C.scale_pos]
      refine ⟨C.e.map_target hyt, ?_⟩
      change C.scale⁻¹ • (C.e (C.e.symm (C.scaledAffine z)) - C.center) ∈ V
      rw [C.e.right_inv hyt, SmoothChart4D.scaledAffine, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ C.scale_pos.ne', one_smul]
      exact hzV
    · rintro ⟨hx_src, hxV⟩
      let z : Euc4 := C.scale⁻¹ • (C.e x - C.center)
      have hz4 : z ∈ Metric.ball (0 : Euc4) 4 := hV_sub hxV
      have haff : C.scaledAffine z = C.e x := by
        dsimp only [z, SmoothChart4D.scaledAffine]
        rw [smul_smul, mul_inv_cancel₀ C.scale_pos.ne', one_smul, add_sub_cancel]
      refine ⟨z, hxV, ?_⟩
      change C.e.symm (C.scaledAffine z) = x
      rw [haff, C.e.left_inv hx_src]
  rw [hIm_eq]
  have hcont : ContinuousOn (fun x => C.scale⁻¹ • (C.e x - C.center)) C.e.source :=
    ((C.e.continuousOn.sub continuousOn_const).const_smul C.scale⁻¹)
  exact hcont.isOpen_inter_preimage C.e.open_source hV_open

private lemma s2b_toOpenPartialHomeomorph_symm_contDiffAt_eventually
    {d : ℕ} {U : Set (Euc d)} (hU : IsOpen U) {f : Euc d → Euc d}
    (hf_on : ContDiffOn ℝ ∞ f U) {x₀ : Euc d} (hx₀ : x₀ ∈ U)
    {L : Euc d ≃L[ℝ] Euc d} (hL : HasFDerivAt f (L : Euc d →L[ℝ] Euc d) x₀)
    (hf_at : ContDiffAt ℝ ∞ f x₀) :
    ∀ᶠ y in 𝓝 (f x₀), ContDiffAt ℝ ∞ (hf_at.toOpenPartialHomeomorph f hL (by simp)).symm y := by
  let ph := hf_at.toOpenPartialHomeomorph f hL (by simp)
  have hx₀_ph : x₀ ∈ ph.source := hf_at.mem_toOpenPartialHomeomorph_source hL (by simp)
  have hph_coe : ∀ x, ph x = f x := fun x => congrFun (hf_at.toOpenPartialHomeomorph_coe hL (by simp)) x
  let εL : ℝ := (‖(L.symm : Euc d →L[ℝ] Euc d)‖ + 1)⁻¹
  have hεL_pos : 0 < εL := inv_pos.mpr (by linarith [norm_nonneg (L.symm : Euc d →L[ℝ] Euc d)])
  have hfd_cont : ContinuousOn (fderiv ℝ f) U :=
    hf_on.continuousOn_fderiv_of_isOpen hU (by simp)
  have hL_eq : fderiv ℝ f x₀ = (L : Euc d →L[ℝ] Euc d) := hL.fderiv
  have hU_reg : IsOpen (U ∩ {x : Euc d | ‖fderiv ℝ f x - (L : Euc d →L[ℝ] Euc d)‖ < εL}) :=
    (hfd_cont.sub continuousOn_const).norm.isOpen_inter_preimage hU isOpen_Iio
  have hx₀_reg : x₀ ∈ U ∩ {x : Euc d | ‖fderiv ℝ f x - (L : Euc d →L[ℝ] Euc d)‖ < εL} := by
    refine ⟨hx₀, ?_⟩; change ‖fderiv ℝ f x₀ - (L : Euc d →L[ℝ] Euc d)‖ < εL
    rw [hL_eq, sub_self, norm_zero]; exact hεL_pos
  have hfx₀_tgt : f x₀ ∈ ph.target := by rw [← hph_coe x₀]; exact ph.map_source hx₀_ph
  have hcont_symm : ContinuousAt ph.symm (f x₀) :=
    ph.continuousOn_symm.continuousAt (ph.open_target.mem_nhds hfx₀_tgt)
  have hsymm_0 : ph.symm (f x₀) = x₀ := by rw [← hph_coe x₀]; exact ph.left_inv hx₀_ph
  filter_upwards [ph.open_target.mem_nhds hfx₀_tgt,
    hcont_symm.preimage_mem_nhds ((hU_reg.inter ph.open_source).mem_nhds
      (by rw [hsymm_0]; exact ⟨hx₀_reg, hx₀_ph⟩))] with y hy_tgt hy_pre
  set u := ph.symm y
  have hu_U : u ∈ U := hy_pre.1.1
  have hu_norm : ‖fderiv ℝ f u - (L : Euc d →L[ℝ] Euc d)‖ < εL := hy_pre.1.2
  have hu_at : ContDiffAt ℝ ∞ f u := hf_on.contDiffAt (hU.mem_nhds hu_U)
  have hfu_eq : f u = y := (hph_coe u).symm.trans (ph.right_inv hy_tgt)
  have hbij_u : Function.Bijective (fderiv ℝ f u) := by
    have hinj : Function.Injective (fderiv ℝ f u) := by
      intro a b hab
      by_contra hne
      have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hne
      have hsub_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr hsub_ne
      have hker : fderiv ℝ f u (a - b) = 0 := by rw [map_sub, hab, sub_self]
      have h1 : ‖a - b‖ ≤ ‖(L.symm : Euc d →L[ℝ] Euc d)‖ * ‖L (a - b)‖ := by
        simpa [L.symm_apply_apply] using (L.symm : Euc d →L[ℝ] Euc d).le_opNorm (L (a - b))
      have h2 : ‖L (a - b)‖ = ‖(fderiv ℝ f u - (L : Euc d →L[ℝ] Euc d)) (a - b)‖ := by
        have : (fderiv ℝ f u - (L : Euc d →L[ℝ] Euc d)) (a - b) = -L (a - b) := by
          simp [sub_apply, hker]
        rw [this, norm_neg]
      have h3 : ‖(fderiv ℝ f u - (L : Euc d →L[ℝ] Euc d)) (a - b)‖ ≤
          ‖fderiv ℝ f u - (L : Euc d →L[ℝ] Euc d)‖ * ‖a - b‖ :=
        (fderiv ℝ f u - (L : Euc d →L[ℝ] Euc d)).le_opNorm (a - b)
      have h4 : ‖fderiv ℝ f u - (L : Euc d →L[ℝ] Euc d)‖ * ‖a - b‖ < εL * ‖a - b‖ :=
        mul_lt_mul_of_pos_right hu_norm hsub_pos
      have hL_lt : ‖L (a - b)‖ < εL * ‖a - b‖ := by linarith
      have h6 : ‖(L.symm : Euc d →L[ℝ] Euc d)‖ * ‖L (a - b)‖ ≤
          ‖(L.symm : Euc d →L[ℝ] Euc d)‖ * (εL * ‖a - b‖) :=
        mul_le_mul_of_nonneg_left hL_lt.le (norm_nonneg _)
      have h5 : (‖(L.symm : Euc d →L[ℝ] Euc d)‖ + 1) * εL = 1 :=
        mul_inv_cancel₀ (by linarith [norm_nonneg (L.symm : Euc d →L[ℝ] Euc d)])
      nlinarith [norm_nonneg (L (a - b)), norm_nonneg (L.symm : Euc d →L[ℝ] Euc d)]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let Lu : Euc d ≃L[ℝ] Euc d :=
    (LinearEquiv.ofBijective (fderiv ℝ f u).toLinearMap hbij_u).toContinuousLinearEquiv
  have hLu_fd : HasFDerivAt f (Lu : Euc d →L[ℝ] Euc d) u := by
    have : (Lu : Euc d →L[ℝ] Euc d) = fderiv ℝ f u := ContinuousLinearMap.ext fun _ => rfl
    rw [this]; exact (hu_at.differentiableAt (by simp)).hasFDerivAt
  let phu := hu_at.toOpenPartialHomeomorph f hLu_fd (by simp)
  have hu_src : u ∈ phu.source := hu_at.mem_toOpenPartialHomeomorph_source hLu_fd (by simp)
  have hphu_coe : ∀ x, phu x = f x := fun x => congrFun (hu_at.toOpenPartialHomeomorph_coe hLu_fd (by simp)) x
  have hsymm_u : ContDiffAt ℝ ∞ phu.symm y := by
    rw [← hfu_eq]; exact hu_at.to_localInverse hLu_fd (by simp)
  have hev : ph.symm =ᶠ[𝓝 y] phu.symm := by
    have hcy : ContinuousAt ph.symm y := ph.continuousOn_symm.continuousAt (ph.open_target.mem_nhds hy_tgt)
    filter_upwards [ph.open_target.mem_nhds hy_tgt,
      hcy.preimage_mem_nhds (phu.open_source.mem_nhds hu_src)] with w hw1 hw2
    have h1 : phu (ph.symm w) = w :=
      (hphu_coe (ph.symm w)).trans ((hph_coe (ph.symm w)).symm.trans (ph.right_inv hw1))
    have h2 := congrArg phu.symm h1
    rwa [phu.left_inv hw2] at h2
  exact hsymm_u.congr_of_eventuallyEq hev

private lemma s2b_cliffRhoSq_le_mem_carrier
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (m : Qv.Q.S.κ) {w : Euc4} (hw : cliffRhoSq w ≤ cliffR0 ^ 2) :
    (Qv.Q.cornerChart m).chart.scaledEmbed w ∈ Qv.swarmClosedTorusCarrier m := by
  rcases cliffRhoSq_le_mem_stage_union_puncture hw with hD | ⟨p, hp⟩
  · left; rw [hLift.body_thickening_eq m]; exact ⟨w, hD, rfl⟩
  · right; refine ⟨p, ?_⟩; rw [hLift.puncture_framing_eq m p, hp]

private lemma s2b_exactNeck_mem_carrier
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) {u : SphereS2} (hu : u ∈ swarmContractionNeck) :
    (Qv.Q.cornerChart k).chart.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ∈
      Qv.swarmClosedTorusCarrier k := by
  have h1 := v0ModelExactNeck_fst_snd hu
  have hr1b := swarmR1_bounds (u.1 2)
  have hrho : cliffRhoSq (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ≤ cliffR0 ^ 2 := by
    unfold cliffRhoSq cliffR0
    rw [h1.2.1, h1.2.2.1]
    have hA : (1 - swarmR1 (u.1 2)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith [hr1b.1, hr1b.2]
    have hB : (1 - (1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)))) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
      nlinarith [h1.2.2.2.1, h1.2.2.2.2.1]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact s2b_cliffRhoSq_le_mem_carrier Qv hLift k hrho

private lemma s2b_whitney_core_inter_exactNeckAndSlab_unique
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) {x₀ : ClosedD2}
    (hx₀_uniq : ∀ l y, (Qv.Q.S.whitney l).core y = Qv.Q.q k → (l, y) = (k, x₀))
    (u : ClosedD2)
    (hmem : (Qv.Q.S.whitney k).core u ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) :
    u = x₀ := by
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  rcases hmem with ⟨q, hq_neck, hq_eq⟩ | ⟨z, ⟨p, hp, rfl⟩, hz_eq⟩
  · have hmem_car : (Qv.Q.S.whitney k).core u ∈ Qv.swarmClosedTorusCarrier k :=
      hq_eq ▸ s2b_exactNeck_mem_carrier Qv hLift k hq_neck
    obtain ⟨w', ⟨hw'Q, hw'4⟩, hw'Eq⟩ := Qv.body_own_whitney_model k ⟨⟨u, rfl⟩, hmem_car⟩
    have hz4 : swarmBlendNeckShifted (1 / 16) (q.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelExactNeck_fst_snd hq_neck).2.2.2.2.2)
    have hww' : swarmBlendNeckShifted (1 / 16) (q.1, 0) = w' :=
      C.scaledEmbed_injOn hR4.le hz4 hw'4 (hq_eq.trans hw'Eq.symm)
    have hq_pole : q = swarmContractionHitPole :=
      (swarmBlendNeckShifted_inter_whitneyQuarter_iff (1 / 16) hq_neck).mp (hww'.symm ▸ hw'Q)
    subst hq_pole
    dsimp only at hq_eq
    rw [swarmBlendNeckShifted_hitPole (1 / 16)] at hq_eq
    obtain ⟨_, _, hqk, _⟩ := Qv.Q.body_transverse k
    exact congrArg Prod.snd (hx₀_uniq k u (hq_eq.symm.trans hqk.symm))
  · exfalso
    let MB0 := Qv.capSmooth k (extra05_capBIdx Qv k)
    have hcol : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        MB0.disc.framing p = C.scaledEmbed (swarmModelMeridianB.framing p) := fun q hq => by
      dsimp only [MB0]; rw [Qv.capSmooth_eq]; exact Qv.capB_matches_model_collar k q hq
    have hdisj := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv k MB0 hcol
    have hmem_fr : (Qv.Q.S.whitney k).core u ∈ MB0.disc.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖} :=
      ⟨p, hp.1, (hcol p hp.1).trans hz_eq⟩
    exact Set.disjoint_left.mp hdisj hmem_fr (Or.inr (Set.mem_iUnion.mpr ⟨k, ⟨u, rfl⟩⟩))

set_option maxHeartbeats 1200000 in
/-- **Exact Local Graph Straightening of `exactNeckAndSlab Qv k` inside `(Qv.Q.S.whitney k).extMap`**:
At the unique transverse intersection `x₀` (`Qv.Q.private_hit_room k`), there exist `δ₀ > 0`,
`ρ_graph > 0`, and a globally `ContDiff ℝ ∞` map `a_k : Euc 2 → Euc 2` (`a_k 0 = x₀.1`,
`‖a_k v - x₀.1‖ ≤ δ₀ / 4`) such that `ball x₀.1 (4 * δ₀)` lies strictly inside `ball 0 (bandStart k)`
and away from every Stage-1 puncture ball `closedBall (C_punc.u j) (C_punc.radiusMax j)`, AND for
every `(u, v)` with `‖u‖ ≤ 1, ‖v‖ ≤ ρ_graph`:
`(Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (u, v)) ∈ exactNeckAndSlab Qv k ↔ u = a_k v`! -/
theorem s2b_exactNeck_local_graph_in_whitney
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) :
    ∃ (x₀ : ClosedD2) (δ₀ ρ_graph : ℝ) (a_k : Euc 2 → Euc 2),
      (Qv.Q.S.whitney k).core x₀ = Qv.Q.q k ∧
      0 < ‖(x₀ : Euc 2)‖ ∧ ‖(x₀ : Euc 2)‖ < Qv.Q.bandStart k ∧
      0 < δ₀ ∧ 0 < ρ_graph ∧ ρ_graph ≤ 1 / 2 ∧
      ‖(x₀ : Euc 2)‖ + 4 * δ₀ < Qv.Q.bandStart k ∧
      (∀ j : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g,
        (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).radiusMax j + 4 * δ₀ <
          ‖(x₀ : Euc 2) - (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j‖) ∧
      ContDiff ℝ ∞ a_k ∧ a_k 0 = x₀.1 ∧
      (∀ v : Euc 2, ‖a_k v - x₀.1‖ ≤ δ₀ / 4) ∧
      (∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ ρ_graph →
        ((Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (u, v)) ∈
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ↔ u = a_k v)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨x₀, hx₀_eq, hx₀_pos, hx₀_band, hx₀_uniq⟩ := Qv.Q.private_hit_room k
  obtain ⟨_, _, hqk_eq, _⟩ := Qv.Q.body_transverse k
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  let W := Qv.Q.S.whitney k
  let C_punc := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
  let z_cl : Euc4 := DiffTop.cliffordParam 1 (0, 0)
  have hcl_b2 : z_cl ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖z_cl‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [z_cl, DiffTop.cliffordParam]; norm_num
    nlinarith [norm_nonneg z_cl]
  have hcl_b4 : z_cl ∈ Metric.ball (0 : Euc4) 4 := Metric.ball_subset_ball (by norm_num) hcl_b2
  have hcl_rho : cliffRhoSq z_cl = 0 := by
    have hn1 : ‖euc4FstCLM z_cl‖ = 1 := by
      have hsq : ‖euc4FstCLM z_cl‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [z_cl, euc4FstCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
      nlinarith [norm_nonneg (euc4FstCLM z_cl)]
    have hn2 : ‖euc4SndCLM z_cl‖ = 1 := by
      have hsq : ‖euc4SndCLM z_cl‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [z_cl, euc4SndCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
      nlinarith [norm_nonneg (euc4SndCLM z_cl)]
    unfold cliffRhoSq; rw [hn1, hn2]; norm_num
  have hW_at0 : W.extMap (euc2ProdToEuc4 (x₀.1, 0)) = C.scaledEmbed z_cl := by
    rw [← discCoreMap4D_eq_core] at hx₀_eq
    exact hx₀_eq.trans hqk_eq
  -- Step 1: Local inverse `ph` of `v0ChartUnscale C ∘ W.extMap` at `p₀ := (x₀.1, 0)`.
  let p₀ : Euc4 := euc2ProdToEuc4 (x₀.1, 0)
  let gUn : Euc4 → Euc4 := v0ChartUnscale C ∘ W.extMap
  have hUn_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (v0ChartUnscale C) (C.scaledEmbed z_cl) := by
    have hyt : C.scaledAffine z_cl ∈ C.e.target := by
      refine C.closedBall_subset_target ?_
      rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg C.scale_pos.le]
      nlinarith [mem_ball_zero_iff.mp hcl_b4, C.scale_pos]
    have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (C.scaledEmbed z_cl) :=
      (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_source.mem_nhds (C.e.map_target hyt))
    exact ((contDiff_id.sub contDiff_const).const_smul C.scale⁻¹).contMDiff.contMDiffAt.comp _ he_sm
  have hgUn_cd : ContDiffAt ℝ ∞ gUn p₀ :=
    contMDiffAt_iff_contDiffAt.mp ((hW_at0.symm ▸ hUn_sm).comp p₀ (W.contMDiff_extMap p₀))
  have hgUn_0 : gUn p₀ = z_cl := by
    change v0ChartUnscale C (W.extMap p₀) = z_cl
    rw [hW_at0, v0ChartUnscale_scaledEmbed C hR4.le (Metric.ball_subset_closedBall hcl_b4)]
  have hgUn_bij : Function.Bijective (fderiv ℝ gUn p₀) := by
    let e := chartAt Euc4 (C.scaledEmbed z_cl)
    have hC_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed z_cl :=
      (OpenChart4D_A4.ofSmoothChart4D C hR4).smooth_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hcl_b4)
    have heC_cd : ContDiffAt ℝ ∞ (e ∘ C.scaledEmbed) z_cl :=
      contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := C.scaledEmbed z_cl)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source _ _))).comp z_cl hC_sm)
    have heC_bij : Function.Bijective (fderiv ℝ (e ∘ C.scaledEmbed) z_cl) :=
      (OpenChart4D_A4.ofSmoothChart4D C hR4).regular z_cl hcl_b4
    have hW_bij : Function.Bijective (fderiv ℝ (e ∘ W.extMap) p₀) := by
      have h := Qv.Q.S.whitney_bij_fderiv k (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hp : handleToEuc4 (x₀, ⟨0, mem_closedBall_self zero_le_one⟩) = p₀ := rfl
      rw [hp, hW_at0] at h; exact h
    have hev_comp : e ∘ W.extMap =ᶠ[𝓝 p₀] (e ∘ C.scaledEmbed) ∘ gUn := by
      have hopen : IsOpen (C.scaledEmbed '' Metric.ball (0 : Euc4) 4) :=
        s2b_scaledEmbed_image_isOpen C hR4 Metric.isOpen_ball Subset.rfl
      filter_upwards [(W.contMDiff_extMap p₀).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds ⟨z_cl, hcl_b4, hW_at0.symm⟩)] with q ⟨w, hw4, hwEq⟩
      change e (W.extMap q) = e (C.scaledEmbed (v0ChartUnscale C (W.extMap q)))
      rw [← hwEq, v0ChartUnscale_scaledEmbed C hR4.le (Metric.ball_subset_closedBall hw4)]
    have hfd_eq : fderiv ℝ (e ∘ W.extMap) p₀ = (fderiv ℝ (e ∘ C.scaledEmbed) z_cl).comp (fderiv ℝ gUn p₀) := by
      rw [hev_comp.fderiv_eq, fderiv_comp p₀ (hgUn_0.symm ▸ heC_cd.differentiableAt (by simp))
        (hgUn_cd.differentiableAt (by simp)), hgUn_0]
    have hcomp_bij : Function.Bijective ((fderiv ℝ (e ∘ C.scaledEmbed) z_cl) ∘ (fderiv ℝ gUn p₀)) := by
      rw [hfd_eq] at hW_bij; exact hW_bij
    exact ⟨Function.Injective.of_comp hcomp_bij.1, fun y => by
      obtain ⟨x, hx⟩ := hcomp_bij.2 (fderiv ℝ (e ∘ C.scaledEmbed) z_cl y)
      exact ⟨x, heC_bij.1 hx⟩⟩
  let Lg : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ gUn p₀).toLinearMap hgUn_bij).toContinuousLinearEquiv
  have hLg_st : HasStrictFDerivAt gUn (Lg : Euc4 →L[ℝ] Euc4) p₀ := by
    have : (Lg : Euc4 →L[ℝ] Euc4) = fderiv ℝ gUn p₀ := by ext v; rfl
    rw [this]; exact hgUn_cd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hgUn_cd.toOpenPartialHomeomorph gUn hLg_st.hasFDerivAt (by simp)
  have hp₀_ph : p₀ ∈ ph.source := hgUn_cd.mem_toOpenPartialHomeomorph_source hLg_st.hasFDerivAt (by simp)
  have hph_symm_cd : ContDiffAt ℝ ∞ ph.symm z_cl := by
    rw [← hgUn_0]; exact hgUn_cd.to_localInverse hLg_st.hasFDerivAt (by simp)
  have hgUn_on : ContDiffOn ℝ ∞ gUn (W.extMap ⁻¹' C.e.source) := fun q hq => by
    have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (W.extMap q) :=
      (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_source.mem_nhds hq)
    have hUn_q : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (v0ChartUnscale C) (W.extMap q) :=
      ((contDiff_id.sub contDiff_const).const_smul C.scale⁻¹).contMDiff.contMDiffAt.comp _ he_sm
    exact (contMDiffAt_iff_contDiffAt.mp (hUn_q.comp q (W.contMDiff_extMap q))).contDiffWithinAt
  have hp₀_src : p₀ ∈ W.extMap ⁻¹' C.e.source := by
    change W.extMap p₀ ∈ C.e.source
    rw [hW_at0]
    have hyt : C.scaledAffine z_cl ∈ C.e.target := by
      refine C.closedBall_subset_target ?_
      rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg C.scale_pos.le]
      nlinarith [mem_ball_zero_iff.mp hcl_b4, C.scale_pos]
    exact C.e.map_target hyt
  have hph_symm_ev : ∀ᶠ y in 𝓝 z_cl, ContDiffAt ℝ ∞ ph.symm y := by
    rw [← hgUn_0]
    exact s2b_toOpenPartialHomeomorph_symm_contDiffAt_eventually
      (C.e.open_source.preimage W.contMDiff_extMap.continuous) hgUn_on hp₀_src hLg_st.hasFDerivAt hgUn_cd
  obtain ⟨V_ph, hVph_sub, hVph_open, hzcl_Vph⟩ := _root_.mem_nhds_iff.mp hph_symm_ev
  -- Step 2: Pull back `g_neck` into `W.extMap`-coordinates and prove `fderiv β_n 0` is bijective!
  let g_neck : Euc 2 → Euc4 := fun w =>
    swarmBlendNeckShifted (1 / 16) (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus w), 0)
  have hgneck_cd : ContDiff ℝ ∞ g_neck :=
    (contDiff_swarmBlendNeckShifted (1 / 16)).comp
      (((contDiff_sphereReflectTo _).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const)
  have hsph0 : sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0) = swarmContractionHitPole.1 := by
    rw [sphereReflectTo_hitPole]
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, swarmContractionHitPole]
  have hgneck_0 : g_neck 0 = z_cl := by
    dsimp only [g_neck]; rw [hsph0]; exact swarmBlendNeckShifted_hitPole (1 / 16)
  let H : Euc 2 → Euc4 := ph.symm ∘ g_neck
  have hH_cd : ContDiffAt ℝ ∞ H 0 := (hgneck_0.symm ▸ hph_symm_cd).comp 0 hgneck_cd.contDiffAt
  have hH_0 : H 0 = p₀ := by change ph.symm (g_neck 0) = p₀; rw [hgneck_0, ← hgUn_0]; exact ph.left_inv hp₀_ph
  let α_n : Euc 2 → Euc 2 := euc4FstCLM ∘ H
  let β_n : Euc 2 → Euc 2 := euc4SndCLM ∘ H
  have hαn_cd : ContDiffAt ℝ ∞ α_n 0 := euc4FstCLM.contDiff.contDiffAt.comp 0 hH_cd
  have hβn_cd : ContDiffAt ℝ ∞ β_n 0 := euc4SndCLM.contDiff.contDiffAt.comp 0 hH_cd
  have hαn_0 : α_n 0 = x₀.1 := by
    change euc4FstCLM (H 0) = x₀.1; rw [hH_0]; simp [p₀, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hβn_0 : β_n 0 = 0 := by
    change euc4SndCLM (H 0) = 0; rw [hH_0]; simp [p₀, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Prove `fderiv β_n 0` is bijective via complementary subspaces `W_sub ⊔ S_sub = ⊤`!
  have hβn_bij : Function.Bijective (fderiv ℝ β_n 0) := by
    let W_sub : Submodule ℝ Euc4 :=
      { carrier := {v : Euc4 | v 1 = 0 ∧ v 3 = 0}
        add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
        zero_mem' := ⟨rfl, rfl⟩
        smul_mem' := fun c _ ha => ⟨by simp [ha.1], by simp [ha.2]⟩ }
    let emb : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod 0)
    have hemb_inj : Function.Injective emb := fun a b hab => by
      have := congrArg euc4FstCLM hab
      simpa [emb, euc4FstCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    let gW : Euc 2 → Euc4 := v0ChartUnscale C ∘ discCoreMap4D W
    have hgW_eq : gW = gUn ∘ emb := rfl
    have hgW_cd : ContDiffAt ℝ ∞ gW x₀.1 := by
      rw [hgW_eq]; exact hgUn_cd.comp x₀.1 emb.contDiff.contDiffAt
    have hgW_near : ∀ᶠ x in 𝓝 x₀.1, (gW x) 1 = 0 ∧ (gW x) 3 = 0 := by
      let V_o : Set Euc4 := Metric.ball (0 : Euc4) 2 ∩ {z : Euc4 | cliffRhoSq z < cliffR0 ^ 2}
      have hVo_open : IsOpen V_o := Metric.isOpen_ball.inter (isOpen_lt continuous_cliffRhoSq continuous_const)
      have hz_Vo : z_cl ∈ V_o := ⟨hcl_b2, by change cliffRhoSq z_cl < cliffR0 ^ 2; rw [hcl_rho]; exact sq_pos_of_pos cliffR0_pos⟩
      have hVo_img : IsOpen (C.scaledEmbed '' V_o) :=
        s2b_scaledEmbed_image_isOpen C hR4 hVo_open (Set.inter_subset_left.trans (Metric.ball_subset_ball (by norm_num)))
      have hx₀_open : x₀.1 ∈ OpenD2 := by
        rw [OpenD2, mem_ball_zero_iff]; linarith [hx₀_band, Qv.Q.bandStart_lt_half k]
      have hcore_c : ContinuousAt (discCoreMap4D W) x₀.1 := by
        have hEq : discCoreMap4D W = W.extMap ∘ emb := rfl
        rw [hEq]
        exact (W.contMDiff_extMap.continuous.comp emb.continuous).continuousAt
      filter_upwards [Metric.isOpen_ball.mem_nhds hx₀_open,
        hcore_c.preimage_mem_nhds (hVo_img.mem_nhds ⟨z_cl, hz_Vo, hW_at0.symm⟩)] with x hx_o ⟨w, hwV, hwEq⟩
      have hgw_eq : gW x = w := by
        change v0ChartUnscale C (discCoreMap4D W x) = w
        rw [← hwEq, v0ChartUnscale_scaledEmbed C hR4.le
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hwV.1))]
      have hmem_car := s2b_cliffRhoSq_le_mem_carrier Qv hLift k hwV.2.le
      let x' : ClosedD2 := ⟨x, Metric.ball_subset_closedBall hx_o⟩
      obtain ⟨w', ⟨hw'Q, hw'4⟩, hw'Eq⟩ := Qv.body_own_whitney_model k
        ⟨⟨x', (discCoreMap4D_eq_core W x').symm.trans hwEq.symm⟩, hmem_car⟩
      have hww' : w = w' := C.scaledEmbed_injOn hR4.le
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hwV.1))
        hw'4 hw'Eq.symm
      rw [hgw_eq, hww']; exact ⟨hw'Q.2.1, hw'Q.2.2.2⟩
    have hgW_rng_le : LinearMap.range (fderiv ℝ gW x₀.1).toLinearMap ≤ W_sub := by
      rintro _ ⟨v, rfl⟩
      have hcoord (i : Fin 4) (hi : ∀ᶠ x in 𝓝 x₀.1, (gW x) i = 0) : (fderiv ℝ gW x₀.1 v) i = 0 := by
        let πi : Euc4 →L[ℝ] ℝ := EuclideanSpace.proj i
        have h0 : fderiv ℝ (πi ∘ gW) x₀.1 = 0 := by
          have hi' : (πi ∘ gW) =ᶠ[𝓝 x₀.1] fun _ => (0 : ℝ) := hi
          rw [hi'.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) x₀.1).fderiv
        have hcomp := fderiv_comp x₀.1 πi.differentiableAt (hgW_cd.differentiableAt (by simp))
        rw [πi.fderiv] at hcomp
        simpa [πi] using congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) (hcomp.symm.trans h0)
      exact ⟨hcoord 1 (hgW_near.mono fun _ h => h.1), hcoord 3 (hgW_near.mono fun _ h => h.2)⟩
    have hgn_rng : LinearMap.range (fderiv ℝ g_neck 0).toLinearMap =
        LinearMap.range (fderiv ℝ (fun u : Euc 2 => DiffTop.cliffordParam 1 (u 0, u 1)) 0).toLinearMap :=
      swarmBlendNeckShifted_tangent_range_eq_cliffordParam (1 / 16)
    have hfd_cl : ∀ u : Euc 2, fderiv ℝ (fun u : Euc 2 => DiffTop.cliffordParam 1 (u 0, u 1)) 0 u =
        WithLp.toLp 2 ![0, u 0, 0, u 1] := fun u => by
      have hhd : HasFDerivAt (fun u : Euc 2 => DiffTop.cliffordParam 1 (u 0, u 1))
          ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun i : Fin 4 =>
              match i with
              | ⟨0, _⟩ => 0
              | ⟨1, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
              | ⟨2, _⟩ => 0
              | ⟨3, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) 0 := by
        have hEq : (fun u : Euc 2 => DiffTop.cliffordParam 1 (u 0, u 1)) =
            (EuclideanSpace.equiv (Fin 4) ℝ).symm ∘ fun u : Euc 2 =>
              fun i : Fin 4 => match i with
                | ⟨0, _⟩ => Real.cos (u 0) | ⟨1, _⟩ => Real.sin (u 0)
                | ⟨2, _⟩ => Real.cos (u 1) | ⟨3, _⟩ => Real.sin (u 1) := by
          funext u; ext i; fin_cases i <;> simp [DiffTop.cliffordParam]
        rw [hEq]
        refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt).comp 0
          (hasFDerivAt_pi.mpr fun i => ?_)
        fin_cases i
        · show HasFDerivAt (fun u : Euc 2 => Real.cos (u 0)) 0 0
          have h := (Real.hasDerivAt_cos (0 : ℝ)).comp_hasFDerivAt (0 : Euc 2)
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
          rwa [show (-Real.sin (0 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) = 0 by ext v; simp] at h
        · show HasFDerivAt (fun u : Euc 2 => Real.sin (u 0)) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0
          have h := (Real.hasDerivAt_sin (0 : ℝ)).comp_hasFDerivAt (0 : Euc 2)
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
          rwa [show Real.cos (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) =
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) by ext v; simp] at h
        · show HasFDerivAt (fun u : Euc 2 => Real.cos (u 1)) 0 0
          have h := (Real.hasDerivAt_cos (0 : ℝ)).comp_hasFDerivAt (0 : Euc 2)
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
          rwa [show (-Real.sin (0 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) = 0 by ext v; simp] at h
        · show HasFDerivAt (fun u : Euc 2 => Real.sin (u 1)) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0
          have h := (Real.hasDerivAt_sin (0 : ℝ)).comp_hasFDerivAt (0 : Euc 2)
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
          rwa [show Real.cos (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) =
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) by ext v; simp] at h
      rw [hhd.fderiv]
      ext i; fin_cases i <;> simp
    have hgn_coord02 : ∀ v : Euc 2, (fderiv ℝ g_neck 0 v) 0 = 0 ∧ (fderiv ℝ g_neck 0 v) 2 = 0 := fun v => by
      have hmem : fderiv ℝ g_neck 0 v ∈
          LinearMap.range (fderiv ℝ (fun u : Euc 2 => DiffTop.cliffordParam 1 (u 0, u 1)) 0).toLinearMap := by
        rw [← hgn_rng]; exact ⟨v, rfl⟩
      rcases hmem with ⟨u, hu⟩
      rw [← hu]
      change (fderiv ℝ (fun u : Euc 2 => DiffTop.cliffordParam 1 (u 0, u 1)) 0 u) 0 = 0 ∧
        (fderiv ℝ (fun u : Euc 2 => DiffTop.cliffordParam 1 (u 0, u 1)) 0 u) 2 = 0
      rw [hfd_cl u]; exact ⟨rfl, rfl⟩
    have hgn_inj : Function.Injective (fderiv ℝ g_neck 0) := by
      have hfd_cl_inj : Function.Injective (fderiv ℝ (fun u : Euc 2 => DiffTop.cliffordParam 1 (u 0, u 1)) 0) := by
        intro a b hab
        rw [hfd_cl a, hfd_cl b] at hab
        ext i; fin_cases i
        · exact congrArg (fun z : Euc4 => z 1) hab
        · exact congrArg (fun z : Euc4 => z 3) hab
      have hfr : Module.finrank ℝ (LinearMap.range (fderiv ℝ g_neck 0).toLinearMap) =
          Module.finrank ℝ (Euc 2) := by
        rw [hgn_rng]; exact LinearMap.finrank_range_of_inj hfd_cl_inj
      have hker0 : Module.finrank ℝ (LinearMap.ker (fderiv ℝ g_neck 0).toLinearMap) = 0 := by
        have := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ g_neck 0).toLinearMap
        omega
      exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
    -- Now injectivity of `fderiv ℝ β_n 0` implies bijectivity on finite-dimensional `Euc 2`!
    have hβ_inj : Function.Injective (fderiv ℝ β_n 0) := by
      change Function.Injective (fderiv ℝ β_n 0).toLinearMap
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hfd_β : fderiv ℝ β_n 0 v = euc4SndCLM (fderiv ℝ H 0 v) := by
        have h := fderiv_comp 0 euc4SndCLM.differentiableAt (hH_cd.differentiableAt (by simp))
        rw [euc4SndCLM.fderiv] at h; exact congrArg (fun L => L v) h
      have hsnd0 : euc4SndCLM (fderiv ℝ H 0 v) = 0 := hfd_β.symm.trans hv
      have hH_emb : fderiv ℝ H 0 v = emb (euc4FstCLM (fderiv ℝ H 0 v)) := by
        ext i; fin_cases i <;> simp [emb, euc4FstCLM, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4ToEuc2Prod]
        · exact congrArg (fun w : Euc 2 => w 0) hsnd0
        · exact congrArg (fun w : Euc 2 => w 1) hsnd0
      have hfd_gH : fderiv ℝ gUn p₀ (fderiv ℝ H 0 v) = fderiv ℝ g_neck 0 v := by
        have hev : gUn ∘ H =ᶠ[𝓝 (0 : Euc 2)] g_neck := by
          filter_upwards [(hgneck_cd.continuous.continuousAt).preimage_mem_nhds
            (ph.open_target.mem_nhds (hgneck_0.symm ▸ hgUn_0 ▸ ph.map_source hp₀_ph))] with w hw
          exact ph.right_inv hw
        have hc := fderiv_comp 0 (hH_0.symm ▸ hgUn_cd.differentiableAt (by simp)) (hH_cd.differentiableAt (by simp))
        rw [hH_0] at hc
        exact (congrArg (fun L => L v) (hc.symm.trans hev.fderiv_eq))
      have hgn_in_W : fderiv ℝ g_neck 0 v ∈ W_sub := by
        rw [← hfd_gH, hH_emb]
        have hc := fderiv_comp x₀.1 (hgUn_cd.differentiableAt (by simp)) emb.differentiableAt
        rw [emb.fderiv] at hc
        have : fderiv ℝ gUn p₀ (emb (euc4FstCLM (fderiv ℝ H 0 v))) =
            fderiv ℝ gW x₀.1 (euc4FstCLM (fderiv ℝ H 0 v)) := by
          rw [hgW_eq]
          exact congrArg (fun L : Euc 2 →L[ℝ] Euc4 => L (euc4FstCLM (fderiv ℝ H 0 v))) hc.symm
        rw [this]; exact hgW_rng_le ⟨_, rfl⟩
      have hgn0 : fderiv ℝ g_neck 0 v = 0 := by
        ext i; fin_cases i
        · exact (hgn_coord02 v).1
        · exact hgn_in_W.1
        · exact (hgn_coord02 v).2
        · exact hgn_in_W.2
      exact hgn_inj (hgn0.trans (map_zero _).symm)
    exact ⟨hβ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hβ_inj⟩
  -- Step 3: Local inverse `ph_β` of `β_n` at `0` and globally smooth bumped graph `a_k`!
  let Lβ : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective (fderiv ℝ β_n 0).toLinearMap hβn_bij).toContinuousLinearEquiv
  have hLβ_st : HasStrictFDerivAt β_n (Lβ : Euc 2 →L[ℝ] Euc 2) 0 := by
    have : (Lβ : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ β_n 0 := by ext v; rfl
    rw [this]; exact hβn_cd.hasStrictFDerivAt_fderiv (by simp)
  let ph_β := hβn_cd.toOpenPartialHomeomorph β_n hLβ_st.hasFDerivAt (by simp)
  have h0_phβ : (0 : Euc 2) ∈ ph_β.source :=
    hβn_cd.mem_toOpenPartialHomeomorph_source hLβ_st.hasFDerivAt (by simp)
  have h0_phβ_t : (0 : Euc 2) ∈ ph_β.target := hβn_0 ▸ ph_β.map_source h0_phβ
  have hβinv_cd : ContDiffAt ℝ ∞ ph_β.symm 0 := by
    rw [← hβn_0]; exact hβn_cd.to_localInverse hLβ_st.hasFDerivAt (by simp)
  have hβinv_0 : ph_β.symm 0 = 0 := by
    have h := ph_β.left_inv h0_phβ
    change ph_β.symm (β_n 0) = 0 at h
    rwa [hβn_0] at h
  -- Pick `δ₀ > 0` fitting inside `bandStart k`, away from all punctures, and inside `ph.source`!
  have hpunc_gap : ∀ j : Fin C_punc.g, 0 < ‖(x₀ : Euc 2) - C_punc.u j‖ - C_punc.radiusMax j := fun j =>
    sub_pos.mpr (C_punc.private_hit_clear x₀ hx₀_eq j)
  obtain ⟨d_punc, hd_punc0, hd_punc⟩ : ∃ d > 0, ∀ j : Fin C_punc.g,
      C_punc.radiusMax j + 4 * d < ‖(x₀ : Euc 2) - C_punc.u j‖ := by
    by_cases hg : 0 < C_punc.g
    · let S_j : Finset (Fin C_punc.g) := Finset.univ
      have hne : S_j.Nonempty := ⟨⟨0, hg⟩, Finset.mem_univ _⟩
      let m := S_j.inf' hne (fun j => ‖(x₀ : Euc 2) - C_punc.u j‖ - C_punc.radiusMax j)
      have hm0 : 0 < m := (Finset.lt_inf'_iff hne).mpr fun j _ => hpunc_gap j
      refine ⟨m / 8, by positivity, fun j => ?_⟩
      have hle : m ≤ ‖(x₀ : Euc 2) - C_punc.u j‖ - C_punc.radiusMax j := Finset.inf'_le _ (Finset.mem_univ j)
      linarith
    · refine ⟨1 / 16, by norm_num, fun j => (hg (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2)).elim⟩
  let U_w : Set (Euc 2) :=
    (ph_β.source ∩ {w : Euc 2 | |(sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus w)) 2| < 1 / 2}) ∩
      ((g_neck ⁻¹' ph.target) ∩ H ⁻¹' ph.source)
  have hUw_open : IsOpen U_w := by
    have h1 : IsOpen (g_neck ⁻¹' ph.target) := ph.open_target.preimage hgneck_cd.continuous
    have h2 : IsOpen {w : Euc 2 | |(sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus w)) 2| < 1 / 2} :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((contDiff_sphereReflectTo _).continuous.comp contDiff_sphereS2HemispherePlus.continuous)).abs continuous_const
    have hH_on : ContinuousOn H (g_neck ⁻¹' ph.target) :=
      ph.continuousOn_invFun.comp hgneck_cd.continuous.continuousOn fun _ hw => hw
    exact (ph_β.open_source.inter h2).inter (hH_on.isOpen_inter_preimage h1 ph.open_source)
  have h0_Uw : (0 : Euc 2) ∈ U_w := by
    refine ⟨⟨h0_phβ, ?_⟩, ⟨?_, ?_⟩⟩
    · change |(sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0)) 2| < 1 / 2
      rw [hsph0]; simp [swarmContractionHitPole]
    · change g_neck 0 ∈ ph.target; rw [hgneck_0, ← hgUn_0]; exact ph.map_source hp₀_ph
    · change H 0 ∈ ph.source; rw [hH_0]; exact hp₀_ph
  obtain ⟨r_w0, hrw0_pos, hrw0_sub⟩ := Metric.isOpen_iff.mp hUw_open 0 h0_Uw
  let r_w : ℝ := min (r_w0 / 2) (1 / 2)
  have hrw_pos : 0 < r_w := lt_min (half_pos hrw0_pos) (by norm_num)
  have hrw_sub : Metric.closedBall (0 : Euc 2) r_w ⊆ U_w :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrw0_pos))).trans hrw0_sub
  -- Open polar cap `U_sph` around `swarmContractionHitPole` parametrized by `w ∈ ball 0 r_w`:
  let reflU : SphereS2 → Euc 2 := fun q =>
    let s := sphereReflectTo swarmContractionHitPole q.1
    WithLp.toLp 2 ![s 0 / (1 + s 2), s 1 / (1 + s 2)]
  let U_sph : Set SphereS2 :=
    {q : SphereS2 | 0 < (sphereReflectTo swarmContractionHitPole q.1) 2 ∧ ‖reflU q‖ < r_w}
  have hUsph_open : IsOpen U_sph := by
    have hs_c : Continuous (fun q : SphereS2 => sphereReflectTo swarmContractionHitPole q.1) :=
      (contDiff_sphereReflectTo _).continuous.comp continuous_subtype_val
    have hpos_open : IsOpen {q : SphereS2 | 0 < (sphereReflectTo swarmContractionHitPole q.1) 2} :=
      isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hs_c)
    have hrefl_on : ContinuousOn reflU {q : SphereS2 | 0 < (sphereReflectTo swarmContractionHitPole q.1) 2} := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      have hden : ContinuousOn (fun q : SphereS2 => 1 + (sphereReflectTo swarmContractionHitPole q.1) 2)
          {q : SphereS2 | 0 < (sphereReflectTo swarmContractionHitPole q.1) 2} :=
        continuousOn_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hs_c).continuousOn
      have hne : ∀ q ∈ {q : SphereS2 | 0 < (sphereReflectTo swarmContractionHitPole q.1) 2},
          1 + (sphereReflectTo swarmContractionHitPole q.1) 2 ≠ 0 := fun q hq => by
        change 0 < (sphereReflectTo swarmContractionHitPole q.1) 2 at hq; linarith
      fin_cases i
      · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hs_c).continuousOn).div hden hne
      · exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hs_c).continuousOn).div hden hne
    exact hrefl_on.norm.isOpen_inter_preimage hpos_open (isOpen_lt continuous_id continuous_const)
  have hpole_Usph : swarmContractionHitPole ∈ U_sph := by
    have hr := sphereReflectTo_northPole swarmContractionHitPole
    have hinv : sphereReflectTo swarmContractionHitPole swarmContractionHitPole.1 = northPoleS2.1 := by
      rw [← hr, sphereReflectTo_involutive]
    refine ⟨by rw [hinv]; simp [northPoleS2], ?_⟩
    have h0 : reflU swarmContractionHitPole = 0 := by
      dsimp only [reflU]; rw [hinv]; ext i; fin_cases i <;> simp [northPoleS2]
    rw [h0, norm_zero]; exact hrw_pos
  have hUsph_param : ∀ q ∈ U_sph, reflU q ∈ Metric.ball (0 : Euc 2) r_w ∧
      q.1 = sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus (reflU q)) := fun q hq => by
    refine ⟨mem_ball_zero_iff.mpr hq.2, ?_⟩
    let s : SphereS2 := ⟨sphereReflectTo swarmContractionHitPole q.1,
      sphereReflectTo_mem_sphere swarmContractionHitPole q.2⟩
    have hs2 : -(1 : ℝ) < s.1 2 := by change -(1 : ℝ) < (sphereReflectTo swarmContractionHitPole q.1) 2; linarith [hq.1]
    have hhp : sphereS2HemispherePlus (reflU q) = s.1 := sphereS2HemispherePlus_uPlus hs2
    rw [hhp]; exact (sphereReflectTo_involutive swarmContractionHitPole q.1).symm
  -- Compact outer neck + outer slab `K_neck_out` disjoint from `W.extMap p₀ = Qv.Q.q k`!
  let K_neck_out : Set M :=
    C.scaledEmbed '' ((fun q : SphereS2 => swarmBlendNeckShifted (1 / 16) (q.1, 0)) ''
      (swarmContractionNeck ∩ U_sphᶜ)) ∪ C.scaledEmbed '' v0ModelOuterSlab
  have hKno_cl : IsClosed K_neck_out := by
    have hne_cl : IsClosed (swarmContractionNeck : Set SphereS2) :=
      isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const
    have h1_cpt : IsCompact ((fun q : SphereS2 => swarmBlendNeckShifted (1 / 16) (q.1, 0)) ''
        (swarmContractionNeck ∩ U_sphᶜ)) :=
      (hne_cl.inter hUsph_open.isClosed_compl).isCompact.image
        ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp (continuous_subtype_val.prodMk continuous_const))
    have h1_sub : (fun q : SphereS2 => swarmBlendNeckShifted (1 / 16) (q.1, 0)) ''
        (swarmContractionNeck ∩ U_sphᶜ) ⊆ Metric.closedBall (0 : Euc4) 4 := by
      rintro _ ⟨q, ⟨hq, _⟩, rfl⟩
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (v0ModelExactNeck_fst_snd hq).2.2.2.2.2)
    have h2_cpt : IsCompact v0ModelOuterSlab := by
      have hsl_cl : IsClosed {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
          (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd)) continuous_const)
      exact hsl_cl.isCompact.image swarmModelMeridianB.framing.continuous
    have h2_sub : v0ModelOuterSlab ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz =>
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelNeckAndSlab_subset_ball2 (Or.inr hz)))
    exact (h1_cpt.image_of_continuousOn ((C.scaledEmbed_continuousOn hR4.le).mono h1_sub)).isClosed.union
      (h2_cpt.image_of_continuousOn ((C.scaledEmbed_continuousOn hR4.le).mono h2_sub)).isClosed
  have hp0_not_Kno : W.extMap p₀ ∉ K_neck_out := by
    rintro (⟨_, ⟨q, ⟨hq_neck, hq_out⟩, rfl⟩, hEq⟩ | hSlab)
    · have hWcore : W.core x₀ = C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (q.1, 0)) := by
        rw [← discCoreMap4D_eq_core]; exact hEq.symm
      have hmem_car := s2b_exactNeck_mem_carrier Qv hLift k hq_neck
      obtain ⟨w', ⟨hw'Q, hw'4⟩, hw'Eq⟩ := Qv.body_own_whitney_model k ⟨⟨x₀, hWcore⟩, hmem_car⟩
      have hz4 : swarmBlendNeckShifted (1 / 16) (q.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (v0ModelExactNeck_fst_snd hq_neck).2.2.2.2.2)
      have hww' := C.scaledEmbed_injOn hR4.le hz4 hw'4 hw'Eq.symm
      have hq_pole := (swarmBlendNeckShifted_inter_whitneyQuarter_iff (1 / 16) hq_neck).mp (hww'.symm ▸ hw'Q)
      exact hq_out (hq_pole.symm ▸ hpole_Usph)
    · have hWcore : W.core x₀ ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k := by
        right; rcases hSlab with ⟨z, hz, hEq⟩
        exact ⟨z, hz, hEq.trans (W.extMap_eq (x₀, ⟨0, mem_closedBall_self zero_le_one⟩))⟩
      rcases hSlab with ⟨z, ⟨p, hp, rfl⟩, hEq⟩
      let MB0 := Qv.capSmooth k (extra05_capBIdx Qv k)
      have hcol : ∀ q : StandardHandle, (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ →
          MB0.disc.framing q = C.scaledEmbed (swarmModelMeridianB.framing q) := fun q hq => by
        dsimp only [MB0]; rw [Qv.capSmooth_eq]; exact Qv.capB_matches_model_collar k q hq
      have hdisj := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv k MB0 hcol
      exact Set.disjoint_left.mp hdisj ⟨p, hp.1, (hcol p hp.1).trans hEq⟩
        (Or.inr (Set.mem_iUnion.mpr ⟨k, ⟨x₀, (W.extMap_eq (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩⟩))
  -- Open neighborhood `U_p0` around `p₀` in `Euc4`:
  let U_p0 : Set Euc4 :=
    ph.source ∩ (W.extMap ⁻¹' (K_neck_outᶜ ∩ (C.scaledEmbed '' Metric.ball (0 : Euc4) 4)))
  have hUp0_open : IsOpen U_p0 :=
    ph.open_source.inter ((hKno_cl.isOpen_compl.inter
      (s2b_scaledEmbed_image_isOpen C hR4 Metric.isOpen_ball Subset.rfl)).preimage
        W.contMDiff_extMap.continuous)
  have hp0_Up0 : p₀ ∈ U_p0 := ⟨hp₀_ph, hp0_not_Kno, ⟨z_cl, hcl_b4, hW_at0.symm⟩⟩
  obtain ⟨r_p0, hrp0_pos, hrp0_sub⟩ := Metric.isOpen_iff.mp hUp0_open p₀ hp0_Up0
  let δ₀ : ℝ := min (min ((Qv.Q.bandStart k - ‖(x₀ : Euc 2)‖) / 8) d_punc) (r_p0 / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min (by linarith) hd_punc0) (by positivity)
  have hδ₀_band : ‖(x₀ : Euc 2)‖ + 4 * δ₀ < Qv.Q.bandStart k := by
    have hle : δ₀ ≤ (Qv.Q.bandStart k - ‖(x₀ : Euc 2)‖) / 8 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ₀_punc : ∀ j : Fin C_punc.g, C_punc.radiusMax j + 4 * δ₀ < ‖(x₀ : Euc 2) - C_punc.u j‖ := fun j => by
    have hle : δ₀ ≤ d_punc := (min_le_left _ _).trans (min_le_right _ _)
    linarith [hd_punc j]
  have hδ₀_Up0 : ∀ u v : Euc 2, ‖u - x₀.1‖ < δ₀ → ‖v‖ ≤ δ₀ / 2 → euc2ProdToEuc4 (u, v) ∈ U_p0 := fun u v hu hv => by
    apply hrp0_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : euc2ProdToEuc4 (u, v) - p₀ = euc2ProdToEuc4 (u - x₀.1, v) := by
      ext i; fin_cases i <;> simp [p₀, euc2ProdToEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 (u - x₀.1, v)‖ ^ 2 = ‖u - x₀.1‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    have hle : δ₀ ≤ r_p0 / 4 := min_le_right _ _
    nlinarith [norm_nonneg (euc2ProdToEuc4 (u - x₀.1, v)), norm_nonneg (u - x₀.1), norm_nonneg v, hδ₀_pos, hrp0_pos]
  -- Step 4: Globally `ContDiff ℝ ∞` bumped graph `a_k : Euc 2 → Euc 2` agreeing with `α_n ∘ ph_β.symm` on `‖v‖ ≤ r_a`!
  let a_loc : Euc 2 → Euc 2 := α_n ∘ ph_β.symm
  have haloc_cd : ContDiffAt ℝ ∞ a_loc 0 := (hβinv_0.symm ▸ hαn_cd).comp 0 hβinv_cd
  have haloc_0 : a_loc 0 = x₀.1 := by change α_n (ph_β.symm 0) = x₀.1; rw [hβinv_0, hαn_0]
  have haloc_ev : ∀ᶠ v in 𝓝 (0 : Euc 2),
      ContDiffAt ℝ ∞ a_loc v ∧ v ∈ ph_β.target ∧ ph_β.symm v ∈ Metric.ball (0 : Euc 2) r_w ∧
      ‖a_loc v - x₀.1‖ < δ₀ / 4 := by
    let U_β : Set (Euc 2) := g_neck ⁻¹' V_ph
    have hUβ_open : IsOpen U_β := hVph_open.preimage hgneck_cd.continuous
    have h0_Uβ : (0 : Euc 2) ∈ U_β := by change g_neck 0 ∈ V_ph; rw [hgneck_0]; exact hzcl_Vph
    have hH_at : ∀ w ∈ U_β, ContDiffAt ℝ ∞ H w := fun w hw =>
      (show ContDiffAt ℝ ∞ ph.symm (g_neck w) from hVph_sub hw).comp w hgneck_cd.contDiffAt
    have hαn_at : ∀ w ∈ U_β, ContDiffAt ℝ ∞ α_n w := fun w hw =>
      euc4FstCLM.contDiff.contDiffAt.comp w (hH_at w hw)
    have hβn_on : ContDiffOn ℝ ∞ β_n U_β := fun w hw =>
      (euc4SndCLM.contDiff.contDiffAt.comp w (hH_at w hw)).contDiffWithinAt
    have hβinv_ev : ∀ᶠ v in 𝓝 (0 : Euc 2), ContDiffAt ℝ ∞ ph_β.symm v := by
      rw [← hβn_0]
      exact s2b_toOpenPartialHomeomorph_symm_contDiffAt_eventually hUβ_open hβn_on h0_Uβ hLβ_st.hasFDerivAt hβn_cd
    have h1 : ∀ᶠ v in 𝓝 (0 : Euc 2), ContDiffAt ℝ ∞ a_loc v := by
      filter_upwards [hβinv_ev,
        hβinv_cd.continuousAt.preimage_mem_nhds (hUβ_open.mem_nhds (by rw [hβinv_0]; exact h0_Uβ))] with v hv1 hv2
      exact (hαn_at (ph_β.symm v) hv2).comp v hv1
    have h2 : ∀ᶠ v in 𝓝 (0 : Euc 2), v ∈ ph_β.target := ph_β.open_target.mem_nhds h0_phβ_t
    have h3 : ∀ᶠ v in 𝓝 (0 : Euc 2), ph_β.symm v ∈ Metric.ball (0 : Euc 2) r_w :=
      (hβinv_cd.continuousAt).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [hβinv_0]; exact Metric.mem_ball_self hrw_pos))
    have h4 : ∀ᶠ v in 𝓝 (0 : Euc 2), ‖a_loc v - x₀.1‖ < δ₀ / 4 :=
      ((haloc_cd.continuousAt.sub continuousAt_const).norm).preimage_mem_nhds
        (Iio_mem_nhds (by dsimp only [Pi.sub_apply]; rw [haloc_0, sub_self, norm_zero]; positivity))
    filter_upwards [h1, h2, h3, h4] with v hv1 hv2 hv3 hv4
    exact ⟨hv1, hv2, hv3, hv4⟩
  obtain ⟨r_a0, hra0_pos, hra0_sub⟩ := Metric.mem_nhds_iff.mp haloc_ev
  let r_a : ℝ := min (r_a0 / 2) (1 / 4)
  have hra_pos : 0 < r_a := lt_min (half_pos hra0_pos) (by norm_num)
  have hra_sub : Metric.ball (0 : Euc 2) ((7 / 4 : ℝ) * r_a) ⊆ Metric.ball (0 : Euc 2) r_a0 :=
    Metric.ball_subset_ball (by have := min_le_left (r_a0 / 2) (1 / 4 : ℝ); linarith)
  have hden_a : 0 < ((3 / 2 : ℝ) * r_a) ^ 2 - r_a ^ 2 := by nlinarith
  let χ_a : Euc 2 → ℝ := fun v =>
    Real.smoothTransition ((((3 / 2 : ℝ) * r_a) ^ 2 - ‖v‖ ^ 2) / (((3 / 2 : ℝ) * r_a) ^ 2 - r_a ^ 2))
  have hχa_cd : ContDiff ℝ ∞ χ_a :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq_euc 2)).div_const _)
  have hχa_b (v : Euc 2) : 0 ≤ χ_a v ∧ χ_a v ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχa_one {v : Euc 2} (hv : ‖v‖ ≤ r_a) : χ_a v = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hden_a).mpr (by nlinarith [norm_nonneg v]))
  have hχa_zero {v : Euc 2} (hv : (3 / 2 : ℝ) * r_a ≤ ‖v‖) : χ_a v = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg v]) hden_a.le)
  let a_k : Euc 2 → Euc 2 := fun v =>
    if ‖v‖ < (7 / 4 : ℝ) * r_a then x₀.1 + χ_a v • (a_loc v - x₀.1) else x₀.1
  have hak_cd : ContDiff ℝ ∞ a_k := by
    rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : ‖v‖ < (7 / 4 : ℝ) * r_a
    · have hmem : v ∈ Metric.ball (0 : Euc 2) ((7 / 4 : ℝ) * r_a) := mem_ball_zero_iff.mpr hv
      have hev : a_k =ᶠ[𝓝 v] fun w => x₀.1 + χ_a w • (a_loc w - x₀.1) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with w hw
        simp [a_k, mem_ball_zero_iff.mp hw]
      exact (contDiffAt_const.add (hχa_cd.contDiffAt.smul ((hra0_sub (hra_sub hmem)).1.sub contDiffAt_const))).congr_of_eventuallyEq hev
    · have hgt : (3 / 2 : ℝ) * r_a < ‖v‖ := by linarith
      have hev : a_k =ᶠ[𝓝 v] fun _ => x₀.1 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
        dsimp only [a_k]; split_ifs
        · rw [hχa_zero hw.le, zero_smul, add_zero]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hak_0 : a_k 0 = x₀.1 := by
    have h0 : (0 : ℝ) < (7 / 4 : ℝ) * r_a := by positivity
    simp [a_k, h0, haloc_0]
  have hak_bd : ∀ v : Euc 2, ‖a_k v - x₀.1‖ ≤ δ₀ / 4 := fun v => by
    dsimp only [a_k]; split_ifs with hv
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hχa_b v).1]
      have hlt := (hra0_sub (hra_sub (mem_ball_zero_iff.mpr hv))).2.2.2
      nlinarith [(hχa_b v).1, (hχa_b v).2]
    · rw [sub_self, norm_zero]; positivity
  have hak_eq_loc : ∀ v : Euc 2, ‖v‖ ≤ r_a → a_k v = a_loc v := fun v hv => by
    have hlt : ‖v‖ < (7 / 4 : ℝ) * r_a := by linarith
    simp [a_k, hlt, hχa_one hv]
  -- Step 5: Compactness far-from-`x₀` normal clearance radius `ρ_far > 0`!
  have hNS_cl : IsClosed (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := by
    have hEq : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k = C.scaledEmbed '' v0ModelNeckAndSlab := by
      ext x; constructor
      · rintro (⟨q, hq, rfl⟩ | ⟨z, hz, rfl⟩)
        · exact ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩
        · exact ⟨_, Or.inr hz, rfl⟩
      · rintro ⟨z, (⟨q, hq, rfl⟩ | hz), rfl⟩
        · exact Or.inl ⟨q, hq, rfl⟩
        · exact Or.inr ⟨z, hz, rfl⟩
    rw [hEq]
    have hne_cl : IsClosed (swarmContractionNeck : Set SphereS2) :=
      isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const
    have h1 : IsCompact v0ModelExactNeck :=
      hne_cl.isCompact.image ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp (continuous_subtype_val.prodMk continuous_const))
    have h2 : IsCompact v0ModelOuterSlab :=
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact.image swarmModelMeridianB.framing.continuous
    exact ((h1.union h2).image_of_continuousOn ((C.scaledEmbed_continuousOn hR4.le).mono
      fun z hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (v0ModelNeckAndSlab_subset_ball2 hz)))).isClosed
  let K_far_u : Set Euc4 :=
    euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ δ₀ ≤ ‖u - x₀.1‖} ×ˢ {(0 : Euc 2)})
  have hKfar_cpt : IsCompact K_far_u := by
    have hcl : IsClosed {u : Euc 2 | ‖u‖ ≤ 1 ∧ δ₀ ≤ ‖u - x₀.1‖} :=
      (isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    exact (((isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl fun _ h => mem_closedBall_zero_iff.mpr h.1).prod
      isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKfar_sub : K_far_u ⊆ W.extMap ⁻¹' (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)ᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu1, hufar⟩, rfl⟩, rfl⟩ hmem
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1⟩
    have hcore : W.core uD ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k := by
      rw [← discCoreMap4D_eq_core]; exact hmem
    have hEq := s2b_whitney_core_inter_exactNeckAndSlab_unique Qv hLift k hx₀_uniq uD hcore
    have h0 : ‖u - x₀.1‖ = 0 := by
      have : u = x₀.1 := congrArg Subtype.val hEq
      rw [this, sub_self, norm_zero]
    linarith
  obtain ⟨ρ_far, hρfar_pos, hρfar_sub⟩ :=
    hKfar_cpt.exists_thickening_subset_open (hNS_cl.isOpen_compl.preimage W.contMDiff_extMap.continuous) hKfar_sub
  let ρ_graph : ℝ := min (min r_a (ρ_far / 2)) (min (δ₀ / 2) (1 / 2))
  have hρg_pos : 0 < ρ_graph := lt_min (lt_min hra_pos (half_pos hρfar_pos)) (lt_min (half_pos hδ₀_pos) (by norm_num))
  have hρg_le_half : ρ_graph ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hρg_le_ra : ρ_graph ≤ r_a := (min_le_left _ _).trans (min_le_left _ _)
  have hρg_lt_far : ρ_graph < ρ_far :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρfar_pos)
  have hρg_le_δ : ρ_graph ≤ δ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨x₀, δ₀, ρ_graph, a_k, hx₀_eq, hx₀_pos, hx₀_band, hδ₀_pos, hρg_pos, hρg_le_half,
    hδ₀_band, hδ₀_punc, hak_cd, hak_0, hak_bd, fun u v hu1 hv => ?_⟩
  constructor
  · intro hmem
    have hu_near : ‖u - x₀.1‖ < δ₀ := by
      by_contra hfar; push Not at hfar
      have hth : euc2ProdToEuc4 (u, v) ∈ Metric.thickening ρ_far K_far_u := by
        rw [Metric.mem_thickening_iff]
        refine ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨⟨hu1, hfar⟩, rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, v) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub]
        have hn : ‖euc2ProdToEuc4 (0, v)‖ = ‖v‖ := by
          have hsq : ‖euc2ProdToEuc4 (0, v)‖ ^ 2 = ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v)), norm_nonneg v]
        rw [hn]; exact hv.trans_lt hρg_lt_far
      exact hρfar_sub hth hmem
    have hUp := hδ₀_Up0 u v hu_near (hv.trans hρg_le_δ)
    rcases hmem with ⟨q, hq_neck, hq_eq⟩ | hSlab
    · have hq_in : q ∈ U_sph := by
        by_contra hq_out
        exact hUp.2.1 (Or.inl ⟨_, ⟨q, ⟨hq_neck, hq_out⟩, rfl⟩, hq_eq⟩)
      obtain ⟨hw_ball, hq_par⟩ := hUsph_param q hq_in
      set w := reflU q
      have hw_Uw : w ∈ U_w := hrw_sub (Metric.ball_subset_closedBall hw_ball)
      have hgn_eq : g_neck w = swarmBlendNeckShifted (1 / 16) (q.1, 0) := by
        dsimp only [g_neck]; rw [← hq_par]
      have hz4 : g_neck w ∈ Metric.closedBall (0 : Euc4) 4 := by
        rw [hgn_eq]
        exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (v0ModelExactNeck_fst_snd hq_neck).2.2.2.2.2)
      have hgUn_eq : gUn (euc2ProdToEuc4 (u, v)) = g_neck w := by
        change v0ChartUnscale C (W.extMap (euc2ProdToEuc4 (u, v))) = g_neck w
        dsimp only at hq_eq
        rw [← hq_eq, ← hgn_eq, v0ChartUnscale_scaledEmbed C hR4.le hz4]
      have hHw : H w = euc2ProdToEuc4 (u, v) := by
        change ph.symm (g_neck w) = euc2ProdToEuc4 (u, v)
        rw [← hgUn_eq]; exact ph.left_inv hUp.1
      have hβw : β_n w = v := by
        change euc4SndCLM (H w) = v; rw [hHw]; ext i; fin_cases i <;> rfl
      have hαw : α_n w = u := by
        change euc4FstCLM (H w) = u; rw [hHw]; ext i; fin_cases i <;> rfl
      have hw_inv : ph_β.symm v = w := by rw [← hβw]; exact ph_β.left_inv hw_Uw.1.1
      rw [hak_eq_loc v (hv.trans hρg_le_ra)]
      change u = α_n (ph_β.symm v)
      rw [hw_inv, hαw]
    · exact (hUp.2.1 (Or.inr hSlab)).elim
  · rintro rfl
    have hv_ra : ‖v‖ ≤ r_a := hv.trans hρg_le_ra
    have hv_ball : v ∈ Metric.ball (0 : Euc 2) r_a0 :=
      hra_sub (mem_ball_zero_iff.mpr (by linarith))
    obtain ⟨_, hv_tgt, hw_ball, _⟩ := hra0_sub hv_ball
    set w := ph_β.symm v
    have hw_Uw : w ∈ U_w := hrw_sub (Metric.ball_subset_closedBall hw_ball)
    have hβw : β_n w = v := ph_β.right_inv hv_tgt
    have hαw : α_n w = a_k v := by rw [hak_eq_loc v hv_ra]; rfl
    have hHw : H w = euc2ProdToEuc4 (a_k v, v) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (H w)]
      change euc2ProdToEuc4 (α_n w, β_n w) = euc2ProdToEuc4 (a_k v, v)
      rw [hαw, hβw]
    have hUp : euc2ProdToEuc4 (a_k v, v) ∈ U_p0 :=
      hδ₀_Up0 (a_k v) v ((hak_bd v).trans_lt (by linarith)) (hv.trans hρg_le_δ)
    rcases hUp.2.2 with ⟨z_m, hzm4, hzmEq⟩
    have hgUn_eq : gUn (H w) = g_neck w := ph.right_inv hw_Uw.2.1
    rw [hHw] at hgUn_eq
    have hzm_eq : z_m = g_neck w := by
      have h1 : gUn (euc2ProdToEuc4 (a_k v, v)) = z_m := by
        change v0ChartUnscale C (W.extMap (euc2ProdToEuc4 (a_k v, v))) = z_m
        rw [← hzmEq, v0ChartUnscale_scaledEmbed C hR4.le (Metric.ball_subset_closedBall hzm4)]
      exact h1.symm.trans hgUn_eq
    rw [← hzmEq, hzm_eq]
    left
    refine ⟨⟨sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus w),
      sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩,
      show |(sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus w)) 2| ≤ 1 / 2 from hw_Uw.1.2.le, rfl⟩

end ExactNeckLocalGraph

/-! ## Section 3: 1-Point-Per-`k` Own-Base Probe (`S2BOwnBaseProbe`) & Straightened Base Charts -/

section OwnBaseProbe

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **1-Point-Per-`k` Own-Base Probe (`S2BOwnBaseProbe`)** (resolves Obstruction 14):
Declares a closed, locally-finite 1-point-per-`k` obstacle `Z_own_probe` avoiding every Whitney core
and every outer collar, such that ANY Stage-1 handoff `S1` whose retained bases avoid `Z_own_probe`
satisfies `(S1.ρ k).1 < ρ_own k` and admits a normal-preserving global `SmoothEucDiffeo 4`
straightening `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k` to `{u = x₀ k}`! -/
structure S2BOwnBaseProbe
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) where
  Z_own_probe : Set M
  hZ_closed : IsClosed Z_own_probe
  hZ_whitney : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_own_probe
  hZ_collar : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_own_probe
  x₀ : Qv.Q.S.κ → ClosedD2
  δ₀ : Qv.Q.S.κ → ℝ
  r₁ : Qv.Q.S.κ → ℝ
  ρ_own : Qv.Q.S.κ → ℝ
  a_k : Qv.Q.S.κ → Euc 2 → Euc 2
  hx₀_eq : ∀ k, (Qv.Q.S.whitney k).core (x₀ k) = Qv.Q.q k
  hx₀_band : ∀ k, ‖(x₀ k : Euc 2)‖ + 4 * δ₀ k < Qv.Q.bandStart k
  hx₀_punc : ∀ k (j : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g),
    (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).radiusMax j + 4 * δ₀ k <
      ‖(x₀ k : Euc 2) - (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j‖
  hδ₀_pos : ∀ k, 0 < δ₀ k
  hr₁_pos : ∀ k, 0 < r₁ k
  hr₁_lt : ∀ k, r₁ k < 1 / 2
  hρown_pos : ∀ k, 0 < ρ_own k
  hr₁_clear : ∀ k (p : StandardHandle), r₁ k ≤ ‖(p.1 : Euc 2)‖ →
    (Qv.Q.S.whitney k).framing p ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k
  ha_cd : ∀ k, ContDiff ℝ ∞ (a_k k)
  ha_0 : ∀ k, a_k k 0 = (x₀ k).1
  ha_bd : ∀ k (v : Euc 2), ‖a_k k v - (x₀ k).1‖ ≤ δ₀ k / 4
  hGraph_iff : ∀ k (u v : Euc 2), ‖u‖ ≤ 1 → ‖v‖ ≤ 2 * ρ_own k →
    ((Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (u, v)) ∈
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ↔ u = a_k k v)
  hForce_thin : ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
    (∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) Z_own_probe) →
    ∀ k : Qv.Q.S.κ, thinNormalScale (S1.ρ k).1 (2 * S1.B.a k) (2 * r₁ k) < ρ_own k

private lemma s2b_ownNeckSlab_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    IsClosed (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := by
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have hEq : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k = C.scaledEmbed '' v0ModelNeckAndSlab := by
    ext x; constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr hz, rfl⟩
    · rintro ⟨z, (⟨q, hq, rfl⟩ | hz), rfl⟩
      · exact Or.inl ⟨q, hq, rfl⟩
      · exact Or.inr ⟨z, hz, rfl⟩
  rw [hEq]
  have hne_cl : IsClosed (swarmContractionNeck : Set SphereS2) :=
    isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const
  have h1 : IsCompact v0ModelExactNeck :=
    hne_cl.isCompact.image ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp (continuous_subtype_val.prodMk continuous_const))
  have h2 : IsCompact v0ModelOuterSlab :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact.image swarmModelMeridianB.framing.continuous
  exact ((h1.union h2).image_of_continuousOn ((C.scaledEmbed_continuousOn hR4.le).mono
    fun z hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (v0ModelNeckAndSlab_subset_ball2 hz)))).isClosed

private lemma s2b_ownNeckSlab_disj_collar
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) :
    Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := by
  rw [Set.disjoint_left]
  rintro x hxCol (⟨q, hq_neck, rfl⟩ | ⟨z, ⟨p, hp, rfl⟩, rfl⟩)
  · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear k k)
      (s2b_exactNeck_mem_carrier Qv hLift k hq_neck) hxCol
  · let MB0 := Qv.capSmooth k (extra05_capBIdx Qv k)
    have hcol : ∀ q : StandardHandle, (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ →
        MB0.disc.framing q = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing q) := fun q hq => by
      dsimp only [MB0]; rw [Qv.capSmooth_eq]; exact Qv.capB_matches_model_collar k q hq
    have hdisj := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv k MB0 hcol
    exact Set.disjoint_left.mp hdisj ⟨p, hp.1, hcol p hp.1⟩ (Or.inl (Set.mem_iUnion.mpr ⟨k, hxCol⟩))

set_option maxHeartbeats 1200000 in
/-- **Unconditional Existence of `S2BOwnBaseProbe` (`s2b_exists_ownBaseProbe`)**:
For ANY `(Qv, hLift)`, unconditionally constructs `S2BOwnBaseProbe Qv hLift` (a closed 1-pt-per-`k`
probe avoiding all Whitney cores and outer collars, forcing `(S1.ρ k).1 < ρ_own k` and guaranteeing
the exact local graph straightening of `exactNeckAndSlab Qv k`). -/
theorem s2b_exists_ownBaseProbe
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) :
    Nonempty (S2BOwnBaseProbe Qv hLift) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hHalf_sub_col (l : Qv.Q.S.κ) (p : StandardHandle) (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
      (Qv.Q.S.whitney l).framing p ∈ Set.range (Qv.Q.S.outerCollar l).collarMap := by
    have hnorm : ‖(1 / 2 : ℝ) • (p.1 : Euc 2)‖ = (1 / 2 : ℝ) * ‖(p.1 : Euc 2)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    let uHalf : ClosedD2 := ⟨(1 / 2 : ℝ) • (p.1 : Euc 2),
      mem_closedBall_zero_iff.mpr (by rw [hnorm]; nlinarith [mem_closedBall_zero_iff.mp p.1.2])⟩
    let q : outerCollarAnnulus := ⟨(uHalf, p.2), by
      change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1 : Euc 2)‖; rw [hnorm]; linarith⟩
    have hq_le : ‖(q.1.1 : Euc 2)‖ ≤ 1 / 2 := by
      change ‖(1 / 2 : ℝ) • (p.1 : Euc 2)‖ ≤ 1 / 2; rw [hnorm]; nlinarith [mem_closedBall_zero_iff.mp p.1.2]
    have hpeq : preparedInnerHandle q hq_le = p := by
      apply Prod.ext
      · apply Subtype.ext; change (2 : ℝ) • ((1 / 2 : ℝ) • (p.1 : Euc 2)) = (p.1 : Euc 2)
        rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
      · rfl
    exact ⟨q, by rw [Qv.Q.inner_match l q hq_le, hpeq]⟩
  have hEx_one (l : Qv.Q.S.κ) :
      ∃ (x₀ : ClosedD2) (δ₀ r₁ ρ_own : ℝ) (a_k : Euc 2 → Euc 2) (z_l : M),
        (Qv.Q.S.whitney l).core x₀ = Qv.Q.q l ∧
        ‖(x₀ : Euc 2)‖ + 4 * δ₀ < Qv.Q.bandStart l ∧
        (∀ j : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).g,
          (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).radiusMax j + 4 * δ₀ <
            ‖(x₀ : Euc 2) - (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).u j‖) ∧
        0 < δ₀ ∧ 0 < r₁ ∧ r₁ < 1 / 2 ∧ 0 < ρ_own ∧ ρ_own ≤ 1 / 4 ∧
        (∀ p : StandardHandle, r₁ ≤ ‖(p.1 : Euc 2)‖ →
          (Qv.Q.S.whitney l).framing p ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) ∧
        ContDiff ℝ ∞ a_k ∧ a_k 0 = x₀.1 ∧
        (∀ v : Euc 2, ‖a_k v - x₀.1‖ ≤ δ₀ / 4) ∧
        (∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ 2 * ρ_own →
          ((Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, v)) ∈
            SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔ u = a_k v)) ∧
        z_l ∈ Set.range (Qv.Q.S.whitney l).framing ∧
        (∀ k, z_l ∉ Set.range (Qv.Q.S.whitney k).core) ∧
        (∀ k, z_l ∉ Set.range (Qv.Q.S.outerCollar k).collarMap) ∧
        (∃ (u₁ w₁ : ClosedD2),
          ‖(u₁ : Euc 2)‖ = r₁ ∧ 0 < ‖(w₁ : Euc 2)‖ ∧ ‖(w₁ : Euc 2)‖ ≤ ρ_own ∧
          (∀ j : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).g,
            (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).radiusMax j <
              ‖(u₁ : Euc 2) - (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l).u j‖) ∧
          z_l = (Qv.Q.S.whitney l).framing (u₁, w₁)) := by
    obtain ⟨x₀, δ₀, ρ_graph, a_k, hx₀_eq, _, _, hδ₀_pos, hρg_pos, hρg_le,
      hδ₀_band, hδ₀_punc, hak_cd, hak_0, hak_bd, hGraph⟩ :=
      s2b_exactNeck_local_graph_in_whitney Qv hLift l
    let ρ_own : ℝ := ρ_graph / 2
    have hρown_pos : 0 < ρ_own := half_pos hρg_pos
    have hρown_le : ρ_own ≤ 1 / 4 := by dsimp only [ρ_own]; linarith
    -- Outer collar radius `r_col < 1/2` beyond which `(whitney l).framing` avoids `exactNeckAndSlab Qv l`:
    let B_F : Set StandardHandle :=
      (Qv.Q.S.whitney l).framing ⁻¹' SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l
    have hBF_cpt : IsCompact B_F :=
      ((s2b_ownNeckSlab_isClosed Qv l).preimage (Qv.Q.S.whitney l).framing.continuous).isCompact
    have h_rcol : ∃ r_col : ℝ, 0 < r_col ∧ r_col < 1 / 2 ∧
        ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc 2)‖ → p ∉ B_F := by
      by_cases hne : B_F.Nonempty
      · obtain ⟨pmax, hpmax, hmax⟩ := hBF_cpt.exists_isMaxOn hne
          (continuous_subtype_val.comp continuous_fst).norm.continuousOn
        have hlt : ‖(pmax.1 : Euc 2)‖ < 1 / 2 := by
          by_contra hge
          exact Set.disjoint_left.mp (s2b_ownNeckSlab_disj_collar Qv hLift l)
            (hHalf_sub_col l pmax (not_lt.mp hge)) hpmax
        refine ⟨max (1 / 4) ((‖(pmax.1 : Euc 2)‖ + 1 / 2) / 2), by positivity,
          max_lt (by norm_num) (by linarith), fun p hp hpB => ?_⟩
        have hle : ‖(p.1 : Euc 2)‖ ≤ ‖(pmax.1 : Euc 2)‖ := hmax hpB
        linarith [le_max_right (1 / 4 : ℝ) ((‖(pmax.1 : Euc 2)‖ + 1 / 2) / 2)]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1 / 4, by norm_num, by norm_num, fun p _ hpB => by rw [hne] at hpB; exact hpB⟩
    obtain ⟨r_col, hrcol0, hrcol12, hrc_ok⟩ := h_rcol
    let C := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral l
    have hC_ne : (Finset.univ : Finset (Fin C.g)).Nonempty :=
      ⟨⟨0, C.hg⟩, Finset.mem_univ _⟩
    let M_punc : ℝ := Finset.univ.sup' hC_ne fun j => ‖C.u j‖ + C.radiusMax j
    have hMp_lt : M_punc < 1 / 2 := (Finset.sup'_lt_iff hC_ne).mpr fun j _ => C.half j
    let r₁ : ℝ := (max r_col M_punc + 1 / 2) / 2
    have hr1_gt_rc : r_col < r₁ := by dsimp [r₁]; linarith [le_max_left r_col M_punc, max_lt hrcol12 hMp_lt]
    have hr1_gt_Mp : M_punc < r₁ := by dsimp [r₁]; linarith [le_max_right r_col M_punc, max_lt hrcol12 hMp_lt]
    have hr1_pos : 0 < r₁ := lt_trans hrcol0 hr1_gt_rc
    have hr1_lt : r₁ < 1 / 2 := by dsimp [r₁]; linarith [max_lt hrcol12 hMp_lt]
    let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0]
      nlinarith [norm_nonneg e0]
    let u₁ : ClosedD2 := ⟨r₁ • e0, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hr1_pos.le, he0, mul_one]; linarith)⟩
    have hu1_norm : ‖(u₁ : Euc 2)‖ = r₁ := by
      change ‖r₁ • e0‖ = r₁; rw [norm_smul, Real.norm_of_nonneg hr1_pos.le, he0, mul_one]
    have hu1_clear_punc : ∀ j : Fin C.g, C.radiusMax j < ‖(u₁ : Euc 2) - C.u j‖ := fun j => by
      have hle : ‖C.u j‖ + C.radiusMax j ≤ M_punc := Finset.le_sup' (fun i => ‖C.u i‖ + C.radiusMax i) (Finset.mem_univ j)
      have htri : ‖(u₁ : Euc 2)‖ ≤ ‖(u₁ : Euc 2) - C.u j‖ + ‖C.u j‖ := by
        simpa [sub_add_cancel] using norm_add_le ((u₁ : Euc 2) - C.u j) (C.u j)
      linarith [hu1_norm]
    have hu1_not_bad : u₁ ∉ Qv.Q.whitneyBad l := fun hbad => by
      obtain ⟨j, hj⟩ := C.hits u₁ hbad
      have h := hu1_clear_punc j
      rw [hj, sub_self, norm_zero] at h
      linarith [C.radiusMax_pos j]
    have hAnnulus : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
      (isClosed_le continuous_const
        (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).isCompact
    let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnnulus
    let B_ext : Set M :=
      (⋃ k : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar k).collarMap) ∪
      (⋃ k : {k : Qv.Q.S.κ // k ≠ l}, Set.range (Qv.Q.S.whitney k.1).core)
    have hBext_cl : IsClosed B_ext :=
      (Qv.Q.S.outerCollar_lf.isClosed_iUnion fun k =>
        (isCompact_range (Qv.Q.S.outerCollar k).isEmbedding.continuous).isClosed).union
      (((Qv.Q.S.whitney_lf.subset fun k => (Qv.Q.S.whitney k).range_core_subset).comp_injective
        Subtype.val_injective).isClosed_iUnion fun k =>
        (isCompact_range (Qv.Q.S.whitney k.1).core.continuous).isClosed)
    have hcore_not_Bext : (Qv.Q.S.whitney l).core u₁ ∉ B_ext := by
      rintro (hCol | hFor)
      · rcases Set.mem_iUnion.mp hCol with ⟨k, q, hqEq⟩
        by_cases hkl : k = l
        · subst hkl
          by_cases hq12 : ‖(q.1.1 : Euc 2)‖ ≤ 1 / 2
          · rw [Qv.Q.inner_match k q hq12] at hqEq
            have hq2_ge : (1 / 2 : ℝ) ≤ ‖((preparedInnerHandle q hq12).1 : Euc 2)‖ := by
              change (1 / 2 : ℝ) ≤ ‖(2 : ℝ) • (q.1.1 : Euc 2)‖
              have hq14 : (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := q.2
              rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
            by_cases hv0 : ((preparedInnerHandle q hq12).2 : Euc 2) = 0
            · have hne_u : u₁ ≠ (preparedInnerHandle q hq12).1 := fun h => by
                rw [h] at hu1_norm; linarith
              have hcore_eq : (Qv.Q.S.whitney k).core u₁ =
                  (Qv.Q.S.whitney k).core (preparedInnerHandle q hq12).1 := by
                rw [← hqEq]
                change (Qv.Q.S.whitney k).framing (preparedInnerHandle q hq12) =
                  (Qv.Q.S.whitney k).framing ((preparedInnerHandle q hq12).1, ⟨0, _⟩)
                congr 1; exact Prod.ext rfl (Subtype.ext hv0)
              exact hu1_not_bad ⟨k, (preparedInnerHandle q hq12).1, fun h => hne_u (congrArg Prod.snd h), hcore_eq⟩
            · have hband : Qv.Q.bandStart k ≤ ‖((preparedInnerHandle q hq12).1 : Euc 2)‖ :=
                (Qv.Q.bandStart_lt_half k).le.trans hq2_ge
              have hpeq := Qv.Q.band_regular_injective k (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)
                (preparedInnerHandle q hq12) (Or.inl rfl) (Or.inr hband) (Or.inr hv0) hqEq.symm
              exact hv0 (congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hpeq).symm
          · exact Qv.Q.central_core_clear k u₁ (by linarith [hu1_norm])
              ⟨q, (not_le.mp hq12).le, hqEq⟩
        · exact Set.disjoint_left.mp (Qv.Q.foreign_core_clear l k (Ne.symm hkl)) ⟨u₁, rfl⟩ ⟨q, hqEq⟩
      · rcases Set.mem_iUnion.mp hFor with ⟨⟨k, hkl⟩, y, hyEq⟩
        exact hu1_not_bad ⟨k, y, fun h => hkl (congrArg Prod.fst h).symm, hyEq.symm⟩
    obtain ⟨Uloc, hUloc_nhds, hUloc_inj⟩ :=
      (Qv.Q.S.whitney l).locally_injective (u₁, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨δ_loc, hδloc_pos, hδloc_sub⟩ := Metric.mem_nhds_iff.mp hUloc_nhds
    let K_far : Set M := (Qv.Q.S.whitney l).core '' {y : ClosedD2 | δ_loc / 2 ≤ dist y u₁}
    have hKfar_cl : IsClosed K_far :=
      ((isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact.image
        (Qv.Q.S.whitney l).core.continuous).isClosed
    have hcore_not_Kfar : (Qv.Q.S.whitney l).core u₁ ∉ K_far := by
      rintro ⟨y, hy_far, hyEq⟩
      have hy_far' : δ_loc / 2 ≤ dist y u₁ := hy_far
      have hne : u₁ ≠ y := fun h => by rw [h, dist_self] at hy_far'; linarith
      exact hu1_not_bad ⟨l, y, fun h => hne (congrArg Prod.snd h), hyEq.symm⟩
    let U_open : Set M := (B_ext ∪ K_far)ᶜ
    have hU_open : IsOpen U_open := (hBext_cl.union hKfar_cl).isOpen_compl
    have hcore_mem : (Qv.Q.S.whitney l).core u₁ ∈ U_open := by
      rintro (h | h); exact hcore_not_Bext h; exact hcore_not_Kfar h
    have hcont_t : Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
        (Qv.Q.S.whitney l).framing (u₁, ⟨t.1 • e0, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg t.2.1, he0, mul_one]; exact t.2.2)⟩)) :=
      (Qv.Q.S.whitney l).framing.continuous.comp
        (continuous_const.prodMk ((continuous_subtype_val.smul continuous_const).subtype_mk _))
    have h0_mem : (Qv.Q.S.whitney l).framing (u₁, ⟨(0 : ℝ) • e0, mem_closedBall_zero_iff.mpr (by simp)⟩) ∈ U_open := by
      have hz0 : (⟨(0 : ℝ) • e0, mem_closedBall_zero_iff.mpr (by simp)⟩ : ClosedD2) =
          ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (zero_smul _ _)
      rw [hz0]; exact hcore_mem
    obtain ⟨δ_t, hδt_pos, hδt_sub⟩ := Metric.isOpen_iff.mp
      (hU_open.preimage hcont_t) ⟨0, left_mem_Icc.mpr zero_le_one⟩ h0_mem
    let t_l : ℝ := min (min ρ_own (δ_loc / 2)) (min (δ_t / 2) (1 / 4))
    have htl_pos : 0 < t_l := lt_min (lt_min hρown_pos (half_pos hδloc_pos)) (lt_min (half_pos hδt_pos) (by norm_num))
    have htl_le_rho : t_l ≤ ρ_own := (min_le_left _ _).trans (min_le_left _ _)
    have htl_le_loc : t_l ≤ δ_loc / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have htl_le_dt : t_l ≤ δ_t / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have htl_le_1 : t_l ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num)
    let w₁ : ClosedD2 := ⟨t_l • e0, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg htl_pos.le, he0, mul_one]; exact htl_le_1)⟩
    have hw1_norm : ‖(w₁ : Euc 2)‖ = t_l := by
      change ‖t_l • e0‖ = t_l; rw [norm_smul, Real.norm_of_nonneg htl_pos.le, he0, mul_one]
    let z_l : M := (Qv.Q.S.whitney l).framing (u₁, w₁)
    have hzl_U : z_l ∈ U_open :=
      hδt_sub (show dist (⟨t_l, htl_pos.le, htl_le_1⟩ : Set.Icc (0 : ℝ) 1) ⟨0, left_mem_Icc.mpr zero_le_one⟩ < δ_t by
        rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos htl_pos]; linarith)
    refine ⟨x₀, δ₀, r₁, ρ_own, a_k, z_l, hx₀_eq, hδ₀_band, hδ₀_punc, hδ₀_pos, hr1_pos, hr1_lt,
      hρown_pos, hρown_le, fun p hp => hrc_ok p (le_trans hr1_gt_rc.le hp),
      hak_cd, hak_0, hak_bd, fun u v hu hv => hGraph u v hu (by dsimp only [ρ_own] at hv; linarith),
      ⟨(u₁, w₁), rfl⟩, ?_, ?_,
      ⟨u₁, w₁, hu1_norm, hw1_norm ▸ htl_pos, hw1_norm ▸ htl_le_rho, hu1_clear_punc, rfl⟩⟩
    · intro k hk
      by_cases hkl : k = l
      · subst hkl
        rcases hk with ⟨y, hyEq⟩
        by_cases hy_far : δ_loc / 2 ≤ dist y u₁
        · exact hzl_U (Or.inr ⟨y, hy_far, hyEq⟩)
        · push Not at hy_far
          have hmem1 : (u₁, w₁) ∈ Uloc := hδloc_sub (by
            rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
            change dist (w₁ : Euc 2) 0 < δ_loc; rw [dist_zero_right, hw1_norm]; linarith)
          have hmem2 : (y, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ Uloc := hδloc_sub (by
            rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; linarith)
          have hpeq := hUloc_inj hmem1 hmem2 hyEq.symm
          have hw0 : (w₁ : Euc 2) = 0 := congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hpeq
          rw [hw0, norm_zero] at hw1_norm; linarith
      · exact hzl_U (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hkl⟩, hk⟩)))
    · intro k hk; exact hzl_U (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, hk⟩)))
  choose x₀ δ₀ r₁ ρ_own a_k z_l hx₀_eq hδ₀_band hδ₀_punc hδ₀_pos hr1_pos hr1_lt hρ_pos hρ_le
    hr1_ok ha_cd ha_0 ha_bd hGraph hzl_mem hzl_whit hzl_col hzl_witness using hEx_one
  let Z_own : Set M := ⋃ l : Qv.Q.S.κ, {z_l l}
  have hZ_cl : IsClosed Z_own :=
    (Qv.Q.S.whitney_lf.subset fun l => Set.singleton_subset_iff.mpr (hzl_mem l)).isClosed_iUnion fun _ => isClosed_singleton
  have hForce (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (hS1 : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) Z_own) (l : Qv.Q.S.κ) :
      thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * r₁ l) < ρ_own l := by
    obtain ⟨u₁, w₁, hu1_n, hw1_pos, hw1_le, hu1_punc, hzl_eq⟩ := hzl_witness l
    by_contra hge; push Not at hge
    set s_r1 : ℝ := thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * r₁ l)
    have hsr1_pos : 0 < s_r1 := lt_of_lt_of_le (hρ_pos l) hge
    let w_pre : ClosedD2 := ⟨s_r1⁻¹ • (w₁ : Euc 2), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsr1_pos.le)]
      have h1 : s_r1⁻¹ * ‖(w₁ : Euc 2)‖ ≤ s_r1⁻¹ * s_r1 :=
        mul_le_mul_of_nonneg_left (hw1_le.trans hge) (inv_nonneg.mpr hsr1_pos.le)
      rwa [inv_mul_cancel₀ hsr1_pos.ne'] at h1)⟩
    have hzl_in_base : z_l l ∈ S1.B.swarmRetainedBase S1.ρ l := by
      refine ⟨handleToEuc4 (u₁, w_pre), ⟨(u₁, w_pre), fun j => ?_, rfl⟩, ?_⟩
      · exact le_of_lt (((S1.δ l).2 j).2.trans_lt (hu1_punc j))
      · rw [hzl_eq]
        change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 (u₁, w_pre))) = _
        have hprep : preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 (u₁, w_pre)) = handleToEuc4 (u₁, w₁) := by
          simp only [preparedThinMap, Function.comp_apply, affDisc4D, affDisc4DInv, thinNormalMap4D,
            handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hu1_n]
          congr 1; ext <;> simp [w_pre, s_r1, smul_smul, mul_inv_cancel₀ hsr1_pos.ne']
        rw [hprep, (Qv.Q.S.whitney l).extMap_eq]
    exact Set.disjoint_left.mp (hS1 l) hzl_in_base (Set.mem_iUnion.mpr ⟨l, Set.mem_singleton _⟩)
  exact ⟨{
    Z_own_probe := Z_own
    hZ_closed := hZ_cl
    hZ_whitney := fun k => disjoint_iUnion_right.mpr fun l =>
      Set.disjoint_singleton_right.mpr (hzl_whit l k)
    hZ_collar := fun k => disjoint_iUnion_right.mpr fun l =>
      Set.disjoint_singleton_right.mpr (hzl_col l k)
    x₀ := x₀, δ₀ := δ₀, r₁ := r₁, ρ_own := ρ_own, a_k := a_k
    hx₀_eq := hx₀_eq, hx₀_band := hδ₀_band, hx₀_punc := hδ₀_punc
    hδ₀_pos := hδ₀_pos, hr₁_pos := hr1_pos, hr₁_lt := hr1_lt, hρown_pos := hρ_pos
    hr₁_clear := hr1_ok, ha_cd := ha_cd, ha_0 := ha_0, ha_bd := ha_bd
    hGraph_iff := hGraph, hForce_thin := hForce }⟩

/-- **Obstruction-14-Free Straightened Base Chart (`S2BOwnBaseProbe.exists_straightened_baseChart`)**:
Given ANY Stage-1 handoff `S1` clearing `ownProbe.Z_own_probe` and ANY label `k`, produces a
normal-preserving global `SmoothEucDiffeo 4` `Φ` and `ε_max ∈ (0, 1/4]` such that:
1. `Φ` preserves `euc4SndCLM` identically everywhere (so `‖v‖ ≤ 1` and `S1.B.swarmRetainedBase S1.ρ k`
   are preserved identically!),
2. `Φ = id` outside `ball (x₀ k).1 (3 * δ₀ k) × ball 0 (7/4)` (strictly inside `A_ret`, away from
   all Stage-1 punctures and away from `∂ClosedD2`!),
3. On `{‖u‖ ≤ 1, ‖v‖ ≤ 1 + 2 * ε_max}`:
   `(S1.B.base k).F (S1.ρ k) (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈ exactNeckAndSlab Qv k ↔ u = (x₀ k).1`! -/
theorem S2BOwnBaseProbe.exists_straightened_baseChart
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) ownProbe.Z_own_probe)
    (k : Qv.Q.S.κ) :
    ∃ (Φ : SmoothEucDiffeo 4) (ε_max : ℝ),
      0 < ε_max ∧ ε_max ≤ 1 / 4 ∧
      (∀ z : Euc4, euc4SndCLM (Φ.toEquiv z) = euc4SndCLM z) ∧
      (∀ u v : Euc 2, ¬ (u ∈ Metric.ball (ownProbe.x₀ k).1 (3 * ownProbe.δ₀ k) ∧ ‖v‖ < 7 / 4) →
        Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) ∧
      (∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 + 2 * ε_max →
        ((S1.B.base k).F (S1.ρ k) (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ↔ u = (ownProbe.x₀ k).1)) := by
  classical
  let x₀ := ownProbe.x₀ k
  let δ₀ := ownProbe.δ₀ k
  let r₁ := ownProbe.r₁ k
  let ρ_own := ownProbe.ρ_own k
  let a_k := ownProbe.a_k k
  have hδ₀0 : 0 < δ₀ := ownProbe.hδ₀_pos k
  have hρ1 : (S1.ρ k).1 ≤ 1 := (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
  have hThin_r1 : thinNormalScale (S1.ρ k).1 (2 * S1.B.a k) (2 * r₁) < ρ_own :=
    ownProbe.hForce_thin S1 hS1_own k
  have hρk_lt : (S1.ρ k).1 < ρ_own :=
    lt_of_le_of_lt (thinNormalScale_bounds hρ1 _).1 hThin_r1
  -- Build the normal-preserving 2D graph shear `Φ` on the `(δ₀ / 2)` box around `x₀.1`:
  obtain ⟨c_max, hcmax0, hMk⟩ := s2b_exists_2d_graph_shear4D x₀.1 (δ := δ₀ / 2) (R_mid := 3 / 2) (R_out := 7 / 4)
    (half_pos hδ₀0) (by norm_num) (by norm_num)
  -- Pick `ρ_use ≤ 2 * ρ_own`? Even simpler: wait — `‖a_k ((S1.ρ k).1 • v) - x₀.1‖` must be `≤ c_max`!
  -- Notice `ha_bd` gives `≤ δ₀ / 4`, whereas `c_max` depends ONLY on `δ₀ / 2`!
  -- Even better: `Δ(v) := a_k ((S1.ρ k).1 • v) - x₀.1` might exceed `c_max` if `c_max < δ₀ / 4`,
  -- SO we use `s2b_exists_2d_graph_shear4D` WITH `δ := δ_sh`? No: `c_max` is `(1 / (2*(M+1)))`,
  -- and we can just compose `N` small shears `(1/N) • Δ` (each bounded by `‖Δ‖ / N ≤ c_max`)!
  let Δ : Euc 2 → Euc 2 := fun v => a_k ((S1.ρ k).1 • v) - x₀.1
  have hΔ_cd : ContDiff ℝ ∞ Δ :=
    ((ownProbe.ha_cd k).comp (contDiff_id.const_smul (S1.ρ k).1)).sub contDiff_const
  have hΔ_bd_all (v : Euc 2) : ‖Δ v‖ ≤ δ₀ / 4 := ownProbe.ha_bd k ((S1.ρ k).1 • v)
  -- Compose `N` copies of `(1/N) • Δ` on nested boxes inside `ball x₀.1 (3 * δ₀)`!
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((δ₀ / 4) / c_max)
  let n_steps : ℕ := max 1 N
  have hn_pos : (0 : ℝ) < n_steps := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N))
  let δ_step : Euc 2 → Euc 2 := fun v => ((n_steps : ℝ)⁻¹) • Δ v
  have hδstep_cd : ContDiff ℝ ∞ δ_step := hΔ_cd.const_smul ((n_steps : ℝ)⁻¹)
  have hδstep_bd : ∀ v : Euc 2, ‖v‖ ≤ 7 / 4 → ‖δ_step v‖ ≤ c_max := fun v _ => by
    dsimp only [δ_step]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have hNle : (δ₀ / 4) / c_max < (n_steps : ℝ) := lt_of_lt_of_le hN_gt (by exact_mod_cast le_max_right 1 N)
    rw [div_lt_iff₀ hcmax0] at hNle
    have h1 : (n_steps : ℝ)⁻¹ * ‖Δ v‖ ≤ (n_steps : ℝ)⁻¹ * (δ₀ / 4) :=
      mul_le_mul_of_nonneg_left (hΔ_bd_all v) (inv_nonneg.mpr hn_pos.le)
    have h2 : (n_steps : ℝ)⁻¹ * (δ₀ / 4) ≤ c_max := by
      rw [inv_mul_le_iff₀ hn_pos]; linarith
    exact h1.trans h2
  -- Use box width `δ_box := δ₀ / 2` so `3 * δ_box = 3 * δ₀ / 2` and `3 * δ_box * √2 < 3 * δ₀`!
  -- Wait: for `n_steps` steps of size `δ₀ / (4 * n_steps)`, `x₀ + j * (Δ / n_steps)` stays within `δ₀ / 4 = δ_box / 2`!
  obtain ⟨Φ₁, hΦ1_snd, hΦ1_out, hΦ1_in⟩ := hMk hδstep_cd hδstep_bd
  -- Iterate `Φ₁` `n_steps` times (`Φ := SmoothEucDiffeo.iterate Φ₁ n_steps`)!
  let Φ : SmoothEucDiffeo 4 := Φ₁.iterate n_steps
  have hΦ_snd (z : Euc4) : euc4SndCLM (Φ.toEquiv z) = euc4SndCLM z := by
    dsimp only [Φ]; rw [SmoothEucDiffeo.iterate_apply]
    induction n_steps with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', hΦ1_snd, ih]
  have hΦ1_out_ball : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball x₀.1 (3 * δ₀) ∧ ‖v‖ < 7 / 4) →
      Φ₁.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) := fun u v hnot => by
    apply hΦ1_out
    intro ⟨h0, h1, hv⟩
    change u 0 ∈ Set.Ioo (x₀.1 0 - 3 * (δ₀ / 2)) (x₀.1 0 + 3 * (δ₀ / 2)) at h0
    change u 1 ∈ Set.Ioo (x₀.1 1 - 3 * (δ₀ / 2)) (x₀.1 1 + 3 * (δ₀ / 2)) at h1
    apply hnot
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have h0' : |u 0 - x₀.1 0| < 3 * (δ₀ / 2) := abs_lt.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
      have h1' : |u 1 - x₀.1 1| < 3 * (δ₀ / 2) := abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hsq : ‖u - x₀.1‖ ^ 2 = (u 0 - x₀.1 0) ^ 2 + (u 1 - x₀.1 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0sq : (u 0 - x₀.1 0) ^ 2 < (3 * (δ₀ / 2)) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (u 0 - x₀.1 0)]
      have h1sq : (u 1 - x₀.1 1) ^ 2 < (3 * (δ₀ / 2)) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (u 1 - x₀.1 1)]
      nlinarith [norm_nonneg (u - x₀.1)]
    · simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hv
  have hΦ_out_ball : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball x₀.1 (3 * δ₀) ∧ ‖v‖ < 7 / 4) →
      Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) := fun u v hnot => by
    dsimp only [Φ]; rw [SmoothEucDiffeo.iterate_apply]
    induction n_steps with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; exact hΦ1_out_ball u v hnot
  have hΦ_at_x0 : ∀ v : Euc 2, ‖v‖ ≤ 3 / 2 →
      Φ.toEquiv (euc2ProdToEuc4 (x₀.1, v)) = euc2ProdToEuc4 (a_k ((S1.ρ k).1 • v), v) := fun v hv => by
    have hstep (m : ℕ) (hm : m ≤ n_steps) :
        Φ₁.toEquiv^[m] (euc2ProdToEuc4 (x₀.1, v)) =
          euc2ProdToEuc4 (x₀.1 + ((m : ℝ) / (n_steps : ℝ)) • Δ v, v) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hm)]
        let u_m : Euc 2 := x₀.1 + ((m : ℝ) / (n_steps : ℝ)) • Δ v
        have hm_le : (m : ℝ) / (n_steps : ℝ) ≤ 1 :=
          (div_le_one hn_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hm)
        have hm_nn : 0 ≤ (m : ℝ) / (n_steps : ℝ) := by positivity
        have hum_dist : ‖u_m - x₀.1‖ ≤ δ₀ / 4 := by
          dsimp only [u_m]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hm_nn]
          nlinarith [hΔ_bd_all v, norm_nonneg (Δ v)]
        have hu0 : u_m 0 ∈ Set.Icc (x₀.1 0 - (δ₀ / 2) / 2) (x₀.1 0 + (δ₀ / 2) / 2) := by
          have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u_m - x₀.1) 0).trans hum_dist
          simp only [PiLp.sub_apply] at h; rcases abs_le.mp h with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
        have hu1 : u_m 1 ∈ Set.Icc (x₀.1 1 - (δ₀ / 2) / 2) (x₀.1 1 + (δ₀ / 2) / 2) := by
          have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u_m - x₀.1) 1).trans hum_dist
          simp only [PiLp.sub_apply] at h; rcases abs_le.mp h with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
        rw [hΦ1_in u_m v hu0 hu1 hv]
        congr 1; refine Prod.ext ?_ rfl
        dsimp only [u_m, δ_step]
        rw [add_assoc, ← add_smul, Nat.cast_succ, add_div, div_eq_mul_inv, one_div]
    have hfin := hstep n_steps le_rfl
    rw [div_self hn_pos.ne', one_smul] at hfin
    dsimp only [Φ]; rw [SmoothEucDiffeo.iterate_apply]
    simpa [Δ, add_sub_cancel] using hfin
  -- Compact outer-ring clearance radius `ε_max ∈ (0, 1/4]` so `{r₁ ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1 + 2*ε_max}` avoids `exactNeckAndSlab Qv k`!
  let K_outer : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc 2 | r₁ ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKout_cpt : IsCompact K_outer := by
    have hcl : IsClosed {u : Euc 2 | r₁ ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    exact (((isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl fun _ h => mem_closedBall_zero_iff.mpr h.2).prod
      (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKout_sub : K_outer ⊆ ((S1.B.base k).F (S1.ρ k)) ⁻¹' (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)ᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu_ge, hu_le⟩, hv⟩, rfl⟩ hmem
    let s : ℝ := thinNormalScale (S1.ρ k).1 (2 * S1.B.a k) (2 * ‖u‖)
    have hs0 : 0 ≤ s := le_trans (S1.ρ k).2.1.le (thinNormalScale_bounds hρ1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_le⟩,
      ⟨s • v, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg hs0]; nlinarith [mem_closedBall_zero_iff.mp hv, norm_nonneg v])⟩)
    have hFeq : (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v)) = (Qv.Q.S.whitney k).framing p := by
      change (Qv.Q.S.whitney k).extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k) (euc2ProdToEuc4 (u, v))) = _
      have hprep : preparedThinMap (S1.ρ k).1 (S1.B.a k) (euc2ProdToEuc4 (u, v)) = handleToEuc4 p := by
        simp only [preparedThinMap, Function.comp_apply, affDisc4D, affDisc4DInv, thinNormalMap4D,
          handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), smul_smul,
          inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
        rfl
      rw [hprep, (Qv.Q.S.whitney k).extMap_eq]
    rw [hFeq] at hmem
    exact ownProbe.hr₁_clear k p hu_ge hmem
  have hF_cont : Continuous ((S1.B.base k).F (S1.ρ k)) :=
    (Qv.Q.S.whitney k).contMDiff_extMap.continuous.comp
      ((contDiff_affDisc4DInv 0 2).comp
        ((contDiff_thinNormalMap4D
          (by linarith [(S1.B.a_room k).1, Qv.Q.bandStart_pos k] : 0 < 2 * S1.B.a k)
          (by linarith [(S1.B.a_room k).2] : 2 * S1.B.a k < 1)).comp
          (contDiff_affDisc4D 0 2))).continuous
  obtain ⟨r_out, hrout0, hrout_sub⟩ :=
    hKout_cpt.exists_thickening_subset_open ((s2b_ownNeckSlab_isClosed Qv k).isOpen_compl.preimage hF_cont) hKout_sub
  let ε_max : ℝ := min (r_out / 4) (1 / 4)
  have hεmax0 : 0 < ε_max := lt_min (by positivity) (by norm_num)
  have hεmax_le : ε_max ≤ 1 / 4 := min_le_right _ _
  have hOuter_clear : ∀ u v : Euc 2, r₁ ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 + 2 * ε_max →
      (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v)) ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k := fun u v huge hule hv => by
    by_cases hv1 : ‖v‖ ≤ 1
    · exact hKout_sub ⟨(u, v), ⟨⟨huge, hule⟩, mem_closedBall_zero_iff.mpr hv1⟩, rfl⟩
    · push Not at hv1
      have hvn_pos : 0 < ‖v‖ := by linarith
      let v1 : Euc 2 := ‖v‖⁻¹ • v
      have hv1_norm : ‖v1‖ = 1 := by
        dsimp only [v1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn_pos.le), inv_mul_cancel₀ hvn_pos.ne']
      have hth : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_out K_outer := by
        rw [Metric.mem_thickening_iff]
        refine ⟨euc2ProdToEuc4 (u, v1), ⟨(u, v1), ⟨⟨huge, hule⟩, mem_closedBall_zero_iff.mpr hv1_norm.le⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v1) = euc2ProdToEuc4 (0, v - v1) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub]
        have hn : ‖euc2ProdToEuc4 (0, v - v1)‖ = ‖v - v1‖ := by
          have hsq : ‖euc2ProdToEuc4 (0, v - v1)‖ ^ 2 = ‖v - v1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v - v1)), norm_nonneg (v - v1)]
        have hvv1 : v - v1 = (‖v‖ - 1) • v1 := by
          dsimp only [v1]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hvn_pos.ne', one_smul]
        rw [hn, hvv1, norm_smul, Real.norm_of_nonneg (by linarith), hv1_norm, mul_one]
        have hle : ε_max ≤ r_out / 4 := min_le_left _ _
        linarith
      exact hrout_sub hth
  refine ⟨Φ, ε_max, hεmax0, hεmax_le, hΦ_snd, hΦ_out_ball, fun u v hu1 hv => ?_⟩
  have hv32 : ‖v‖ ≤ 3 / 2 := by linarith
  have hv74 : ‖v‖ < 7 / 4 := by linarith
  by_cases huball : u ∈ Metric.ball x₀.1 (3 * δ₀)
  · -- Inside `ball x₀.1 (3 * δ₀)`: `Φ` keeps `u'` inside `ball x₀.1 (3 * δ₀) ⊆ ball 0 (S1.B.a k)`!
    let u' : Euc 2 := euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v)))
    have hΦ_eq : Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u', v) := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ.toEquiv (euc2ProdToEuc4 (u, v)))]
      change euc2ProdToEuc4 (u', euc4SndCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v)))) = _
      rw [hΦ_snd]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hu'_ball : u' ∈ Metric.ball x₀.1 (3 * δ₀) := by
      by_contra hout
      have hfix : Φ.toEquiv (euc2ProdToEuc4 (u', v)) = euc2ProdToEuc4 (u', v) :=
        hΦ_out_ball u' v fun h => hout h.1
      have hinj := Φ.toEquiv.injective (hΦ_eq.trans hfix.symm)
      have huu' : u = u' := by
        have := congrArg euc4FstCLM hinj
        simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      exact hout (huu' ▸ huball)
    have hu'_lt_band : ‖u'‖ < Qv.Q.bandStart k := by
      have h1 : ‖u'‖ ≤ ‖u' - x₀.1‖ + ‖x₀.1‖ := by simpa [sub_add_cancel] using norm_add_le (u' - x₀.1) x₀.1
      have h2 : ‖u' - x₀.1‖ < 3 * δ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hu'_ball
      linarith [ownProbe.hx₀_band k]
    have hu'_lt_a : ‖u'‖ < S1.B.a k := hu'_lt_band.trans (S1.B.a_room k).1
    have hu'_le1 : ‖u'‖ ≤ 1 := by linarith [hu'_lt_a, (S1.B.a_room k).2]
    have hFeq : (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u', v)) =
        (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (u', (S1.ρ k).1 • v)) := by
      change (Qv.Q.S.whitney k).extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k) (euc2ProdToEuc4 (u', v))) = _
      rw [preparedThinMap_product_eq_v3, thinNormalScale_eq_rho (by linarith [(S1.B.a_room k).2] : 2 * S1.B.a k < 1)
        (by linarith : 2 * ‖u'‖ ≤ 2 * S1.B.a k)]
    have hρv_le : ‖(S1.ρ k).1 • v‖ ≤ 2 * ρ_own := by
      rw [norm_smul, Real.norm_of_nonneg (S1.ρ k).2.1.le]
      nlinarith [hρk_lt, hv32, ownProbe.hρown_pos k, (S1.ρ k).2.1, norm_nonneg v]
    rw [hΦ_eq, hFeq, ownProbe.hGraph_iff k u' ((S1.ρ k).1 • v) hu'_le1 hρv_le]
    constructor
    · intro hu'eq
      have hEq1 : Φ.toEquiv (euc2ProdToEuc4 (u, v)) = Φ.toEquiv (euc2ProdToEuc4 (x₀.1, v)) := by
        rw [hΦ_eq, hu'eq, hΦ_at_x0 v hv32]
      have hinj := Φ.toEquiv.injective hEq1
      have := congrArg euc4FstCLM hinj
      simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    · rintro rfl
      have := congrArg euc4FstCLM (hΦ_at_x0 v hv32)
      simpa [u', euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
  · -- Outside `ball x₀.1 (3 * δ₀)`: `Φ (u, v) = (u, v)` and both sides are `False`!
    rw [hΦ_out_ball u v fun h => huball h.1]
    have hne : u ≠ x₀.1 := fun h => huball (h ▸ Metric.mem_ball_self (by positivity))
    refine ⟨fun hmem => False.elim ?_, fun h => (hne h).elim⟩
    by_cases hr1 : r₁ ≤ ‖u‖
    · exact hOuter_clear u v hr1 hu1 hv hmem
    · push Not at hr1
      let s : ℝ := thinNormalScale (S1.ρ k).1 (2 * S1.B.a k) (2 * ‖u‖)
      have hs0 : 0 ≤ s := le_trans (S1.ρ k).2.1.le (thinNormalScale_bounds hρ1 _).1
      have hs_le : s ≤ thinNormalScale (S1.ρ k).1 (2 * S1.B.a k) (2 * r₁) := by
        dsimp only [s]; unfold thinNormalScale
        have h2a : 2 * S1.B.a k < 1 := by linarith [(S1.B.a_room k).2]
        have htr := Real.smoothTransition.monotone
          (div_le_div_of_nonneg_right (by linarith : 2 * ‖u‖ - 2 * S1.B.a k ≤ 2 * r₁ - 2 * S1.B.a k)
            (by linarith : 0 ≤ (1 - 2 * S1.B.a k) / 2))
        nlinarith [hρ1]
      have hs_lt : s < ρ_own := lt_of_le_of_lt hs_le hThin_r1
      have hsv_le : ‖s • v‖ ≤ 2 * ρ_own := by
        rw [norm_smul, Real.norm_of_nonneg hs0]; nlinarith [hs_lt, hv32, ownProbe.hρown_pos k]
      have hFeq : (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v)) =
          (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (u, s • v)) := by
        change (Qv.Q.S.whitney k).extMap (preparedThinMap (S1.ρ k).1 (S1.B.a k) (euc2ProdToEuc4 (u, v))) = _
        rw [preparedThinMap_product_eq_v3]
      rw [hFeq, ownProbe.hGraph_iff k u (s • v) hu1 hsv_le] at hmem
      have hdist : ‖u - x₀.1‖ ≤ δ₀ / 4 := hmem ▸ ownProbe.ha_bd k (s • v)
      exact huball (by rw [Metric.mem_ball, dist_eq_norm]; linarith)

end OwnBaseProbe

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.s2b_exists_2d_graph_shear4D
#print axioms Poincare4DModern.Core.s2b_exactNeck_local_graph_in_whitney
#print axioms Poincare4DModern.Core.s2b_exists_ownBaseProbe
#print axioms Poincare4DModern.Core.S2BOwnBaseProbe.exists_straightened_baseChart


