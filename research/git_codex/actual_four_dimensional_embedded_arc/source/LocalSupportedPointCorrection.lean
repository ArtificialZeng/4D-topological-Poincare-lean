import DifferentialGeometry.Topology.Manifold.PartialChartSupportedExtension
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.LocalDiffeomorph

noncomputable section
set_option autoImplicit false
open Set Metric Filter Function
open scoped ContDiff Manifold Topology NNReal

namespace Poincare4D.LocalSupportedPointCorrection

/- The small-displacement argument below is the single-map proof from
DifferentialGeometry/Analysis/Calculus/Inverse/LipschitzPerturbationHomeomorph.lean,
lines 15--114, specialized to a uniform derivative bound 1/2. It uses only the
already-built Mathlib inverse-function APIs, without the ODE flow engine. -/
private theorem small_displacement_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {η : E → E} (hη : ContDiff ℝ ∞ η)
    (hbound : ∀ x, ‖fderiv ℝ η x‖ ≤ (1 / 2 : ℝ)) :
    ∃ D : E ≃ₘ[ℝ] E, ∀ x, D x = x + η x := by
  have ha : ApproximatesLinearOn (fun x => x + η x)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      univ (1 / 2 : ℝ≥0) := by
    intro x _ y _
    have hk : ‖η x - η y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hη.differentiable (by simp) z) (fun z _ => hbound z)
        convex_univ (mem_univ y) (mem_univ x)
    have he : x + η x - (y + η y) -
        ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (x - y) =
        η x - η y := by
      rw [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
      abel
    rw [he]
    exact hk
  have hhalf : (1 / 2 : ℝ≥0) <
      ‖(((ContinuousLinearEquiv.refl ℝ E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊⁻¹ := by
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnnorm_id, inv_one]
    norm_num
  let h : E ≃ₜ E := ApproximatesLinearOn.toHomeomorph (fun x => x + η x) ha (Or.inr hhalf)
  let A (x : E) : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.unitsEquiv ℝ E
      (Units.oneSub (-fderiv ℝ η x) (by
        rw [norm_neg]
        exact (hbound x).trans_lt (by norm_num)))
  have hA (x : E) : (A x : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E + fderiv ℝ η x := by
    ext v
    change v - -fderiv ℝ η x v = v + fderiv ℝ η x v
    exact sub_neg_eq_add _ _
  have hderiv (x : E) : HasFDerivAt h (A x : E →L[ℝ] E) x := by
    change HasFDerivAt (fun x => x + η x) (A x : E →L[ℝ] E) x
    rw [hA]
    exact (hasFDerivAt_id x).fun_add (hη.differentiable (by simp) x).hasFDerivAt
  have hs : ContDiff ℝ ∞ h := by
    change ContDiff ℝ ∞ (fun x => x + η x)
    exact contDiff_id.add hη
  have hsi : ContDiff ℝ ∞ h.symm := Homeomorph.contDiff_symm h hderiv hs
  exact ⟨{ toEquiv := h.toEquiv
           contMDiff_toFun := hs.contMDiff
           contMDiff_invFun := hsi.contMDiff }, fun _ => rfl⟩

/-- A small displacement can be realized inside a prescribed Euclidean ball.
The inverse fixes the complement of the same ball. -/
private theorem euclidean_local_correction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (p : E) {R : ℝ} (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ ∀ a, dist a p < δ →
      ∃ D : E ≃ₘ[ℝ] E, D p = a ∧
        ∀ x ∉ closedBall p R, D x = x ∧ D.symm x = x := by
  let β : ContDiffBump p := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have hβ : ContDiff ℝ ∞ (β : E → ℝ) := β.contDiff
  obtain ⟨C, hC⟩ :=
    (hβ.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (β.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC p)
  let δ : ℝ := min R ((1 / 2) / (C + 1))
  have hδ : 0 < δ := lt_min hR (div_pos (by norm_num) (by linarith))
  have hδC : δ * (C + 1) ≤ 1 / 2 :=
    (le_div_iff₀ (by linarith : 0 < C + 1)).mp (min_le_right _ _)
  refine ⟨δ, hδ, min_le_left _ _, ?_⟩
  intro a ha
  let η : E → E := fun x => β x • (a - p)
  have hη : ContDiff ℝ ∞ η := hβ.smul contDiff_const
  have hηbound (x : E) : ‖fderiv ℝ η x‖ ≤ (1 / 2 : ℝ) := by
    rw [show η = (fun x => β x • (a - p)) from rfl,
      fderiv_smul_const (hβ.differentiable (by simp) x),
      ContinuousLinearMap.norm_smulRight_apply]
    have han : ‖a - p‖ ≤ δ := by simpa only [dist_eq_norm] using ha.le
    have hh := mul_le_mul (hC x) han (norm_nonneg _) hC0
    nlinarith
  obtain ⟨D, hD⟩ := small_displacement_diffeomorph hη hηbound
  have hmove : D p = a := by
    rw [hD]
    have hb : β p = 1 := β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
    simp [η, hb]
  have hfix : ∀ x ∉ closedBall p R, D x = x := by
    intro x hx
    rw [hD]
    have hb : β x = 0 := β.zero_of_le_dist (le_of_lt (lt_of_not_ge (by simpa only [mem_closedBall] using hx)))
    simp [η, hb]
  refine ⟨D, hmove, ?_⟩
  intro x hx
  refine ⟨hfix x hx, ?_⟩
  have hh := D.symm_apply_apply x
  rwa [hfix x hx] at hh

abbrev E4 := Fin 4 → ℝ
abbrev L2E4 := EuclideanSpace ℝ (Fin 4)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  (I4 : ModelWithCorners ℝ E4 H) [I4.Boundaryless]
  [ChartedSpace H M] [IsManifold I4 ∞ M] [T2Space M]

/-- Restore a nearby point to the original point by an actual diffeomorphism
supported in an arbitrary prescribed open neighborhood. The chart-supported
extension follows SupportedPointMotion.lean:24--42,57--78,84--88; orientation
and its three-dimensional witness are unnecessary for this conclusion. -/
theorem exists_local_supported_correction
    (V : Set M) (hV : IsOpen V) (p : M) (hp : p ∈ V) :
    ∃ N : Set M, IsOpen N ∧ p ∈ N ∧ N ⊆ V ∧ ∀ a ∈ N,
      ∃ (F : M ≃ₘ⟮I4, I4⟯ M) (K : Set M),
        IsCompact K ∧ K ⊆ V ∧ F a = p ∧
        ∀ x ∉ K, F x = x ∧ F.symm x = x := by
  let L : E4 ≃L[ℝ] L2E4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  let φ : PartialDiffeomorph I4 𝓘(ℝ, L2E4) M L2E4 ∞ :=
    (DifferentialGeometry.PartialDiffeomorph.extChartAt I4 ∞ p).trans
      L.toDiffeomorph.toPartialDiffeomorph
  let e := φ.toOpenPartialHomeomorph
  have hpsrc : p ∈ e.source := by
    exact ⟨mem_extChartAt_source p, mem_univ _⟩
  have hpt : e p ∈ e.target ∩ e.symm ⁻¹' V := by
    refine ⟨e.map_source hpsrc, ?_⟩
    rw [mem_preimage, e.left_inv hpsrc]
    exact hp
  have htopen : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hV
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (htopen.mem_nhds hpt)
  let R := ρ / 2
  have hR : 0 < R := half_pos hρ
  have hRsub : closedBall (e p) R ⊆ e.target ∩ e.symm ⁻¹' V := by
    intro y hy
    exact hρsub (closedBall_subset_ball (half_lt_self hρ) hy)
  obtain ⟨δ, hδ, hδR, hlocal⟩ := euclidean_local_correction (e p) hR
  let N : Set M := e.source ∩ e ⁻¹' ball (e p) δ
  have hNo : IsOpen N := e.isOpen_inter_preimage isOpen_ball
  have hpN : p ∈ N := ⟨hpsrc, mem_ball_self hδ⟩
  have hNV : N ⊆ V := by
    intro x hx
    have hxb : e x ∈ closedBall (e p) R := mem_closedBall.mpr ((mem_ball.mp hx.2).le.trans hδR)
    have hh := (hRsub hxb).2
    change e.symm (e x) ∈ V at hh
    rwa [e.left_inv hx.1] at hh
  refine ⟨N, hNo, hpN, hNV, ?_⟩
  intro a ha
  obtain ⟨D, hmove, hfix⟩ := hlocal (e a) (mem_ball.mp ha.2)
  obtain ⟨J, _, _, hJe, hKc, _, hJfix⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_diffeomorph_extension_of_partial_chart_family
      e φ.contMDiffOn_toFun φ.contMDiffOn_invFun (fun _ : ℝ => D)
      (D.contDiff.comp contDiff_snd) (D.symm.contDiff.comp contDiff_snd)
      (isCompact_closedBall (e p) R) (fun y hy => (hRsub hy).1)
      (fun _ y hy => hfix y hy)
  have hJa : J 1 p = a := by
    rw [(hJe 1 p).1, DifferentialGeometry.Topology.Manifold.extendChartById,
      ite_eq_left hpsrc, hmove, e.left_inv ha.1]
  refine ⟨(J 1).symm, e.symm '' closedBall (e p) R, hKc, ?_, ?_, ?_⟩
  · rintro x ⟨y, hy, rfl⟩
    exact (hRsub hy).2
  · rw [← hJa, Diffeomorph.symm_apply_apply]
  · intro x hx
    exact ⟨(hJfix 1 x hx).2, (hJfix 1 x hx).1⟩

omit [I4.Boundaryless] [IsManifold I4 ∞ M] [T2Space M] in
/-- Every diffeomorphism preserves the nonzero velocity of a smooth real curve. -/
theorem postcompose_immersion
    (F : M ≃ₘ⟮I4, I4⟯ M) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I4 ∞ γ) (t : ℝ)
    (himm : mfderiv 𝓘(ℝ, ℝ) I4 γ t (1 : ℝ) ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) I4 (F ∘ γ) t (1 : ℝ) ≠ 0 := by
  have hchain := mfderiv_comp_apply t (F.mdifferentiable (by simp) (γ t))
    (hγ.mdifferentiable (by simp) t) (1 : ℝ)
  intro hz
  have hzero : (F.mfderivToContinuousLinearEquiv (by simp) (γ t))
      (mfderiv 𝓘(ℝ, ℝ) I4 γ t (1 : ℝ)) = 0 := hchain.symm.trans hz
  apply himm
  apply (F.mfderivToContinuousLinearEquiv (by simp) (γ t)).injective
  simpa only [map_zero] using hzero

end Poincare4D.LocalSupportedPointCorrection
