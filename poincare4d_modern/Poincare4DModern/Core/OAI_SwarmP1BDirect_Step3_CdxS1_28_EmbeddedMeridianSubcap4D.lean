import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_27_MeridianSlideFit4D

/-! Exact two-factor restriction of an embedded smooth cap. -/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open private cinfFramedDisc_of_global_smooth_l4 from
  Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

def cdxS1_scaleBox (s t : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (s • (euc4ToEuc2Prod z).1,t • (euc4ToEuc2Prod z).2)

theorem cdxS1_scaleBox_cd (s t : ℝ) : ContDiff ℝ ∞ (cdxS1_scaleBox s t) :=
  euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul s).prodMk
    (euc4SndCLM.contDiff.const_smul t))

theorem cdxS1_scaleBox_bij {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (z : Euc4) :
    Bijective (fderiv ℝ (cdxS1_scaleBox s t) z) := by
  have hLR : cdxS1_scaleBox s⁻¹ t⁻¹ ∘ cdxS1_scaleBox s t = id := by
    funext x
    simp [cdxS1_scaleBox,euc4ToEuc2Prod_euc2ProdToEuc4,smul_smul,
      inv_mul_cancel₀ hs,inv_mul_cancel₀ ht,euc2ProdToEuc4_euc4ToEuc2Prod]
  have hf : (fderiv ℝ (cdxS1_scaleBox s⁻¹ t⁻¹) (cdxS1_scaleBox s t z)).comp
      (fderiv ℝ (cdxS1_scaleBox s t) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z ((cdxS1_scaleBox_cd s⁻¹ t⁻¹).differentiable (by simp) _)
      ((cdxS1_scaleBox_cd s t).differentiable (by simp) _),hLR,fderiv_id]
  have hi : Injective (fderiv ℝ (cdxS1_scaleBox s t) z) := by
    intro x y h
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hf
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hf
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hx hy
    rw [← hx,h,hy]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

def cdxS1_scaleHandle (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (p : StandardHandle) : StandardHandle :=
  (⟨s • p.1.1, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans (by simpa using mem_closedBall_zero_iff.mp p.1.2))⟩,
   ⟨t • p.2.1, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans (by simpa using mem_closedBall_zero_iff.mp p.2.2))⟩)

theorem cdxS1_scaleHandle_inj (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hs0 : s ≠ 0) (ht0 : t ≠ 0) : Injective (cdxS1_scaleHandle s t hs ht) := by
  intro p q he
  exact Prod.ext (Subtype.ext (smul_right_injective Euc2 hs0
    (congrArg (fun p : StandardHandle => p.1.1) he)))
    (Subtype.ext (smul_right_injective Euc2 ht0 (congrArg (fun p : StandardHandle => p.2.1) he)))

/-- Independently rescale the base and the normal directions of an
embedded cap, allowing a negative normal factor. All formulas are
exact, including the global extension. -/
theorem cdxS1_embedded_subcap {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hC : Injective C.disc.framing)
    {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hs0 : s ≠ 0) (ht0 : t ≠ 0) :
    ∃ (b' : FramedDiskBoundary M K) (C' : SmoothCap4D b'),
      C'.disc.extMap = C.disc.extMap ∘ cdxS1_scaleBox s t ∧
      (∀ p : StandardHandle, C'.disc.framing p = C.disc.framing (cdxS1_scaleHandle s t hs ht p)) ∧
      Injective C'.disc.framing ∧ range C'.disc.framing ⊆ range C.disc.framing := by
  let F := C.disc.extMap ∘ cdxS1_scaleBox s t
  let sh := cdxS1_scaleHandle s t hs ht
  have hFcd : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F :=
    C.disc.contMDiff_extMap.comp (cdxS1_scaleBox_cd s t).contMDiff
  have hSh (p : StandardHandle) : cdxS1_scaleBox s t (handleToEuc4 p) = handleToEuc4 (sh p) := by
    simp only [cdxS1_scaleBox,handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4]
    rfl
  have hFr (p : StandardHandle) : F (handleToEuc4 p) = C.disc.framing (sh p) := by
    change C.disc.extMap (cdxS1_scaleBox s t (handleToEuc4 p)) = _
    rw [hSh,C.disc.extMap_eq]
  have hi : Injective (fun p => F (handleToEuc4 p)) := by
    intro p q he
    change F (handleToEuc4 p) = F (handleToEuc4 q) at he
    rw [hFr,hFr] at he
    exact cdxS1_scaleHandle_inj s t hs ht hs0 ht0 (hC he)
  have hBij (p : StandardHandle) :
      Bijective (fderiv ℝ (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) (handleToEuc4 p)) := by
    let x := handleToEuc4 p
    have hd : DifferentiableAt ℝ (chartAt Euc4 (F x) ∘ C.disc.extMap) (cdxS1_scaleBox s t x) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ,Euc4)) (x := F x)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (cdxS1_scaleBox s t x)
          C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    change Bijective (fderiv ℝ ((chartAt Euc4 (F x) ∘ C.disc.extMap) ∘ cdxS1_scaleBox s t) x)
    rw [fderiv_comp x hd ((cdxS1_scaleBox_cd s t).differentiable (by simp) _)]
    have hb := C.bij_fderiv (sh p)
    rw [← hSh p] at hb
    exact hb.comp (cdxS1_scaleBox_bij hs0 ht0 x)
  have hSub : F '' (handleToEuc4 '' (univ : Set StandardHandle)) ⊆ range C.disc.framing := by
    rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩
    exact ⟨sh p,(hFr p).symm⟩
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let b' : FramedDiskBoundary M K := {
    map := fun p => F (handleToEuc4 p.1)
    isEmbedding := (hFcd.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding
      (fun p q he => Subtype.ext (hi he)) |>.isEmbedding
    disjoint_obstacle := C.disc.disjoint_K.mono_left (by rintro _ ⟨p,rfl⟩; exact ⟨sh p.1,(hFr p.1).symm⟩) }
  let C' : SmoothCap4D b' := {
    disc := cinfFramedDisc_of_global_smooth_l4 b' F hFcd (fun _ => rfl)
      (C.disc.disjoint_K.mono_left hSub) hBij
    bij_fderiv := hBij
    open_disj_bdy := disjoint_left.mpr (by
      rintro _ ⟨p,hp,rfl⟩ ⟨q,hq⟩
      have he : p = q.1 := hi hq.symm
      have hp' : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
      rw [he,mem_sphere_zero_iff_norm.mp q.2] at hp'
      exact lt_irrefl 1 hp') }
  exact ⟨b',C',rfl,hFr,hi,by rintro _ ⟨p,rfl⟩; exact ⟨sh p,(hFr p).symm⟩⟩

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS1_scaleBox_bij
#print axioms Poincare4DModern.Core.cdxS1_embedded_subcap
