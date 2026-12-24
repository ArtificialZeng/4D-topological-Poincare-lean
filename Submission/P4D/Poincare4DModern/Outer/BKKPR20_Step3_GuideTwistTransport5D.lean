import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuideEndpointTwist5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_EndpointSchur5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Transport a previously constructed guide chart by its compact endpoint
swirls, and turn a positive Schur determinant into the exact positive
triangular coefficients in the rotated guide coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- The rotation used in the endpoint swirl, as a continuous linear map. -/
def step3GuideRot2CLM (θ : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  ({toFun:=rot2Mat θ,
    map_add':=fun u v => by ext i;fin_cases i <;> simp [rot2Mat] <;> ring,
    map_smul':=fun c u => by ext i;fin_cases i <;> simp [rot2Mat] <;> ring} :
      Euc 2 →ₗ[ℝ] Euc 2).toContinuousLinearMap

lemma step3GuideRot2CLM_det (θ : ℝ) : LinearMap.det (step3GuideRot2CLM θ).toLinearMap=1 := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B,Matrix.det_fin_two]
  simp [B,step3GuideRot2CLM,rot2Mat,LinearMap.toMatrix_apply] <;> nlinarith [Real.cos_sq_add_sin_sq θ]

/-- Tangent rotation preserves Schur determinant and aligns its second
column. Hence the first diagonal entry is strictly positive as well. -/
lemma step3_rotatedSchur_positive (Q : Euc 2 →L[ℝ] Euc 2)
    (hQ : 0 < LinearMap.det Q.toLinearMap)
    (θ : ℝ) (hθ : rot2Mat (-θ) (Q (WithLp.toLp 2 ![(0:ℝ),1])) =
      WithLp.toLp 2 ![(0:ℝ),‖Q (WithLp.toLp 2 ![(0:ℝ),1])‖]) :
    let Q' := (step3GuideRot2CLM (-θ)).comp Q
    0 < Q' (WithLp.toLp 2 ![(1:ℝ),0]) 0 ∧
      0 < Q' (WithLp.toLp 2 ![(0:ℝ),1]) 1 ∧
      Q' (WithLp.toLp 2 ![(0:ℝ),1]) 0 = 0 := by
  intro Q'
  have hp : 0 < LinearMap.det Q'.toLinearMap := by
    change 0 < LinearMap.det ((step3GuideRot2CLM (-θ)).toLinearMap.comp Q.toLinearMap)
    rw [LinearMap.det_comp,step3GuideRot2CLM_det,one_mul]; exact hQ
  have hcol : Q' (WithLp.toLp 2 ![(0:ℝ),1]) = WithLp.toLp 2 ![(0:ℝ),‖Q (WithLp.toLp 2 ![(0:ℝ),1])‖] := hθ
  have hzero : Q' (WithLp.toLp 2 ![(0:ℝ),1]) 0=0 := congrArg (fun z : Euc 2 => z 0) hcol
  have hinj : Function.Injective Q := (det_ne_zero_iff_bijective Q).mp hQ.ne' |>.1
  have hnz : Q (WithLp.toLp 2 ![(0:ℝ),1]) ≠ 0 := by
    intro he
    have hz := hinj (he.trans Q.map_zero.symm)
    have h := congrArg (fun z : Euc 2 => z 1) hz
    norm_num at h
  have hc : 0 < Q' (WithLp.toLp 2 ![(0:ℝ),1]) 1 := by rw [hcol]; exact norm_pos_iff.mpr hnz
  refine ⟨?_,hc,hzero⟩
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B,Matrix.det_fin_two] at hp
  have hA (i j : Fin 2) : LinearMap.toMatrix B B Q'.toLinearMap i j = Q' (B j) i := by
    simp [B,LinearMap.toMatrix_apply]
  simp only [hA] at hp
  have hB0 : B 0 = WithLp.toLp 2 ![(1:ℝ),0] := by ext i;fin_cases i <;> simp [B]
  have hB1 : B 1 = WithLp.toLp 2 ![(0:ℝ),1] := by ext i;fin_cases i <;> simp [B]
  rw [hB0,hB1,hzero,zero_mul,sub_zero] at hp
  exact pos_of_mul_pos_left hp hc.le

section Transport
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {ρ ρ' : ℝ} (E : Euc4 → M) (inv : M → Euc4)
  (D : Euc4≃ₜEuc4)

private lemma guideDiffeo_bij_fderiv (D : Euc4≃ₜEuc4)
    (hD : ContDiff ℝ ∞ D) (hi : ContDiff ℝ ∞ D.symm) (z : Euc4) :
    Function.Bijective (fderiv ℝ D z) := by
  have h := ((hi.differentiable (by simp) (D z)).hasFDerivAt.comp z
    (hD.differentiable (by simp) z).hasFDerivAt).fderiv
  have he : (D.symm : Euc4→Euc4) ∘ D = id := funext D.symm_apply_apply
  rw [he,fderiv_id] at h
  have hi' : Function.Injective (fderiv ℝ D z) := by
    intro v w hvw
    have hv := congrArg (fun L : Euc4→L[ℝ] Euc4 => L v) h
    have hw := congrArg (fun L : Euc4→L[ℝ] Euc4 => L w) h
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hv hw
    rw [hvw,←hw] at hv; exact hv
  exact ⟨hi',LinearMap.injective_iff_surjective.mp hi'⟩

/-- The corrected chart is E ∘ D, with the exact inverse D⁻¹ ∘ inv.
All containment, sheet capture, and regularity are inherited on the
smaller guide thickening. -/
theorem step3GuideTube_applyTwist
    (hE : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E)
    (hEi : Set.InjOn E (Metric.thickening ρ step3GuideAxis))
    (hEb : ∀ z∈Metric.thickening ρ step3GuideAxis,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hInv : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ inv (E '' Metric.thickening ρ step3GuideAxis))
    (hLeft : ∀ z∈Metric.thickening ρ step3GuideAxis, inv (E z)=z)
    {A : Set M} (hSheet : ∀ z∈Metric.thickening ρ step3GuideAxis, E z∈A ↔ z 0=0 ∧ z 1=0)
    (hD : ContDiff ℝ ∞ D) (hDi : ContDiff ℝ ∞ D.symm)
    (hPlane : ∀ z, ((D z) 0=0 ∧ (D z) 1=0) ↔ (z 0=0 ∧ z 1=0))
    (hSub : D '' Metric.thickening ρ' step3GuideAxis ⊆ Metric.thickening ρ step3GuideAxis) :
    let E' := E ∘ D
    let inv' := D.symm ∘ inv
    ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E' ∧
      Set.InjOn E' (Metric.thickening ρ' step3GuideAxis) ∧
      (∀ z∈Metric.thickening ρ' step3GuideAxis,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (E' z) ∘ E') z)) ∧
      E' '' Metric.thickening ρ' step3GuideAxis ⊆ E '' Metric.thickening ρ step3GuideAxis ∧
      IsOpen (E' '' Metric.thickening ρ' step3GuideAxis) ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ inv' (E' '' Metric.thickening ρ' step3GuideAxis) ∧
      (∀ z∈Metric.thickening ρ' step3GuideAxis, inv' (E' z)=z) ∧
      (∀ y∈E' '' Metric.thickening ρ' step3GuideAxis, E' (inv' y)=y) ∧
      (∀ y∈E' '' Metric.thickening ρ' step3GuideAxis, inv' y∈Metric.thickening ρ' step3GuideAxis) ∧
      (∀ z∈Metric.thickening ρ' step3GuideAxis, E' z∈A ↔ z 0=0 ∧ z 1=0) := by
  intro E' inv'
  have hMap : ∀ z∈Metric.thickening ρ' step3GuideAxis, D z∈Metric.thickening ρ step3GuideAxis := fun z hz => hSub ⟨z,hz,rfl⟩
  have hsm : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E' := hE.comp hD.contMDiff
  have hinj : Set.InjOn E' (Metric.thickening ρ' step3GuideAxis) :=
    fun z hz w hw he => D.injective (hEi (hMap z hz) (hMap w hw) he)
  have hsub : E' '' Metric.thickening ρ' step3GuideAxis ⊆ E '' Metric.thickening ρ step3GuideAxis := by
    rintro _ ⟨z,hz,rfl⟩; exact ⟨D z,hMap z hz,rfl⟩
  have hb (z : Euc4) (hz : z∈Metric.thickening ρ' step3GuideAxis) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E' z) ∘ E') z) := by
    have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞
      (chartAt Euc4 (E (D z))) (E (D z)) :=
      (contMDiffOn_chart (I:=𝓘(ℝ,Euc4)) (x:=E (D z))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
    have hd : DifferentiableAt ℝ (chartAt Euc4 (E (D z)) ∘ E) (D z) :=
      (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hE.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (E (D z)) ∘ E) ∘ D) z)
    rw [(hd.hasFDerivAt.comp z (hD.differentiable (by simp) z).hasFDerivAt).fderiv]
    exact (hEb _ (hMap z hz)).comp (guideDiffeo_bij_fderiv D hD hDi z)
  have hemb := isOpenEmbedding_of_continuous_injective_manifold
    (U:=Metric.thickening ρ' step3GuideAxis) Metric.isOpen_thickening
    (f:=fun z : Metric.thickening ρ' step3GuideAxis => E' z.1)
    (hsm.continuous.comp continuous_subtype_val) (fun z w h => Subtype.ext (hinj z.2 w.2 h))
  have hrange : Set.range (fun z : Metric.thickening ρ' step3GuideAxis => E' z.1) = E' '' Metric.thickening ρ' step3GuideAxis := by
    ext y; constructor
    · rintro ⟨z,rfl⟩; exact ⟨z.1,z.2,rfl⟩
    · rintro ⟨z,hz,rfl⟩; exact ⟨⟨z,hz⟩,rfl⟩
  have ho : IsOpen (E' '' Metric.thickening ρ' step3GuideAxis) := hrange ▸ hemb.isOpen_range
  have hi' : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ inv' (E' '' Metric.thickening ρ' step3GuideAxis) :=
    hDi.contMDiff.comp_contMDiffOn (hInv.mono hsub)
  have hl (z : Euc4) (hz : z∈Metric.thickening ρ' step3GuideAxis) : inv' (E' z)=z := by
    change D.symm (inv (E (D z)))=z
    rw [hLeft _ (hMap z hz),D.symm_apply_apply]
  refine ⟨hsm,hinj,hb,hsub,ho,hi',hl,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩; rw [hl z hz]
  · rintro _ ⟨z,hz,rfl⟩; rw [hl z hz]; exact hz
  · intro z hz
    change E (D z)∈A ↔ _
    rw [hSheet _ (hMap z hz)]
    exact hPlane z

end Transport
#print axioms step3_rotatedSchur_positive
#print axioms step3GuideTube_applyTwist
end Poincare4DModern.Outer
