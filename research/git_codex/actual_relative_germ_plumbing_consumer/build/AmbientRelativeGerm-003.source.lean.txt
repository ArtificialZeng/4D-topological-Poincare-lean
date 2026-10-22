import BranchGermTarget
import RelativeIdentityGerm

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeGermPlumbing

def pullbackDiffeomorph (D : E4 ≃ₘ[ℝ] E4) : Ambient ≃ₘ[ℝ] Ambient :=
  (ambientEuclidean.toDiffeomorph.trans D).trans ambientEuclidean.symm.toDiffeomorph

theorem pullbackDiffeomorph_apply (D : E4 ≃ₘ[ℝ] E4) (x : Ambient) :
    pullbackDiffeomorph D x=ambientEuclidean.symm (D (ambientEuclidean x)) := rfl

theorem pullbackDiffeomorph_symm_apply (D : E4 ≃ₘ[ℝ] E4) (x : Ambient) :
    (pullbackDiffeomorph D).symm x=ambientEuclidean.symm (D.symm (ambientEuclidean x)) := rfl

/-- The inner-product supplier is genuinely consumed, with its hypotheses
transported from the actual product-norm Ambient. No isotopy is assumed. -/
theorem ambient_relative_germ
    {f : Ambient → Ambient} {U : Set Ambient}
    (hU : IsOpen U) (h0U : (0:Ambient)∈U)
    (hf : ContDiffOn ℝ ∞ f U) (hf0 : f 0=0)
    (hdf : fderiv ℝ f 0=ContinuousLinearMap.id ℝ Ambient)
    (haxis : ∀ x∈U,x∈zeroAxis → f x=x) :
    ∃ D : ℝ → (Ambient ≃ₘ[ℝ] Ambient),
      ContDiff ℝ ∞ (fun q : ℝ×Ambient=>D q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ×Ambient=>(D q.1).symm q.2) ∧
      D 0=Diffeomorph.refl 𝓘(ℝ,Ambient) Ambient ∞ ∧
      (D 1 : Ambient→Ambient)=ᶠ[𝓝 0] f ∧
      (∀ t z,D t (z,0)=(z,0) ∧ (D t).symm (z,0)=(z,0)) ∧
      ∃ Q : Set Ambient,IsCompact Q ∧ Q⊆U ∧
        ∀ t x,x∉Q → D t x=x ∧ (D t).symm x=x := by
  have hf' := euclideanTransport_smooth hf
  have h0' : (0:E4)∈ambientEuclidean '' U := by
    exact ⟨0,h0U,map_zero _⟩
  have hU' : IsOpen (ambientEuclidean '' U) := ambientEuclidean.toHomeomorph.isOpenMap U hU
  have hder : fderiv ℝ (euclideanTransport f) 0=ContinuousLinearMap.id ℝ E4 :=
    euclideanTransport_derivative ((hf.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)) hdf
  have hd : HasFDerivAt (euclideanTransport f) (ContinuousLinearMap.id ℝ E4) 0 := by
    rw [← hder]
    exact ((hf'.contDiffAt (hU'.mem_nhds h0')).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨E,hE,hEinv,hE0,hEg,_hEz,hEa,K,hK,hKU,hKo⟩ :=
    ActualRelativeIdentityGerm.exists_compact_isotopy_realizing_identity_tangent_germ_fixing
      hU' h0' hf' (euclideanTransport_zero hf0) hd (euclideanTransport_axis haxis)
  let D := fun t=>pullbackDiffeomorph (E t)
  have hDs : ContDiff ℝ ∞ (fun q:ℝ×Ambient=>D q.1 q.2) := by
    exact ambientEuclidean.symm.contDiff.comp
      (hE.comp (contDiff_fst.prodMk (ambientEuclidean.contDiff.comp contDiff_snd)))
  have hDsi : ContDiff ℝ ∞ (fun q:ℝ×Ambient=>(D q.1).symm q.2) := by
    exact ambientEuclidean.symm.contDiff.comp
      (hEinv.comp (contDiff_fst.prodMk (ambientEuclidean.contDiff.comp contDiff_snd)))
  have hD0 : D 0=Diffeomorph.refl 𝓘(ℝ,Ambient) Ambient ∞ := by
    ext1 x
    change ambientEuclidean.symm (E 0 (ambientEuclidean x))=x
    rw [hE0]
    exact ambientEuclidean.symm_apply_apply x
  have hDg : (D 1 : Ambient→Ambient)=ᶠ[𝓝 0] f := by
    have he0 : Tendsto ambientEuclidean (𝓝 (0:Ambient)) (𝓝 (0:E4)) := by
      have h := ambientEuclidean.continuous.continuousAt (x:=(0:Ambient))
      simpa only [ContinuousAt, map_zero] using h
    filter_upwards [hEg.comp_tendsto he0] with x hx
    change ambientEuclidean.symm (E 1 (ambientEuclidean x))=f x
    simp only [Function.comp_apply] at hx
    rw [hx,euclideanTransport_at]
    exact ambientEuclidean.symm_apply_apply _
  have hDa : ∀ t z,D t (z,0)=(z,0) ∧ (D t).symm (z,0)=(z,0) := by
    intro t z
    have ha : ambientEuclidean (z,0)∈euclideanZeroAxis := ⟨(z,0),rfl,rfl⟩
    obtain ⟨he,hi⟩ := hEa t _ ha
    constructor
    · change ambientEuclidean.symm (E t (ambientEuclidean (z,0)))=(z,0)
      rw [he,ambientEuclidean.symm_apply_apply]
    · change ambientEuclidean.symm ((E t).symm (ambientEuclidean (z,0)))=(z,0)
      rw [hi,ambientEuclidean.symm_apply_apply]
  refine ⟨D,hDs,hDsi,hD0,hDg,hDa,ambientEuclidean.symm '' K,
    hK.image ambientEuclidean.symm.continuous,?_,?_⟩
  · rintro x ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hKU hy
    simpa only [ambientEuclidean.symm_apply_apply] using hz
  · intro t x hx
    have hk : ambientEuclidean x∉K := by
      intro h
      exact hx ⟨ambientEuclidean x,h,ambientEuclidean.symm_apply_apply x⟩
    obtain ⟨he,hi⟩ := hKo t _ hk
    constructor
    · change ambientEuclidean.symm (E t (ambientEuclidean x))=x
      rw [he,ambientEuclidean.symm_apply_apply]
    · change ambientEuclidean.symm ((E t).symm (ambientEuclidean x))=x
      rw [hi,ambientEuclidean.symm_apply_apply]

end Poincare4D.ActualRelativeGermPlumbing
