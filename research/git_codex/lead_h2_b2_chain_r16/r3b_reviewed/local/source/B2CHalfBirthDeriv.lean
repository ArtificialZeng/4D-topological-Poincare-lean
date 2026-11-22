import B2CHalfBirthRead
import Mathlib.Geometry.Manifold.SmoothEmbedding

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S.HalfBirth
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem val_deriv_surjective (x : HW) :
    Surjective (mfderiv nativeModel nativeModel (Subtype.val : HW → HX) x) := by
  have h := (Manifold.IsImmersion.of_opens (I := nativeModel) (n := ∞)
    (CappedBoundary.cappedOpen cap)).mfderiv_injective (by simp) x
  exact LinearMap.injective_iff_surjective.mp h

private theorem product_deriv_surjective (x : HX) :
    Surjective (mfderiv nativeModel 𝓘(ℝ,Base×ℝ) readProduct x) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  let h : unitInterval → ℝ := Subtype.val
  have hs : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞ h := contMDiff_subtypeVal_Icc
  have hh : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ,ℝ) h x.2 := hs.mdifferentiableAt (by simp)
  have hfst : MDifferentiableAt nativeModel 𝓘(ℝ,Base) (Prod.fst : HX → Base) x :=
    mdifferentiableAt_fst
  have hsnd : MDifferentiableAt nativeModel (𝓡∂ 1) (Prod.snd : HX → unitInterval) x :=
    mdifferentiableAt_snd
  change Surjective (mfderiv nativeModel (𝓘(ℝ,Base).prod 𝓘(ℝ,ℝ))
    (fun z : HX => ((Prod.fst : HX → Base) z,(h ∘ Prod.snd) z)) x)
  rw [mfderiv_prodMk hfst (hh.comp x hsnd),mfderiv_comp x hh hsnd,mfderiv_fst,mfderiv_snd]
  intro v
  let v1 : TangentSpace 𝓘(ℝ,Base) x.1 := v.1
  let v2 : ℝ := v.2
  let k : TangentSpace (𝓡∂ 1) x.2 := (1 : TangentSpace (𝓡∂ 1) x.2)
  refine ⟨(v1,v2 • k),?_⟩
  apply Prod.ext
  · rfl
  · change (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) h x.2) (v2 • k) = v.2
    rw [map_smul]
    have h₁ : (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) h x.2) k = 1 :=
      mfderiv_subtypeVal_Icc_one x.2
    rw [h₁]
    change v2 * 1 = v2
    exact mul_one _

private theorem affine_deriv (x : Base × ℝ) :
    mfderiv 𝓘(ℝ,Base×ℝ) 𝓘(ℝ,E5) affineRead x = coordinates.toContinuousLinearMap := by
  rw [mfderiv_eq_fderiv]
  have hf : HasFDerivAt (fun z : Base × ℝ => z-shift) (1 : (Base × ℝ) →L[ℝ] (Base × ℝ)) x :=
    (hasFDerivAt_id x).sub_const shift
  apply ContinuousLinearMap.ext
  intro v
  exact DFunLike.congr_fun (coordinates.toContinuousLinearMap.hasFDerivAt.comp x hf).fderiv v

theorem readBirth_deriv_surjective (x : HW) :
    Surjective (mfderiv nativeModel 𝓘(ℝ,E5) readBirth x) := by
  have hv := val_smooth.mdifferentiableAt (by simp) (x := x)
  have hp := readProduct_smooth.mdifferentiableAt (by simp) (x := x.val)
  have ha := affineRead_smooth.contMDiff.mdifferentiableAt (by simp) (x := readProduct x.val)
  change Surjective (mfderiv nativeModel 𝓘(ℝ,E5) (affineRead ∘ (readProduct ∘ Subtype.val)) x)
  rw [mfderiv_comp x ha (hp.comp x hv),mfderiv_comp x hp hv,affine_deriv]
  exact coordinates.surjective.comp ((product_deriv_surjective x.val).comp (val_deriv_surjective x))

theorem half_critical_iff {h : E5 → ℝ} (hh : ContDiff ℝ ∞ h) (c : ℝ) (x : HW) :
    IsCriticalPointAt nativeModel (fun y => h (readBirth y)+c) x ↔ fderiv ℝ h (readBirth x) = 0 := by
  change mfderiv nativeModel 𝓘(ℝ,ℝ) ((fun z => h z+c) ∘ readBirth) x = 0 ↔ _
  have hs : ContDiff ℝ ∞ (fun z => h z+c) := hh.add contDiff_const
  rw [mfderiv_comp x (hs.contMDiff.mdifferentiableAt (by simp))
    (readBirth_smooth.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,fderiv_add_const]
  constructor
  · intro he
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := readBirth_deriv_surjective x y
    exact DFunLike.congr_fun he v
  · intro he
    simp [he]

end Poincare4D.B2S.HalfBirth
