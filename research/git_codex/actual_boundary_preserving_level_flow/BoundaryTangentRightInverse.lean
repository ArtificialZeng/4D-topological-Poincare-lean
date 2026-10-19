import NormalizedRegularFamily
import GlobalBoundaryRegularity

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualBoundaryPreservingLevelFlow
open ProperCobordism

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace

abbrev Native := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
abbrev W := CappedCylinder (U : Set P)

theorem bottom_smooth : ContMDiff 𝓘(ℝ,Euclidean4) Native ∞ (bottom (U : Set P)) := by
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _).mp
  exact contMDiff_id.prodMk contMDiff_const

theorem top_smooth : ContMDiff 𝓘(ℝ,Euclidean4) Native ∞ (fun x : U => top (U : Set P) x) := by
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _).mp
  exact (contMDiff_subtype_val (U:=U)).prodMk contMDiff_const

theorem physical_height_smooth : ContMDiff Native 𝓘(ℝ,ℝ) ∞ (BoundaryCompatibleSeed.height U) :=
  contMDiff_subtypeVal_Icc.comp
    (contMDiff_snd.comp (contMDiff_subtype_val (U:=CappedBoundary.cappedOpen U)))

/-- The actual native end tangent map pushes an actual scalar right inverse
into W, with physical height derivative zero. The end-map derivative and the
height tangency equation are proved by the chain rule, not supplied as inputs. -/
private theorem end_tangent_rightInverse
    {S : Type*} [TopologicalSpace S] [ChartedSpace Euclidean4 S]
    (endMap : S → W U) (he : ContMDiff 𝓘(ℝ,Euclidean4) Native ∞ endMap)
    (k : ℝ) (hh : ∀ x, BoundaryCompatibleSeed.height U (endMap x) = k)
    (f : W U → ℝ) (hf : ContMDiff Native 𝓘(ℝ,ℝ) ∞ f) (x : S)
    (hcrit : mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (f ∘ endMap) x ≠ 0) :
    ∃ R : ℝ →L[ℝ] TangentSpace Native (endMap x),
      (by exact (mfderiv Native 𝓘(ℝ,ℝ) f (endMap x)).comp R : ℝ →L[ℝ] ℝ) =
        ContinuousLinearMap.id ℝ ℝ ∧
      (by exact (mfderiv Native 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) (endMap x)).comp R :
        ℝ →L[ℝ] ℝ) = 0 := by
  let D : TangentSpace Native (endMap x) →L[ℝ] ℝ := by
    exact mfderiv Native 𝓘(ℝ,ℝ) f (endMap x)
  let E : TangentSpace 𝓘(ℝ,Euclidean4) x →L[ℝ] TangentSpace Native (endMap x) :=
    mfderiv 𝓘(ℝ,Euclidean4) Native endMap x
  let L : TangentSpace 𝓘(ℝ,Euclidean4) x →L[ℝ] ℝ := D.comp E
  have hcomp : (by exact mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (f ∘ endMap) x :
      TangentSpace 𝓘(ℝ,Euclidean4) x →L[ℝ] ℝ) = L :=
    mfderiv_comp x (hf.contMDiffAt.mdifferentiableAt (by simp))
      (he.contMDiffAt.mdifferentiableAt (by simp))
  have hL : L ≠ 0 := by
    intro hzero
    apply hcrit
    exact hcomp.trans hzero
  obtain ⟨v,hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! hall
    apply hL
    ext v
    exact hall v
  let v' := (L v)⁻¹ • v
  have hOne : L v' = 1 := by
    simp only [v', map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hv
  let R : ℝ →L[ℝ] TangentSpace Native (endMap x) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (E v')
  let Dh : TangentSpace Native (endMap x) →L[ℝ] ℝ := by
    exact mfderiv Native 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) (endMap x)
  have hheight : Dh.comp E = 0 := by
    have hc := mfderiv_comp x
      ((physical_height_smooth U).contMDiffAt.mdifferentiableAt (by simp))
      (he.contMDiffAt.mdifferentiableAt (by simp))
    have heq : BoundaryCompatibleSeed.height U ∘ endMap = fun _ : S => k := funext hh
    rw [heq, mfderiv_const] at hc
    exact hc.symm
  refine ⟨R, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro r
    change D (r • E v') = r
    rw [map_smul]
    change r * L v' = r
    rw [hOne,mul_one]
  · apply ContinuousLinearMap.ext
    intro r
    change Dh (r • E v') = 0
    rw [map_smul]
    have hz : Dh (E v') = 0 := congrArg (fun A => A v') hheight
    simp only [hz, smul_zero]

/-- Actual bottom tangency and scalar right inverse, produced from regularity
of the ORIGINAL restriction to P. -/
theorem bottom_tangent_rightInverse (f : W U → ℝ)
    (hf : ContMDiff Native 𝓘(ℝ,ℝ) ∞ f) (x : P)
    (hcrit : mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (fun y => f (bottom (U : Set P) y)) x ≠ 0) :
    ∃ R : ℝ →L[ℝ] TangentSpace Native (bottom (U : Set P) x),
      (by exact (mfderiv Native 𝓘(ℝ,ℝ) f (bottom (U : Set P) x)).comp R : ℝ →L[ℝ] ℝ) =
        ContinuousLinearMap.id ℝ ℝ ∧
      (by exact (mfderiv Native 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U)
        (bottom (U : Set P) x)).comp R : ℝ →L[ℝ] ℝ) = 0 :=
  end_tangent_rightInverse U (bottom (U : Set P)) (bottom_smooth U) 0
    (fun _ => rfl) f hf x hcrit

/-- The top uses the ORIGINAL open base U and actual physical height one. -/
theorem top_tangent_rightInverse (f : W U → ℝ)
    (hf : ContMDiff Native 𝓘(ℝ,ℝ) ∞ f) (x : U)
    (hcrit : mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (fun y : U => f (top (U : Set P) y)) x ≠ 0) :
    ∃ R : ℝ →L[ℝ] TangentSpace Native (top (U : Set P) x),
      (by exact (mfderiv Native 𝓘(ℝ,ℝ) f (top (U : Set P) x)).comp R : ℝ →L[ℝ] ℝ) =
        ContinuousLinearMap.id ℝ ℝ ∧
      (by exact (mfderiv Native 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U)
        (top (U : Set P) x)).comp R : ℝ →L[ℝ] ℝ) = 0 :=
  end_tangent_rightInverse U (fun x : U => top (U : Set P) x) (top_smooth U) 1
    (fun _ => rfl) f hf x hcrit

end Poincare4D.ActualBoundaryPreservingLevelFlow
