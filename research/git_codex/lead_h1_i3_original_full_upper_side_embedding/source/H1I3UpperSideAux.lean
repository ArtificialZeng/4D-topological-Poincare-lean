import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import DifferentialGeometry.Topology.Morse.Defs

/-! Dimension change of the actual FourDimensionalProductModel proof.
The added coordinate is regular in the transported five-dimensional model. -/
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3UpperSideAux

abbrev E4 := Fin 4 → ℝ
abbrev E5 := Fin 5 → ℝ

/-- Actual coordinate equivalence, with the new real coordinate placed first. -/
def coordinateEquiv : (E4 × ℝ) ≃L[ℝ] E5 :=
  (ContinuousLinearEquiv.prodComm ℝ E4 ℝ).trans
    (Fin.consEquivL ℝ (fun _ : Fin 5 => ℝ))

variable {H : Type*} [TopologicalSpace H] (I4 : ModelWithCorners ℝ E4 H)

/-- A genuine five-dimensional model for the product, retaining its natural chart space. -/
def productModel : ModelWithCorners ℝ E5 (ModelProd H ℝ) :=
  (I4.prod 𝓘(ℝ, ℝ)).transContinuousLinearEquiv coordinateEquiv

instance productModel_boundaryless [I4.Boundaryless] : (productModel I4).Boundaryless := by
  constructor
  change Set.range ((I4.prod 𝓘(ℝ, ℝ)).transContinuousLinearEquiv coordinateEquiv) = univ
  rw [ModelWithCorners.transContinuousLinearEquiv_range,
    ModelWithCorners.range_eq_univ, Set.image_univ, coordinateEquiv.surjective.range_eq]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

instance productModel_isManifold [IsManifold I4 ∞ M] :
    IsManifold (productModel I4) ∞ (M × ℝ) := by
  dsimp [productModel]
  infer_instance

/-- Projection back to the original four-dimensional manifold is smooth. -/
theorem contMDiff_fst : ContMDiff (productModel I4) I4 ∞ (@Prod.fst M ℝ) := by
  simpa only [productModel,
    ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left] using
    (_root_.contMDiff_fst : ContMDiff (I4.prod 𝓘(ℝ, ℝ)) I4 ∞ (@Prod.fst M ℝ))

/-- The new coordinate is a smooth real-valued function. -/
theorem contMDiff_snd : ContMDiff (productModel I4) 𝓘(ℝ, ℝ) ∞ (@Prod.snd M ℝ) := by
  simpa only [productModel,
    ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left] using
    (_root_.contMDiff_snd : ContMDiff (I4.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (@Prod.snd M ℝ))

variable {F K Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] [TopologicalSpace Y] [ChartedSpace K Y]
  {IY : ModelWithCorners ℝ F K}

/-- Zero-coordinate lifting preserves smoothness, including for parameter families. -/
theorem contMDiff_lift {γ : Y → M} (hγ : ContMDiff IY I4 ∞ γ) :
    ContMDiff IY (productModel I4) ∞ (fun y => (γ y, (0 : ℝ))) := by
  simpa only [productModel,
    ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right] using
    (hγ.prodMk (contMDiff_const : ContMDiff IY 𝓘(ℝ, ℝ) ∞ (fun _ : Y => (0 : ℝ))))

/-- Smoothness descends along the first projection. -/
theorem contMDiff_fst_comp {γ : Y → M × ℝ}
    (hγ : ContMDiff IY (productModel I4) ∞ γ) :
    ContMDiff IY I4 ∞ (fun y => (γ y).1) :=
  (contMDiff_fst I4).comp hγ

/-- The added coordinate has no critical points in the actual transported model. -/
theorem snd_not_isCriticalPointAt (x : M × ℝ) :
    ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt
      (productModel I4) (@Prod.snd M ℝ) x := by
  let J := I4.prod 𝓘(ℝ, ℝ)
  let d : (M × ℝ) ≃ₘ⟮J, productModel I4⟯ (M × ℝ) :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv J (M × ℝ) coordinateEquiv
  have hold : mfderiv J 𝓘(ℝ, ℝ) (@Prod.snd M ℝ) x ≠ 0 := by
    rw [mfderiv_snd]
    let v : TangentSpace 𝓘(ℝ, ℝ) x.2 :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.2).symm 1
    have hv : v ≠ 0 := by
      intro h
      have hh := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.2) h
      simp [v] at hh
    intro hz
    have hh := congrArg (fun L :
      TangentSpace J x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x.2 => L (0, v)) hz
    change v = 0 at hh
    exact hv hh
  intro hz
  change mfderiv (productModel I4) 𝓘(ℝ, ℝ) (@Prod.snd M ℝ) x = 0 at hz
  have hc := mfderiv_comp x
    ((contMDiff_snd I4).mdifferentiable (by simp) (d x))
    (d.mdifferentiable (by simp) x)
  apply hold
  change mfderiv J 𝓘(ℝ, ℝ) ((@Prod.snd M ℝ) ∘ d) x = 0
  have hz' : mfderiv (productModel I4) 𝓘(ℝ, ℝ) (@Prod.snd M ℝ) (d x) = 0 := by
    change mfderiv (productModel I4) 𝓘(ℝ, ℝ) (@Prod.snd M ℝ) x = 0
    exact hz
  rw [hc, hz']
  ext v
  rfl

/-- An immersed curve stays immersed after zero-coordinate lifting. -/
theorem lift_immersion {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I4 ∞ γ)
    (θ : ℝ) (himm : mfderiv 𝓘(ℝ, ℝ) I4 γ θ (1 : ℝ) ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) (productModel I4)
      (fun t => (γ t, (0 : ℝ))) θ (1 : ℝ) ≠ 0 := by
  intro hz
  have hc := mfderiv_comp_apply θ
    ((contMDiff_fst I4).mdifferentiable (by simp) (γ θ, (0 : ℝ)))
    ((contMDiff_lift I4 hγ).mdifferentiable (by simp) θ) (1 : ℝ)
  apply himm
  change mfderiv 𝓘(ℝ, ℝ) I4 ((@Prod.fst M ℝ) ∘
    (fun t => (γ t, (0 : ℝ)))) θ (1 : ℝ) = 0
  rw [hc, hz, map_zero]

/-- Immersion descends from the zero level to the original four-dimensional manifold. -/
theorem descent_immersion {c : ℝ → M × ℝ}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (productModel I4) ∞ c)
    (hlev : ∀ t, (c t).2 = 0) (θ : ℝ)
    (himm : mfderiv 𝓘(ℝ, ℝ) (productModel I4) c θ (1 : ℝ) ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) I4 (fun t => (c t).1) θ (1 : ℝ) ≠ 0 := by
  let g : ℝ → M := fun t => (c t).1
  let l : M → M × ℝ := fun x => (x, 0)
  have hg : ContMDiff 𝓘(ℝ, ℝ) I4 ∞ g := contMDiff_fst_comp I4 hc
  have hl : ContMDiff I4 (productModel I4) ∞ l :=
    contMDiff_lift I4 contMDiff_id
  have heq : l ∘ g = c := by
    funext t
    exact Prod.ext rfl (hlev t).symm
  intro hz
  have hd := mfderiv_comp_apply θ
    (hl.mdifferentiable (by simp) (g θ)) (hg.mdifferentiable (by simp) θ) (1 : ℝ)
  rw [heq] at hd
  apply himm
  rw [hd, hz, map_zero]
  rfl

end Poincare4D.H1.Handle.I3UpperSideAux
