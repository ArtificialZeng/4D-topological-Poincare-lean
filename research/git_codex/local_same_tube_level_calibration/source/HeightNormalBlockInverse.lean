import ActualRegularArcTube
import DifferentialGeometry.Analysis.Calculus.Inverse.LocalInverse
import Mathlib.Analysis.Calculus.Deriv.Inverse

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Function
open scoped Manifold ContDiff

namespace Poincare4D.LocalSameTubeLevelCalibration
open ManifoldArcRealization

/-- Convert a genuinely smooth normed local inverse to the original product
ArcModel, without changing its maps, source or target. -/
def arcPartialDiffeomorphOfNormed (e : OpenPartialHomeomorph ArcParameters ArcParameters)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞ where
  toPartialEquiv := e.toPartialEquiv
  open_source := e.open_source
  open_target := e.open_target
  contMDiffOn_toFun := by
    dsimp only [ArcModel]
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact he.contMDiffOn
  contMDiffOn_invFun := by
    dsimp only [ArcModel]
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hi.contMDiffOn

/-- The genuine block-triangular inverse for (F(t,v),v). Its invertibility
is proved, not assumed: the actual first derivative on the axis is nonzero,
and finite dimension converts the proved zero kernel into surjectivity. -/
theorem exists_local_height_normal_coordinates
    {F : ArcParameters → ℝ} {S : Set ArcParameters} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F S) (x : ArcParameters) (hx : x ∈ S)
    (hfirst : (fderiv ℝ F x) ((1 : ℝ), 0) ≠ 0) :
    ∃ G : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞,
      x ∈ G.source ∧ G.source ⊆ S ∧ ∀ z, G z = (F z, z.2) := by
  let L : ArcParameters →L[ℝ] ℝ := fderiv ℝ F x
  let B : ArcParameters →L[ℝ] ArcParameters :=
    L.prod (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))
  have hzero (z : ArcParameters) (hz : B z = 0) : z = 0 := by
    have hv : z.2 = 0 := congrArg Prod.snd hz
    have hs : L z = 0 := congrArg Prod.fst hz
    have hzv : z = (z.1, 0) := Prod.ext rfl hv
    rw [hzv] at hs
    have hsm : L (z.1, 0) = z.1 • L ((1 : ℝ), 0) := by
      simpa only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero] using
        L.map_smul z.1 ((1 : ℝ), (0 : Fin 3 → ℝ))
    rw [hsm] at hs
    have ht : z.1 = 0 := (smul_eq_zero.mp hs).resolve_right hfirst
    exact Prod.ext ht hv
  have hBi : Injective B := by
    intro u v huv
    exact sub_eq_zero.mp (hzero (u-v) (by rw [map_sub, huv, sub_self]))
  have hBs : Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hBi
  let A : ArcParameters ≃L[ℝ] ArcParameters :=
    (LinearEquiv.ofBijective B.toLinearMap ⟨hBi, hBs⟩).toContinuousLinearEquiv
  let Q : ArcParameters → ArcParameters := fun z => (F z, z.2)
  have hQ : ContDiffOn ℝ ∞ Q S := hF.prodMk contDiffOn_snd
  have hDQ : HasFDerivAt Q (A : ArcParameters →L[ℝ] ArcParameters) x :=
    (hF.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt |>.prodMk
      (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)).hasFDerivAt
  obtain ⟨e, hxe, heS, he, hi, heq⟩ :=
    DifferentialGeometry.Analysis.exists_localInverse_of_hasFDerivAt_equiv hQ hS hx hDQ
  exact ⟨arcPartialDiffeomorphOfNormed e he hi, hxe, heS, heq⟩

end Poincare4D.LocalSameTubeLevelCalibration
