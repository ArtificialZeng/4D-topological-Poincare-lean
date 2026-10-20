import MixedCornerFrame
import ActualTransverseCornerChart
import Mathlib.Analysis.Calculus.FDeriv.Prod

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff Classical

namespace Poincare4D.CornerThickeningChart
open MixedCornerFrame
abbrev D4 := (ℝ×ℝ)×(ℝ×ℝ)

def normalPart (a b : E2) : D4 →L[ℝ] E2×E2 :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (ℝ×ℝ) (ℝ×ℝ))).smulRight (quarterTurn b)).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (ℝ×ℝ) (ℝ×ℝ))).smulRight (quarterTurn a))

def thickening (α β : ℝ→E2) (z : ℝ×ℝ) (w : D4) : E2×E2 :=
  (β w.1.2,α w.1.1)+normalPart (fderiv ℝ α z.1 1) (fderiv ℝ β z.2 1) w

@[simp] theorem thickening_zero (α β : ℝ→E2) (z y : ℝ×ℝ) :
    thickening α β z (y,0)=(β y.2,α y.1) := by
  simp [thickening,normalPart]

theorem thickening_hasFDerivAt (α β : ℝ→E2) (z : ℝ×ℝ)
    (hα : DifferentiableAt ℝ α z.1) (hβ : DifferentiableAt ℝ β z.2) :
    HasFDerivAt (thickening α β z)
      (mixedFrameMap (fderiv ℝ α z.1 1) (fderiv ℝ β z.2 1)).toContinuousLinearMap (z,0) := by
  let P₁ : D4→L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ))
  let P₂ : D4→L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (ℝ×ℝ))
  have hb : HasFDerivAt (fun w:D4=>β w.1.2)
      ((fderiv ℝ β z.2).comp P₁) (z,0) :=
    hβ.hasFDerivAt.comp (z,0) P₁.hasFDerivAt
  have ha : HasFDerivAt (fun w:D4=>α w.1.1)
      ((fderiv ℝ α z.1).comp P₂) (z,0) :=
    hα.hasFDerivAt.comp (z,0) P₂.hasFDerivAt
  have hh := (hb.prodMk ha).add
    (normalPart (fderiv ℝ α z.1 1) (fderiv ℝ β z.2 1)).hasFDerivAt
  have hd : ((fderiv ℝ β z.2).comp P₁).prod ((fderiv ℝ α z.1).comp P₂)+
      normalPart (fderiv ℝ α z.1 1) (fderiv ℝ β z.2 1)=
      (mixedFrameMap (fderiv ℝ α z.1 1) (fderiv ℝ β z.2 1)).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro w
    have hbcoef : fderiv ℝ β z.2 w.1.2=w.1.2 • fderiv ℝ β z.2 1 := by
      simpa using (fderiv ℝ β z.2).map_smul w.1.2 (1:ℝ)
    have hacoef : fderiv ℝ α z.1 w.1.1=w.1.1 • fderiv ℝ α z.1 1 := by
      simpa using (fderiv ℝ α z.1).map_smul w.1.1 (1:ℝ)
    change (fderiv ℝ β z.2 w.1.2+w.2.1 • quarterTurn (fderiv ℝ β z.2 1),
      fderiv ℝ α z.1 w.1.1+w.2.2 • quarterTurn (fderiv ℝ α z.1 1))=_
    rw [hbcoef,hacoef]
    rfl
  rw [hd] at hh
  exact hh

theorem thickening_fderiv_invertible (α β : ℝ→E2) (z : ℝ×ℝ)
    (hα : DifferentiableAt ℝ α z.1) (hβ : DifferentiableAt ℝ β z.2)
    (ha : fderiv ℝ α z.1 1≠0) (hb : fderiv ℝ β z.2 1≠0) :
    (fderiv ℝ (thickening α β z) (z,0)).IsInvertible := by
  refine ⟨mixedFrameEquiv (fderiv ℝ α z.1 1) (fderiv ℝ β z.2 1) ha hb,?_⟩
  exact (thickening_hasFDerivAt α β z hα hβ).fderiv.symm

theorem thickening_smooth (α β : ℝ→E2) (z : ℝ×ℝ)
    {W : Set (ℝ×ℝ)}
    (hM : ContDiffOn ℝ ∞ (fun y:ℝ×ℝ=>(β y.2,α y.1)) W) :
    ContDiffOn ℝ ∞ (thickening α β z) (Prod.fst ⁻¹' W) := by
  exact (hM.comp contDiff_fst.contDiffOn (fun w hw=>hw)).add
    (normalPart (fderiv ℝ α z.1 1) (fderiv ℝ β z.2 1)).contDiff.contDiffOn

/-- The true inverse theorem produces both smooth maps on true open domains.
The zero-normal slice remains the original mixed-coordinate parametrization. -/
theorem exists_thickening_chart (α β : ℝ→E2)
    {W : Set (ℝ×ℝ)} (hW : IsOpen W)
    (hM : ContDiffOn ℝ ∞ (fun y:ℝ×ℝ=>(β y.2,α y.1)) W)
    {z : ℝ×ℝ} (hz : z∈W)
    (hα : DifferentiableAt ℝ α z.1) (hβ : DifferentiableAt ℝ β z.2)
    (ha : fderiv ℝ α z.1 1≠0) (hb : fderiv ℝ β z.2 1≠0) :
    ∃J : OpenPartialHomeomorph D4 (E2×E2),
      (z,0)∈J.source ∧ J.source⊆Prod.fst ⁻¹' W ∧
      (J : D4→E2×E2)=thickening α β z ∧
      ContDiffOn ℝ ∞ J J.source ∧ ContDiffOn ℝ ∞ J.symm J.target ∧
      (∀y:ℝ×ℝ,J (y,0)=(β y.2,α y.1)) := by
  obtain ⟨J,hzJ,hJW,hJ,hJs,hJi⟩ :=
    ActualTransverseSphereCornerChart.exists_smooth_ift_chart
      (thickening α β z) (hW.preimage continuous_fst) (thickening_smooth α β z hM)
      hz (thickening_fderiv_invertible α β z hα hβ ha hb)
  exact ⟨J,hzJ,hJW,hJ,hJs,hJi,fun y=>by rw [hJ];exact thickening_zero α β z y⟩

end Poincare4D.CornerThickeningChart
