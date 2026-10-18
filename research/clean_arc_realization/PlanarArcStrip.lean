import Poincare4D.NormalGraphCoreFrame
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.MetricSpace.Thickening

/-! A whole-strip construction around any smooth embedded regular source arc.
This provides the source-side normalization inside an immersed auxiliary
surface. It does not assume a full-arc chart and does not claim the missing
four-dimensional normal thickening or endpoint marked pair comparison. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CleanArcRealization
open Set Metric Topology KinkyPlumbing
open scoped ContDiff Manifold

abbrev Plane := ℂ

def strip (α : ℝ → Plane) (p : Plane) : Plane :=
  α p.re+(p.im : Plane)*Complex.I*deriv α p.re

theorem strip_axis (α : ℝ → Plane) (t : ℝ) : strip α (t : Plane) = α t := by
  simp [strip]

theorem contDiff_strip {α : ℝ → Plane} (hα : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (strip α) := by
  have hd : ContDiff ℝ ∞ (deriv α) := (contDiff_infty_iff_deriv.mp hα).2
  exact (hα.comp Complex.reCLM.contDiff).add
    ((((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const)).mul
      (hd.comp Complex.reCLM.contDiff))

def stripDerivative (α : ℝ → Plane) (t : ℝ) : Plane →L[ℝ] Plane :=
  NormalSectionLocalIndices.complexMul (deriv α t)

theorem hasFDerivAt_strip_axis {α : ℝ → Plane} (hα : ContDiff ℝ ∞ α) (t : ℝ) :
    HasFDerivAt (strip α) (stripDerivative α t) (t : Plane) := by
  have hd : ContDiff ℝ ∞ (deriv α) := (contDiff_infty_iff_deriv.mp hα).2
  have hr := Complex.reCLM.hasFDerivAt (x := (t : Plane))
  have hi := Complex.imCLM.hasFDerivAt (x := (t : Plane))
  have ha := ((hα.differentiable (by simp) t).hasFDerivAt.comp (t : Plane) hr)
  have hda := ((hd.differentiable (by simp) t).hasFDerivAt.comp (t : Plane) hr)
  have hn := ((Complex.ofRealCLM.hasFDerivAt.comp (t : Plane) hi).mul_const Complex.I).mul hda
  convert ha.add hn using 1
  · rfl
  · ext u
    simp [stripDerivative,NormalSectionLocalIndices.complexMul]
    apply Complex.ext <;> simp <;> ring

theorem stripDerivative_injective {α : ℝ → Plane} {t : ℝ} (ht : deriv α t ≠ 0) :
    Function.Injective (stripDerivative α t) := by
  intro u v h
  exact mul_left_cancel₀ ht h

def stripEquiv {α : ℝ → Plane} {t : ℝ} (ht : deriv α t ≠ 0) : Plane ≃L[ℝ] Plane :=
  (LinearEquiv.ofInjectiveEndo (stripDerivative α t).toLinearMap
    (stripDerivative_injective ht)).toContinuousLinearEquiv

theorem isLocalDiffeomorphAt_strip_axis {α : ℝ → Plane} (hα : ContDiff ℝ ∞ α)
    {t : ℝ} (ht : deriv α t ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ (strip α) (t : Plane) := by
  exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    (strip α) (contDiff_strip hα).contMDiff.contMDiffOn isOpen_univ (t : Plane) (mem_univ _)
    (stripEquiv ht) (hasFDerivAt_strip_axis hα t).hasMFDerivAt

/-- No neighborhood parametrization is supplied as input: the actual strip
map, its invertible derivative and compact injectivity construct one. -/
theorem exists_whole_arc_strip {α : ℝ → Plane} (hα : ContDiff ℝ ∞ α)
    (hinj : InjOn α (Icc (0 : ℝ) 1))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, deriv α t ≠ 0) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞,
      ∃ ε : ℝ, 0 < ε ∧ (∀ t : ℝ, D (t : Plane) = α t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, |u|≤ε → (⟨t,u⟩ : Plane) ∈ D.source) ∧
      (D : Plane → Plane) = strip α := by
  let K : Set Plane := Complex.ofReal '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hne : K.Nonempty := ⟨0,0,by norm_num,rfl⟩
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ (strip α) K := by
    rintro ⟨p,⟨t,ht,rfl⟩⟩
    exact isLocalDiffeomorphAt_strip_axis hα (hreg t ht)
  have hKi : InjOn (strip α) K := by
    rintro p ⟨t,ht,rfl⟩ q ⟨s,hs,rfl⟩ he
    rw [strip_axis,strip_axis] at he
    exact congrArg Complex.ofReal (hinj ht hs he)
  obtain ⟨D,hKD,hD⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hloc hK hne hKi
  obtain ⟨ε,hε,he⟩ := hK.exists_cthickening_subset_open D.open_source hKD
  refine ⟨D,ε,hε,?_,?_,hD⟩
  · intro t
    rw [hD,strip_axis]
  · intro t ht u hu
    apply he
    apply Metric.mem_cthickening_of_dist_le (⟨t,u⟩ : Plane) (t : Plane) ε K ⟨t,ht,rfl⟩
    have hh : (⟨t,u⟩ : Plane)-(t : Plane) = (u : Plane)*Complex.I := by
      apply Complex.ext <;> simp
    rw [dist_eq_norm,hh,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
    exact hu

end Poincare4D.CleanArcRealization
