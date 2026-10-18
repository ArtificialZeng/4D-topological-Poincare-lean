import VolumeComplement

/-! An actual four-dimensional neighborhood of a smooth embedded arc in an
immersed surface in real four-space. Neither a transverse frame nor a whole
arc chart is input: the first normal direction is constructed by the
three-dimensional tangent sweep, and the second by determinants. Endpoint
sheet matching is a further relative problem and is not asserted here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CleanArcRealization
open Set Metric Topology
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def normalField (δ : Plane → FourSpace) (α : ℝ → Plane) (v : FourSpace) (t : ℝ) : FourSpace :=
  volumeComplement (tangentColumns (fderiv ℝ δ (α t)) v)

def thickening (δ : Plane → FourSpace) (α : ℝ → Plane) (v : FourSpace)
    (p : FourSpace) : FourSpace :=
  δ (strip α p.1) + p.2.re • v + p.2.im • normalField δ α v p.1.re

theorem thickening_axis (δ : Plane → FourSpace) (α : ℝ → Plane) (v : FourSpace) (t : ℝ) :
    thickening δ α v ((t : Plane),0) = δ (α t) := by
  simp [thickening,strip_axis]

theorem contDiff_normalField {δ : Plane → FourSpace} {α : ℝ → Plane}
    (hδ : ContDiff ℝ ∞ δ) (hα : ContDiff ℝ ∞ α) (v : FourSpace) :
    ContDiff ℝ ∞ (normalField δ α v) := by
  apply contDiff_volumeComplement
  intro i
  fin_cases i
  · exact contDiff_const
  · exact ((hδ.fderiv_right (by simp)).comp hα).clm_apply contDiff_const
  · exact ((hδ.fderiv_right (by simp)).comp hα).clm_apply contDiff_const

theorem contDiff_thickening {δ : Plane → FourSpace} {α : ℝ → Plane}
    (hδ : ContDiff ℝ ∞ δ) (hα : ContDiff ℝ ∞ α) (v : FourSpace) :
    ContDiff ℝ ∞ (thickening δ α v) :=
  ((hδ.comp ((contDiff_strip hα).comp contDiff_fst)).add
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul contDiff_const)).add
      ((Complex.imCLM.contDiff.comp contDiff_snd).smul
        ((contDiff_normalField hδ hα v).comp (Complex.reCLM.contDiff.comp contDiff_fst)))

def thickeningDerivative (δ : Plane → FourSpace) (α : ℝ → Plane) (v : FourSpace)
    (t : ℝ) : FourSpace →L[ℝ] FourSpace :=
  ((fderiv ℝ δ (α t)).comp (stripDerivative α t)).comp (ContinuousLinearMap.fst ℝ Plane Plane) +
    ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ Plane Plane)).smulRight v) +
    ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ Plane Plane)).smulRight (normalField δ α v t))

theorem hasFDerivAt_thickening_axis {δ : Plane → FourSpace} {α : ℝ → Plane}
    (hδ : ContDiff ℝ ∞ δ) (hα : ContDiff ℝ ∞ α) (v : FourSpace) (t : ℝ) :
    HasFDerivAt (thickening δ α v) (thickeningDerivative δ α v t) ((t : Plane),0) := by
  have hfst := (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt (x := ((t : Plane),0))
  have hsnd := (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt (x := ((t : Plane),0))
  have hdelta : HasFDerivAt δ (fderiv ℝ δ (α t)) (strip α (t : Plane)) := by
    simpa only [strip_axis] using (hδ.differentiable (by simp) (α t)).hasFDerivAt
  have hbase := hdelta.comp ((t : Plane),0)
    ((hasFDerivAt_strip_axis hα t).comp ((t : Plane),0) hfst)
  have hre := Complex.reCLM.hasFDerivAt.comp ((t : Plane),0) hsnd
  have him := Complex.imCLM.hasFDerivAt.comp ((t : Plane),0) hsnd
  have hn := ((contDiff_normalField hδ hα v).differentiable (by simp) t).hasFDerivAt.comp
    ((t : Plane),0) (Complex.reCLM.hasFDerivAt.comp ((t : Plane),0) hfst)
  convert (hbase.add (hre.smul_const v)).add (him.smul hn) using 1
  · rfl
  · ext p <;> simp [thickeningDerivative,ContinuousLinearMap.comp_assoc]

theorem volumeCovector_tangent (A : Plane →L[ℝ] FourSpace) (v : FourSpace) (z : Plane) :
    volumeCovector (tangentColumns A v) (A z) = 0 := by
  have hz : z = z.re • (1 : Plane) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  rw [hz,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  have h1 := volumeCovector_column (tangentColumns A v) 1
  have h2 := volumeCovector_column (tangentColumns A v) 2
  simpa [tangentColumns] using congrArg₂ (fun a b : ℝ => z.re*a+z.im*b) h1 h2

theorem thickeningDerivative_injective {δ : Plane → FourSpace} {α : ℝ → Plane}
    {v : FourSpace} {t : ℝ} (hα : deriv α t ≠ 0)
    (hδ : Function.Injective (fderiv ℝ δ (α t)))
    (hv : v ∉ LinearMap.range (fderiv ℝ δ (α t)).toLinearMap) :
    Function.Injective (thickeningDerivative δ α v t) := by
  let A := fderiv ℝ δ (α t)
  let L := volumeCovector (tangentColumns A v)
  have hLI := tangentColumns_independent A hδ v hv
  have hLv : L v = 0 := volumeCovector_column (tangentColumns A v) 0
  have hLN : 0 < L (normalField δ α v t) := volumeCovector_complement_pos _ hLI
  apply (thickeningDerivative δ α v t).ker_eq_bot.mp
  apply LinearMap.ker_eq_bot.mpr
  intro p q hpq
  have h : thickeningDerivative δ α v t (p-q) = 0 := by simpa using congrArg (fun z => z-thickeningDerivative δ α v t q) hpq
  have key : ∀ u : FourSpace, thickeningDerivative δ α v t u = 0 → u = 0 := by
    intro u hu
    have he : A (stripDerivative α t u.1) + u.2.re • v + u.2.im • normalField δ α v t = 0 := hu
    have him : u.2.im = 0 := by
      have hh := congrArg L he
      have hLA : L (A (stripDerivative α t u.1)) = 0 := volumeCovector_tangent A v _
      simp only [map_add,map_smul,map_zero,smul_eq_mul] at hh
      rw [hLA,hLv] at hh
      have hee : u.2.im * L (normalField δ α v t) = 0 := by simpa using hh
      exact (mul_eq_zero.mp hee).resolve_right (ne_of_gt hLN)
    have hbase : A (stripDerivative α t u.1) + u.2.re • v = 0 := by simpa [him] using he
    have hre : u.2.re = 0 := by
      by_contra hn
      apply hv
      refine ⟨(-u.2.re)⁻¹ • stripDerivative α t u.1,?_⟩
      change A ((-u.2.re)⁻¹ • stripDerivative α t u.1) = v
      rw [map_smul]
      have heq : A (stripDerivative α t u.1) = -u.2.re • v := by
        simpa only [neg_smul] using eq_neg_of_add_eq_zero_left hbase
      rw [heq,smul_smul,inv_mul_cancel₀ (neg_ne_zero.mpr hn),one_smul]
    have hz : u.2 = 0 := Complex.ext hre him
    have hfirst : u.1 = 0 := stripDerivative_injective hα (hδ (by simpa [hre] using hbase))
    exact Prod.ext hfirst hz
  exact sub_eq_zero.mp (key (p-q) h)

/-- The constructed map has a genuine invertible derivative at each regular
point of the arc. -/
theorem isLocalDiffeomorphAt_thickening_axis {δ : Plane → FourSpace} {α : ℝ → Plane}
    (hδ : ContDiff ℝ ∞ δ) (hα : ContDiff ℝ ∞ α) {v : FourSpace} {t : ℝ}
    (hαt : deriv α t ≠ 0) (hδt : Function.Injective (fderiv ℝ δ (α t)))
    (hv : v ∉ LinearMap.range (fderiv ℝ δ (α t)).toLinearMap) :
    IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞
      (thickening δ α v) ((t : Plane),0) := by
  let E := (LinearEquiv.ofInjectiveEndo (thickeningDerivative δ α v t).toLinearMap
    (thickeningDerivative_injective hαt hδt hv)).toContinuousLinearEquiv
  exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    (thickening δ α v) (contDiff_thickening hδ hα v).contMDiff.contMDiffOn
    isOpen_univ ((t : Plane),0) (mem_univ _) E
      (hasFDerivAt_thickening_axis hδ hα v t).hasMFDerivAt

/-- A whole-arc ambient chart is constructed from the actual surface and
actual regular embedded arc. The same chart contains a uniform closed
three-dimensional normal box and retains the complete explicit formula.
This theorem makes no claim about other sheets meeting either endpoint. -/
theorem exists_whole_arc_thickening {δ : Plane → FourSpace} {α : ℝ → Plane}
    (hδ : ContDiff ℝ ∞ δ) (hα : ContDiff ℝ ∞ α)
    (hinj : InjOn (δ ∘ α) (Icc (0 : ℝ) 1))
    (hαreg : ∀ t ∈ Icc (0 : ℝ) 1, deriv α t ≠ 0)
    (hδreg : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (fderiv ℝ δ (α t))) :
    ∃ v : FourSpace, v ≠ 0 ∧
      ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
      ∃ ε : ℝ, 0 < ε ∧
      (D : FourSpace → FourSpace) = thickening δ α v ∧
      (∀ t : ℝ, D ((t : Plane),0) = δ (α t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, ∀ w : Plane,
        max |u| ‖w‖ ≤ ε → ((⟨t,u⟩ : Plane),w) ∈ D.source) := by
  obtain ⟨v,hv0,hv⟩ := exists_transverse_along_surface hδ hα
  let line : ℝ → FourSpace := fun t => ((t : Plane),0)
  let K : Set FourSpace := line '' Icc (0 : ℝ) 1
  have hline : Continuous line := Complex.continuous_ofReal.prodMk continuous_const
  have hK : IsCompact K := isCompact_Icc.image hline
  have hne : K.Nonempty := ⟨(0,0),0,by norm_num,rfl⟩
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ (thickening δ α v) K := by
    rintro ⟨p,⟨t,ht,rfl⟩⟩
    exact isLocalDiffeomorphAt_thickening_axis hδ hα (hαreg t ht) (hδreg t ht) (hv t)
  have hKi : InjOn (thickening δ α v) K := by
    rintro p ⟨t,ht,rfl⟩ q ⟨s,hs,rfl⟩ he
    simp only [line,thickening_axis] at he
    exact congrArg line (hinj ht hs he)
  obtain ⟨D,hKD,hD⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hloc hK hne hKi
  obtain ⟨ε,hε,he⟩ := hK.exists_cthickening_subset_open D.open_source hKD
  refine ⟨v,hv0,D,ε,hε,hD,?_,?_⟩
  · intro t
    rw [hD,thickening_axis]
  · intro t ht u w huw
    apply he
    apply Metric.mem_cthickening_of_dist_le ((⟨t,u⟩ : Plane),w) (line t) ε K ⟨t,ht,rfl⟩
    have hh : (⟨t,u⟩ : Plane)-(t : Plane) = (u : Plane)*Complex.I := by
      apply Complex.ext <;> simp
    simpa [line,dist_eq_norm,Prod.norm_def,hh,norm_mul,Complex.norm_real,Complex.norm_I,
      Real.norm_eq_abs] using huw

end Poincare4D.CleanArcRealization
