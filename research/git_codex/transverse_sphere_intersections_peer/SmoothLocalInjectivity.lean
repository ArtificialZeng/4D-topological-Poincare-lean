import ActualFramedBandTransport
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.DiscreteSubset

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.TransverseSphereIntersections

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- True local injectivity from the actual derivative and genuine C∞ IFT.
The only boundaryless model is the SOURCE (eventually the actual S2×S2),
not the ambient four-dimensional level with physical boundary. -/
theorem locally_injective_of_actual_derivative
    (f : M→F) (x : M) (hf : ContMDiffAt I 𝓘(ℝ,F) ∞ f x)
    (hD : (mfderiv I 𝓘(ℝ,F) f x).IsInvertible) :
    ∃V : Set M, V∈𝓝 x ∧ InjOn f V := by
  let ψ := f ∘ (extChartAt I x).symm
  have hcoord : ContDiffAt ℝ ∞ ψ (extChartAt I x x) := by
    have h := (contMDiffAt_iff_source.mp hf)
    rw [ModelWithCorners.range_eq_univ] at h
    exact (contMDiffWithinAt_univ.mp h).contDiffAt
  have hinv : (fderiv ℝ ψ (extChartAt I x x)).IsInvertible := by
    let S := tangentSpaceCastModel I x
    let T := NormedSpace.fromTangentSpace (𝕜:=ℝ) (f x)
    have hr : (T.toContinuousLinearMap.comp
        ((mfderiv I 𝓘(ℝ,F) f x).comp S.symm.toContinuousLinearMap)).IsInvertible :=
      (ContinuousLinearMap.isInvertible_equiv (f:=T)).comp
        (hD.comp (ContinuousLinearMap.isInvertible_equiv (f:=S.symm)))
    have hd : T.toContinuousLinearMap.comp
        ((mfderiv I 𝓘(ℝ,F) f x).comp S.symm.toContinuousLinearMap)=
        fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ,F) x f) (range I) (extChartAt I x x) := by
      rw [(hf.mdifferentiableAt (by simp)).mfderiv]
      ext v
      rfl
    rw [hd] at hr
    simpa only [ψ,ModelWithCorners.range_eq_univ,fderivWithin_univ,writtenInExtChartAt,
      Function.comp_assoc,mfld_simps] using hr
  obtain ⟨A,hA⟩ := hinv
  have hderiv : HasFDerivAt ψ (A : E→L[ℝ] F) (extChartAt I x x) := by
    rw [hA]
    exact (hcoord.differentiableAt (by simp)).hasFDerivAt
  let J := hcoord.toOpenPartialHomeomorph ψ hderiv (by simp)
  have hxJ : extChartAt I x x∈J.source := hcoord.mem_toOpenPartialHomeomorph_source hderiv (by simp)
  have hsource : ∀ᶠy in 𝓝 x,y∈(extChartAt I x).source := extChartAt_source_mem_nhds (I:=I) x
  have htarget : ∀ᶠy in 𝓝 x,extChartAt I x y∈J.source :=
    (continuousAt_extChartAt x).eventually (J.open_source.mem_nhds hxJ)
  have hn := hsource.and htarget
  refine ⟨{y | y∈(extChartAt I x).source ∧ extChartAt I x y∈J.source},hn,?_⟩
  intro y hy z hz hyz
  apply (extChartAt I x).injOn hy.1 hz.1
  apply J.injOn hy.2 hz.2
  change f ((extChartAt I x).symm (extChartAt I x y))=
    f ((extChartAt I x).symm (extChartAt I x z))
  rw [(extChartAt I x).left_inv hy.1,(extChartAt I x).left_inv hz.1,hyz]

end Poincare4D.TransverseSphereIntersections
