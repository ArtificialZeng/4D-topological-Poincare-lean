import H3CornerSourceRaw

noncomputable section
open Set Function Metric Topology
open scoped Manifold ContDiff
open Poincare4D.Section10Skeleton (Sphere2)

namespace Poincare4D.H3.OriginalCorner

abbrev Four := ℂ × ℂ
abbrev IFour := 𝓘(ℝ, Four)

section Level
variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 4) S]

abbrev LevelChart := PartialDiffeomorph (𝓡∂ 4) IFour S Four ∞

/-- Inputs on the specified interior chart of the given level, expressed
on the very same two sheet reads. The open domains specify smooth germs. -/
structure SheetGerms (d a : ℂ → S) (x y : ℂ) (q : S) where
  chart : LevelChart (S := S)
  center_mem : q ∈ chart.source
  interior_point : (𝓡∂ 4).IsInteriorPoint q
  descDomain : Set ℂ
  ascDomain : Set ℂ
  desc_open : IsOpen descDomain
  asc_open : IsOpen ascDomain
  desc_mem : x ∈ descDomain
  asc_mem : y ∈ ascDomain
  desc_smooth : ContDiffOn ℝ ∞ (chart ∘ d) descDomain
  asc_smooth : ContDiffOn ℝ ∞ (chart ∘ a) ascDomain
  complementary : ((fderiv ℝ (chart ∘ d) x).coprod
    (fderiv ℝ (chart ∘ a) y)).IsInvertible

def branchSum (d a : ℂ → Four) (center : Four) (z : Four) : Four :=
  d z.1 + a z.2 - center

def outwardPlane (z : ℝ × ℝ) : Four := (z.1, z.2)

def quadrant (r : ℝ) : Set (ℝ × ℝ) := Ico 0 r ×ˢ Ico 0 r

def unused : Four →L[ℝ] (ℝ × ℝ) :=
  (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

/-- Normal quotient coordinates in the actual interior level chart. -/
def normalCoordinates (L : Four ≃L[ℝ] Four) : Four →L[ℝ] (ℝ × ℝ) :=
  unused.comp L.symm.toContinuousLinearMap

structure CornerChart (e : LevelChart (S := S)) (d a : ℂ → S) (q : S) where
  branch : PartialDiffeomorph IFour IFour Four Four ∞
  derivative : Four ≃L[ℝ] Four
  derivative_eq : HasFDerivAt (branchSum (e ∘ d) (e ∘ a) (e q))
    derivative.toContinuousLinearMap 0
  inverse_derivative : HasFDerivAt branch.symm derivative.symm.toContinuousLinearMap (e q)
  branch_formula : ∀ z, branch z = branchSum (e ∘ d) (e ∘ a) (e q) z
  chart : PartialDiffeomorph IFour (𝓡∂ 4) Four S ∞
  chart_eq : chart = branch.trans e.symm
  center : chart 0 = q
  radius : ℝ
  radius_pos : 0 < radius
  square_mem : ∀ z ∈ ball (0 : ℂ) radius, ∀ w ∈ ball (0 : ℂ) radius,
    (z, w) ∈ chart.source
  desc_axis : ∀ z ∈ ball (0 : ℂ) radius, chart (z, 0) = d z
  asc_axis : ∀ w ∈ ball (0 : ℂ) radius, chart (0, w) = a w
  quadrant_smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) ∞
    (chart ∘ outwardPlane) (quadrant radius)
  quadrant_inj : InjOn (chart ∘ outwardPlane) (quadrant radius)
  normal_derivative : HasFDerivAt (unused ∘ branch.symm)
    (normalCoordinates derivative) (e q)
  normal_kernel : ∀ z, normalCoordinates derivative z = 0 ↔
    ∃ s t : ℝ, z = derivative (outwardPlane (s, t))
  normal_desc : normalCoordinates derivative (fderiv ℝ (e ∘ d) 0 Complex.I) = (1, 0)
  normal_asc : normalCoordinates derivative (fderiv ℝ (e ∘ a) 0 Complex.I) = (0, 1)

end Level
end Poincare4D.H3.OriginalCorner
