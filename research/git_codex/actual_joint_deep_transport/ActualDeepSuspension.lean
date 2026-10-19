import ActualCorrectionHeightBound
import RelativeGeneralSuspension
import ActualSpatialFamilyField
import GeneralSublevelTransport

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualJointDeepTransport
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch HCAllStrataCriticalValueContract
open ActualJointGlobalRegularFamily ActualGlobalSpatialFamilyField
open ActualUnconditionalSpatialFamilyField NativeComparisonTransport NativeJointSuspension
open NativeSuspensionFlow
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The actual normalized thin strip lies strictly above the original deep
cut g=c-b, with a quantitative gap from the actual b/40 rounding error. -/
theorem normalized_strip_above_deep (A : JointRoundings F c η)
    (z : CappedCylinder (U : Set P)×ℝ)
    (hz : |normalizedFamily A z| ≤ 2*(A.b/200) ∧ z.2∈Icc (0:ℝ) 1) :
    c-A.b < g z.1 := by
  have h := normalizedFamily_le_baseline A z.1 z.2 hz.2
  have hl := (abs_le.mp hz.1).1
  have hb := A.positive
  linarith

/-- Real relative suspension on the SAME A. The cutoff is actually chosen
inside the open original-baseline region, not inferred from K-membership. -/
theorem exists_actual_deep_suspension (A : JointRoundings F c η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ a : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x≤a})
    (hH : ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (normalizedFamily A))
    (hK : IsCompact {z : CappedCylinder (U : Set P)×ℝ |
      |normalizedFamily A z| ≤ 2*(A.b/200) ∧ z.2∈Icc (0:ℝ) 1})
    (V : SpatialFamilyField U (normalizedFamily A)
      {z | |normalizedFamily A z| ≤ 2*(A.b/200) ∧ z.2∈Icc (0:ℝ) 1}) :
    ∃ S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200),
      (∀ x, g x≤c-A.b → x∉S.active) ∧
      (∀ x, g x≤c-A.b → S.endpointHomeomorph x=x ∧ S.endpointHomeomorph.symm x=x) := by
  let : SigmaCompactSpace (CappedCylinder (U : Set P)) :=
    sigmaCompactSpace_of_compact_sublevels hsub
  let O : Set (CappedCylinder (U : Set P)×ℝ) := {z | c-A.b < g z.1}
  have hO : IsOpen O := isOpen_lt continuous_const (hg.continuous.comp continuous_fst)
  obtain ⟨S,hS⟩ := exists_general_comparison_suspension_in_open U (normalizedFamily A) hH
    (A.b/200) (div_pos A.positive (by norm_num)) hK V O hO
    (fun z hz => normalized_strip_above_deep A z hz)
  have hactive (x : CappedCylinder (U : Set P)) (hx : g x≤c-A.b) : x∉S.active := by
    rw [S.active_eq]
    rintro ⟨z,hz,hzx⟩
    have h := hS hz
    change c-A.b < g z.1 at h
    rw [hzx] at h
    exact (not_lt_of_ge hx) h
  refine ⟨S,hactive,?_⟩
  intro x hx
  exact ⟨S.dynamics.spatial_stationary_outside x (hactive x hx) 0 1,
    S.dynamics.spatial_stationary_outside x (hactive x hx) 1 (-1)⟩

end Poincare4D.ActualJointDeepTransport
