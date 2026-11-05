import ModelZeroCocoreAxisGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualModelZeroCocoreAxis

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ControlledAllStrataAttachment ActualOriginalSelectedCellCollapse
open ActualNativeInteriorPair ActualBoundedEndPair EndRoundingSameCut
open ActualOriginalUpperLevelNormalProduct ActualInitialCocoreAxis ActualOriginalHandleBoundary
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

/-- The full explicit physical axis lies on the actual normalized moving zero
family at every parameter; the cached original chart formula is reused. -/
theorem modelZeroCocoreCurve_zero (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (sz : unitInterval×CoreSphere) :
    normalizedFamily A (modelZeroCocoreCurve A p h₂ sz,(sz.1:ℝ))=0 := by
  change normalizedFamily A ((F.interior.D p.val).χ (axisModelPoint A p h₂ sz),(sz.1:ℝ))=0
  rw [←(A.sameI p).1]
  rw [ActualFreeFaceLevelIsotopy.normalizedFamily_chart_formula A p
    (axisModelPoint A p h₂ sz)
    ((axisModelPoint_norm_lt_R0 A p h₂ sz).trans (A.qI p).R₀_R₁) (sz.1:ℝ)]
  rw [modelSublevelFamily,
    modelRoundedFunction_eq_attached_of_norm_le (F.interior.hk p.val) (g p.val.val)
      (A.qI p).ε (A.qI p).r (A.qI p).δ (A.qI p).R₀ (A.qI p).R₁
      (A.qI p).R₀_R₁ (A.qI p).R₀_nonneg (axisModelPoint_norm_lt_R0 A p h₂ sz).le]
  have hr := (actual_axis_radius_bounds A p sz.1).1
  simp only [modelAttachedFunction,morseNormalForm_split,axisModelPoint,
    negPart_recombine,posPart_recombine,norm_zero,zero_pow (by decide : 2≠0),
    smoothCap_axis (A.qI p).ε (A.qI p).r (A.qI p).δ
      (A.qI p).ε_pos (A.qI p).δ_pos (A.qI p).δ_lt,
    norm_smul,Real.norm_eq_abs,abs_of_pos hr,positiveDirection_norm,mul_one]
  simp only [actual_axis_radius_square]
  ring

variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]

/-- All old geometry is constructed internally: continuous whole axis, exact
Hzero, physical old PA start and same-angle small original positive endpoint. -/
theorem modelZeroCocoreAxisProperty_holds
    (A : JointRoundings F c ρ) (hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    modelZeroCocoreAxisProperty F A hg p h₂ := by
  refine ⟨modelZeroCocoreCurve A p h₂,?_,?_,?_,?_,?_,?_⟩
  · intro s
    exact actual_axis_radius_bounds A p s
  · intro sz
    rfl
  · intro sz
    exact modelZeroCocoreCurve_zero A p h₂ sz
  · intro z
    have h := actual_initial_cocore_axis P U g f₀ f₁ u v N F c ρ A hg p h₂
      (closedPositiveSphere z)
    change (F.interior.D p.val).χ
      (recombine (F.interior.hk p.val) 0
        (axisRadius (A.qI p).ε (A.qI p).r 0 • positiveDirection F p h₂ z))=_
    rw [actual_axis_radius_zero]
    exact h.1.symm
  · intro z
    change (F.interior.D p.val).χ
      (recombine (F.interior.hk p.val) 0
        (axisRadius (A.qI p).ε (A.qI p).r 1 • positiveDirection F p h₂ z))=_
    rw [actual_axis_radius_one]
    rfl
  · intro z
    have h := modelZeroCocoreCurve_zero A p h₂ (1,z)
    change normalizedFamily A (modelZeroCocoreCurve A p h₂ (1,z),(1:ℝ))=0 at h
    rw [normalizedFamily_one] at h
    linarith

theorem modelZeroCocoreAxisTarget_holds : modelZeroCocoreAxisTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F c ρ A hg p h₂
  exact modelZeroCocoreAxisProperty_holds A hg p h₂

end Poincare4D.ActualModelZeroCocoreAxis
