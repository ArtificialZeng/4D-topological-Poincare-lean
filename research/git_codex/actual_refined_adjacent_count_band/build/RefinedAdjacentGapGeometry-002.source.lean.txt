import RefinedAdjacentCountBandTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRefinedAdjacentCountBand

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualJointRoundingContract HCAllStrataCriticalValueContract NativeComparisonTransport
open RegularLevelSmoothTransport ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open CountableMorseSupplier RegularMorseSphereLevels RegularChartFamilyRefinement
open FiniteCommonCriticalAttachments ActualModelZeroCocoreAxis
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Equality reindexing does not change the old physical radius. -/
theorem castTwo_radius {k : ℕ} {hk : k≤5} {c : ℝ}
    (D : MorseChart 5 k hk c fiveModel g) (h : k=2) :
    handleRadius (indexTwoChart D h)=handleRadius D := by
  subst k
  rfl

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Equality reindexing does not change the old attaching height. -/
theorem castThree_height {k : ℕ} {hk : k≤5} {c : ℝ}
    (D : MorseChart 5 k hk c fiveModel g) (h : k=3) :
    handleHeight (indexThreeChart D h)=handleHeight D := by
  subst k
  rfl

omit [T2Space P] in
/-- The actual global punctured gap cannot contain a different original
interior critical value. The width bound is proved, not assumed. -/
theorem selected_gap_le_other (D : OriginalMorseData U g f₀ f₁)
    (F : JointFamily U g f₀ f₁ u v N)
    (p q : {x : CappedCylinder (U : Set P) |
      g x∈Icc u v ∧ IsCriticalPointAt nativeModel g x})
    (hne : g q.val ≠ g p.val) :
    (selectedSphereChart D F p).δ ≤ |g q.val-g p.val| := by
  by_contra h
  have hlt : |g q.val-g p.val| < (selectedSphereChart D F p).δ := lt_of_not_ge h
  have hregular := (selectedSphereChart D F p).regular (g q.val) hlt hne
  exact hregular.1 q.val rfl q.property.2

/-- The current actual small upper sphere lies strictly below the OLD native
index-two sphere, internally from the actual model-axis and original boundI. -/
theorem actual_small_level_lt_old
    (F : JointFamily U g f₀ f₁ u v N) {c ρ : ℝ}
    (A : JointRoundings F c ρ) (hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    c+A.b/4 < g p.val.val+(handleRadius (indexTwoChart (F.interior.D p.val) h₂))^2/2 := by
  obtain ⟨_γ,hradius,_hpoint,_hzero,_hstart,_hend,_hvalue⟩ :=
    actual_model_zero_cocore_axis P U g f₀ f₁ u v N F c ρ A hg p h₂
  have hr := (hradius (0 : unitInterval)).2.2.1
  have hrOld : Real.sqrt (2*(A.qI p).ε) < handleRadius (F.interior.D p.val) :=
    hr.trans ((A.qI p).R₀_R₁.trans ((A.qI p).R₁_R₂.trans (A.boundI p).1))
  have hsqrt : (Real.sqrt (2*(A.qI p).ε))^2=2*(A.qI p).ε :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (A.qI p).ε_pos.le)
  have hOldPos : 0 < handleRadius (F.interior.D p.val) :=
    lt_of_le_of_lt (Real.sqrt_nonneg _) hrOld
  have hp : 0 < (handleRadius (F.interior.D p.val)-Real.sqrt (2*(A.qI p).ε))*
      (handleRadius (F.interior.D p.val)+Real.sqrt (2*(A.qI p).ε)) :=
    mul_pos (sub_pos.mpr hrOld)
      (add_pos_of_pos_of_nonneg hOldPos (Real.sqrt_nonneg _))
  rw [castTwo_radius]
  have hε := (A.ratiosI p).1
  nlinarith [p.property]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The OLD index-three attaching sphere is strictly below the actual source
three lower cut; no membership or successful inequality is input. -/
theorem actual_old_three_lt_cut
    (F : JointFamily U g f₀ f₁ u v N) {c ρ : ℝ}
    (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3) :
    g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃) < c-A.cut.δ := by
  rw [castThree_height]
  have hε := (A.ratiosI p).1
  have hb := (A.boundI p).2
  have hpos := (A.qI p).ε_pos
  linarith [p.property,A.cut_eq]

#print axioms castTwo_radius
#print axioms castThree_height
#print axioms selected_gap_le_other
#print axioms actual_small_level_lt_old
#print axioms actual_old_three_lt_cut

end Poincare4D.ActualRefinedAdjacentCountBand
