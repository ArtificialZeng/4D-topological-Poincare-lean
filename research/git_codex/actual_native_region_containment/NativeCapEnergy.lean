import NativeRegionContainment

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualNativeRegionContainment
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open NativeCriticalAttachment CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualNativeJointEndPair ActualEndRoundingPatch EndLocalRounding
open ActualThreeStratumJointPatch ActualCompactCollarScaleContract
open EndRoundingSameCut PositiveConeCompactCollar CompactLowerNormalExtension BoundedModelEndPair

/-- Strict energy bound for the entire ORIGINAL attached cap. The previously
proved closed-region membership is strengthened exactly at the seam needed
by actual closed pasting, without shrinking or replacing the cell. -/
theorem cut_parameter_energy_lt {n k : ℕ} (hk : k≤n)
    {center η : ℝ} {H X : Type*} [TopologicalSpace H] [TopologicalSpace X]
    [ChartedSpace H X] {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}
    {chart : MorseChart n k hk center I f}
    (d : CutData) (hR : 0<d.R) (q : RoundingData chart η)
    (S : CollarScaleData q.ε q.r q.R₂ (sourceEnergy d)) (heq : d.δ=q.ε)
    (x : Cell k (n-k)) :
    morseNorm n (modelHandleMap hk d.E d.R (parameters d x).1)^2 +
      2*(d.e*((parameters d x).2:ℝ)/2) < q.R₂^2 := by
  let w : MorseModel n×ℝ :=
    (modelHandleMap hk d.E d.R (parameters d x).1,d.e*((parameters d x).2:ℝ)/2)
  have hw : w∈rectangularCap hk d.δ (d.R*d.s) (d.e*d.s/2) := by
    rw [←range_original_parameters hk d hR]
    exact ⟨x,rfl⟩
  have hs := source_cap_size_lt hk d.δ (actualConfig hk d hR q S) S.depth S.depth_pos ⟨w,hw⟩
  have hm : supportQuadraticBound d.δ (actualConfig hk d hR q S) S.depth ≤
      initialQuadraticBound d.δ (actualConfig hk d hR q S) S.depth q.δ := le_max_left _ _
  exact hs.trans_le hm |>.trans (actualConfig_support_lt hk d hR q S heq)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

theorem bottom_original_cap_strict_nativeRegion
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (x : Cell (F.bottom.k p.val) (4-F.bottom.k p.val)) :
    ∃ z : endRegion 4 (A.qB p).R₂,
      nativeBottomPoint A p z = bottomHalf U (closedHandle (F.bottom.D p.val))
        (F.bottom.e p.val) (parameters (bottomCut A p) x) ∧
      morseNorm 4 z.val.1^2+2*z.val.2 < (A.qB p).R₂^2 := by
  let w := bottomCellPhysical A p x
  let z : endRegion 4 (A.qB p).R₂ := ⟨w.1.1,w.2⟩
  refine ⟨z,nativeBottomSource_original_cell A p x,?_⟩
  exact cut_parameter_energy_lt (F.bottom.hk p.val) (bottomCut A p)
    (bottomCut_radius_pos A p) (A.qB p) ((selectedScales A).bottom p) (bottomCut_epsilon A p) x

theorem top_original_cap_strict_nativeRegion
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (x : Cell (F.top.k p.val) (4-F.top.k p.val)) :
    ∃ z : endRegion 4 (A.qT p).R₂,
      nativeTopPoint A p z = topHalf U (closedHandle (F.top.D p.val))
        (F.top.e p.val) (parameters (topCut A p) x) ∧
      morseNorm 4 z.val.1^2+2*z.val.2 < (A.qT p).R₂^2 := by
  let w := topCellPhysical A p x
  let z : endRegion 4 (A.qT p).R₂ := ⟨w.1.1,w.2⟩
  refine ⟨z,nativeTopSource_original_cell A p x,?_⟩
  exact cut_parameter_energy_lt (F.top.hk p.val) (topCut A p)
    (topCut_radius_pos A p) (A.qT p) ((selectedScales A).top p) (topCut_epsilon A p) x

end Poincare4D.ActualNativeRegionContainment
#print axioms Poincare4D.ActualNativeRegionContainment.cut_parameter_energy_lt
#print axioms Poincare4D.ActualNativeRegionContainment.bottom_original_cap_strict_nativeRegion
#print axioms Poincare4D.ActualNativeRegionContainment.top_original_cap_strict_nativeRegion
