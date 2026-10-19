import NativeInteriorPair

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeInteriorPair
open DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ProperMorseHandleAttachment ProperMorseSlabCrossing ProperJointHandles
open CommonEndCutProducer ProperCobordism AllStrataCommonCut HCCommonEndCutContract
open ActualJointRoundingContract ActualCompactCollarScaleContract EndRoundingSameCut
open ActualBoundedEndPair EndLocalRounding ActualEndRoundingPatch ActualInteriorMorseCorrection
open BoundedModelEndPair CompactLowerNormalExtension

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

theorem nativeInteriorRegion_in_nativeInterior
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (x : CappedCylinder (U:Set P)) (hx : x∈nativeInteriorRegion A p) :
    ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint x := by
  obtain ⟨y,rfl⟩ := hx
  have hs : y.1∈(F.interior.D p.val).χ.source := by
    rw [←(A.sameI p).1]
    exact interiorBall_source A p y
  change ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint ((A.DI p).χ y.1)
  rw [(A.sameI p).1]
  exact F.interior.interior p.val _ ((F.interior.D p.val).χ.map_source hs)

/-- The entire original cell is STRICTLY inside the physical R₂ region.
The estimate is inherited from the actual support-collar producer and does
not impose a new size assumption on the original cell. -/
theorem whole_original_interior_cell_subset_interiorRegion
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    range (A.cut.cellMap (.inl p))⊆interior (nativeInteriorRegion A p) := by
  rintro x ⟨z,rfl⟩
  let d := interiorCut A p
  let q := A.qI p
  let S := (selectedScales A).interior p
  let w : MorseModel 5×ℝ :=
    (modelHandleMap (F.interior.hk p.val) d.E d.R (parameters d (z,0)).1,
      d.e*((parameters d (z,0)).2:ℝ)/2)
  have hw : w∈rectangularCap (F.interior.hk p.val) d.δ (d.R*d.s) (d.e*d.s/2) := by
    rw [←range_original_parameters (F.interior.hk p.val) d (interiorCut_radius_pos A p)]
    exact ⟨(z,0),rfl⟩
  have hs := source_cap_size_lt (F.interior.hk p.val) d.δ
    (actualConfig (F.interior.hk p.val) d (interiorCut_radius_pos A p) q S)
      S.depth S.depth_pos ⟨w,hw⟩
  have hb := actualConfig_support_lt (F.interior.hk p.val) d (interiorCut_radius_pos A p)
    q S (interiorCut_epsilon A p)
  have hm : supportQuadraticBound d.δ
      (actualConfig (F.interior.hk p.val) d (interiorCut_radius_pos A p) q S) S.depth≤
    initialQuadraticBound d.δ
      (actualConfig (F.interior.hk p.val) d (interiorCut_radius_pos A p) q S) S.depth q.δ :=
    le_max_left _ _
  have ht : w.2=0 := by
    change d.e*((parameters d (z,0)).2:ℝ)/2=0
    rw [(parameters_zero_time_iff _ _).mpr rfl]
    simp
  have hsize : morseNorm 5 w.1^2<q.R₂^2 := by
    have h := hs.trans_le (hm.trans hb.le)
    simpa only [ht,mul_zero,add_zero] using h
  have hn : morseNorm 5 w.1<q.R₂ := by
    have hr : 0≤q.R₂ := q.R₀_nonneg.trans (q.R₀_R₁.trans q.R₁_R₂).le
    have hy : 0≤morseNorm 5 w.1 := norm_nonneg _
    nlinarith
  rw [←nativeInteriorSource_original_cell A p z]
  exact nativeInteriorPoint_mem_interiorRegion A p w.1 hn

end Poincare4D.ActualNativeInteriorPair
