import NativeGlobalRelative

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeInteriorPair
open DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleCharts
open NativeCriticalAttachment ProperMorseHandleAttachment ProperMorseSlabCrossing ProperJointHandles
open CommonEndCutProducer ProperCobordism AllStrataCommonCut HCCommonEndCutContract
open ActualJointRoundingContract ActualCompactCollarScaleContract EndRoundingSameCut
open ActualBoundedEndPair EndLocalRounding ActualEndRoundingPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

abbrev interiorCut (p : InteriorAt (g:=g) (u:=u) (v:=v) c) : CutData := A.cut.d (.inl p)

theorem interiorCut_radius_pos (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    0<(interiorCut A p).R := by
  rw [interiorCut,A.cut.R_eq]
  exact handleRadius_positive (F.interior.D p.val)

theorem interiorCut_epsilon (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    (interiorCut A p).δ=(A.qI p).ε :=
  (A.cut.δ_eq _).trans (A.cut_eq.trans (A.ratiosI p).1.symm)

/-- The actual dimension-five comparison, restricted to the artificial zero
face.  The artificial coordinate is discarded only after its invariance has
been proved by the existing bounded comparison. -/
def interiorPhysicalFaceHomeomorph (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    {z : {x : cutSource (F.interior.hk p.val) c (interiorCut A p) //
      x.1∈endRegion 5 (A.qI p).R₂} // z.1.1.2=0} ≃ₜ
    {z : {x : initialCone (F.interior.hk p.val) c (A.qI p).ε (A.qI p).r
      (A.qI p).δ (A.qI p).R₀ (A.qI p).R₁ // x.1∈endRegion 5 (A.qI p).R₂} // z.1.1.2=0} :=
  (actualCutPhysicalHomeomorph (F.interior.hk p.val) c (interiorCut A p)
    (interiorCut_radius_pos A p) (A.qI p) ((selectedScales A).interior p)
    (interiorCut_epsilon A p)).subtype fun z =>
      (actualCutHomeomorph_end_iff (F.interior.hk p.val) c (interiorCut A p)
        (interiorCut_radius_pos A p) (A.qI p) ((selectedScales A).interior p)
        (interiorCut_epsilon A p) z.1).symm

theorem interiorPhysicalFace_outer_fixed (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (z : {x : {y : cutSource (F.interior.hk p.val) c (interiorCut A p) //
      y.1∈endRegion 5 (A.qI p).R₂} // x.1.1.2=0})
    (hz : (A.qI p).R₂^2≤morseNorm 5 z.1.1.1.1^2) :
    (interiorPhysicalFaceHomeomorph A p z).1.1.1=z.1.1.1 := by
  apply actualCutHomeomorph_outer_fixed (F.interior.hk p.val) c (interiorCut A p)
    (interiorCut_radius_pos A p) (A.qI p) ((selectedScales A).interior p)
    (interiorCut_epsilon A p) z.1.1
  simpa only [z.2,mul_zero,add_zero] using hz

end Poincare4D.ActualNativeInteriorPair
