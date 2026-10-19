import ControlledGlobalDeepPair
import InteriorPairGeometry
import AllStrataBoundaryPreservation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ControlledAllStrataAttachment
open DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ProperMorseHandleAttachment ProperMorseSlabCrossing ProperJointHandles
open CommonEndCutProducer ProperCobordism AllStrataCommonCut HCCommonEndCutContract
open ActualJointRoundingContract ActualCompactCollarScaleContract EndRoundingSameCut
open ActualBoundedEndPair EndLocalRounding ActualEndRoundingPatch

open ActualNativeInteriorPair ControlledDeepPairScale

private def faceProjection {n : ℕ} (S : Set (MorseModel n×ℝ)) (R : ℝ)
    (z : {x : {y : S // y.1∈endRegion n R} // x.1.1.2=0}) : MorseModel n := z.1.1.1.1

private theorem isEmbedding_faceProjection {n : ℕ} (S : Set (MorseModel n×ℝ)) (R : ℝ) :
    IsEmbedding (faceProjection S R) := by
  apply (IsEmbedding.of_comp_iff (g:=fun y : MorseModel n => (y,(0:ℝ)))
    (isEmbedding_prodMkLeft (0:ℝ))).mp
  have he : (fun y : MorseModel n => (y,(0:ℝ))) ∘ faceProjection S R =
      (Subtype.val : S→MorseModel n×ℝ) ∘ Subtype.val ∘ Subtype.val := by
    funext z
    exact Prod.ext rfl z.2.symm
  rw [he]
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)

private def faceBall {n : ℕ} (S : Set (MorseModel n×ℝ)) (R : ℝ) (hR : 0≤R)
    (z : {x : {y : S // y.1∈endRegion n R} // x.1.1.2=0}) :
    {y : MorseModel n | morseNorm n y≤R} := by
  refine ⟨faceProjection S R z,?_⟩
  have hb := z.1.2.2
  change morseNorm n z.1.1.1.1≤R
  rw [z.2,mul_zero,add_zero] at hb
  nlinarith [show 0≤morseNorm n z.1.1.1.1 from norm_nonneg _]

private theorem isEmbedding_faceBall {n : ℕ} (S : Set (MorseModel n×ℝ)) (R : ℝ) (hR : 0≤R) :
    IsEmbedding (faceBall S R hR) :=
  (IsEmbedding.of_comp_iff (g:=Subtype.val) IsEmbedding.subtypeVal).mp (isEmbedding_faceProjection S R)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

/-- New actual zero-face comparison with controlled depth; no original coordinate
or original closed handle parameter is removed. The extra coordinate is artificial. -/
def controlledInteriorFaceHomeomorph (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    interiorSourceFace A p ≃ₜ interiorTargetFace A p :=
  (actualCutPhysicalHomeomorph (F.interior.hk p.val) c (interiorCut A p)
    (interiorCut_radius_pos A p) (A.qI p) ((controlledCompactCollarScales A).interior p)
    (interiorCut_epsilon A p)).subtype fun z =>
      (actualCutHomeomorph_end_iff (F.interior.hk p.val) c (interiorCut A p)
        (interiorCut_radius_pos A p) (A.qI p) ((controlledCompactCollarScales A).interior p)
        (interiorCut_epsilon A p) z.1).symm

theorem controlledInteriorFace_outer_fixed (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (z : interiorSourceFace A p) (hz : (A.qI p).R₂^2≤morseNorm 5 z.1.1.1.1^2) :
    (controlledInteriorFaceHomeomorph A p z).1.1.1=z.1.1.1 := by
  apply actualCutHomeomorph_outer_fixed (F.interior.hk p.val) c (interiorCut A p)
    (interiorCut_radius_pos A p) (A.qI p) ((controlledCompactCollarScales A).interior p)
    (interiorCut_epsilon A p) z.1.1
  simpa only [z.2,mul_zero,add_zero] using hz

theorem interior_energy (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    (A.qI p).r^2+(A.qI p).δ=3*A.b/10 := by
  rw [(A.ratiosI p).2.1,(A.ratiosI p).2.2.1]
  nlinarith [Real.sq_sqrt A.positive.le]

theorem controlledInteriorFace_deep_fixed (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (z : interiorSourceFace A p)
    (hz : morseNormalForm (F.interior.hk p.val) c z.1.1.1.1≤c-A.b) :
    (controlledInteriorFaceHomeomorph A p z).1.1.1=z.1.1.1 := by
  exact actualCutHomeomorph_deep_fixed (F.interior.hk p.val) c (interiorCut A p)
    (interiorCut_radius_pos A p) (A.qI p) ((controlledCompactCollarScales A).interior p)
    (interiorCut_epsilon A p) (3*A.b/4)
    (by linarith [interior_depth_le A p,A.positive])
    (by rw [interior_energy A p]; linarith [A.positive]) z.1.1
    (by rw [z.2]) (by rw [z.2]; have hd : (interiorCut A p).δ=A.b/4 :=
      (A.cut.δ_eq _).trans A.cut_eq; rw [hd]; linarith)

variable [T2Space P]

def controlledInteriorRangePair (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    range (nativeInteriorSourceMap A p) ≃ₜ range (nativeInteriorTargetMap A p) :=
  ((isEmbedding_nativeInteriorPoint A p).comp (isEmbedding_faceBall _ _ ((A.qI p).R₀_nonneg.trans ((A.qI p).R₀_R₁.trans (A.qI p).R₁_R₂).le))).toHomeomorph.symm.trans
    ((controlledInteriorFaceHomeomorph A p).trans
      ((isEmbedding_nativeInteriorPoint A p).comp (isEmbedding_faceBall _ _ ((A.qI p).R₀_nonneg.trans ((A.qI p).R₀_R₁.trans (A.qI p).R₁_R₂).le))).toHomeomorph)

theorem controlledInteriorRangePair_apply (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (z : interiorSourceFace A p) :
    controlledInteriorRangePair A p ⟨nativeInteriorSourceMap A p z,⟨z,rfl⟩⟩ =
      ⟨nativeInteriorTargetMap A p (controlledInteriorFaceHomeomorph A p z),⟨_,rfl⟩⟩ := by
  let ha : IsEmbedding (nativeInteriorSourceMap A p) :=
    (isEmbedding_nativeInteriorPoint A p).comp (isEmbedding_faceBall _ _ ((A.qI p).R₀_nonneg.trans ((A.qI p).R₀_R₁.trans (A.qI p).R₁_R₂).le))
  let hb : IsEmbedding (nativeInteriorTargetMap A p) :=
    (isEmbedding_nativeInteriorPoint A p).comp (isEmbedding_faceBall _ _ ((A.qI p).R₀_nonneg.trans ((A.qI p).R₀_R₁.trans (A.qI p).R₁_R₂).le))
  change hb.toHomeomorph ((controlledInteriorFaceHomeomorph A p)
    (ha.toHomeomorph.symm (ha.toHomeomorph z)))=_
  rw [Homeomorph.symm_apply_apply]
  rfl

end Poincare4D.ControlledAllStrataAttachment
