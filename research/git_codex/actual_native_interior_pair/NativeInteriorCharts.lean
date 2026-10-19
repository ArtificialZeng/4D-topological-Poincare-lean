import InteriorModelFace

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
open ActualBoundedEndPair EndLocalRounding ActualEndRoundingPatch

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

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

abbrev interiorBall (p : InteriorAt (g:=g) (u:=u) (v:=v) c) : Set (MorseModel 5) :=
  {y | morseNorm 5 y≤(A.qI p).R₂}

instance interiorBall_compact (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    CompactSpace (interiorBall A p) :=
  isCompact_iff_compactSpace.mp (isCompact_morseCollarClosedBall 4 (A.qI p).R₂)

theorem interiorBall_source (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (y : interiorBall A p) : y.1∈(A.DI p).χ.source :=
  (A.DI p).closedBall_subset_source y.1 (y.2.trans (A.qI p).R₂_le)

def nativeInteriorPoint (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (y : interiorBall A p) : CappedCylinder (U:Set P) := (A.DI p).χ y.1

theorem continuous_nativeInteriorPoint (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    Continuous (nativeInteriorPoint A p) :=
  (A.DI p).χ.continuousOn.comp_continuous continuous_subtype_val (interiorBall_source A p)

theorem nativeInteriorPoint_injective (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    Injective (nativeInteriorPoint A p) := by
  intro y z h
  exact Subtype.ext ((A.DI p).χ.injOn (interiorBall_source A p y) (interiorBall_source A p z) h)

theorem isEmbedding_nativeInteriorPoint [T2Space P]
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) : IsEmbedding (nativeInteriorPoint A p) :=
  ((continuous_nativeInteriorPoint A p).isClosedEmbedding (nativeInteriorPoint_injective A p)).isEmbedding

def nativeInteriorRegion (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    Set (CappedCylinder (U:Set P)) := range (nativeInteriorPoint A p)

theorem nativeInteriorRegion_isCompact (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    IsCompact (nativeInteriorRegion A p) := isCompact_range (continuous_nativeInteriorPoint A p)

theorem nativeInteriorRegion_isClosed [T2Space P]
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) : IsClosed (nativeInteriorRegion A p) :=
  (nativeInteriorRegion_isCompact A p).isClosed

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

abbrev interiorSourceFace (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :=
  {z : {x : cutSource (F.interior.hk p.val) c (interiorCut A p) //
    x.1∈endRegion 5 (A.qI p).R₂} // z.1.1.2=0}
abbrev interiorTargetFace (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :=
  {z : {x : initialCone (F.interior.hk p.val) c (A.qI p).ε (A.qI p).r
    (A.qI p).δ (A.qI p).R₀ (A.qI p).R₁ // x.1∈endRegion 5 (A.qI p).R₂} // z.1.1.2=0}

def interiorSourceCoordinate (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (z : interiorSourceFace A p) : interiorBall A p :=
  faceBall _ _ ((A.qI p).R₀_nonneg.trans ((A.qI p).R₀_R₁.trans (A.qI p).R₁_R₂).le) z

def interiorTargetCoordinate (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (z : interiorTargetFace A p) : interiorBall A p :=
  faceBall _ _ ((A.qI p).R₀_nonneg.trans ((A.qI p).R₀_R₁.trans (A.qI p).R₁_R₂).le) z

def nativeInteriorSourceMap (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :=
  nativeInteriorPoint A p ∘ faceBall
    (cutSource (F.interior.hk p.val) c (interiorCut A p)) (A.qI p).R₂
    ((A.qI p).R₀_nonneg.trans ((A.qI p).R₀_R₁.trans (A.qI p).R₁_R₂).le)
def nativeInteriorTargetMap (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :=
  nativeInteriorPoint A p ∘ faceBall
    (initialCone (F.interior.hk p.val) c (A.qI p).ε (A.qI p).r
      (A.qI p).δ (A.qI p).R₀ (A.qI p).R₁) (A.qI p).R₂
    ((A.qI p).R₀_nonneg.trans ((A.qI p).R₀_R₁.trans (A.qI p).R₁_R₂).le)

variable [T2Space P]

def nativeInteriorPairHomeomorph (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    range (nativeInteriorSourceMap A p) ≃ₜ range (nativeInteriorTargetMap A p) :=
  ((isEmbedding_nativeInteriorPoint A p).comp (isEmbedding_faceBall _ _ _)).toHomeomorph.symm.trans
    ((interiorPhysicalFaceHomeomorph A p).trans
      ((isEmbedding_nativeInteriorPoint A p).comp (isEmbedding_faceBall _ _ _)).toHomeomorph)

theorem nativeInteriorPair_apply (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (z : interiorSourceFace A p) :
    nativeInteriorPairHomeomorph A p ⟨nativeInteriorSourceMap A p z,⟨z,rfl⟩⟩ =
      ⟨nativeInteriorTargetMap A p (interiorPhysicalFaceHomeomorph A p z),⟨_,rfl⟩⟩ := by
  let ha : IsEmbedding (nativeInteriorSourceMap A p) :=
    (isEmbedding_nativeInteriorPoint A p).comp (isEmbedding_faceBall _ _ _)
  let hb : IsEmbedding (nativeInteriorTargetMap A p) :=
    (isEmbedding_nativeInteriorPoint A p).comp (isEmbedding_faceBall _ _ _)
  change hb.toHomeomorph ((interiorPhysicalFaceHomeomorph A p)
    (ha.toHomeomorph.symm (ha.toHomeomorph z)))=_
  rw [Homeomorph.symm_apply_apply]
  rfl

end Poincare4D.ActualNativeInteriorPair
