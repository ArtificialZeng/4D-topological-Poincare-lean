import NativePhysicalEndCharts

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualBoundedEndPair
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeCriticalAttachment ProperMorseHandleAttachment ProperMorseSlabCrossing ProperJointHandles
open CommonEndCutProducer ProperCobordism AllStrataCommonCut HCCommonEndCutContract
open ActualJointRoundingContract EndRoundingSameCut EndLocalRounding

private def regionInclusion {n : ℕ} (S : Set (MorseModel n×ℝ)) (R : ℝ)
    (z : {x : S // x.1∈endRegion n R}) : endRegion n R := ⟨z.1.1,z.2⟩

private theorem isEmbedding_regionInclusion {n : ℕ} (S : Set (MorseModel n×ℝ)) (R : ℝ) :
    IsEmbedding (regionInclusion S R) := by
  apply (IsEmbedding.of_comp_iff (g:=(Subtype.val : endRegion n R→MorseModel n×ℝ))
    IsEmbedding.subtypeVal).mp
  change IsEmbedding ((Subtype.val : S→MorseModel n×ℝ) ∘
    (Subtype.val : {x : S // x.1∈endRegion n R}→S))
  exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

private def nativeRangeTransport {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : X≃ₜY) (a : X→Z) (b : Y→Z) (ha : IsEmbedding a) (hb : IsEmbedding b) :
    range a≃ₜrange b := ha.toHomeomorph.symm.trans (e.trans hb.toHomeomorph)

private theorem nativeRangeTransport_apply {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : X≃ₜY) (a : X→Z) (b : Y→Z) (ha : IsEmbedding a) (hb : IsEmbedding b)
    (x : X) : nativeRangeTransport e a b ha hb ⟨a x,⟨x,rfl⟩⟩=⟨b (e x),⟨e x,rfl⟩⟩ := by
  change hb.toHomeomorph (e (ha.toHomeomorph.symm (ha.toHomeomorph x)))=_
  rw [Homeomorph.symm_apply_apply]
  rfl

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

def nativeBottomSourceMap (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :=
  nativeBottomPoint A p ∘ regionInclusion (cutSource (F.bottom.hk p.val) c (bottomCut A p)) (A.qB p).R₂
def nativeBottomTargetMap (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :=
  nativeBottomPoint A p ∘ regionInclusion
    (initialCone (F.bottom.hk p.val) c (A.qB p).ε (A.qB p).r (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁) (A.qB p).R₂
def nativeTopSourceMap (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :=
  nativeTopPoint A p ∘ regionInclusion (cutSource (F.top.hk p.val) c (topCut A p)) (A.qT p).R₂
def nativeTopTargetMap (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :=
  nativeTopPoint A p ∘ regionInclusion
    (initialCone (F.top.hk p.val) c (A.qT p).ε (A.qT p).r (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁) (A.qT p).R₂

variable [T2Space P]

/-- An actual same-W pair homeomorphism in the original bottom chart. Its
source is the exact original cut-source image and its target is the image of
the existing smooth initial sublevel, both inside the original R₂ region. -/
def nativeBottomPairHomeomorph (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    range (nativeBottomSourceMap A p)≃ₜrange (nativeBottomTargetMap A p) :=
  nativeRangeTransport (bottomPhysicalHomeomorph A p) _ _
    ((isEmbedding_nativeBottomPoint A p).comp (isEmbedding_regionInclusion _ _))
    ((isEmbedding_nativeBottomPoint A p).comp (isEmbedding_regionInclusion _ _))

def nativeTopPairHomeomorph (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    range (nativeTopSourceMap A p)≃ₜrange (nativeTopTargetMap A p) :=
  nativeRangeTransport (topPhysicalHomeomorph A p) _ _
    ((isEmbedding_nativeTopPoint A p).comp (isEmbedding_regionInclusion _ _))
    ((isEmbedding_nativeTopPoint A p).comp (isEmbedding_regionInclusion _ _))

theorem nativeBottomPair_apply (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : {x : cutSource (F.bottom.hk p.val) c (bottomCut A p) // x.1∈endRegion 4 (A.qB p).R₂}) :
    nativeBottomPairHomeomorph A p ⟨nativeBottomSourceMap A p z,⟨z,rfl⟩⟩ =
      ⟨nativeBottomTargetMap A p (bottomPhysicalHomeomorph A p z),⟨_,rfl⟩⟩ :=
  nativeRangeTransport_apply _ _ _ _ _ z

theorem nativeTopPair_apply (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : {x : cutSource (F.top.hk p.val) c (topCut A p) // x.1∈endRegion 4 (A.qT p).R₂}) :
    nativeTopPairHomeomorph A p ⟨nativeTopSourceMap A p z,⟨z,rfl⟩⟩ =
      ⟨nativeTopTargetMap A p (topPhysicalHomeomorph A p z),⟨_,rfl⟩⟩ :=
  nativeRangeTransport_apply _ _ _ _ _ z

theorem nativeBottomPair_end_iff (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : range (nativeBottomSourceMap A p)) :
    (((nativeBottomPairHomeomorph A p z).1).val.2:ℝ)=0 ↔ (z.1.val.2:ℝ)=0 := by
  rcases z with ⟨_,⟨x,rfl⟩⟩
  rw [nativeBottomPair_apply]
  change (bottomModelHomeomorph A p x.1).1.2=0 ↔ x.1.1.2=0
  exact bottomModel_end_iff A p x.1

theorem nativeTopPair_end_iff (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : range (nativeTopSourceMap A p)) :
    (((nativeTopPairHomeomorph A p z).1).val.2:ℝ)=1 ↔ (z.1.val.2:ℝ)=1 := by
  rcases z with ⟨_,⟨x,rfl⟩⟩
  rw [nativeTopPair_apply]
  change 1-(topModelHomeomorph A p x.1).1.2=1 ↔ 1-x.1.1.2=1
  simp only [sub_eq_self]
  exact topModel_end_iff A p x.1

end Poincare4D.ActualBoundedEndPair
