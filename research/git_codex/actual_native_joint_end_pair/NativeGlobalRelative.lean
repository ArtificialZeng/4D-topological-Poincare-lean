import NativeGlobalPair

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualNativeJointEndPair
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualJointGlobalRegularFamily CappedEndRounding
open EndLocalRounding EndRoundingSameCut

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

abbrev bottomGlobalSource (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    Set (CappedCylinder (U:Set P)) :=
  (range (nativeBottomPoint A p) ∩ {w | g w ≤ c-A.b/4}) ∪
    range (fun x : Cell (F.bottom.k p.val) (4-F.bottom.k p.val) =>
      bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
        (parameters (bottomCut A p) x))

abbrev topGlobalSource (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    Set (CappedCylinder (U:Set P)) :=
  (range (nativeTopPoint A p) ∩ {w | g w ≤ c-A.b/4}) ∪
    range (fun x : Cell (F.top.k p.val) (4-F.top.k p.val) =>
      topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val)
        (parameters (topCut A p) x))

theorem nativeBottomSourceMap_range_global
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    range (nativeBottomSourceMap A p) = bottomGlobalSource A p := by
  rw [nativeBottomSource_range_eq,nativeBottomLower_quarter]

theorem nativeTopSourceMap_range_global
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    range (nativeTopSourceMap A p) = topGlobalSource A p := by
  rw [nativeTopSource_range_eq,nativeTopLower_quarter]

def bottomGlobalSourcePoint (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (x : {z : cutSource (F.bottom.hk p.val) c (bottomCut A p) //
      z.1∈endRegion 4 (A.qB p).R₂}) : bottomGlobalSource A p :=
  ⟨nativeBottomSourceMap A p x,(nativeBottomSourceMap_range_global A p) ▸ ⟨x,rfl⟩⟩

def topGlobalSourcePoint (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (x : {z : cutSource (F.top.hk p.val) c (topCut A p) //
      z.1∈endRegion 4 (A.qT p).R₂}) : topGlobalSource A p :=
  ⟨nativeTopSourceMap A p x,(nativeTopSourceMap_range_global A p) ▸ ⟨x,rfl⟩⟩

variable [T2Space P]

theorem nativeBottomGlobalPair_apply
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (x : {z : cutSource (F.bottom.hk p.val) c (bottomCut A p) //
      z.1∈endRegion 4 (A.qB p).R₂}) :
    (nativeBottomGlobalPairHomeomorph A p (bottomGlobalSourcePoint A p x)).1 =
      nativeBottomTargetMap A p (bottomPhysicalHomeomorph A p x) :=
  congrArg (fun z : range (nativeBottomTargetMap A p) => z.1) (nativeBottomPair_apply A p x)

theorem nativeTopGlobalPair_apply
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (x : {z : cutSource (F.top.hk p.val) c (topCut A p) //
      z.1∈endRegion 4 (A.qT p).R₂}) :
    (nativeTopGlobalPairHomeomorph A p (topGlobalSourcePoint A p x)).1 =
      nativeTopTargetMap A p (topPhysicalHomeomorph A p x) :=
  congrArg (fun z : range (nativeTopTargetMap A p) => z.1) (nativeTopPair_apply A p x)

/-- The actual global pair preserves the ENTIRE original physical zero face
in both directions, not just the modeled attaching boundary. -/
theorem nativeBottomGlobalPair_end_iff
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) (x : bottomGlobalSource A p) :
    (((nativeBottomGlobalPairHomeomorph A p x).1).val.2:ℝ)=0 ↔ (x.1.val.2:ℝ)=0 :=
  nativeBottomPair_end_iff A p ⟨x.1,(nativeBottomSourceMap_range_global A p).symm ▸ x.2⟩

theorem nativeTopGlobalPair_end_iff
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) (x : topGlobalSource A p) :
    (((nativeTopGlobalPairHomeomorph A p x).1).val.2:ℝ)=1 ↔ (x.1.val.2:ℝ)=1 :=
  nativeTopPair_end_iff A p ⟨x.1,(nativeTopSourceMap_range_global A p).symm ▸ x.2⟩

theorem nativeBottomGlobalPair_deep_fixed
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (x : {z : cutSource (F.bottom.hk p.val) c (bottomCut A p) //
      z.1∈endRegion 4 (A.qB p).R₂})
    (hz : morseNormalForm (F.bottom.hk p.val) c x.1.1.1+x.1.1.2 ≤
      c-(bottomCut A p).δ-bottomDeepWidth A p) :
    (nativeBottomGlobalPairHomeomorph A p (bottomGlobalSourcePoint A p x)).1 =
      nativeBottomSourceMap A p x :=
  nativeBottomPair_deep_fixed A p x hz

theorem nativeTopGlobalPair_deep_fixed
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (x : {z : cutSource (F.top.hk p.val) c (topCut A p) //
      z.1∈endRegion 4 (A.qT p).R₂})
    (hz : morseNormalForm (F.top.hk p.val) c x.1.1.1+x.1.1.2 ≤
      c-(topCut A p).δ-topDeepWidth A p) :
    (nativeTopGlobalPairHomeomorph A p (topGlobalSourcePoint A p x)).1 =
      nativeTopSourceMap A p x :=
  nativeTopPair_deep_fixed A p x hz

/-- Exact identity at the original physical R₂ seam, ready for finite
original-chart pasting; there is no caller-supplied support radius. -/
theorem nativeBottomGlobalPair_outer_fixed
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (x : {z : cutSource (F.bottom.hk p.val) c (bottomCut A p) //
      z.1∈endRegion 4 (A.qB p).R₂})
    (hz : (A.qB p).R₂^2 ≤ morseNorm 4 x.1.1.1^2+2*x.1.1.2) :
    (nativeBottomGlobalPairHomeomorph A p (bottomGlobalSourcePoint A p x)).1 =
      nativeBottomSourceMap A p x := by
  rw [nativeBottomGlobalPair_apply]
  change nativeBottomPoint A p ⟨(bottomModelHomeomorph A p x.1).1,_⟩ =
    nativeBottomPoint A p ⟨x.1.1,x.2⟩
  congr 1
  exact Subtype.ext (bottomModel_outer_fixed A p x.1 hz)

theorem nativeTopGlobalPair_outer_fixed
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (x : {z : cutSource (F.top.hk p.val) c (topCut A p) //
      z.1∈endRegion 4 (A.qT p).R₂})
    (hz : (A.qT p).R₂^2 ≤ morseNorm 4 x.1.1.1^2+2*x.1.1.2) :
    (nativeTopGlobalPairHomeomorph A p (topGlobalSourcePoint A p x)).1 =
      nativeTopSourceMap A p x := by
  rw [nativeTopGlobalPair_apply]
  change nativeTopPoint A p ⟨(topModelHomeomorph A p x.1).1,_⟩ =
    nativeTopPoint A p ⟨x.1.1,x.2⟩
  congr 1
  exact Subtype.ext (topModel_outer_fixed A p x.1 hz)

end Poincare4D.ActualNativeJointEndPair
