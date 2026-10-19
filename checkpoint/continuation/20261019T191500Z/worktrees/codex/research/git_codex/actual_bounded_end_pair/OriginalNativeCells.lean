import NativePairValue

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualBoundedEndPair
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseSlabCrossing ProperJointHandles ProperCobordism ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

def bottomCellPhysical (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (x : Cell (F.bottom.k p.val) (4-F.bottom.k p.val)) :=
  cutCellPhysical (F.bottom.hk p.val) c (bottomCut A p) (bottomCut_radius_pos A p)
    (A.qB p) ((selectedScales A).bottom p) (bottomCut_epsilon A p) x

def topCellPhysical (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (x : Cell (F.top.k p.val) (4-F.top.k p.val)) :=
  cutCellPhysical (F.top.hk p.val) c (topCut A p) (topCut_radius_pos A p)
    (A.qT p) ((selectedScales A).top p) (topCut_epsilon A p) x

theorem nativeBottomSource_original_cell (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (x : Cell (F.bottom.k p.val) (4-F.bottom.k p.val)) :
    nativeBottomSourceMap A p (bottomCellPhysical A p x)=
      bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val) (parameters (bottomCut A p) x) := by
  have hE : (bottomCut A p).E=handleHeight (F.bottom.D p.val) := A.cut.E_eq _
  have hR : (bottomCut A p).R=handleRadius (F.bottom.D p.val) := A.cut.R_eq _
  have he : (bottomCut A p).e=(F.bottom.e p.val:ℝ) := A.cut.e_eq _
  apply Subtype.ext
  apply Prod.ext
  · change (F.bottom.D p.val).χ (modelHandleMap (F.bottom.hk p.val) (bottomCut A p).E (bottomCut A p).R
        (parameters (bottomCut A p) x).1)=
      (F.bottom.D p.val).χ (modelHandleMap (F.bottom.hk p.val) (handleHeight (F.bottom.D p.val))
        (handleRadius (F.bottom.D p.val)) (parameters (bottomCut A p) x).1)
    rw [hE,hR]
  · apply Subtype.ext
    change (bottomCut A p).e*((parameters (bottomCut A p) x).2:ℝ)/2 =
      (F.bottom.e p.val:ℝ)*((parameters (bottomCut A p) x).2:ℝ)/2
    rw [he]

theorem nativeTopSource_original_cell (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (x : Cell (F.top.k p.val) (4-F.top.k p.val)) :
    nativeTopSourceMap A p (topCellPhysical A p x)=
      topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val) (parameters (topCut A p) x) := by
  have hE : (topCut A p).E=handleHeight (F.top.D p.val) := A.cut.E_eq _
  have hR : (topCut A p).R=handleRadius (F.top.D p.val) := A.cut.R_eq _
  have he : (topCut A p).e=(F.top.e p.val:ℝ) := A.cut.e_eq _
  apply Subtype.ext
  apply Prod.ext
  · change ((F.top.D p.val).χ (modelHandleMap (F.top.hk p.val) (topCut A p).E (topCut A p).R
        (parameters (topCut A p) x).1)).val=
      ((F.top.D p.val).χ (modelHandleMap (F.top.hk p.val) (handleHeight (F.top.D p.val))
        (handleRadius (F.top.D p.val)) (parameters (topCut A p) x).1)).val
    rw [hE,hR]
  · apply Subtype.ext
    change 1-(topCut A p).e*((parameters (topCut A p) x).2:ℝ)/2 =
      1-(F.top.e p.val:ℝ)*((parameters (topCut A p) x).2:ℝ)/2
    rw [he]

theorem whole_original_bottom_cell_in_native_source (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    range (fun x : Cell (F.bottom.k p.val) (4-F.bottom.k p.val) =>
      bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val) (parameters (bottomCut A p) x)) ⊆
        range (nativeBottomSourceMap A p) := by
  rintro z ⟨x,rfl⟩
  exact ⟨bottomCellPhysical A p x,nativeBottomSource_original_cell A p x⟩

theorem whole_original_top_cell_in_native_source (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    range (fun x : Cell (F.top.k p.val) (4-F.top.k p.val) =>
      topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val) (parameters (topCut A p) x)) ⊆
        range (nativeTopSourceMap A p) := by
  rintro z ⟨x,rfl⟩
  exact ⟨topCellPhysical A p x,nativeTopSource_original_cell A p x⟩

variable [T2Space P]

theorem nativeBottomPair_deep_fixed (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (x : {z : cutSource (F.bottom.hk p.val) c (bottomCut A p) //
      z.1∈EndLocalRounding.endRegion 4 (A.qB p).R₂})
    (hz : morseNormalForm (F.bottom.hk p.val) c x.1.1.1+x.1.1.2≤
      c-(bottomCut A p).δ-bottomDeepWidth A p) :
    (nativeBottomPairHomeomorph A p ⟨nativeBottomSourceMap A p x,⟨x,rfl⟩⟩).1=
      nativeBottomSourceMap A p x := by
  have hm := bottomModel_deep_fixed A p x.1 x.2.1 hz
  have hi := congrArg (fun z : range (nativeBottomTargetMap A p) => z.1) (nativeBottomPair_apply A p x)
  change _=nativeBottomPoint A p ⟨(bottomModelHomeomorph A p x.1).1,
    (bottomPhysicalHomeomorph A p x).2⟩ at hi
  have he : (⟨(bottomModelHomeomorph A p x.1).1,(bottomPhysicalHomeomorph A p x).2⟩ :
      EndLocalRounding.endRegion 4 (A.qB p).R₂)=⟨x.1.1,x.2⟩ := Subtype.ext hm
  rw [he] at hi
  exact hi

theorem nativeTopPair_deep_fixed (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (x : {z : cutSource (F.top.hk p.val) c (topCut A p) //
      z.1∈EndLocalRounding.endRegion 4 (A.qT p).R₂})
    (hz : morseNormalForm (F.top.hk p.val) c x.1.1.1+x.1.1.2≤
      c-(topCut A p).δ-topDeepWidth A p) :
    (nativeTopPairHomeomorph A p ⟨nativeTopSourceMap A p x,⟨x,rfl⟩⟩).1=
      nativeTopSourceMap A p x := by
  have hm := topModel_deep_fixed A p x.1 x.2.1 hz
  have hi := congrArg (fun z : range (nativeTopTargetMap A p) => z.1) (nativeTopPair_apply A p x)
  change _=nativeTopPoint A p ⟨(topModelHomeomorph A p x.1).1,
    (topPhysicalHomeomorph A p x).2⟩ at hi
  have he : (⟨(topModelHomeomorph A p x.1).1,(topPhysicalHomeomorph A p x).2⟩ :
      EndLocalRounding.endRegion 4 (A.qT p).R₂)=⟨x.1.1,x.2⟩ := Subtype.ext hm
  rw [he] at hi
  exact hi

end Poincare4D.ActualBoundedEndPair
