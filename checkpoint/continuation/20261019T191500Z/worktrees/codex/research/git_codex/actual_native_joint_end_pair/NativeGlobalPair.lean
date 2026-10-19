import NativeJointValue

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualNativeJointEndPair
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualJointGlobalRegularFamily CappedEndRounding

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

theorem nativeBottomLower_quarter (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    nativeBottomLower A p =
      range (nativeBottomPoint A p) ∩ {w | g w ≤ c-A.b/4} := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,rfl⟩,by simpa only [Set.mem_ofPred_eq,bottomCut_quarter A p] using hz⟩
  · rintro ⟨⟨z,rfl⟩,hz⟩
    exact ⟨z,by simpa only [Set.mem_ofPred_eq,bottomCut_quarter A p] using hz,rfl⟩

theorem nativeTopLower_quarter (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    nativeTopLower A p =
      range (nativeTopPoint A p) ∩ {w | g w ≤ c-A.b/4} := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,rfl⟩,by simpa only [Set.mem_ofPred_eq,topCut_quarter A p] using hz⟩
  · rintro ⟨⟨z,rfl⟩,hz⟩
    exact ⟨z,by simpa only [Set.mem_ofPred_eq,topCut_quarter A p] using hz,rfl⟩

variable [T2Space P]

theorem nativeBottomTarget_global (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    (range (nativeBottomPoint A p) ∩ {w |
      bottomEndFamily U (F.bottom.D p.val) (A.qB p).ε (A.qB p).r (A.qB p).δ
        (A.qB p).R₀ (A.qB p).R₁ 0 w ≤ 0} : Set (CappedCylinder (U:Set P))) =
    range (nativeBottomPoint A p) ∩ {w | normalizedFamily A (w,0) ≤ 0} := by
  ext w
  constructor
  · rintro ⟨⟨z,rfl⟩,hz⟩
    exact ⟨⟨z,rfl⟩,by simpa only [Set.mem_ofPred_eq,normalizedFamily_nativeBottom A p z 0] using hz⟩
  · rintro ⟨⟨z,rfl⟩,hz⟩
    exact ⟨⟨z,rfl⟩,by simpa only [Set.mem_ofPred_eq,normalizedFamily_nativeBottom A p z 0] using hz⟩

theorem nativeTopTarget_global (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    (range (nativeTopPoint A p) ∩ {w |
      topEndFamily U (F.top.D p.val) (A.qT p).ε (A.qT p).r (A.qT p).δ
        (A.qT p).R₀ (A.qT p).R₁ 0 w ≤ 0} : Set (CappedCylinder (U:Set P))) =
    range (nativeTopPoint A p) ∩ {w | normalizedFamily A (w,0) ≤ 0} := by
  ext w
  constructor
  · rintro ⟨⟨z,rfl⟩,hz⟩
    exact ⟨⟨z,rfl⟩,by simpa only [Set.mem_ofPred_eq,normalizedFamily_nativeTop A p z 0] using hz⟩
  · rintro ⟨⟨z,rfl⟩,hz⟩
    exact ⟨⟨z,rfl⟩,by simpa only [Set.mem_ofPred_eq,normalizedFamily_nativeTop A p z 0] using hz⟩

/-- Same original W, same original complete cut half-cell, same original
physical R₂ region, and the ACTUAL global normalized s=0 sublevel. -/
def nativeBottomGlobalPairHomeomorph
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    (((range (nativeBottomPoint A p) ∩ {w | g w ≤ c-A.b/4}) ∪
      range (fun x : Cell (F.bottom.k p.val) (4-F.bottom.k p.val) =>
        bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
          (parameters (bottomCut A p) x))) : Set (CappedCylinder (U:Set P))) ≃ₜ
    (range (nativeBottomPoint A p) ∩ {w | normalizedFamily A (w,0) ≤ 0} :
      Set (CappedCylinder (U:Set P))) :=
  (Homeomorph.setCongr (congrArg (fun S => S ∪ range (fun x :
      Cell (F.bottom.k p.val) (4-F.bottom.k p.val) =>
        bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
          (parameters (bottomCut A p) x))) (nativeBottomLower_quarter A p)).symm).trans
    ((nativeBottomLiteralPairHomeomorph A p).trans
      (Homeomorph.setCongr (nativeBottomTarget_global A p)))

def nativeTopGlobalPairHomeomorph
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    (((range (nativeTopPoint A p) ∩ {w | g w ≤ c-A.b/4}) ∪
      range (fun x : Cell (F.top.k p.val) (4-F.top.k p.val) =>
        topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val)
          (parameters (topCut A p) x))) : Set (CappedCylinder (U:Set P))) ≃ₜ
    (range (nativeTopPoint A p) ∩ {w | normalizedFamily A (w,0) ≤ 0} :
      Set (CappedCylinder (U:Set P))) :=
  (Homeomorph.setCongr (congrArg (fun S => S ∪ range (fun x :
      Cell (F.top.k p.val) (4-F.top.k p.val) =>
        topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val)
          (parameters (topCut A p) x))) (nativeTopLower_quarter A p)).symm).trans
    ((nativeTopLiteralPairHomeomorph A p).trans
      (Homeomorph.setCongr (nativeTopTarget_global A p)))

end Poincare4D.ActualNativeJointEndPair
