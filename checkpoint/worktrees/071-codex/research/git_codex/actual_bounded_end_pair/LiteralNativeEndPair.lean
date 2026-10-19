import OriginalNativeCells

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualBoundedEndPair
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperMorseSlabCrossing ProperJointHandles ProperCobordism ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open CappedEndRounding

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

def nativeBottomLower (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) : Set (CappedCylinder (U:Set P)) :=
  nativeBottomPoint A p '' {z | g (nativeBottomPoint A p z)≤c-(bottomCut A p).δ}
def nativeTopLower (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) : Set (CappedCylinder (U:Set P)) :=
  nativeTopPoint A p '' {z | g (nativeTopPoint A p z)≤c-(topCut A p).δ}

theorem nativeBottomSource_range_eq (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    range (nativeBottomSourceMap A p)=nativeBottomLower A p ∪
      range (fun x : Cell (F.bottom.k p.val) (4-F.bottom.k p.val) =>
        bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val) (parameters (bottomCut A p) x)) := by
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    rcases x.1.2 with hx|⟨z,hz⟩
    · exact Or.inl ⟨⟨x.1.1,x.2⟩,(bottom_native_lower_iff A p ⟨x.1.1,x.2⟩).mp hx,rfl⟩
    · have he : x=bottomCellPhysical A p z := Subtype.ext (Subtype.ext hz.symm)
      apply Or.inr
      rw [he,nativeBottomSource_original_cell]
      exact ⟨z,rfl⟩
  · rintro (⟨z,hz,rfl⟩|hx)
    · exact ⟨⟨⟨z.1,Or.inl ((bottom_native_lower_iff A p z).mpr hz)⟩,z.2⟩,rfl⟩
    · exact whole_original_bottom_cell_in_native_source A p hx

theorem nativeTopSource_range_eq (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    range (nativeTopSourceMap A p)=nativeTopLower A p ∪
      range (fun x : Cell (F.top.k p.val) (4-F.top.k p.val) =>
        topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val) (parameters (topCut A p) x)) := by
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    rcases x.1.2 with hx|⟨z,hz⟩
    · exact Or.inl ⟨⟨x.1.1,x.2⟩,(top_native_lower_iff A p ⟨x.1.1,x.2⟩).mp hx,rfl⟩
    · have he : x=topCellPhysical A p z := Subtype.ext (Subtype.ext hz.symm)
      apply Or.inr
      rw [he,nativeTopSource_original_cell]
      exact ⟨z,rfl⟩
  · rintro (⟨z,hz,rfl⟩|hx)
    · exact ⟨⟨⟨z.1,Or.inl ((top_native_lower_iff A p z).mpr hz)⟩,z.2⟩,rfl⟩
    · exact whole_original_top_cell_in_native_source A p hx

variable [T2Space P]

/-- Literal original-W lower sublevel plus the ENTIRE original cut half-cell,
onto the unchanged original native smooth initial sublevel in the same R₂
chart region. Every scalar support datum is internally produced by DS073. -/
def nativeBottomLiteralPairHomeomorph (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    (nativeBottomLower A p ∪
      range (fun x : Cell (F.bottom.k p.val) (4-F.bottom.k p.val) =>
        bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val) (parameters (bottomCut A p) x)) :
      Set (CappedCylinder (U:Set P))) ≃ₜ
    (range (nativeBottomPoint A p) ∩ {z |
      bottomEndFamily U (F.bottom.D p.val) (A.qB p).ε (A.qB p).r (A.qB p).δ
        (A.qB p).R₀ (A.qB p).R₁ 0 z≤0} : Set (CappedCylinder (U:Set P))) :=
  (Homeomorph.setCongr (nativeBottomSource_range_eq A p).symm).trans
    ((nativeBottomPairHomeomorph A p).trans (Homeomorph.setCongr (nativeBottomTarget_range_eq A p)))

def nativeTopLiteralPairHomeomorph (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    (nativeTopLower A p ∪
      range (fun x : Cell (F.top.k p.val) (4-F.top.k p.val) =>
        topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val) (parameters (topCut A p) x)) :
      Set (CappedCylinder (U:Set P))) ≃ₜ
    (range (nativeTopPoint A p) ∩ {z |
      topEndFamily U (F.top.D p.val) (A.qT p).ε (A.qT p).r (A.qT p).δ
        (A.qT p).R₀ (A.qT p).R₁ 0 z≤0} : Set (CappedCylinder (U:Set P))) :=
  (Homeomorph.setCongr (nativeTopSource_range_eq A p).symm).trans
    ((nativeTopPairHomeomorph A p).trans (Homeomorph.setCongr (nativeTopTarget_range_eq A p)))

end Poincare4D.ActualBoundedEndPair
