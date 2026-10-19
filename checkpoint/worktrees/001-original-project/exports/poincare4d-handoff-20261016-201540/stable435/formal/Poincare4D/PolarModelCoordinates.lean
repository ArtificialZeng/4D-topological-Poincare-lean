import Poincare4D.ActualPolarTrace
import Poincare4D.AttachmentAdjunctionProduct

/-! Open polar pieces in the proved EdgeFour model. The parent coordinate
retains the actual open ball/Side restrictions; these are not dropped in
the comparison with the genuine attaching-edge neighborhood. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualAttachmentEdge

open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryPhaseCoordinates PlumbingCorner
open LocalPlumbingInwardCollar (Time zeroTime)
open AttachmentManifoldRoute (Ray childRay parentRay EdgeFour)

def quadrantSwap : Quadrant ≃ₜ Quadrant where
  toFun p := ⟨(p.1.2,p.1.1),p.2.2,p.2.1⟩
  invFun p := ⟨(p.1.2,p.1.1),p.2.2,p.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def childModelCoordinates : OuterCornerSource → Quadrant × (ℝ × ℝ) :=
  (quadrantSwap.prodCongr (Homeomorph.refl _)) ∘ Subtype.val ∘ sourceQuadrantHomeomorph

theorem isOpenEmbedding_childModelCoordinates : IsOpenEmbedding childModelCoordinates :=
  (quadrantSwap.prodCongr (Homeomorph.refl _)).isOpenEmbedding.comp
    (isOpen_quadrantCornerDomain.isOpenEmbedding_subtypeVal.comp sourceQuadrantHomeomorph.isOpenEmbedding)

def timeHalfLine (t : Time) : Ici (0:ℝ) := ⟨t,t.2.1⟩

theorem isOpenEmbedding_timeHalfLine : IsOpenEmbedding timeHalfLine := by
  refine ⟨IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
    IsEmbedding.subtypeVal,?_⟩
  have he : range timeHalfLine = {s : Ici (0:ℝ) | (s:ℝ)<1} := by
    ext s
    constructor
    · rintro ⟨t,rfl⟩
      exact t.2.2
    · intro hs
      exact ⟨⟨s,s.2,hs⟩,rfl⟩
  rw [he]
  exact isOpen_lt continuous_subtype_val continuous_const

def halfPlaneProduct : (ℝ × Ici (0:ℝ)) ≃ₜ HalfPlane where
  toFun p := ⟨(p.1,p.2),p.2.2⟩
  invFun p := (p.1.1,⟨p.1.2,p.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def radialTimeCoordinates : Iio normalRadius × Time → HalfPlane :=
  halfPlaneProduct ∘ Prod.map Subtype.val timeHalfLine

theorem isOpenEmbedding_radialTimeCoordinates : IsOpenEmbedding radialTimeCoordinates :=
  halfPlaneProduct.isOpenEmbedding.comp
    (isOpen_Iio.isOpenEmbedding_subtypeVal.prodMap isOpenEmbedding_timeHalfLine)

def parentReorder : (RawPolarSource × Time) ≃ₜ
    ((Iio normalRadius × Time) × (AngleWindow × AngleWindow)) where
  toFun p := ((p.1.2.1,p.2),(p.1.1,p.1.2.2))
  invFun p := ((p.2.1,(p.1.1,p.2.2)),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def forgetPolarTube (negative : Bool) (c d : ℝ) : PolarTubeSource negative c d → RawPolarSource :=
  Subtype.val ∘ Subtype.val

theorem isOpenEmbedding_forgetPolarTube (negative : Bool) (c d : ℝ) :
    IsOpenEmbedding (forgetPolarTube negative c d) :=
  (isOpen_polarBallSet negative c d).isOpenEmbedding_subtypeVal.comp
    (isOpen_polarSideSet negative c d).isOpenEmbedding_subtypeVal

def parentModelCoordinates (negative : Bool) (c d : ℝ) :
    SmallParentSource negative c d → HalfPlane × (ℝ × ℝ) :=
  Prod.map radialTimeCoordinates (Prod.map Subtype.val Subtype.val) ∘ parentReorder ∘
    Prod.map (forgetPolarTube negative c d) id ∘ Subtype.val

theorem isOpenEmbedding_parentModelCoordinates (negative : Bool) (c d : ℝ) :
    IsOpenEmbedding (parentModelCoordinates negative c d) :=
  (isOpenEmbedding_radialTimeCoordinates.prodMap
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)).comp
    (parentReorder.isOpenEmbedding.comp
      (((isOpenEmbedding_forgetPolarTube negative c d).prodMap IsOpenEmbedding.id).comp
        (isOpen_smallParentSet negative c d).isOpenEmbedding_subtypeVal))

def modelMark (a : PolarTrace) : Ray × (ℝ × ℝ) :=
  (⟨a.2.1,a.2.1.2.1⟩,((a.1:ℝ),(a.2.2:ℝ)))

def modelChild : Ray × (ℝ × ℝ) → Quadrant × (ℝ × ℝ) := Prod.map childRay id
def modelParent : Ray × (ℝ × ℝ) → HalfPlane × (ℝ × ℝ) := Prod.map parentRay id

theorem injective_modelChild : Function.Injective modelChild := by
  intro a b h
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun p : Quadrant × (ℝ × ℝ) => p.1.1.1) h
  · exact congrArg (fun p : Quadrant × (ℝ × ℝ) => p.2) h

theorem injective_modelParent : Function.Injective modelParent := by
  intro a b h
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun p : HalfPlane × (ℝ × ℝ) => p.1.1.1) h
  · exact congrArg (fun p : HalfPlane × (ℝ × ℝ) => p.2) h

theorem childModelCoordinates_trace (a : PolarTrace) :
    childModelCoordinates (cornerTrace a) = modelChild (modelMark a) := rfl

theorem parentModelCoordinates_trace (negative : Bool) (c d : ℝ) (a : PolarTrace) :
    parentModelCoordinates negative c d (smallParentTrace negative c d a) =
      modelParent (modelMark a) := rfl

theorem lift_model_child_trace (a : Ray × (ℝ × ℝ)) (q : OuterCornerSource)
    (h : modelChild a = childModelCoordinates q) :
    ∃ a₀ : PolarTrace, cornerTrace a₀ = q ∧ modelMark a₀ = a := by
  have hy : (q.1.1:ℝ)=0 := (congrArg (fun p : Quadrant × (ℝ × ℝ) => p.1.1.2) h).symm
  let a₀ : PolarTrace := (q.1.2,q.2)
  have hq : cornerTrace a₀ = q := by
    apply Prod.ext
    · apply Prod.ext
      · exact Subtype.ext hy.symm
      · rfl
    · rfl
  refine ⟨a₀,hq,injective_modelChild ?_⟩
  exact (childModelCoordinates_trace a₀).symm.trans ((congrArg childModelCoordinates hq).trans h.symm)

theorem lift_model_parent_trace (negative : Bool) (c d : ℝ) (a : Ray × (ℝ × ℝ))
    (q : SmallParentSource negative c d)
    (h : modelParent a = parentModelCoordinates negative c d q) :
    ∃ a₀ : PolarTrace, smallParentTrace negative c d a₀ = q ∧ modelMark a₀ = a := by
  have ht : zeroTime = q.1.2 := Subtype.ext
    (congrArg (fun p : HalfPlane × (ℝ × ℝ) => p.1.1.2) h)
  have hx : 0 ≤ parentDeficit negative c d q.1 := by
    have he : (a.1:ℝ) = parentDeficit negative c d q.1 :=
      congrArg (fun p : HalfPlane × (ℝ × ℝ) => p.1.1.1) h
    rw [← he]
    exact a.1.2
  let a₀ : PolarTrace := ((parentRaw negative c d q.1).1,
    (⟨parentDeficit negative c d q.1,hx,q.2⟩,(parentRaw negative c d q.1).2.2))
  have hq : smallParentTrace negative c d a₀ = q := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      rfl
    · exact ht
  refine ⟨a₀,hq,injective_modelParent ?_⟩
  exact (parentModelCoordinates_trace negative c d a₀).symm.trans
    ((congrArg (parentModelCoordinates negative c d) hq).trans h.symm)

end Poincare4D.ActualAttachmentEdge
