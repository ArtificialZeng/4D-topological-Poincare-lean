import DiffeomorphismTubeTransport
import NormalProductRestriction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMovedBeltCriticalTube
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualMorseSphereNormalFraming ActualNormalTubeObstacleAvoidance
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace 4) X] [ChartedSpace (EuclideanHalfSpace 4) Y]
  {r δ : ℝ} (Q : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)

/-- The old tube's actual inverse normal coordinate specifies the smaller open. -/
def smallTubeOpen (δ : ℝ) : Opens X :=
  ⟨Subtype.val '' {z : Q | ‖(T.symm z).1.val‖<δ},
    Q.isOpen.isOpenMap_subtype_val _ (isOpen_lt
      (continuous_norm.comp (continuous_subtype_val.comp
        (continuous_fst.comp T.symm.continuous))) continuous_const)⟩

/-- Literal normal vector inclusion; neither scaling nor a changed sphere. -/
theorem smallNormalInclusion_smooth (hδr : δ≤r) :
    ContMDiff NormalProductModel NormalProductModel ∞
      (smallNormalInclusion (E:=E2) (S:=CellBoundary 3) hδr) := by
  exact (normalBall_factor_smooth r _
    ((normalBall_val_smooth δ).comp contMDiff_fst) (fun w=>w.1.property.trans_le hδr)).prodMk
      contMDiff_snd

/-- Smooth upgrade of the existing literal normal-product restriction. -/
def smallTubeDiffeomorph (hδr : δ≤r) :
    NormalSphereProduct δ ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ smallTubeOpen Q T δ := by
  let ff (w : NormalSphereProduct δ) : smallTubeOpen Q T δ :=
    ⟨(T (smallNormalInclusion hδr w)).val,
      ⟨T (smallNormalInclusion hδr w),by simpa [smallNormalInclusion] using w.1.property,rfl⟩⟩
  let old (y : smallTubeOpen Q T δ) : Q :=
    ⟨y.val,by obtain ⟨z,_,hz⟩:=y.property; rw [←hz]; exact z.property⟩
  have hn (y : smallTubeOpen Q T δ) : ‖(T.symm (old y)).1.val‖<δ := by
    obtain ⟨z,hz,hzy⟩:=y.property
    have he : old y=z := Subtype.ext hzy.symm
    rwa [he]
  let gg (y : smallTubeOpen Q T δ) : NormalSphereProduct δ :=
    (⟨(T.symm (old y)).1.val,hn y⟩,(T.symm (old y)).2)
  have ho : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ old :=
    (ContMDiff.subtypeVal_comp_iff Q old).mp (contMDiff_subtype_val (U:=smallTubeOpen Q T δ))
  refine { toFun := ff
           invFun := gg
           left_inv := ?_
           right_inv := ?_
           contMDiff_toFun := ?_
           contMDiff_invFun := ?_ }
  · intro w
    have he : old (ff w)=T (smallNormalInclusion hδr w) := Subtype.ext rfl
    apply Prod.ext
    · apply Subtype.ext
      change (T.symm (old (ff w))).1.val=w.1.val
      rw [he,T.symm_apply_apply]
      rfl
    · change (T.symm (old (ff w))).2=w.2
      rw [he,T.symm_apply_apply]
      rfl
  · intro y
    apply Subtype.ext
    have he : smallNormalInclusion hδr (gg y)=T.symm (old y) := by
      apply Prod.ext
      · apply Subtype.ext
        rfl
      · rfl
    change (T (smallNormalInclusion hδr (gg y))).val=y.val
    rw [he,T.apply_symm_apply]
  · apply (ContMDiff.subtypeVal_comp_iff (smallTubeOpen Q T δ) ff).mp
    exact (contMDiff_subtype_val (U:=Q)).comp
      (T.contMDiff.comp (smallNormalInclusion_smooth hδr))
  · exact (normalBall_factor_smooth δ _
      ((normalBall_val_smooth r).comp (contMDiff_fst.comp (T.symm.contMDiff.comp ho))) hn).prodMk
        (contMDiff_snd.comp (T.symm.contMDiff.comp ho))

@[simp] theorem smallTubeDiffeomorph_apply_val (hδr : δ≤r) (w : NormalSphereProduct δ) :
    (smallTubeDiffeomorph Q T hδr w).val=(T (smallNormalInclusion hδr w)).val := rfl

section OpenTransport
variable (O : Opens X) (V : Opens Y) (E : O ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ V)
  (hQ : (Q:Set X)⊆O)

/-- Image open in the WHOLE target, using inherited Opens atlases. -/
def openImage : Opens Y :=
  ⟨Subtype.val '' (E '' ((Subtype.val : O→X) ⁻¹' (Q:Set X))),
    V.isOpen.isOpenMap_subtype_val _ (E.toHomeomorph.isOpenMap _
      (Q.isOpen.preimage continuous_subtype_val))⟩

/-- Actual restriction of an open-complement diffeomorphism, then inclusion in
its whole ambient target; the inverse undoes E before the old tube inverse. -/
def openImageDiffeomorph : Q ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ openImage Q O V E := by
  let ff (x : Q) : openImage Q O V E :=
    ⟨(E ⟨x.val,hQ x.property⟩).val,⟨E ⟨x.val,hQ x.property⟩,
      ⟨⟨x.val,hQ x.property⟩,x.property,rfl⟩,rfl⟩⟩
  have hin (y : openImage Q O V E) :
      (E.symm ⟨y.val,by obtain ⟨z,_,hz⟩:=y.property;rw [←hz];exact z.property⟩).val∈Q := by
    obtain ⟨z,⟨x,hx,hxz⟩,hzy⟩:=y.property
    have he : (⟨y.val,by obtain ⟨z,_,hz⟩:=y.property;rw [←hz];exact z.property⟩ : V)=E x :=
      Subtype.ext (hzy.symm.trans (congrArg Subtype.val hxz.symm))
    rw [he,E.symm_apply_apply]
    exact hx
  let yy (y : openImage Q O V E) : V :=
    ⟨y.val,by obtain ⟨z,_,hz⟩:=y.property;rw [←hz];exact z.property⟩
  let gg (y : openImage Q O V E) : Q := ⟨(E.symm (yy y)).val,hin y⟩
  refine { toFun := ff
           invFun := gg
           left_inv := ?_
           right_inv := ?_
           contMDiff_toFun := ?_
           contMDiff_invFun := ?_ }
  · intro x
    apply Subtype.ext
    change (E.symm (yy (ff x))).val=x.val
    have he : yy (ff x)=E ⟨x.val,hQ x.property⟩ := Subtype.ext rfl
    rw [he,E.symm_apply_apply]
  · intro y
    apply Subtype.ext
    change (E ⟨(E.symm (yy y)).val,_⟩).val=y.val
    have he : (⟨(E.symm (yy y)).val,hQ (hin y)⟩ : O)=E.symm (yy y) := Subtype.ext rfl
    rw [he,E.apply_symm_apply]
  · apply (ContMDiff.subtypeVal_comp_iff (openImage Q O V E) ff).mp
    apply (contMDiff_subtype_val (U:=V)).comp
    apply E.contMDiff.comp
    exact (ContMDiff.subtypeVal_comp_iff O _).mp (contMDiff_subtype_val (U:=Q))
  · apply (ContMDiff.subtypeVal_comp_iff Q gg).mp
    apply (contMDiff_subtype_val (U:=O)).comp
    apply E.symm.contMDiff.comp
    exact (ContMDiff.subtypeVal_comp_iff V yy).mp
      (contMDiff_subtype_val (U:=openImage Q O V E))

@[simp] theorem openImageDiffeomorph_apply_val (x : Q) :
    (openImageDiffeomorph Q O V E hQ x).val=(E ⟨x.val,hQ x.property⟩).val := rfl
end OpenTransport

end Poincare4D.ActualMovedBeltCriticalTube
