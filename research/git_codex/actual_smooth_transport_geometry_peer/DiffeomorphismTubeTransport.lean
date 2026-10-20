import DiffeomorphismNormalTransport

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.FramedSphereTransport
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualMorseSphereNormalFraming OriginalSmoothSphereTubes

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace 4) X] [ChartedSpace (EuclideanHalfSpace 4) Y]
  (F : X ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ Y)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Independently specified actual image of the entire old tube region. -/
def transportedTubeOpen (O : Opens X) : Opens Y :=
  ⟨F '' (O:Set X),F.toHomeomorph.isOpenMap _ O.isOpen⟩

variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)

/-- Same original normal coordinates, followed by F. The inverse first
applies F^-1 and then the genuine old normal-coordinate inverse. -/
def transportedTubeDiffeomorph :
    NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ transportedTubeOpen F O := by
  let ff (z : NormalSphereProduct r) : transportedTubeOpen F O :=
    ⟨F (T z).val,⟨(T z).val,(T z).property,rfl⟩⟩
  let gg (y : transportedTubeOpen F O) : O :=
    ⟨F.symm y.val,by
      obtain ⟨x,hx,hxy⟩ := y.property
      rw [←hxy,F.symm_apply_apply]
      exact hx⟩
  refine { toFun := ff
           invFun := T.symm ∘ gg
           left_inv := ?_
           right_inv := ?_
           contMDiff_toFun := ?_
           contMDiff_invFun := ?_ }
  · intro z
    change T.symm (gg (ff z))=z
    have hh : gg (ff z)=T z := Subtype.ext (F.symm_apply_apply (T z).val)
    rw [hh,T.symm_apply_apply]
  · intro y
    apply Subtype.ext
    change F (T (T.symm (gg y))).val=y.val
    rw [T.apply_symm_apply]
    exact F.apply_symm_apply y.val
  · apply (ContMDiff.subtypeVal_comp_iff (transportedTubeOpen F O) ff).mp
    exact F.contMDiff.comp (wholeTube_smooth O T)
  · apply T.symm.contMDiff.comp
    apply (ContMDiff.subtypeVal_comp_iff O gg).mp
    exact F.symm.contMDiff.comp
      (contMDiff_subtype_val (I:=𝓡∂ 4) (U:=transportedTubeOpen F O))

@[simp] theorem transportedTubeDiffeomorph_apply_val (z : NormalSphereProduct r) :
    (transportedTubeDiffeomorph F O T z).val=F (T z).val := rfl

@[simp] theorem transportedTubeDiffeomorph_symm_apply (y : transportedTubeOpen F O) :
    (transportedTubeDiffeomorph F O T).symm y=
      T.symm ⟨F.symm y.val,by
        obtain ⟨x,hx,hxy⟩ := y.property
        rw [←hxy,F.symm_apply_apply]
        exact hx⟩ := rfl

/-- Exact whole zero-section map, retaining the OLD source coordinates. -/
theorem transportedTube_zero_section (hr : 0<r) :
    tubeZeroSphere hr (transportedTubeOpen F O) (transportedTubeDiffeomorph F O T)=
      F ∘ tubeZeroSphere hr O T := rfl

end Poincare4D.FramedSphereTransport
