import NormalPreservingNativeLift
import ActualHeightCompensatedFoot

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.NativeArcNormalLift
open ManifoldArcRealization NormalPreservingNativeLift

abbrev arcEndModel := ArcModel.prod (𝓡∂ 1)
abbrev ArcEndParameters := ArcParameters × unitInterval

/-- Retain the complete old three-dimensional normal labels, while lifting
the genuine scalar-normal calibration in the actual half-interval model.
Both inverse smoothness and the source/target are derived, not postulated. -/
def arcNormalLift
    (P : PartialDiffeomorph planeModel planeModel (ℝ×ℝ) (ℝ×ℝ) ∞)
    (hP : ∀z∈P.source,(P z).2=z.2) (w : ℝ) (hw : 0<w) :
    PartialDiffeomorph arcEndModel arcEndModel ArcEndParameters ArcEndParameters ∞ := by
  let Q := normalPreservingNativeLift P hP w hw
  have hQ (z : ℝ×unitInterval) : (Q z).2=z.2 := rfl
  have hiQ (z : ℝ×unitInterval) : (Q.symm z).2=z.2 := rfl
  let π : ArcEndParameters→ℝ×unitInterval := fun z => (z.1.1,z.2)
  have hπ : ContMDiff arcEndModel nativeModel ∞ π := by
    exact (contMDiff_fst.fst).prodMk contMDiff_snd
  refine {
    toFun := fun z => (((Q (π z)).1,z.1.2),z.2)
    invFun := fun z => (((Q.symm (π z)).1,z.1.2),z.2)
    source := π ⁻¹' Q.source
    target := π ⁻¹' Q.target
    map_source' := ?_
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    open_source := Q.open_source.preimage hπ.continuous
    open_target := Q.open_target.preimage hπ.continuous
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := ?_ }
  · intro z hz
    change ((Q (π z)).1,z.2)∈Q.target
    have heq : ((Q (π z)).1,z.2)=Q (π z) := Prod.ext rfl (hQ (π z)).symm
    rw [heq]
    exact Q.map_source hz
  · intro z hz
    change ((Q.symm (π z)).1,z.2)∈Q.source
    have heq : ((Q.symm (π z)).1,z.2)=Q.symm (π z) := Prod.ext rfl (hiQ (π z)).symm
    rw [heq]
    exact Q.map_target hz
  · intro z hz
    have heq : ((Q (π z)).1,z.2)=Q (π z) := Prod.ext rfl (hQ (π z)).symm
    have hid := Q.left_inv hz
    apply Prod.ext
    · apply Prod.ext
      · change (Q.symm ((Q (π z)).1,z.2)).1=z.1.1
        rw [heq]
        exact congrArg Prod.fst hid
      · rfl
    · rfl
  · intro z hz
    have heq : ((Q.symm (π z)).1,z.2)=Q.symm (π z) := Prod.ext rfl (hiQ (π z)).symm
    have hid := Q.right_inv hz
    apply Prod.ext
    · apply Prod.ext
      · change (Q ((Q.symm (π z)).1,z.2)).1=z.1.1
        rw [heq]
        exact congrArg Prod.fst hid
      · rfl
    · rfl
  · have h := Q.contMDiffOn.comp hπ.contMDiffOn (fun _ hz => hz)
    have hf : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞
        (fun z => (Q (π z)).1) (π ⁻¹' Q.source) :=
      contMDiff_fst.comp_contMDiffOn h
    exact (hf.prodMk (contMDiff_fst.snd.contMDiffOn)).prodMk contMDiff_snd.contMDiffOn
  · have h := Q.symm.contMDiffOn.comp hπ.contMDiffOn (fun _ hz => hz)
    have hf : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞
        (fun z => (Q.symm (π z)).1) (π ⁻¹' Q.target) :=
      contMDiff_fst.comp_contMDiffOn h
    exact (hf.prodMk (contMDiff_fst.snd.contMDiffOn)).prodMk contMDiff_snd.contMDiffOn

theorem arcNormalLift_apply
    (P : PartialDiffeomorph planeModel planeModel (ℝ×ℝ) (ℝ×ℝ) ∞)
    (hP : ∀z∈P.source,(P z).2=z.2) (w : ℝ) (hw : 0<w) (z : ArcEndParameters) :
    arcNormalLift P hP w hw z=
      (((P (z.1.1,w*(z.2:ℝ))).1,z.1.2),z.2) := rfl

theorem arcNormalLift_source
    (P : PartialDiffeomorph planeModel planeModel (ℝ×ℝ) (ℝ×ℝ) ∞)
    (hP : ∀z∈P.source,(P z).2=z.2) (w : ℝ) (hw : 0<w) (z : ArcEndParameters) :
    z∈(arcNormalLift P hP w hw).source ↔ (z.1.1,w*(z.2:ℝ))∈P.source := Iff.rfl

end Poincare4D.NativeArcNormalLift
