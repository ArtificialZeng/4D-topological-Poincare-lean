import A9XInteriorAtlas5
import A9XOrdinaryRoot5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Topology
open scoped ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree)

theorem interiorHandleChart_bijective_transition {Q : LevelTree} (S : SmoothStage Q 2)
    (flip : Handle Q → Bool) (x y z : Handle Q)
    (hx : z ∈ (interiorHandleChart S flip x).source)
    (hy : z ∈ (interiorHandleChart S flip y).source) :
    Function.Bijective (fderiv ℝ ((interiorHandleChart S flip y) ∘
      (interiorHandleChart S flip x).symm) (interiorHandleChart S flip x z)) := by
  let X := interiorHandleChart S flip x
  let Y := interiorHandleChart S flip y
  let F := Y ∘ X.symm
  let G := X ∘ Y.symm
  let u := X z
  have hU : u ∈ X.target ∩ X.symm ⁻¹' Y.source := by
    refine ⟨X.map_source hx,?_⟩
    change X.symm (X z) ∈ Y.source
    rw [X.left_inv hx]
    exact hy
  have hV : F u ∈ Y.target ∩ Y.symm ⁻¹' X.source := by
    change Y (X.symm (X z)) ∈ Y.target ∩ Y.symm ⁻¹' X.source
    rw [X.left_inv hx]
    refine ⟨Y.map_source hy,?_⟩
    change Y.symm (Y z) ∈ X.source
    rwa [Y.left_inv hy]
  have hO : IsOpen (X.target ∩ X.symm ⁻¹' Y.source) :=
    X.symm.isOpen_inter_preimage Y.open_source
  have hP : IsOpen (Y.target ∩ Y.symm ⁻¹' X.source) :=
    Y.symm.isOpen_inter_preimage X.open_source
  have hF : DifferentiableAt ℝ F u :=
    ((interiorHandleChart_smooth S flip x y).contDiffAt (hO.mem_nhds hU)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ G (F u) :=
    ((interiorHandleChart_smooth S flip y x).contDiffAt (hP.mem_nhds hV)).differentiableAt (by simp)
  have he : G ∘ F =ᶠ[𝓝 u] id := by
    filter_upwards [hO.mem_nhds hU] with w hw
    change X (Y.symm (Y (X.symm w))) = w
    rw [Y.left_inv hw.2,X.right_inv hw.1]
  have hd : (fderiv ℝ G (F u)).comp (fderiv ℝ F u) = ContinuousLinearMap.id ℝ FourSpace := by
    rw [← fderiv_comp u hG hF,he.fderiv_eq,fderiv_id]
  have hI : Function.Injective (fderiv ℝ F u) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h := congrArg (fun D : FourSpace →L[ℝ] FourSpace => D v) hd
    simpa [ContinuousLinearMap.comp_apply,hv] using h.symm
  exact ⟨hI,LinearMap.injective_iff_surjective.mp hI⟩

theorem interiorHandleChart_determinant_ne_zero {Q : LevelTree} (S : SmoothStage Q 2)
    (flip : Handle Q → Bool) (x y z : Handle Q)
    (hx : z ∈ (interiorHandleChart S flip x).source)
    (hy : z ∈ (interiorHandleChart S flip y).source) :
    LinearMap.det (fderiv ℝ ((interiorHandleChart S flip y) ∘
      (interiorHandleChart S flip x).symm) (interiorHandleChart S flip x z)).toLinearMap ≠ 0 := by
  let A := (fderiv ℝ ((interiorHandleChart S flip y) ∘
      (interiorHandleChart S flip x).symm) (interiorHandleChart S flip x z)).toLinearMap
  have h : Function.Bijective A := interiorHandleChart_bijective_transition S flip x y z hx hy
  exact fun hz => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr h.1)

theorem stageInteriorInHandle_actual {Q : LevelTree} (S : SmoothStage Q 2)
    (a : FiniteBranchingPlumbingTower.PortIndex Q 1) :
    (joinedCore a 0).val.val ∈ stageInteriorInHandle Q :=
  ⟨(joinedCore a 0).val,joinTrack_off_physicalBoundary S a 1 0,rfl⟩

end Poincare4D.A9X
