import Submission.P4D.Port436
import Submission.P4D.ThinHandleLift
import Submission.P4D.NormedBallAmbientTransport

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Metric Topology
open LashofCompactNormalThickening

namespace LashofLowerHandleRectangles

private theorem product_closedBall {F : Type*} [NormedAddCommGroup F] :
    closedBall (0:ℝ × F) 1 = Icc (-1:ℝ) 1 ×ˢ closedBall (0:F) 1 := by
  ext x
  simp only [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,max_le_iff,
    mem_prod,mem_Icc,abs_le]

private theorem homeomorph_image_preimage {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₜ N) (S : Set N) :
    e '' (e ⁻¹' S) = S := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    exact ⟨e.symm x,by simpa using hx,e.apply_symm_apply x⟩

/-- An actual full one-handle is converted to rectangular free coordinates;
the resulting map acts on the entire original ambient four-space. -/
theorem exists_one_coordinates :
    ∃ e : Poincare4D.Euclidean4 ≃ₜ (ℝ × (ℝ × LashofTwoHandleGeometry.Plane)),
      e '' LashofHandleContract.handleCore =
        thick (closedBall (0:ℝ) 1) (closedBall (0:LashofTwoHandleGeometry.Plane) 1) ∧
      e '' LashofHandleContract.attaching =
        thick (sphere (0:ℝ) 1) (closedBall (0:LashofTwoHandleGeometry.Plane) 1) := by
  let a : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (ℝ × LashofTwoHandleGeometry.Plane) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [LashofTwoHandleGeometry.Plane])
  obtain ⟨H,hH⟩ := Poincare4D.NormedBallAmbientTransport.exists_homeomorph_closedUnitBall a
  let c := LashofPhysicalCoreCompression.oneCoordinates
  have hK : c '' LashofHandleContract.handleCore =
      closedBall (0:ℝ) 1 ×ˢ closedBall (0:EuclideanSpace ℝ (Fin 3)) 1 := by
    have hp : c ⁻¹' (closedBall (0:ℝ) 1 ×ˢ closedBall (0:EuclideanSpace ℝ (Fin 3)) 1) =
        LashofHandleContract.handleCore := by
      ext x
      simp only [c,LashofPhysicalCoreCompression.oneCoordinates,LashofHandleContract.handleCore,
        mem_preimage,mem_prod,mem_closedBall_zero_iff,Real.norm_eq_abs]
      rfl
    rw [← hp]
    exact homeomorph_image_preimage _ _
  have hX : c '' LashofHandleContract.attaching =
      sphere (0:ℝ) 1 ×ˢ closedBall (0:EuclideanSpace ℝ (Fin 3)) 1 := by
    have hp : c ⁻¹' (sphere (0:ℝ) 1 ×ˢ closedBall (0:EuclideanSpace ℝ (Fin 3)) 1) =
        LashofHandleContract.attaching := by
      ext x
      simp only [c,LashofPhysicalCoreCompression.oneCoordinates,LashofHandleContract.attaching,
        mem_preimage,mem_prod,mem_sphere_zero_iff_norm,mem_closedBall_zero_iff,
        Real.norm_eq_abs]
      rfl
    rw [← hp]
    exact homeomorph_image_preimage _ _
  refine ⟨c.trans ((Homeomorph.refl ℝ).prodCongr H),?_,?_⟩
  · change (Prod.map id H ∘ c) '' _ = _
    calc
      _ = Prod.map id H '' (c '' LashofHandleContract.handleCore) := (image_image _ _ _).symm
      _ = _ := by rw [hK,Set.prodMap_image_prod,image_id,hH,product_closedBall]; rfl
  · change (Prod.map id H ∘ c) '' _ = _
    calc
      _ = Prod.map id H '' (c '' LashofHandleContract.attaching) := (image_image _ _ _).symm
      _ = _ := by rw [hX,Set.prodMap_image_prod,image_id,hH,product_closedBall]; rfl

/-- The actual full two-handle similarly supplies the thin three-handle half. -/
theorem exists_two_coordinates :
    ∃ e : LashofTwoHandleGeometry.Space ≃ₜ
        (LashofTwoHandleGeometry.Plane × (ℝ × LashofThreeHandleGeometry.Free)),
      e '' LashofTwoHandleGeometry.core =
        thick (closedBall (0:LashofTwoHandleGeometry.Plane) 1)
          (closedBall (0:LashofThreeHandleGeometry.Free) 1) ∧
      e '' LashofTwoHandleGeometry.attaching =
        thick (sphere (0:LashofTwoHandleGeometry.Plane) 1)
          (closedBall (0:LashofThreeHandleGeometry.Free) 1) := by
  let a : LashofTwoHandleGeometry.Plane ≃L[ℝ] (ℝ × LashofThreeHandleGeometry.Free) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [LashofTwoHandleGeometry.Plane,LashofThreeHandleGeometry.Free])
  obtain ⟨H,hH⟩ := Poincare4D.NormedBallAmbientTransport.exists_homeomorph_closedUnitBall a
  have hK : LashofTwoHandleGeometry.core =
      closedBall (0:LashofTwoHandleGeometry.Plane) 1 ×ˢ closedBall (0:LashofTwoHandleGeometry.Plane) 1 := by
    ext x
    simp only [LashofTwoHandleGeometry.core,mem_prod,mem_closedBall_zero_iff,mem_ofPred_eq]
  have hX : LashofTwoHandleGeometry.attaching =
      sphere (0:LashofTwoHandleGeometry.Plane) 1 ×ˢ closedBall (0:LashofTwoHandleGeometry.Plane) 1 := by
    ext x
    simp only [LashofTwoHandleGeometry.attaching,mem_prod,mem_sphere_zero_iff_norm,
      mem_closedBall_zero_iff,mem_ofPred_eq]
  refine ⟨(Homeomorph.refl LashofTwoHandleGeometry.Plane).prodCongr H,?_,?_⟩
  · change Prod.map id H '' _ = _
    rw [hK,Set.prodMap_image_prod,image_id,hH,product_closedBall]
    rfl
  · change Prod.map id H '' _ = _
    rw [hX,Set.prodMap_image_prod,image_id,hH,product_closedBall]
    rfl

#print axioms product_closedBall
#print axioms homeomorph_image_preimage
#print axioms exists_one_coordinates
#print axioms exists_two_coordinates
end LashofLowerHandleRectangles
