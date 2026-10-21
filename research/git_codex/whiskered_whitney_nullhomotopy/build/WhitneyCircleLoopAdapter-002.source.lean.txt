import WhiskeredSphereTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric ContinuousMap
open scoped unitInterval

namespace Poincare4D.WhiskeredWhitney
universe w
open ActualWhitneyCircle

/-- A homotopy of the actual two arcs relative to their endpoints deforms
only the upper semicircle of the ORIGINAL circleMap. Endpoint stationarity
is exactly the gluing condition at the two real-axis points. -/
def circleHomotopyToRight {V : Type w} [TopologicalSpace V] (A : CleanArcPair V)
    (H : (cleanLeftPath A).Homotopy (cleanRightPath A)) :
    (circleMap A).Homotopy (A.right.comp ⟨circleTime,continuous_circleTime⟩) where
  toFun z := if 0 ≤ (z.2 : ℂ).im then H (z.1,circleTime z.2) else A.right (circleTime z.2)
  continuous_toFun := by
    apply (H.continuous.comp (continuous_fst.prodMk
      (continuous_circleTime.comp continuous_snd))).if_le
      (A.right.continuous.comp (continuous_circleTime.comp continuous_snd))
      continuous_const ((Complex.continuous_im.comp continuous_subtype_val).comp continuous_snd)
    intro z hz
    change H (z.1,circleTime z.2) = A.right (circleTime z.2)
    rcases circleTime_eq_of_im_zero z.2 hz.symm with ht|ht
    · rw [ht,Path.Homotopy.source]
      exact A.start
    · rw [ht,Path.Homotopy.target]
      exact A.finish
  map_zero_left := by
    intro z
    change (if 0 ≤ (z : ℂ).im then H (0,circleTime z) else A.right (circleTime z)) = _
    rw [H.apply_zero]
    rfl
  map_one_left := by
    intro z
    change (if 0 ≤ (z : ℂ).im then H (1,circleTime z) else A.right (circleTime z)) = _
    rw [H.apply_one]
    exact ite_self _

/-- Convert the actual Whitney-loop nullhomotopy into a nullhomotopy of the
unchanged Circle map. The final factor through unitInterval is contractible;
no simple-connectivity assumption is made on the ambient V. -/
theorem circleMap_nullhomotopic_of_loop_null {V : Type w} [TopologicalSpace V]
    (A : CleanArcPair V) (h : (cleanWhitneyLoop A).Homotopic (Path.refl (A.left 0))) :
    (circleMap A).Nullhomotopic := by
  obtain ⟨H⟩ := homotopic_of_loop_null (cleanLeftPath A) (cleanRightPath A) h
  let _ : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
  have hr : A.right.Nullhomotopic := by
    simpa only [ContinuousMap.comp_id] using (id_nullhomotopic unitInterval).comp_right A.right
  obtain ⟨z,⟨K⟩⟩ := hr.comp_left (⟨circleTime,continuous_circleTime⟩ : C(Circle,unitInterval))
  exact ⟨z,⟨(circleHomotopyToRight A H).trans K⟩⟩

theorem whitneyCircleLoopAdapterTarget_holds : whitneyCircleLoopAdapterTarget.{w} := by
  intro V _ A h
  have hn := circleMap_nullhomotopic_of_loop_null A h
  exact ⟨hn,Poincare.Topology.exists_disk_extension_of_nullhomotopic (circleMap A) hn⟩

end Poincare4D.WhiskeredWhitney
