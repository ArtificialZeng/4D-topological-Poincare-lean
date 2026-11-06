import NativeWhitneyAddedCellMeridianLiteral

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology

namespace Poincare4D.ActualNativeWhitneyAddedCellMeridian
open ActualDoublePointPlumbing (closedPolydisk H0)
open ActualOriginalClosedMixedPairs (rightCore)
open ActualOriginalFiniteMixedPlumbing (mixedCell)

/-- Restrict the actual closed-cell recognition map on both sides. The
literal left inverse-chart formula determines the marked meridian. -/
theorem nativeWhitneyAddedCellMeridianTarget_holds :
    nativeWhitneyAddedCellMeridianTarget := by
  intro X ι _ _ _ _ S g R E i j D C a s V d x hs P r physical model
  let chart := P.plumbing.plumbing.normalForm.chart
  let T := P.recognition.toModel
  have hAxis (z : mixedCell P.plumbing) : z.val ∈ range S ↔ (T z).val.1 = 0 := by
    have hzT : (T z).val = chart z.val := P.recognition.toModel_apply z
    constructor
    · intro hz
      have h : chart z.val ∈ rightCore r := by
        rw [← P.sphere_model_image]
        exact ⟨z.val, ⟨hz, z.property⟩, rfl⟩
      rw [hzT]
      exact h.2
    · intro hz
      have h : (T z).val ∈ rightCore r := ⟨(T z).property, hz⟩
      rw [← P.sphere_model_image] at h
      obtain ⟨y, hy, hxy⟩ := h
      have hT : T (⟨y, hy.2⟩ : mixedCell P.plumbing) = T z :=
        Subtype.ext ((P.recognition.toModel_apply _).trans hxy)
      have heq : y = z.val := congrArg Subtype.val (T.injective hT)
      exact heq ▸ hy.1
  let intoCell (z : physical) : mixedCell P.plumbing := ⟨z.val, z.property.1⟩
  let intoPolydisk (u : model) : closedPolydisk r := ⟨u.val, u.property.1.1, u.property.2⟩
  have hTo (z : physical) : (T (intoCell z)).val ∈ model := by
    refine ⟨⟨(T (intoCell z)).property.1, ?_⟩, (T (intoCell z)).property.2⟩
    intro h
    exact z.property.2 ((hAxis (intoCell z)).2 (mem_singleton_iff.mp h))
  have hInv (u : model) : (T.symm (intoPolydisk u)).val ∈ physical := by
    refine ⟨(T.symm (intoPolydisk u)).property, ?_⟩
    intro hz
    have h := (hAxis (T.symm (intoPolydisk u))).1 hz
    rw [T.apply_symm_apply] at h
    exact u.property.1.2 (mem_singleton_iff.mpr h)
  have hIntoCell : Continuous intoCell := continuous_subtype_val.subtype_mk _
  have hIntoPolydisk : Continuous intoPolydisk := continuous_subtype_val.subtype_mk _
  let F : physical ≃ₜ model := {
    toFun := fun z => ⟨(T (intoCell z)).val, hTo z⟩
    invFun := fun u => ⟨(T.symm (intoPolydisk u)).val, hInv u⟩
    left_inv := by
      intro z
      apply Subtype.ext
      change (T.symm (T (intoCell z))).val = (intoCell z).val
      rw [T.symm_apply_apply]
    right_inv := by
      intro u
      apply Subtype.ext
      change (T (T.symm (intoPolydisk u))).val = (intoPolydisk u).val
      rw [T.apply_symm_apply]
    continuous_toFun := ((continuous_subtype_val.comp T.continuous).comp hIntoCell).subtype_mk _
    continuous_invFun := ((continuous_subtype_val.comp T.symm.continuous).comp hIntoPolydisk).subtype_mk _ }
  have hF (z : physical) : (F z).val = chart z.val :=
    P.recognition.toModel_apply (intoCell z)
  refine ⟨F, hF, ?_⟩
  intro u hu
  have hr : 0 < r := P.plumbing.plumbing.radius_pos
  have huB : u ∈ closedBall (0 : ℂ) r := sphere_subset_closedBall hu
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr.le
  have hp : (u, 0) ∈ closedPolydisk r := ⟨huB, h0⟩
  have hnz : u ≠ 0 := by
    intro h
    have hr0 : (0 : ℝ) = r := by simpa only [h, dist_self] using (mem_sphere.mp hu)
    exact (ne_of_lt hr) hr0
  have hLeft : H0 P.plumbing.plumbing.normalForm (u, 0) = d (x + u) :=
    P.plumbing.plumbing.left_eq u huB
  have hCell : d (x + u) ∈ mixedCell P.plumbing := by
    rw [← hLeft]
    exact Or.inl ⟨(u, 0), hp, rfl⟩
  have hChart : chart (d (x + u)) = (u, 0) := by
    rw [← hLeft]
    exact chart.toOpenPartialHomeomorph.right_inv (P.plumbing.plumbing.closed_target hp)
  have hnS : d (x + u) ∉ range S := by
    intro hS
    have h := (hAxis (⟨d (x + u), hCell⟩ : mixedCell P.plumbing)).1 hS
    have he : (T (⟨d (x + u), hCell⟩ : mixedCell P.plumbing)).val = (u, 0) :=
      (P.recognition.toModel_apply _).trans hChart
    rw [he] at h
    exact hnz h
  exact ⟨⟨hCell, hnS⟩, (hF _).trans hChart⟩

end Poincare4D.ActualNativeWhitneyAddedCellMeridian
#print axioms Poincare4D.ActualNativeWhitneyAddedCellMeridian.nativeWhitneyAddedCellMeridianTarget_holds
