import LocalPointInverse

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofFormalSpatialGerms LashofFormalPointLocalInverse

#check @LashofFormalPointLocalInverse.exists_regular_point_inverse
#print axioms LashofFormalPointLocalInverse.intrinsicRepresentative
#print axioms LashofFormalPointLocalInverse.openImageHomeomorph
#print axioms LashofFormalPointLocalInverse.exists_regular_point_inverse

private def originalIdentity : FormalRepresentative (E := ℝ) Unit ℝ ℝ ({0} : Set ℝ) :=
  regularDifferentialRepresentative
    (LashofRegularGerms.inclusion (⊤ : TopologicalSpace.Opens ℝ) (subset_univ _))

/-- Actual nonempty original-space calibration: the produced regular family
recovers the identity on a uniform neighbourhood, not only its central value. -/
example : ∃ (g : LashofRegularGerms.Representative Unit ℝ ℝ ({0} : Set ℝ))
    (W : TopologicalSpace.Opens ℝ) (_h0 : (0:ℝ) ∈ W) (hWg : W ≤ g.domain),
    ∀ (a : Unit) (y : W), g.family.eval (a,⟨y.val,hWg y.property⟩) = y.val := by
  obtain ⟨g,W,h0,hWF,hWg,_hc,hv⟩ := exists_regular_point_inverse originalIdentity
  refine ⟨g,W,h0,hWg,?_⟩
  intro a y
  have h := (hv a y).2.2
  rw [ambientDifferential_apply (E := ℝ) g.domain g.family _ (hWg y.property)] at h
  have hF : originalIdentity.map.toFun
      (originFibrePoint originalIdentity.domain (originalIdentity.contains (mem_singleton 0)) a y.val) =
      (0,y.val) := by
    exact ambientDifferential_apply (E := ℝ) (⊤ : TopologicalSpace.Opens ℝ)
      (LashofHandleContract.RegularFamily.inclusion Unit ⊤) _ (mem_univ _)
  exact congrArg Prod.snd (h.trans hF)
