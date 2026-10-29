import CrossParentInversePhysicalCore
import PhysicalPositiveCompatibilityCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Filter Topology
open scoped ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient)

theorem oldRootCrossPositiveCompatibilityTarget_holds : oldRootCrossPositiveCompatibilityTarget := by
  intro T v D b
  cases b with
  | none =>
    constructor
    · apply positiveCompatOn_of_empty
      intro p q h
      obtain ⟨_,a,ha,_⟩ := ThreeStageSmoothAtlas.par_cross D rfl p q h
      exact absurd ha.symm (Option.some_ne_none a)
    · apply positiveCompatOn_of_empty
      intro q p h
      obtain ⟨_,a,ha,_⟩ := ThreeStageSmoothAtlas.par_cross D rfl p q h.symm
      exact absurd ha.symm (Option.some_ne_none a)
  | some a =>
    constructor
    · apply positiveCompatOn_of_pointwise (fun p =>
        crossParentInv (T.sign 1 (T.children 1 v).1 (T.children 1 v).2) D.c₁ D.c₂
          (patchCoord (T.sign 1 (T.children 1 v).1) a p))
      intro p q h
      obtain ⟨him,a',ha,hpc⟩ := ThreeStageSmoothAtlas.par_cross D rfl p q h
      obtain rfl := Option.some.inj ha
      have hpc' : patchCoord (T.sign 1 (T.children 1 v).1) a p =
          crossParent (T.sign 1 (T.children 1 v).1 (T.children 1 v).2) q := hpc
      have hmem : patchCoord (T.sign 1 (T.children 1 v).1) a p ∈ ThreeStageSmoothAtlas.negImage D :=
        ⟨q.1,⟨q.2,him⟩,hpc'.symm⟩
      have h1 := (contDiff_patchCoord (T.sign 1 (T.children 1 v).1) a).contDiffAt (x := (p : Ambient))
      have h2 := (ThreeStageSmoothAtlas.contDiffOn_crossParentInvD D).contDiffAt ((ThreeStageSmoothAtlas.isOpen_negImage D).mem_nhds hmem)
      refine ⟨h2.comp (p : Ambient) h1,?_,?_⟩
      · change _ = crossParentInv _ _ _ (patchCoord _ _ (p : Ambient))
        rw [hpc',ThreeStageSmoothAtlas.crossParentInv_crossParent D q.2 him.le]
      · change 0 < LinearMap.det (fderiv ℝ
          ((crossParentInv (T.sign 1 (T.children 1 v).1 (T.children 1 v).2) D.c₁ D.c₂) ∘
            patchCoord (T.sign 1 (T.children 1 v).1) a) p).toLinearMap
        apply physical_comp_det_positive
        · exact h1.differentiableAt (by simp)
        · exact h2.differentiableAt (by simp)
        · rw [det_fderiv_patchCoord_eq_one]
          exact zero_lt_one
        · rw [hpc']
          exact (oldCrossParentInverseOrientationTarget_holds T v D q q.2 him).1
    · apply positiveCompatOn_of_pointwise (fun q => patchCoordInv (T.sign 1 (T.children 1 v).1) a
        (crossParent (T.sign 1 (T.children 1 v).1 (T.children 1 v).2) q))
      intro q p h
      obtain ⟨him,a',ha,hpc⟩ := ThreeStageSmoothAtlas.par_cross D rfl p q h.symm
      obtain rfl := Option.some.inj ha
      have hpc' : patchCoord (T.sign 1 (T.children 1 v).1) a p =
          crossParent (T.sign 1 (T.children 1 v).1 (T.children 1 v).2) q := hpc
      have h1 := (cda_crossParent (T.sign 1 (T.children 1 v).1 (T.children 1 v).2) him.ne)
      have h2 := (contDiff_patchCoordInv (T.sign 1 (T.children 1 v).1) a).contDiffAt
        (x := crossParent (T.sign 1 (T.children 1 v).1 (T.children 1 v).2) q)
      refine ⟨h2.comp (q : Ambient) h1,?_,?_⟩
      · rw [← hpc',patchCoordInv_patchCoord]
      · change 0 < LinearMap.det (fderiv ℝ
          (patchCoordInv (T.sign 1 (T.children 1 v).1) a ∘
            crossParent (T.sign 1 (T.children 1 v).1 (T.children 1 v).2)) q).toLinearMap
        apply physical_comp_det_positive
        · exact h1.differentiableAt (by simp)
        · exact h2.differentiableAt (by simp)
        · exact (oldCrossParentInverseOrientationTarget_holds T v D q q.2 him).2
        · rw [det_fderiv_patchCoordInv_eq_one]
          exact zero_lt_one

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.oldRootCrossPositiveCompatibilityTarget_holds
