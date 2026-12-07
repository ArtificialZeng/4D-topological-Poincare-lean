import Poincare4DModern.Core.BKKPR15_16Stage4V3GenusOneMeridian4D

/-! Concrete inward-match of the actual genus-one model stage with the
old fully regular collar. This checks the whole closed inward annulus
and explicitly derives open inner containment. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem exists_genusOne_root_inward_v3
    (S : SmoothModelSurfaceStage4D genusOneBaseBoundaryA3) (hg : S.toThickened.genus=1)
    (ψ : SmoothEucDiffeo 2)
    (houter : ∀ x : Euc2, 1≤‖x‖ → ψ.toEquiv x=x)
    (hhole : ∀ x : Euc2, ‖x‖≤1/16 → ψ.toEquiv x=x)
    (hbase : S.baseMap = fun z => genusOneBaseMapA3 (euc2ProdToEuc4
      (ψ.toEquiv (euc4FstCLM z),euc4SndCLM z))) :
    ∃ e : Euc2 ≃ₜ Euc2,
      ContDiff ℝ ∞ (e : Euc2 → Euc2) ∧
      ContDiff ℝ ∞ (e.symm : Euc2 → Euc2) ∧
      e '' ClosedD2 = ClosedD2 ∧
      (∀ z ∈ BoundaryS1, e z = z) ∧
      (∀ (p : outerCollarAnnulus), ‖(p.1.1:Euc2)‖ ≤ 1/2 →
        nvV3OuterCollar.collarMap p =
          S.baseMap (euc2ProdToEuc4 (e ((2:ℝ) • p.1.1.1),p.1.2.1))) ∧
      (∀ (p : outerCollarAnnulus), ‖(p.1.1:Euc2)‖ ≤ 1/2 →
        ∀ j : Fin S.toThickened.genus, punctureRadius S.toThickened.genus <
          ‖e ((2:ℝ) • p.1.1.1)-punctureCenter S.toThickened.genus j‖) ∧
      nvV3OuterCollar.collarMap '' outerCollarInnerOpen ⊆ S.toThickened.intSet := by
  let e : Euc2 ≃ₜ Euc2 :=
    ⟨ψ.toEquiv.symm,ψ.contDiff_invFun.continuous,ψ.contDiff_toFun.continuous⟩
  have he (z : Euc2) : ψ.toEquiv (e z)=z := ψ.toEquiv.apply_symm_apply z
  obtain ⟨hUnit,_,hOpen,hHole⟩ := nvV3_normalizer_closed_ranges ψ houter hhole
  have heUnit (z : Euc2) : ‖e z‖≤1 ↔ ‖z‖≤1 := by
    rw [← hUnit (e z),he]
  have heOpen (z : Euc2) : ‖e z‖<1 ↔ ‖z‖<1 := by
    rw [← hOpen (e z),he]
  have heHole (z : Euc2) : 1/16<‖e z‖ ↔ 1/16<‖z‖ := by
    rw [← hHole (e z),he]
  have hmatch (p : outerCollarAnnulus) :
      nvV3OuterCollar.collarMap p =
        S.baseMap (euc2ProdToEuc4 (e ((2:ℝ) • p.1.1.1),p.1.2.1)) := by
    rw [nvV3OuterCollar_exact,hbase]
    change _ = genusOneBaseMapA3 (euc2ProdToEuc4
      (ψ.toEquiv (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2))
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,he]
  have hpunct (p : outerCollarAnnulus) (j : Fin S.toThickened.genus) :
      punctureRadius S.toThickened.genus <
        ‖e ((2:ℝ) • p.1.1.1)-punctureCenter S.toThickened.genus j‖ := by
    rw [nvV3_punctureRadius_one hg,nvV3_punctureCenter_one hg j,sub_zero,heHole]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    have hp : (1/4:ℝ) ≤ ‖(p.1.1:Euc2)‖ := p.2
    linarith
  refine ⟨e,ψ.contDiff_invFun,ψ.contDiff_toFun,?_,?_,fun p _ => hmatch p,fun p _ j => hpunct p j,?_⟩
  · ext z; constructor
    · rintro ⟨w,hw,rfl⟩
      rw [mem_closedBall_zero_iff,heUnit]
      exact mem_closedBall_zero_iff.mp hw
    · intro hz
      refine ⟨e.symm z,mem_closedBall_zero_iff.mpr ?_,e.apply_symm_apply z⟩
      exact (heUnit _).mp (by rw [e.apply_symm_apply]; exact mem_closedBall_zero_iff.mp hz)
  · intro z hz
    apply ψ.toEquiv.injective
    rw [he,houter z (mem_sphere_zero_iff_norm.mp hz).ge]
  · rintro _ ⟨p,hp,rfl⟩
    have hn : ‖(2:ℝ) • p.1.1.1‖<1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
      have h := hp.2.1
      linarith
    have hnorm := (heOpen _).mpr hn
    let q : StandardHandle := 
      (⟨e ((2:ℝ) • p.1.1.1),mem_closedBall_zero_iff.mpr hnorm.le⟩,p.1.2)
    have hq : q∈handleInterior ∩ {p : StandardHandle | ∀ j : Fin S.toThickened.genus,
        punctureRadius S.toThickened.genus < ‖(p.1:Euc2)-punctureCenter S.toThickened.genus j‖} := by
      exact ⟨⟨mem_ball_zero_iff.mpr hnorm,mem_ball_zero_iff.mpr hp.2.2⟩,hpunct p⟩
    rw [S.intSet_eq,hmatch]
    exact Or.inl (Or.inl ⟨_,⟨q,hq,rfl⟩,rfl⟩)

#print axioms exists_genusOne_root_inward_v3
end Poincare4DModern.Core
