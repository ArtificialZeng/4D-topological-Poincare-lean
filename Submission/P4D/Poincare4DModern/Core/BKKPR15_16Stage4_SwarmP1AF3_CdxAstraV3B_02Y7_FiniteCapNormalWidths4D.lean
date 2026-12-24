import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T3_FullFibersFromPrescribedGerms4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Prescribed normal widths on disjoint source balls of a single cap. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Thin the normal fiber by the prescribed factor on each half-radius disk.
The base point is preserved, so the open part of the cap stays off its
attaching boundary throughout the transition regions. -/
theorem cdxAstraV3B_cap_with_normal_widths
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {I : Type*} [Finite I]
    (c : I → Euc2) (r s : I → ℝ) (hr : ∀ i, 0 < r i)
    (hin : ∀ i, ball (c i) (r i) ⊆ OpenD2)
    (hpw : Pairwise fun i j => Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hs : ∀ i, 0 < s i) (hs1 : ∀ i, s i ≤ 1) :
    ∃ T : SmoothCap4D b, range T.disc.framing ⊆ range C.disc.framing ∧
      (∀ i (u v : Euc2), ‖u - c i‖ ≤ r i / 2 →
        T.disc.extMap (euc2ProdToEuc4 (u,v)) = C.disc.extMap (euc2ProdToEuc4 (u,s i • v))) ∧
      (∀ q : StandardHandle, (∀ i, r i ≤ ‖q.1.1 - c i‖) → T.disc.framing q = C.disc.framing q) := by
  classical
  let _ := Fintype.ofFinite I
  let e := Fintype.equivFin I
  obtain ⟨D,width,_,hWidth,_,hLocal,hExt,_,hRange,hOutside,hBij⟩ :=
    swarmW13_thin_disc_in_balls C.disc C.bij_fderiv (c ∘ e.symm) (r ∘ e.symm) (s ∘ e.symm)
      (fun i => hr _) (fun i => hin _) (fun _ _ hij => hpw (e.symm.injective.ne hij))
      (fun i => hs _) (fun i => hs1 _)
  have hFormula (u v : Euc2) : D.extMap (euc2ProdToEuc4 (u,v)) =
      C.disc.extMap (euc2ProdToEuc4 (u,width u • v)) := by
    have hf : euc4FstCLM (euc2ProdToEuc4 (u,v)) = u :=
      congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u,v))
    have hn : euc4SndCLM (euc2ProdToEuc4 (u,v)) = v :=
      congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u,v))
    rw [hExt,hf,hn]
  have hOpen : Disjoint (D.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range b.map) := by
    apply disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩
    let u := (p.1 : Euc2)
    let v := (p.2 : Euc2)
    have hv : ‖width u • v‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (hWidth u).1.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (hWidth u).1.le).trans
        (by simpa only [mul_one] using (hWidth u).2)
    let q : StandardHandle := (p.1,⟨width u • v,mem_closedBall_zero_iff.mpr hv⟩)
    have hEq : D.framing p = C.disc.framing q := by
      rw [← D.extMap_eq, ← C.disc.extMap_eq]
      exact hFormula u v
    rw [hEq]
    exact disjoint_left.mp C.open_disj_bdy ⟨q,hp,rfl⟩
  refine ⟨⟨D,hBij,hOpen⟩,hRange,?_,fun q hq => hOutside q (fun i => hq (e.symm i))⟩
  intro i u v hu
  have hw : width u = s i := by
    simpa only [comp_apply,Equiv.symm_apply_apply] using
      hLocal (e i) u (by simpa only [comp_apply,Equiv.symm_apply_apply] using hu)
  exact (hFormula u v).trans (by rw [hw])

#print axioms cdxAstraV3B_cap_with_normal_widths
end Poincare4DModern.Core
