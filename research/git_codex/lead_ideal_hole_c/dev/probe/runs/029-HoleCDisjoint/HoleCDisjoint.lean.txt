import HoleCFamily

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Set Metric
open Poincare4D.BingShrinking.Whitehead (Ambient solidTorus stageT)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapHalfWidth)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint leftEndpoint_lt_rightEndpoint)

namespace HoleCData
variable {P : List Bool → Set (List Step)} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
  {e : List Bool} {p : List Step} {lam₁ tol : ℝ}
  {Xc Xm : Type} [MetricSpace Xc] [MetricSpace Xm] {qc : ↥coreK → Xc} {qm : ↥coreK → Xm}
  {B : HoleCBase P θ e p lam₁ qc qm} (D : HoleCData B tol)

theorem chart_inj_params (hP : IsPathDesign P) (hp : p ∈ P e)
    (hqc : IsHoleCQuotient P θ e p qc) {i j : D.Idx} {q q' : Ambient}
    (hq : q ∈ solidTorus 1) (hq' : q' ∈ solidTorus 1) (heq : D.chart i q = D.chart j q') :
    D.ratio i q = D.ratio j q' ∧ D.facePoint i q = D.facePoint j q' := by
  have hi := D.ratio_valid i hq
  have hj := D.ratio_valid j hq'
  have hX := D.facePoint_mem hP hp i hq
  have hY := D.facePoint_mem hP hp j hq'
  rw [D.chart_apply, D.chart_apply] at heq
  exact holeCParam_inj hP qc hqc B.r_lt.le B.L_lt.le hi.1 hi.2.1 hj.1 hj.2.1
    hX.1 hY.1 hX.2 hY.2 (B.param_singleton hP hi.1 hi.2.1 hi.2.2 hX.1 hX.2)
    (B.param_core ⟨hj.1.le,hj.2.1⟩ hY.1 hY.2) heq

theorem chart_disjoint (hP : IsPathDesign P) (hp : p ∈ P e) (hqc : IsHoleCQuotient P θ e p qc) :
    Pairwise fun i j : D.Idx => Disjoint (D.chart i '' solidTorus 1) (D.chart j '' solidTorus 1) := by
  intro i j hne
  rw [Set.disjoint_left]
  rintro _ ⟨q,hq,rfl⟩ ⟨q',hq',heq⟩
  obtain ⟨hR,hX⟩ := D.chart_inj_params hP hp hqc hq hq' heq.symm
  have hf : D.face i = D.face j := by
    have hh := congrArg (fun X : Ambient => X.2.1) hX
    rw [D.facePoint_height, D.facePoint_height] at hh
    have hl := leftEndpoint_lt_rightEndpoint e
    cases hi : D.face i <;> cases hj : D.face j <;> simp only [hi,hj,holeCFaceLevel,Bool.false_eq_true,↓reduceIte] at hh ⊢ <;>
      first | rfl | exfalso; linarith
  have hs : D.side i = D.side j := by
    have hi := D.ratio_mem i hq
    have hj := D.ratio_mem j hq'
    have hd := D.delta_pos
    rw [← hR] at hj
    cases hi' : D.side i <;> cases hj' : D.side j <;>
      simp only [hi',hj',n0,n3,Bool.false_eq_true,↓reduceIte] at hi hj ⊢ <;>
      first | rfl | exfalso; linarith [hi.1,hi.2,hj.1,hj.2]
  have ht : D.tube i = D.tube j := by
    by_contra hn
    have hti := D.facePoint_tube i hq
    have htj := D.facePoint_tube j hq'
    rw [← hX] at htj
    have hj : D.tube j ∈ holeCModelIdx P e p (D.face i) D.K := by
      have hj := j.2.1
      change D.tube j ∈ holeCModelIdx P e p (D.face j) D.K at hj
      rwa [← hf] at hj
    exact Set.disjoint_left.1 ((isPieceSystem_holeCModel hP hp (D.face i)).disjoint D.K
      (D.tube i) i.2.1 (D.tube j) hj hn) hti htj
  have hst : D.step i ≠ D.step j := by
    intro he
    apply hne
    exact Subtype.ext (Prod.ext hf (Prod.ext hs (Prod.ext ht he)))
  obtain ⟨v,hv⟩ := i.2.2
  obtain ⟨v',hv'⟩ := j.2.2
  have hvi : (p ++ D.tube i) ++ D.step i :: v ∈ P (e ++ branchWord (holeCBranch (D.face i)) (D.K+1+1)) := by
    change p ++ (D.tube i ++ D.step i :: v) ∈ P (e ++ branchWord (holeCBranch (D.face i)) (D.K+1+1)) at hv
    simpa only [List.append_assoc] using hv
  have hvj : (p ++ D.tube i) ++ D.step j :: v' ∈ P (e ++ branchWord (holeCBranch (D.face i)) (D.K+1+1)) := by
    change p ++ (D.tube j ++ D.step j :: v') ∈ P (e ++ branchWord (holeCBranch (D.face j)) (D.K+1+1)) at hv'
    simpa only [← hf,← ht,List.append_assoc] using hv'
  obtain ⟨hn,hk⟩ := first_step_anti hP hvi hvj hst
  have hqi : ‖q.2.2‖ ≤ 1 := (norm_snd_le q.2).trans hq
  have hqj : ‖q'.2.2‖ ≤ 1 := (norm_snd_le q'.2).trans hq'
  have hsp : pathMap (D.tube i) (outer (D.step i) (q.1,q.2.2)) =
      pathMap (D.tube j) (outer (D.step j) (q'.1,q'.2.2)) :=
    congrArg (fun X : Ambient => (X.1,X.2.2)) hX
  rw [← ht] at hsp
  have ho := pathMap_injOn (D.tube i)
    (openT_subset_stageT (outer_unit_mem_openT (D.step i) (x := (q.1,q.2.2)) hqi))
    (openT_subset_stageT (outer_unit_mem_openT (D.step j) (x := (q'.1,q'.2.2)) hqj)) hsp
  exact outer_unit_ne hn hk hqi hqj ho

theorem chart_frontier_disjoint (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}
    (hρ : ∀ e, ρ e < rightEndpoint e-leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    (hp : p ∈ P e) (hqc : IsHoleCQuotient P θ e p qc) (i : D.Idx) :
    Disjoint (D.chart i '' solidTorus 1) (frontier (qc '' holeSet e p)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q,hq,rfl⟩ hfront
  rw [D.chart_apply] at hfront
  have hX := D.facePoint_mem hP hp i hq
  have hv := D.ratio_valid i hq
  have hw := D.ratio_mem i hq
  have hd := D.delta_pos
  have hS := B.param_singleton hP hv.1 hv.2.1 hv.2.2 hX.1 hX.2
  cases hi : D.side i
  · have h1 : D.ratio i q < 1 := by
      have hh := hw.2
      simp only [hi,n3,Bool.false_eq_true,↓reduceIte] at hh
      linarith
    have hint := holeCParam_mem_interior_image hP hne hρ hF hp qc hqc hS
      (holeRay_mem_interior_closedHole B.r_lt hv.1 h1 hX.1 hX.2)
    exact hfront.2 hint
  · have h1 : 1 < D.ratio i q := by
      have hh := hw.1
      simp only [hi,n0,Bool.false_eq_true,↓reduceIte] at hh
      linarith
    have hout := holeCParam_notMem_image qc hqc h1 hX.1 (B.param_core ⟨hv.1.le,hv.2.1⟩ hX.1 hX.2) hS.1.2
    exact hout ((isClosed_holeCImage qc hqc).frontier_subset hfront)
end HoleCData
end Poincare4D.IdealDesign
