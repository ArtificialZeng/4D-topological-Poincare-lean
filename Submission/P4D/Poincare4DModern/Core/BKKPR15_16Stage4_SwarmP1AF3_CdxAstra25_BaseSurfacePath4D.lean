import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_03_Stage1AndStage2MeridianCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_14_RetainedBasePath4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Paths along the actual stage-one torus core and retained Whitney sheet. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private theorem retained_disc_join {n : ℕ} {c : Fin n → Euc 2} {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) (hin : ∀ i, ‖c i‖ + d i < 1)
    (hg : Pairwise fun i j => d i + d j < ‖c i - c j‖)
    (a b : ClosedD2) (ha : ∀ i, d i ≤ ‖a.1 - c i‖) (hb : ∀ i, d i ≤ ‖b.1 - c i‖) :
    JoinedIn {u : ClosedD2 | ∀ i, d i ≤ ‖u.1 - c i‖} a b := by
  let clip (x : Euc 2) := (max 1 ‖x‖)⁻¹ • x
  have hc : Continuous clip :=
    ((continuous_const.max continuous_norm).inv₀ fun x =>
      ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).smul continuous_id
  have hfix (x : Euc 2) (hx : ‖x‖ ≤ 1) : clip x = x := by simp [clip,max_eq_left hx]
  have hone (x : Euc 2) (hx : 1 < ‖x‖) : ‖clip x‖ = 1 := by
    simp only [clip,max_eq_right hx.le,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans hx))]
  have hclip (x : Euc 2) : ‖clip x‖ ≤ 1 := by
    by_cases h : ‖x‖ ≤ 1
    · rwa [hfix x h]
    · exact (hone x (lt_of_not_ge h)).le
  obtain ⟨γ,hγ⟩ := cdx25B_exists_retainedBasePath (R := 2) (by norm_num) hd
    (fun i => (hin i).trans (by norm_num)) hg
    ((mem_closedBall_zero_iff.mp a.2).trans_lt (by norm_num))
    ((mem_closedBall_zero_iff.mp b.2).trans_lt (by norm_num)) ha hb
  let f (x : Euc 2) : ClosedD2 := ⟨clip x,mem_closedBall_zero_iff.mpr (hclip x)⟩
  have hf : Continuous f := hc.subtype_mk _
  have hfa : f a.1 = a := Subtype.ext (hfix a.1 (mem_closedBall_zero_iff.mp a.2))
  have hfb : f b.1 = b := Subtype.ext (hfix b.1 (mem_closedBall_zero_iff.mp b.2))
  let path : Path a b := ((γ.map hf).cast hfa.symm hfb.symm)
  refine ⟨path,fun t i => ?_⟩
  change d i ≤ ‖clip (γ t) - c i‖
  by_cases h : ‖γ t‖ ≤ 1
  · rw [hfix _ h]
    exact (hγ t).2 i
  · have ht := norm_sub_norm_le (clip (γ t)) (c i)
    rw [hone _ (lt_of_not_ge h)] at ht
    linarith [hin i]

/-- From any point of a stage-one punctured torus core one can follow that
core across its own seam, then stay on the retained zero section until
any specified retained Whitney point. Endpoints on the rims are allowed. -/
theorem cdxAstra25_torus_core_join_retained_Whitney
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ)
    (j : Fin (S1.C k).g) {y : M} (hy : y ∈ (S1.t k).torusMap j '' modelPuncturedTorusCore)
    (z : ClosedD2) (hz : ∀ i, (S1.δ k).1 i ≤ ‖z.1 - (S1.C k).u i‖) :
    JoinedIn ((S1.t k).torusMap j '' modelPuncturedTorusCore ∪
      (Qv.Q.S.whitney k).core '' {u : ClosedD2 | ∀ i, (S1.δ k).1 i ≤ ‖u.1 - (S1.C k).u i‖})
      y ((Qv.Q.S.whitney k).core z) := by
  obtain ⟨_,⟨⟨θ,φ⟩,hθφ,rfl⟩,rfl⟩ := hy
  obtain ⟨_,_,_,γ,_,_,_,_,_,_,_,_,_,hγ0,hγ1,hγ⟩ :=
    s32c_puncturedTorus_path_to_seam θ φ hθφ
  let raw (q : BoundaryS1 × BoundaryS1) := torusThickMap q.1.1 q.2.1 0
  have hc : Continuous raw := by
    unfold raw torusThickMap
    apply continuous_euc2ProdToEuc4.comp
    fun_prop
  have hdom (q : BoundaryS1 × BoundaryS1) (hq : q ∈ torusPunctured2D) :
      raw q ∈ (S1.t k).torusOpenDom j := (S1.t k).htor_dom j
        ⟨(q,⟨0,mem_closedBall_self zero_le_one⟩),⟨hq,trivial⟩,rfl⟩
  let endTor := (S1.t k).torusMap j (raw (γ 1))
  have hjoinTor : JoinedIn ((S1.t k).torusMap j '' modelPuncturedTorusCore)
      ((S1.t k).torusMap j (raw (θ,φ))) endTor := by
    refine ⟨⟨⟨fun t => (S1.t k).torusMap j (raw (γ t)),
      ((S1.t k).htor_cd j).continuousOn.comp_continuous (hc.comp γ.continuous)
        (fun t => hdom _ (hγ t))⟩,?_,rfl⟩,fun t => ⟨_,⟨γ t,hγ t,rfl⟩,rfl⟩⟩
    change (S1.t k).torusMap j (raw (γ 0)) = _
    rw [hγ0]
  let s := ((S1.t k).seamParam j).symm ⟨γ 1,hγ1⟩
  let a := (S1.C k).u j + (S1.δ k).1 j • s.1
  have hn : ‖(S1.δ k).1 j • s.1‖ = (S1.δ k).1 j := by
    rw [norm_smul,Real.norm_of_nonneg ((S1.C k).size_pos (S1.δ k) j).le,
      norm_eq_one_of_boundaryS1 s,mul_one]
  have ha : ‖a‖ ≤ 1 := (norm_add_le _ _).trans (by rw [hn]; exact ((S1.C k).size_in (S1.δ k) j).le)
  let a' : ClosedD2 := ⟨a,mem_closedBall_zero_iff.mpr ha⟩
  have haj : ‖a - (S1.C k).u j‖ = (S1.δ k).1 j := by simpa [a] using hn
  have haret (i : Fin (S1.C k).g) : (S1.δ k).1 i ≤ ‖a - (S1.C k).u i‖ := by
    by_cases h : i = j
    · subst i; exact haj.ge
    · have ht := norm_sub_le_norm_sub_add_norm_sub ((S1.C k).u i) a ((S1.C k).u j)
      rw [norm_sub_rev ((S1.C k).u i) a,haj] at ht
      linarith [(S1.C k).size_gap (S1.δ k) h]
  have hBase := retained_disc_join ((S1.C k).size_pos (S1.δ k)) ((S1.C k).size_in (S1.δ k))
    ((S1.C k).size_gap (S1.δ k)) a' z haret hz
  have he : (Qv.Q.S.whitney k).core a' = endTor := by
    let p : attachingRegion := ⟨(boundaryS1ToD2 s,⟨0,mem_closedBall_self zero_le_one⟩),s.2⟩
    have hs := (S1.t k).hseam_glue j p
    have eqp : (S1.t k).seamParam j ⟨p.1.1.1,p.2⟩ = ⟨γ 1,hγ1⟩ :=
      ((S1.t k).seamParam j).apply_symm_apply _
    rw [eqp] at hs
    exact (S1.B.swarmF_core_eq S1.ρ k a').symm.trans hs
  rw [← he] at hjoinTor
  exact (hjoinTor.mono subset_union_left).trans
    ((hBase.map (Qv.Q.S.whitney k).core.continuous.continuousOn).mono subset_union_right)

#print axioms cdxAstra25_torus_core_join_retained_Whitney
end Poincare4DModern.Core
