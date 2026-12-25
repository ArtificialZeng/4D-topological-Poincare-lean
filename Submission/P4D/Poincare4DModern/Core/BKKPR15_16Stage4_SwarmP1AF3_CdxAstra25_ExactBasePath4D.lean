import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_BaseSurfacePath4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! The stage-one route can detour around the private point of the
Whitney sheet and avoid all the frozen exact necks and slabs. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private retained_disc_join from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_BaseSurfacePath4D

/-- Adjoin a round hole about one prescribed interior point. Original rims
and the outer boundary remain available as path endpoints. -/
theorem cdxAstra25_retained_disc_join_off_point {n : ℕ} {c : Fin n → Euc 2} {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) (hin : ∀ i, ‖c i‖ + d i < 1)
    (hg : Pairwise fun i j => d i + d j < ‖c i - c j‖)
    (a b x : ClosedD2) (ha : ∀ i, d i ≤ ‖a.1 - c i‖) (hb : ∀ i, d i ≤ ‖b.1 - c i‖)
    (hx : ‖x.1‖ < 1) (hgap : ∀ i, d i < ‖x.1 - c i‖) (hax : a ≠ x) (hbx : b ≠ x) :
    JoinedIn {u : ClosedD2 | (∀ i, d i ≤ ‖u.1-c i‖) ∧ u ≠ x} a b := by
  classical
  let gap (i : Fin n) := ‖x.1-c i‖ - d i
  let s := insert (1-‖x.1‖) (insert ‖a.1-x.1‖ (insert ‖b.1-x.1‖ (Finset.univ.image gap)))
  have hs : s.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  have hpositive (v : ℝ) (hv : v ∈ s) : 0 < v := by
    simp only [s,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hv
    rcases hv with rfl | rfl | rfl | ⟨i,rfl⟩
    · linarith
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hax (Subtype.ext h)))
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hbx (Subtype.ext h)))
    · exact sub_pos.mpr (hgap i)
  have hmin := hpositive (s.min' hs) (s.min'_mem hs)
  let e := s.min' hs / 2
  have he : 0 < e := half_pos hmin
  have hbound (v : ℝ) (hv : v ∈ s) : e < v := (half_lt_self hmin).trans_le (Finset.min'_le _ _ hv)
  let C : Fin (n+1) → Euc 2 := Fin.cons x.1 c
  let D : Fin (n+1) → ℝ := Fin.cons e d
  have hp : ∀ i, 0 < D i := Fin.cases he hd
  have hi : ∀ i, ‖C i‖ + D i < 1 := by
    intro i
    cases i using Fin.cases with
    | zero =>
      change ‖x.1‖ + e < 1
      linarith [hbound (1-‖x.1‖) (by simp [s])]
    | succ i => exact hin i
  have hfar (i) : e + d i < ‖x.1-c i‖ := by
    have h := hbound (gap i) (by simp [s])
    dsimp [gap] at h
    linarith
  have hpw : Pairwise fun i j => D i + D j < ‖C i-C j‖ := by
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (h rfl).elim
    · exact hfar _
    · rename_i i
      rw [add_comm,norm_sub_rev]
      exact hfar i
    · exact hg (fun he => h (congrArg Fin.succ he))
  have ha' : ∀ i, D i ≤ ‖a.1-C i‖ := Fin.cases (hbound ‖a.1-x.1‖ (by simp [s])).le ha
  have hb' : ∀ i, D i ≤ ‖b.1-C i‖ := Fin.cases (hbound ‖b.1-x.1‖ (by simp [s])).le hb
  apply (retained_disc_join hp hi hpw a b ha' hb').mono
  intro u hu
  refine ⟨fun i => hu i.succ,?_⟩
  intro huh
  subst u
  have h := hu 0
  change e ≤ ‖x.1-x.1‖ at h
  simpa using (lt_of_lt_of_le he h)

/-- The private Whitney point belongs to its own exact contraction neck. -/
theorem cdxAstra25_private_point_mem_exact
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    Qv.Q.q k ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k := by
  obtain ⟨_,_,hq,_⟩ := Qv.Q.body_transverse k
  refine Or.inl ⟨swarmContractionHitPole,by simp [swarmContractionNeck,swarmContractionHitPole],?_⟩
  change (Qv.Q.cornerChart k).chart.scaledEmbed (swarmBlendNeckShifted (1/16) (swarmContractionHitPole.1,0)) = _
  rw [swarmBlendNeckShifted_hitPole]
  exact hq.symm

/-- From any point of a stage-one punctured torus core one can follow that
core across its own seam, then stay on the retained zero section until
any specified retained Whitney point. Endpoints on the rims are allowed. -/
theorem cdxAstra25_torus_core_join_exact_clear
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ)
    (j : Fin (S1.C k).g) {y : M} (hy : y ∈ (S1.t k).torusMap j '' modelPuncturedTorusCore)
    (z : ClosedD2) (hz : ∀ i, (S1.δ k).1 i ≤ ‖z.1 - (S1.C k).u i‖)
    (hoff : (Qv.Q.S.whitney k).core z ≠ Qv.Q.q k)
    (hclear : ∀ m, Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) :
    JoinedIn (((S1.t k).torusMap j '' modelPuncturedTorusCore ∪
      (Qv.Q.S.whitney k).core '' {u : ClosedD2 | ∀ i, (S1.δ k).1 i ≤ ‖u.1 - (S1.C k).u i‖})
      \ (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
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
  obtain ⟨x,hx,_,hband,huniq⟩ := Qv.Q.private_hit_room k
  have hxgap (i) : (S1.δ k).1 i < ‖x.1 - (S1.C k).u i‖ :=
    (((S1.δ k).2 i).2).trans_lt ((S1.C k).private_hit_clear x hx i)
  have hax : a' ≠ x := by
    intro heq
    have hh : a = x.1 := congrArg Subtype.val heq
    have hhgap := hxgap j
    rw [← hh, haj] at hhgap
    exact lt_irrefl _ hhgap
  have hbx : z ≠ x := fun h => hoff (h ▸ hx)
  have hBase := cdxAstra25_retained_disc_join_off_point
    ((S1.C k).size_pos (S1.δ k)) ((S1.C k).size_in (S1.δ k)) ((S1.C k).size_gap (S1.δ k))
    a' z x haret hz (hband.trans ((Qv.Q.bandStart_lt_half k).trans (by norm_num))) hxgap hax hbx
  have he : (Qv.Q.S.whitney k).core a' = endTor := by
    let p : attachingRegion := ⟨(boundaryS1ToD2 s,⟨0,mem_closedBall_self zero_le_one⟩),s.2⟩
    have hs := (S1.t k).hseam_glue j p
    have eqp : (S1.t k).seamParam j ⟨p.1.1.1,p.2⟩ = ⟨γ 1,hγ1⟩ :=
      ((S1.t k).seamParam j).apply_symm_apply _
    rw [eqp] at hs
    exact (S1.B.swarmF_core_eq S1.ρ k a').symm.trans hs
  rw [← he] at hjoinTor
  refine (hjoinTor.mono (V := ((S1.t k).torusMap j '' modelPuncturedTorusCore ∪
      (Qv.Q.S.whitney k).core '' {u : ClosedD2 | ∀ i, (S1.δ k).1 i ≤ ‖u.1-(S1.C k).u i‖})
      \ ⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ?_).trans
    ((hBase.map (Qv.Q.S.whitney k).core.continuous.continuousOn).mono ?_)
  · rintro _ hm
    refine ⟨Or.inl hm,?_⟩
    rintro ht
    rcases mem_iUnion.mp ht with ⟨m,hm'⟩
    rcases hm with ⟨_,⟨q,hq,rfl⟩,rfl⟩
    exact Set.disjoint_left.mp (hclear m)
      ⟨_,⟨(q,⟨0,mem_closedBall_self zero_le_one⟩),⟨hq,trivial⟩,rfl⟩,rfl⟩ hm'
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨Or.inr ⟨u,hu.1,rfl⟩,
      (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).2 k u
        (fun h => hu.2 (congrArg Prod.snd (huniq k u h)))⟩

#print axioms cdxAstra25_private_point_mem_exact
#print axioms cdxAstra25_retained_disc_join_off_point
#print axioms cdxAstra25_torus_core_join_exact_clear
end Poincare4DModern.Core
