import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_50_ExactBBBurden4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46C_RobustBBRepairObstruction4D

/-! Localization of the crossing obstruction: every old geometric
bad-bad point persists in any specified open image neighborhood under
sufficiently small continuous changes of the bad core maps. Simultaneous
persistence of finitely many points in disjoint regions gives a quantitative
lower bound on the actual number of unavoidable Case-B punctures. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {Idx : Type} {K_obs : Set M}
  {b : Idx → FramedDiskBoundary M K_obs}
  {C₀ : ∀ x : Idx, SmoothCap4D (b x)}
  {orient : SmoothOrientation4D M}
  {Z_open : Set M} {Z_core : Idx → Set M}
  (G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core)
  (bad : Idx → Bool)

theorem cdxUltra25B_badDoublePoint_localPersistence
    {m : M} (hm : m ∈ cdxUltra25B_doublePointSet G bad)
    {U : Set M} (hU : IsOpen U) (hmU : m ∈ U) :
    ∃ ε > 0, ∀ (C : Idx → C(ClosedD2,M)),
      (∀ x (u : ClosedD2), bad x = true →
        dist ((G.C x).disc.core u) (C x u) < ε) →
      ∃ (x y : Idx) (u v : ClosedD2),
        bad x = true ∧ bad y = true ∧ (x,u) ≠ (y,v) ∧
        C x u = C y v ∧ C x u ∈ U := by
  obtain ⟨x,y,u,v,hx,hy,hne,hu,hv⟩ := hm
  have hEq : (G.C x).disc.core u = (G.C y).disc.core v := hu.trans hv.symm
  have hEq' : discCoreMap4D (G.C x).disc u.1 = discCoreMap4D (G.C y).disc v.1 := by
    rw [discCoreMap4D_eq_core _ u,discCoreMap4D_eq_core _ v]
    exact hEq
  have hData : ‖u.1‖ < 1 ∧ ‖v.1‖ < 1 ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (G.C x).disc)
        (discCoreMap4D (G.C y).disc) u.1 v.1 := by
    by_cases h : x = y
    · subst y
      have hn : u ≠ v := fun e => hne (Prod.ext rfl e)
      obtain ⟨hu',hv'⟩ := G.hit_lt_rcol_self x u v hn hEq
      exact ⟨hu'.trans (G.hr_col x).2,hv'.trans (G.hr_col x).2,
        (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq').mp
          (G.self_tr x u v hn hEq)⟩
    · obtain ⟨hu',hv'⟩ := G.hit_lt_rcol_pair x y h u v hEq
      exact ⟨hu'.trans (G.hr_col x).2,hv'.trans (G.hr_col y).2,
        (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq').mp
          (G.pair_tr x y h u v hEq)⟩
  obtain ⟨V,W,hV,hW,huV,hvW,hDisj⟩ :
      ∃ V W : Set Euc2, IsOpen V ∧ IsOpen W ∧ u.1 ∈ V ∧ v.1 ∈ W ∧
        (x = y → Disjoint V W) := by
    by_cases h : x = y
    · subst y
      have hn : u.1 ≠ v.1 := fun e => hne (Prod.ext rfl (Subtype.ext e))
      obtain ⟨V,W,hV,hW,huV,hvW,hD⟩ := t2_separation hn
      exact ⟨V,W,hV,hW,huV,hvW,fun _ => hD⟩
    · exact ⟨Set.univ,Set.univ,isOpen_univ,isOpen_univ,mem_univ _,mem_univ _,fun e => (h e).elim⟩
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hU m hmU
  let f := discCoreMap4D (G.C x).disc
  have hf : Continuous f := (swarmW03_contMDiff_discCoreMap4D _).continuous
  let V' := (V ∩ f ⁻¹' Metric.ball m (δ/2)) ∩ OpenD2
  let W' := W ∩ OpenD2
  have hV' : IsOpen V' := (hV.inter (Metric.isOpen_ball.preimage hf)).inter Metric.isOpen_ball
  have hW' : IsOpen W' := hW.inter Metric.isOpen_ball
  have huF : f u.1 ∈ Metric.ball m (δ/2) := by
    change discCoreMap4D (G.C x).disc u.1 ∈ _
    rw [discCoreMap4D_eq_core _ u,hu]
    exact Metric.mem_ball_self (half_pos hδ)
  have huV' : u.1 ∈ V' := ⟨⟨huV,huF⟩,mem_ball_zero_iff.mpr hData.1⟩
  have hvW' : v.1 ∈ W' := ⟨hvW,mem_ball_zero_iff.mpr hData.2.1⟩
  obtain ⟨ε,hε,hStable⟩ := cdxUltra25_transverse_caps_local_repair_hits
    (G.C x) (G.C y) u v hV' hW' inter_subset_right inter_subset_right huV' hvW'
    hEq hData.2.2
  refine ⟨min ε (δ/2),lt_min hε (half_pos hδ),?_⟩
  intro C hClose
  obtain ⟨a,c,ha,hc,hHit⟩ := hStable (C x) (C y)
    (fun w => (hClose x w hx).trans_le (min_le_left _ _))
    (fun w => (hClose y w hy).trans_le (min_le_left _ _))
  have hneq : (x,a) ≠ (y,c) := by
    intro he
    have hxy : x = y := congrArg Prod.fst he
    have hac : a = c := congrArg Prod.snd he
    exact Set.disjoint_left.mp (hDisj hxy) ha.1.1 (hac.symm ▸ hc.1)
  have hfNear : dist ((G.C x).disc.core a) m < δ/2 := by
    have hfa := ha.1.2
    change discCoreMap4D (G.C x).disc a.1 ∈ Metric.ball m (δ/2) at hfa
    rw [discCoreMap4D_eq_core _ a] at hfa
    exact hfa
  have hNew : C x a ∈ U := by
    apply hBall
    apply Metric.mem_ball.mpr
    calc
      dist (C x a) m ≤ dist (C x a) ((G.C x).disc.core a) +
          dist ((G.C x).disc.core a) m := dist_triangle _ _ _
      _ < δ := by rw [dist_comm (C x a)]; linarith [(hClose x a hx).trans_le (min_le_right _ _)]
  exact ⟨x,y,a,c,hx,hy,hneq,hHit,hNew⟩

section Simultaneous

variable {K_obs' : Set M}
  {b' : Idx → FramedDiskBoundary M K_obs'}
  {C₀' : ∀ x : Idx, SmoothCap4D (b' x)}
  {Z_open' : Set M} {Z_core' : Idx → Set M}

/-- Given finitely many old bad-bad points in disjoint specified open
regions, every sufficiently close family has a distinct compulsory
bad-partner puncture in each region, even when the initial cap family
or its attaching maps are changed. Only bad core maps need be close. -/
theorem cdxUltra25B_finite_badPuncture_persistence
    {n : ℕ} (m : Fin n → M) (U : Fin n → Set M)
    (hm : ∀ i, m i ∈ cdxUltra25B_doublePointSet G bad)
    (hU : ∀ i, IsOpen (U i)) (hmU : ∀ i, m i ∈ U i)
    (hDisj : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ ε > 0, ∀ (G' : Extra05EGenericCapFamily b' C₀' orient Z_open' Z_core'),
      (∀ x (u : ClosedD2), bad x = true →
        dist ((G.C x).disc.core u) ((G'.C x).disc.core u) < ε) →
      ∀ S : Extra05EPunctureSelection G',
      ∃ p : Fin n → CdxUltra25BBadPuncture S bad,
        Function.Injective p ∧ ∀ i, cdxUltra25B_puncturePoint S (p i).1 ∈ U i := by
  classical
  choose d hd hPersist using fun i => cdxUltra25B_badDoublePoint_localPersistence G bad
    (hm i) (hU i) (hmU i)
  have hmin : ∀ s : Finset (Fin n), ∃ ε > 0, ∀ i ∈ s, ε ≤ d i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨ε,hε,hsmall⟩ := ih
      refine ⟨min (d i) ε,lt_min (hd i) hε,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hsmall j hj)
  obtain ⟨ε,hε,hsmall⟩ := hmin Finset.univ
  refine ⟨ε,hε,?_⟩
  intro G' hClose S
  have hp (i : Fin n) : ∃ p : CdxUltra25BBadPuncture S bad,
      cdxUltra25B_puncturePoint S p.1 ∈ U i := by
    obtain ⟨x,y,u,v,hx,hy,hne,he,hu⟩ := hPersist i (fun x => (G'.C x).disc.core)
      (fun x w hx => (hClose x w hx).trans_le (hsmall i (Finset.mem_univ i)))
    have hBB : (G'.C x).disc.core u ∈ cdxUltra25B_doublePointSet G' bad :=
      ⟨x,y,u,v,hx,hy,hne,rfl,he.symm⟩
    obtain ⟨p,hp⟩ := cdxUltra25B_doublePoint_has_bad_puncture bad S hBB
    exact ⟨p,hp.symm ▸ hu⟩
  choose p hp using hp
  refine ⟨p,?_ ,hp⟩
  intro i j he
  by_contra hne
  exact Set.disjoint_left.mp (hDisj hne) (hp i) (he.symm ▸ hp j)

end Simultaneous

#print axioms cdxUltra25B_badDoublePoint_localPersistence
#print axioms cdxUltra25B_finite_badPuncture_persistence
end Poincare4DModern.Core
