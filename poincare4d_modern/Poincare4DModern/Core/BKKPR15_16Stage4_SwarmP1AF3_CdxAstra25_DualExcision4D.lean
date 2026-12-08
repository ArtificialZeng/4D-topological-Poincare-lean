import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_FactoryCriterion4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_03_StabilityAndHitSetup4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney07_PieceCliffordAndMeridians4D
import Batteries.Tactic.OpenPrivate

/-! Excision on the actual Stage 3 dual spheres. A neighborhood of the
distinguished intersection misses all contacts with a locally finite family
of cap framings. Small parallel copies still meet the protected sheet in
that neighborhood. This tests a puncture at the B contact of a proposed tube. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private swarmW07_compact_avoid_closed_of_c0_small swarmW07_geom_dual_transverse_sign_ne_zero from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney07_PieceCliffordAndMeridians4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η δ : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r η K ι}
  (S : Stage3CleanDualOutput P δ)

local notation "Z" => stage3WhitneyObstacle P S.F'

/-- The preimage of the Stage 3 obstacle on the donor sphere is a singleton.
A compact retained part misses this point exactly when a positive normal
width above the entire part clears the obstacle. -/
theorem cdxAstra25_dual_retained_width_iff (i : ι) :
    ∃ p : SphereS2, (S.G' i).core ⁻¹' Z = {p} ∧
      ∀ L : Set SphereS2, IsCompact L → (p ∉ L ↔
        ∃ e > (0 : ℝ), ∀ u ∈ L, ∀ v : ClosedD2, ‖v.1‖ < e →
          (S.G' i).framing (u,v) ∉ Z) := by
  obtain ⟨x,p,hp⟩ := S.geom_dual_diag i
  have hZ : (S.G' i).core ⁻¹' Z = {p} := by
    ext u
    constructor
    · rintro ((hK | hB) | hF)
      · exact False.elim (Set.disjoint_left.mp (S.G' i).disjoint_K
          ((S.G' i).range_core_subset ⟨u,rfl⟩) hK)
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hB
        exact False.elim (Set.disjoint_left.mp (S.G'_disj_bdy i j)
          ((S.G' i).range_core_subset ⟨u,rfl⟩) hj)
      · obtain ⟨j,y,hy⟩ := mem_iUnion.mp hF
        by_cases hji : j = i
        · subst j
          exact (S.geom_dual_diag_unique i y x u p hy hp).2
        · exact False.elim (Set.disjoint_left.mp (S.geom_dual_off_diag j i hji)
            ⟨y,hy⟩ ⟨u,rfl⟩)
    · rintro rfl
      exact Or.inr (mem_iUnion.mpr ⟨i,x,hp⟩)
  refine ⟨p,hZ,?_⟩
  intro L hL
  constructor
  · intro hout
    let : CompactSpace L := isCompact_iff_compactSpace.mp hL
    let F : L × Euc 2 → M := fun q => (S.G' i).extMap (q.1.1.1,q.2)
    have hF : Continuous F := (S.G' i).contMDiff_extMap.continuous.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
    have h0 (u : L) : F (u,0) ∉ Z := by
      change (S.G' i).extMap (u.1.1,0) ∉ Z
      rw [(S.G' i).extMap_eq u.1 ⟨0,mem_closedBall_self zero_le_one⟩]
      intro hu
      have hm : u.1 ∈ (S.G' i).core ⁻¹' Z := hu
      rw [hZ,mem_singleton_iff] at hm
      exact hout (hm ▸ u.2)
    obtain ⟨e,he,havoid⟩ := swarmW07_compact_avoid_closed_of_c0_small hF S.isClosed_obstacleW h0
    refine ⟨e,he,fun u hu v hv => ?_⟩
    rw [← (S.G' i).extMap_eq]
    exact havoid ⟨u,hu⟩ v.1 hv
  · rintro ⟨e,he,ha⟩ hpL
    exact ha p hpL ⟨0,mem_closedBall_self zero_le_one⟩ (by simpa using he)
      (Or.inr (mem_iUnion.mpr ⟨i,x,hp⟩))

private lemma clear_rectangle {A B N : Type*} [MetricSpace A] [MetricSpace B]
    [TopologicalSpace N] {F : A × B → N} (hF : Continuous F)
    {T : Set N} (hT : IsClosed T) (p : A) (z : B) (hp : F (p,z) ∉ T) :
    ∃ a > 0, ∃ b > 0, ∀ q v, dist q p < a → dist v z < b → F (q,v) ∉ T := by
  have hO : IsOpen (F ⁻¹' Tᶜ) := hT.isOpen_compl.preimage hF
  obtain ⟨U,V,hU,hV,hu,hv,hbox⟩ := isOpen_prod_iff.mp hO p z hp
  obtain ⟨a,ha,haU⟩ := Metric.isOpen_iff.mp hU p hu
  obtain ⟨b,hb,hbV⟩ := Metric.isOpen_iff.mp hV z hv
  exact ⟨a,ha,b,hb,fun q v hq hv => hbox (Set.mk_mem_prod (haU hq) (hbV hv))⟩

private lemma near_protected_hit (i : ι) (x : ClosedD2) (p : SphereS2)
    (hp : (S.F' i).core x = (S.G' i).core p) {d : ℝ} (hd : 0 < d) :
    ∃ e > 0, ∀ v : ClosedD2, ‖v.1‖ < e → ∃ (q : SphereS2) (w : ClosedD2),
      (S.G' i).parallelPushoff v q = (S.F' i).core w ∧ dist q p < d := by
  have hInt (w : ClosedD2) (q : SphereS2) (h : (S.F' i).core w = (S.G' i).core q) :
      ‖w.1‖ < 1 := by
    by_contra hn
    have hw : w.1 ∉ OpenD2 := fun hw => hn (mem_ball_zero_iff.mp hw)
    have hm := swarmW03_core_mem_boundary_of_not_open (S.F' i) w hw
    rw [h] at hm
    exact Set.disjoint_left.mp (S.G'_disj_bdy i i) ((S.G' i).range_core_subset ⟨q,rfl⟩) hm
  obtain ⟨_,e,he,_,hs⟩ := swarmV5FinalM3_disc_sphere_constPushoff_stability
    P.orient (S.F' i) (S.G' i) hInt (swarmW07_geom_dual_transverse_sign_ne_zero S i) hd
  refine ⟨e,he,?_⟩
  intro v hv
  obtain ⟨f,hnear,_⟩ := hs v hv
  let old : {t : ClosedD2 × SphereS2 | (S.F' i).core t.1 = (S.G' i).core t.2} :=
    ⟨(x,p),hp⟩
  exact ⟨(f old).1.2,(f old).1.1,(f old).2.symm,(hnear old).2⟩

/-- Even deleting a uniform neighborhood of *every* contact with T from
a small parallel copy leaves a point on the protected disc. The two
bounds work simultaneously over the small parallel copies. -/
theorem cdxAstra25_parallel_dual_excision (i : ι) {T : Set M}
    (hT : IsClosed T) (hdisj : Disjoint T Z) :
    ∃ d > (0 : ℝ), ∃ e > (0 : ℝ), ∀ v : ClosedD2, ‖v.1‖ < e →
      ∃ (p : SphereS2) (x : ClosedD2),
        (S.G' i).parallelPushoff v p = (S.F' i).core x ∧
        ∀ q : SphereS2, (S.G' i).parallelPushoff v q ∈ T → d < dist p q := by
  obtain ⟨x,p,hpole⟩ := S.geom_dual_diag i
  let z : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  have hnot : (S.G' i).framing (p,z) ∉ T := fun h =>
    Set.disjoint_left.mp hdisj h (Or.inr (mem_iUnion.mpr ⟨i,x,hpole⟩))
  obtain ⟨a,ha,b,hb,hbox⟩ := clear_rectangle (S.G' i).framing.continuous hT p z hnot
  have ha3 : 0 < a/3 := div_pos ha (by norm_num)
  obtain ⟨s,hs,hnear⟩ := near_protected_hit S i x p hpole ha3
  refine ⟨a/3,ha3,min b s,lt_min hb hs,?_⟩
  intro v hv
  obtain ⟨y,w,hw,hy⟩ := hnear v (lt_of_lt_of_le hv (min_le_right _ _))
  refine ⟨y,w,hw,?_⟩
  intro q hq
  have hvb : dist v z < b := by
    change dist (v : Euc 2) 0 < b
    rw [dist_zero_right]
    exact lt_of_lt_of_le hv (min_le_left _ _)
  have hdist : a ≤ dist q p := le_of_not_gt fun h => hbox q v h hvb hq
  have ht := dist_triangle q y p
  rw [dist_comm q y] at ht
  linarith only [ht,hdist,hy,ha]

/-- Apply the excision test to all framings of one generic family over a
legal separator. No candidate cap can contain the remaining sphere patch,
even when a separate cut is made at every contact. -/
theorem cdxAstra25_generic_dual_puncture_obstruction
    {η_fill : ControlRadius}
    {P₀ : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P₀}
    {lift : SwarmCliffordModelLiftEq_v5 Qv} {oc : Sub24OutwardCaps Qv lift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv lift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv lift oc S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P₀.orient (s2bZopen Qv S1) (s2bZcore sep)) (i : ι) :
    let T := ⋃ y, Set.range (G.C y).disc.framing
    ∃ d > (0 : ℝ), ∃ e > (0 : ℝ), ∀ v : ClosedD2, ‖v.1‖ < e →
      ∀ (cuts : Set SphereS2),
        (∀ p ∈ cuts, ∃ q, (Qv.Q.S.G' i).parallelPushoff v q ∈ T ∧ dist p q ≤ d) →
        ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
          (C : SmoothCap4D (s2bParBdry x)),
          ¬ ((Qv.Q.S.G' i).parallelPushoff v '' cutsᶜ ⊆ Set.range C.disc.framing) := by
  intro T
  have hT : IsClosed T := G.lf.isClosed_iUnion fun y =>
    (isCompact_range (G.C y).disc.framing.continuous).isClosed
  have hdisj : Disjoint T (stage3WhitneyObstacle P₀ Qv.Q.S.F') :=
    disjoint_iUnion_left.mpr fun y => (G.C y).disc.disjoint_K
  obtain ⟨d,hd,e,he,h⟩ := cdxAstra25_parallel_dual_excision Qv.Q.S i hT hdisj
  refine ⟨d,hd,e,he,?_⟩
  intro v hv cuts hc x C hsub
  obtain ⟨p,w,hw,hfar⟩ := h v hv
  have hp : p ∉ cuts := by
    intro hm
    obtain ⟨q,hq,hdq⟩ := hc p hm
    exact (not_lt_of_ge hdq) (hfar q hq)
  exact Set.disjoint_left.mp C.disc.disjoint_K (hsub ⟨p,hp,rfl⟩)
    (Or.inr (mem_iUnion.mpr ⟨i,w,hw.symm⟩))

#print axioms cdxAstra25_dual_retained_width_iff
#print axioms cdxAstra25_parallel_dual_excision
#print axioms cdxAstra25_generic_dual_puncture_obstruction
end Poincare4DModern.Core
