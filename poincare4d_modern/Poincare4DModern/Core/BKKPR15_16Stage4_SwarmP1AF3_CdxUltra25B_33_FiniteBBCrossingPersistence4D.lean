import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46C_RobustBBRepairObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_22_OverlapGraph4D

/-! Simultaneous finite geometric crossing persistence. A positive threshold
exists for any finite set of distinct B-B intersection images, giving one
distinct new geometric B-B hit for every old hit. The replacement may leave
the original framing ranges. This is not a disk-embedding existence result. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private theorem cdxUltra25B_finite_pos_lower_bound {J : Type} [Finite J]
    (a : J → ℝ) (ha : ∀ j, 0 < a j) : ∃ ε > 0, ∀ j, ε ≤ a j := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  by_cases h : (Finset.univ : Finset J).Nonempty
  · refine ⟨Finset.univ.inf' h a, ?_, fun j => Finset.inf'_le _ (Finset.mem_univ j)⟩
    exact (Finset.lt_inf'_iff _).mpr fun j _ => ha j
  · refine ⟨1,zero_lt_one,fun j => ?_⟩
    exact (h ⟨j,Finset.mem_univ j⟩).elim

section Abstract
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {I : Type} {K : Set M} {b : I → FramedDiskBoundary M K}
  {C₀ : ∀ x : I, SmoothCap4D (b x)} {orient : SmoothOrientation4D M}
  {Zo : Set M} {Zc : I → Set M}

/-- The set of geometric B-B collision images, counted without an
ordering of the two sheets. The definition also includes true self-hits. -/
def cdxUltra25B_geometricHits (F : I → C(ClosedD2,M)) (bad : I → Bool) : Set M :=
  {p | ∃ x y : I, ∃ u v : ClosedD2, bad x = true ∧ bad y = true ∧
    (x,u) ≠ (y,v) ∧ F x u = p ∧ F y v = p}

/-- At a chosen old hit, arbitrarily small ambient neighborhoods may be
specified in advance for the old two parameter patches. The local
replacement retains a genuine crossing in those patches. -/
theorem cdxUltra25B_generic_hit_stable_near_point
    (G : Extra05EGenericCapFamily b C₀ orient Zo Zc)
    (bad : I → Bool) {p : M}
    (hp : p ∈ cdxUltra25B_geometricHits (fun a => (G.C a).disc.core) bad)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ε ≤ δ ∧ ∀ F : I → C(ClosedD2,M),
      (∀ a u, bad a = true → dist ((G.C a).disc.core u) (F a u) < ε) →
      ∃ q ∈ cdxUltra25B_geometricHits F bad, dist q p < 2 * δ := by
  obtain ⟨x,y,u,v,hx,hy,hne,hu,hv⟩ := hp
  have heq : (G.C x).disc.core u = (G.C y).disc.core v := hu.trans hv.symm
  have heq' : discCoreMap4D (G.C x).disc u.1 = discCoreMap4D (G.C y).disc v.1 := by
    rw [discCoreMap4D_eq_core _ u,discCoreMap4D_eq_core _ v]
    exact heq
  have hInner : ‖(u : Euc2)‖ < 1 ∧ ‖(v : Euc2)‖ < 1 := by
    by_cases hxy : x = y
    · subst y
      have huv : u ≠ v := fun e => hne (Prod.ext rfl e)
      have h := G.hit_lt_rcol_self x u v huv heq
      exact ⟨h.1.trans (G.hr_col x).2,h.2.trans (G.hr_col x).2⟩
    · have h := G.hit_lt_rcol_pair x y hxy u v heq
      exact ⟨h.1.trans (G.hr_col x).2,h.2.trans (G.hr_col y).2⟩
  have hTr : IsManifoldTransverseAt 4 (discCoreMap4D (G.C x).disc)
      (discCoreMap4D (G.C y).disc) u.1 v.1 := by
    apply (manifoldTransverseSign4D_ne_zero_iff_transverse orient heq').mp
    by_cases hxy : x = y
    · subst y
      exact G.self_tr x u v (fun e => hne (Prod.ext rfl e)) heq
    · exact G.pair_tr x y hxy u v heq
  obtain ⟨U,W,hU,hW,huU,hvW,hSep⟩ :
      ∃ U W : Set Euc2, IsOpen U ∧ IsOpen W ∧ u.1 ∈ U ∧ v.1 ∈ W ∧
        (x = y → Disjoint U W) := by
    by_cases hxy : x = y
    · have huv : u.1 ≠ v.1 := fun e => hne (Prod.ext hxy (Subtype.ext e))
      obtain ⟨U,W,hU,hW,huU,hvW,hUW⟩ := t2_separation huv
      exact ⟨U,W,hU,hW,huU,hvW,fun _ => hUW⟩
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,mem_univ _,mem_univ _,fun e => (hxy e).elim⟩
  let f := discCoreMap4D (G.C x).disc
  let g := discCoreMap4D (G.C y).disc
  have hf : Continuous f := (swarmW03_contMDiff_discCoreMap4D _).continuous
  have hg : Continuous g := (swarmW03_contMDiff_discCoreMap4D _).continuous
  let V₁ := (U ∩ OpenD2) ∩ f ⁻¹' Metric.ball p δ
  let V₂ := (W ∩ OpenD2) ∩ g ⁻¹' Metric.ball p δ
  have hV₁ : IsOpen V₁ := (hU.inter Metric.isOpen_ball).inter (Metric.isOpen_ball.preimage hf)
  have hV₂ : IsOpen V₂ := (hW.inter Metric.isOpen_ball).inter (Metric.isOpen_ball.preimage hg)
  have hu₁ : u.1 ∈ V₁ := by
    refine ⟨⟨huU,mem_ball_zero_iff.mpr hInner.1⟩,?_⟩
    change dist (discCoreMap4D (G.C x).disc u.1) p < δ
    rw [discCoreMap4D_eq_core _ u,hu,dist_self]
    exact hδ
  have hv₂ : v.1 ∈ V₂ := by
    refine ⟨⟨hvW,mem_ball_zero_iff.mpr hInner.2⟩,?_⟩
    change dist (discCoreMap4D (G.C y).disc v.1) p < δ
    rw [discCoreMap4D_eq_core _ v,hv,dist_self]
    exact hδ
  obtain ⟨ε,hε,H⟩ := cdxUltra25_transverse_caps_local_repair_hits
    (G.C x) (G.C y) u v hV₁ hV₂
    (inter_subset_left.trans inter_subset_right) (inter_subset_left.trans inter_subset_right)
    hu₁ hv₂ heq hTr
  refine ⟨min ε δ,lt_min hε hδ,min_le_right _ _,?_⟩
  intro F hF
  obtain ⟨a,c,ha,hc,hEq⟩ := H (F x) (F y)
    (fun w => (hF x w hx).trans_le (min_le_left _ _))
    (fun w => (hF y w hy).trans_le (min_le_left _ _))
  have hne' : (x,a) ≠ (y,c) := by
    intro e
    have ex := congrArg Prod.fst e
    have eu := congrArg Prod.snd e
    have hca : a.1 ∈ W := by
      rw [show a.1 = c.1 from congrArg Subtype.val eu]
      exact hc.1.1
    exact Set.disjoint_left.mp (hSep ex) ha.1.1 hca
  refine ⟨F x a,⟨x,y,a,c,hx,hy,hne',rfl,hEq.symm⟩,?_⟩
  have hNear : dist ((G.C x).disc.core a) p < δ := by
    have h : dist (discCoreMap4D (G.C x).disc a.1) p < δ := ha.2
    rwa [discCoreMap4D_eq_core _ a] at h
  calc
    dist (F x a) p ≤ dist (F x a) ((G.C x).disc.core a) + dist ((G.C x).disc.core a) p :=
      dist_triangle _ _ _
    _ < 2 * δ := by
      rw [dist_comm (F x a)]
      linarith [(hF x a hx).trans_le (min_le_right ε δ)]

/-- A finite collection of geometrically distinct old B-B intersections
persists injectively under sufficiently small simultaneous changes of the
B-side core maps alone. Neither A-side motion nor genericity of the new
family is constrained. -/
theorem cdxUltra25B_finite_geometricHits_persist
    (G : Extra05EGenericCapFamily b C₀ orient Zo Zc)
    (bad : I → Bool) {J : Type} [Finite J]
    (p : J → M) (hp : Injective p)
    (hHit : ∀ j, p j ∈ cdxUltra25B_geometricHits (fun a => (G.C a).disc.core) bad) :
    ∃ ε > 0, ∀ F : I → C(ClosedD2,M),
      (∀ a u, bad a = true → dist ((G.C a).disc.core u) (F a u) < ε) →
      ∃ q : J → M, Injective q ∧ ∀ j, q j ∈ cdxUltra25B_geometricHits F bad := by
  classical
  let d : J × J → ℝ := fun jk => if jk.1 = jk.2 then 1 else dist (p jk.1) (p jk.2) / 4
  have hd (jk : J × J) : 0 < d jk := by
    dsimp [d]
    split_ifs with he
    · exact zero_lt_one
    · exact div_pos (dist_pos.mpr (fun h => he (hp h))) (by norm_num)
  obtain ⟨δ,hδ,hDist⟩ := cdxUltra25B_finite_pos_lower_bound d hd
  choose ε hε hεδ H using fun j => cdxUltra25B_generic_hit_stable_near_point G bad (hHit j) hδ
  obtain ⟨ε',hε',hεle⟩ := cdxUltra25B_finite_pos_lower_bound ε hε
  refine ⟨ε',hε',?_⟩
  intro F hNear
  choose q hq hqNear using fun j => H j F (fun a u ha => (hNear a u ha).trans_le (hεle j))
  refine ⟨q,?_,hq⟩
  intro j k hEq
  by_contra hne
  have hSep : 4 * δ ≤ dist (p j) (p k) := by
    have hh := hDist (j,k)
    simp [d,hne] at hh
    linarith
  have hh := dist_triangle (p j) (q j) (p k)
  rw [dist_comm (p j) (q j)] at hh
  have hkk : dist (q j) (p k) < 2 * δ := by rw [hEq]; exact hqNear k
  linarith [hqNear j]

end Abstract

#print axioms cdxUltra25B_geometricHits
#print axioms cdxUltra25B_generic_hit_stable_near_point
#print axioms cdxUltra25B_finite_geometricHits_persist

end Poincare4DModern.Core
