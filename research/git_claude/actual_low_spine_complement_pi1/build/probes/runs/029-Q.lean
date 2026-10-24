import PathPushoff
import ChildTorus
import MeridianFilling
import Poincare4D.FinitePhysicalInteriorCover
import Poincare4D.FiniteSeamCharts
import Poincare4D.FiniteNormalCharts
import StageRetainedBoundaryLocal

/-! Flat convex chart pieces at every core point of an original finite-kink block. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualLowSpinePi1Proof
open Set Topology Function Metric
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open DifferentialGeometry.Topology

variable {n : ℕ}

/-- **Outside points.** An outside point is a core point iff its normal coordinate is zero (port points included). -/
theorem outside_core_iff (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n) :
    FiniteKinkPlumbing.outsideInclusion sign o ∈ FiniteKinkRetraction.coreSet sign ↔ (o.2 : Plane) = 0 := by
  constructor
  · rintro (⟨x, hx, he⟩ | ⟨q, hq, he⟩)
    · have hxo := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective he
      rw [← hxo]
      exact hx
    · obtain ⟨a, ha, hao⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts sign)
        FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n) q o).mp he
      rw [← ha] at hq
      rw [← hao]
      rcases a with ⟨⟨k, b⟩, z, w⟩
      change (KinkyPlumbing.closedRealization _ _ (GlobalSelfPlumbing.localPorts (sign k) (b, (z, w)))).1 = 0 ∨
        (KinkyPlumbing.closedRealization _ _ (GlobalSelfPlumbing.localPorts (sign k) (b, (z, w)))).2 = 0 at hq
      rw [GlobalPlumbingCore.localPorts_realization] at hq
      have hz : (z : Plane) ≠ 0 := by
        intro h0
        have hn := mem_sphere_zero_iff_norm.mp z.2
        rw [h0, norm_zero] at hn
        norm_num [GlobalSelfPlumbing.portRadius] at hn
      change (w : Plane) = 0
      cases b
      · simp only [Bool.false_eq_true, ite_false] at hq
        exact hq.resolve_left hz
      · simp only [ite_true, KinkyPlumbing.signedSwap_apply] at hq
        rcases hq with h | h
        · exact (KinkyPlumbing.planeTwist (sign k)).injective (h.trans (map_zero _).symm)
        · exact absurd ((KinkyPlumbing.planeTwist (sign k)).injective (h.trans (map_zero _).symm)) hz
  · intro h
    exact Or.inl ⟨o, h, rfl⟩

/-- **Patch points.** A local patch point is a core point iff one realization coordinate vanishes. -/
theorem local_core_iff (sign : Fin n → Bool) (k : Fin n) (q : GlobalSelfPlumbing.LocalPatch (sign k)) :
    FiniteKinkPlumbing.localInclusion sign k q ∈ FiniteKinkRetraction.coreSet sign ↔
      (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q).1 = 0 ∨
      (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q).2 = 0 := by
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    exact ThreeStageMeridian.local_not_core sign k q hne.1 hne.2 h
  · intro h
    exact Or.inr ⟨⟨k, q⟩, h, rfl⟩

/-! ## The core in each canonical chart -/

theorem outsideChart_core_iff (sign : Fin n → Bool) (p : FiniteNormalGerms.outsideSource n) :
    FiniteNormalGerms.outsideChart sign p ∈ FiniteKinkRetraction.coreSet sign ↔ (p : Ambient).2 = 0 :=
  outside_core_iff sign _

theorem localChart_core_iff (sign : Fin n → Bool) (k : Fin n) (p : GlobalPlumbingInteriorCharts.localSource) :
    FiniteNormalGerms.localChart sign k p ∈ FiniteKinkRetraction.coreSet sign ↔
      (p : Ambient).1 = 0 ∨ (p : Ambient).2 = 0 := by
  have hr : KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingInteriorCharts.localLift (sign k) p) = (p : Ambient) := by
    change ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) _)
      ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) _).symm _) : Ambient) = _
    rw [Homeomorph.apply_symm_apply]
  change FiniteKinkPlumbing.localInclusion sign k (GlobalPlumbingInteriorCharts.localLift (sign k) p) ∈ _ ↔ _
  rw [local_core_iff, hr]


theorem seam_core_iff (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (p : GlobalPlumbingSeam.Source) :
    FiniteOrientationTransitions.finiteSeamMap sign a p ∈ FiniteKinkRetraction.coreSet sign ↔
      (p : Ambient).2 = 0 := by
  have hcov : p ∈ GlobalPlumbingSeam.lowPiece ∪ GlobalPlumbingSeam.highPiece := by
    rw [GlobalPlumbingSeam.pieces_cover]; trivial
  rcases hcov with hl | hh
  · have h1 := FiniteOrientationTransitions.finiteSeamMap_low sign a ⟨p, hl⟩
    change FiniteOrientationTransitions.finiteSeamMap sign a p = _ at h1
    rw [h1, local_core_iff]
    have hz : (p : Ambient).1 ≠ 0 := by
      intro h0
      have hg := GlobalPlumbingSeam.source_base_gt_normal p
      rw [h0, norm_zero] at hg
      norm_num [GlobalSelfPlumbing.normalRadius] at hg
    rcases a with ⟨k, b⟩
    cases b
    · change (p : Ambient).1 = 0 ∨ (p : Ambient).2 = 0 ↔ _
      exact ⟨fun h => h.resolve_left hz, Or.inr⟩
    · change (KinkyPlumbing.signedSwap (sign k) (p : Ambient)).1 = 0 ∨
        (KinkyPlumbing.signedSwap (sign k) (p : Ambient)).2 = 0 ↔ _
      simp only [KinkyPlumbing.signedSwap_apply]
      constructor
      · rintro (h | h)
        · exact (KinkyPlumbing.planeTwist (sign k)).injective (h.trans (map_zero _).symm)
        · exact absurd ((KinkyPlumbing.planeTwist (sign k)).injective (h.trans (map_zero _).symm)) hz
      · intro h
        left
        rw [h, map_zero]
  · have h1 := FiniteOrientationTransitions.finiteSeamMap_high sign a ⟨p, hh⟩
    change FiniteOrientationTransitions.finiteSeamMap sign a p = _ at h1
    rw [h1, outside_core_iff]
    have hc := congrArg Prod.snd (FiniteOrientationTransitions.finiteSeamMap_high_coordinates a ⟨p, hh⟩)
    exact Iff.of_eq (congrArg (· = (0 : Plane)) hc)

/-- The flat model of the core in each canonical chart. -/
def chartCore : FiniteOrientationTransitions.ChartIndex n → Set Ambient
  | .localPiece _ => {q | q.1 = 0 ∨ q.2 = 0}
  | .outside => {q | q.2 = 0}
  | .seam _ => {q | q.2 = 0}

theorem chartMap_core_iff (sign : Fin n → Bool) (i : FiniteOrientationTransitions.ChartIndex n)
    (p : FiniteOrientationTransitions.sourceSet i) :
    FiniteOrientationTransitions.chartMap sign i p ∈ FiniteKinkRetraction.coreSet sign ↔
      (p : Ambient) ∈ chartCore i := by
  cases i with
  | localPiece k => exact localChart_core_iff sign k p
  | outside => exact outsideChart_core_iff sign p
  | seam a => exact seam_core_iff sign a p


/-! ## Connectivity and density in `ℂ²` -/

theorem isPathConnected_ball_diff_zero (c : Plane) {ρ : ℝ} (hρ : 0 < ρ) (hc : c = 0 ∨ ρ ≤ ‖c‖) :
    IsPathConnected (ball c ρ \ {0}) := by
  rcases hc with rfl | hc
  · have himg : ball (0 : Plane) ρ \ {0} =
        (fun p : ℝ × Plane => (p.1 : ℂ) * p.2) '' (Ioo 0 ρ ×ˢ sphere (0 : Plane) 1) := by
      ext z
      constructor
      · rintro ⟨hz, hz0⟩
        have hz0' : z ≠ 0 := hz0
        have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0'
        refine ⟨(‖z‖, z / (‖z‖ : ℂ)), ⟨⟨hn, by simpa using hz⟩, ?_⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hn.le,
            div_self hn.ne']
        · change (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z
          field_simp [Complex.ofReal_ne_zero.mpr hn.ne']
      · rintro ⟨⟨r, u⟩, ⟨⟨hr0, hrρ⟩, hu⟩, rfl⟩
        have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
        refine ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hu1, mul_one]
          exact hrρ
        · intro h0
          have h0' : (r : ℂ) * u = 0 := h0
          rcases mul_eq_zero.mp h0' with h | h
          · exact hr0.ne' (Complex.ofReal_eq_zero.mp h)
          · rw [h, norm_zero] at hu1
            exact zero_ne_one hu1
    rw [himg]
    have hrank : 1 < Module.rank ℝ Plane := by
      rw [Complex.rank_real_complex]
      norm_num
    exact ((convex_Ioo 0 ρ).isPathConnected (nonempty_Ioo.mpr hρ)).prod
      (isPathConnected_sphere hrank 0 zero_le_one) |>.image (by fun_prop)
  · have he : ball c ρ \ {0} = ball c ρ := by
      apply sdiff_singleton_eq_self
      intro h0
      rw [mem_ball, dist_comm, dist_zero_right] at h0
      linarith
    rw [he]
    exact (convex_ball c ρ).isPathConnected ⟨c, mem_ball_self hρ⟩

/-- A point off both coordinate axes, arbitrarily close inside an open set. -/
theorem exists_off_axes (K : Set Ambient) (hK : IsOpen K) (y : Ambient) (hy : y ∈ K) (r : ℝ) (hr : 0 < r) :
    ∃ q ∈ K, q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ dist q y < r := by
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.mp hK y hy
  let m1 : ℝ := if y.1 = 0 then 1 else ‖y.1‖
  let m2 : ℝ := if y.2 = 0 then 1 else ‖y.2‖
  have hm1 : 0 < m1 := by
    by_cases h : y.1 = 0
    · simp [m1, h]
    · simp only [m1, h, ite_false]; exact norm_pos_iff.mpr h
  have hm2 : 0 < m2 := by
    by_cases h : y.2 = 0
    · simp [m2, h]
    · simp only [m2, h, ite_false]; exact norm_pos_iff.mpr h
  obtain ⟨M, hMdef⟩ : ∃ M, M = min (min r ρ') (min m1 m2) := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hMdef]; positivity
  have hMr : M ≤ r := hMdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hMρ : M ≤ ρ' := hMdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hM1 : M ≤ m1 := hMdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hM2 : M ≤ m2 := hMdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = M / 2 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hδr : δ < r := by rw [hδdef]; linarith
  have hδρ : δ < ρ' := by rw [hδdef]; linarith
  have hδ1 : δ < m1 := by rw [hδdef]; linarith
  have hδ2 : δ < m2 := by rw [hδdef]; linarith
  let q : Ambient := (y.1 + (δ : ℂ), y.2 + (δ : ℂ))
  have hdist : dist q y = δ := by
    rw [Prod.dist_eq]
    simp only [q, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hδ.le, max_self]
  have hne : ∀ (c : Plane) (m : ℝ), m = (if c = 0 then 1 else ‖c‖) → δ < m → c + (δ : ℂ) ≠ 0 := by
    intro c m hm hδm h
    by_cases hc : c = 0
    · rw [hc, zero_add] at h
      exact hδ.ne' (Complex.ofReal_eq_zero.mp h)
    · have hm' : m = ‖c‖ := by simp [hm, hc]
      have hcδ : c = -(δ : ℂ) := eq_neg_of_add_eq_zero_left h
      have hnorm : ‖c‖ = δ := by rw [hcδ, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      linarith
  refine ⟨q, hball ?_, hne y.1 m1 rfl hδ1, hne y.2 m2 rfl hδ2, by rw [hdist]; exact hδr⟩
  rw [mem_ball, hdist]
  exact hδρ


/-! ## Flat pieces in the canonical interior charts -/

theorem chart_flatPiece (sign : Fin n → Bool) (i : FiniteOrientationTransitions.ChartIndex n)
    (p₀ : FiniteOrientationTransitions.sourceSet i) (hp₀ : (p₀ : Ambient) ∈ chartCore i) :
    ∃ F : FlatPiece (FiniteKinkRetraction.coreSet sign) Ambient,
      FiniteOrientationTransitions.chartMap sign i p₀ ∈ range F.Φ ∧
      range F.Φ ⊆ range (FiniteOrientationTransitions.chartMap sign i) := by
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.mp (FiniteOrientationTransitions.isOpen_sourceSet i) _ p₀.2
  let m1 : ℝ := if (p₀ : Ambient).1 = 0 then 1 else ‖(p₀ : Ambient).1‖
  let m2 : ℝ := if (p₀ : Ambient).2 = 0 then 1 else ‖(p₀ : Ambient).2‖
  have hm1 : 0 < m1 := by
    by_cases h : (p₀ : Ambient).1 = 0
    · simp [m1, h]
    · simp only [m1, h, ite_false]; exact norm_pos_iff.mpr h
  have hm2 : 0 < m2 := by
    by_cases h : (p₀ : Ambient).2 = 0
    · simp [m2, h]
    · simp only [m2, h, ite_false]; exact norm_pos_iff.mpr h
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = min ρ₀ (min m1 m2) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρρ₀ : ρ ≤ ρ₀ := hρdef ▸ min_le_left _ _
  have hρ1 : (p₀ : Ambient).1 = 0 ∨ ρ ≤ ‖(p₀ : Ambient).1‖ := by
    by_cases h : (p₀ : Ambient).1 = 0
    · exact Or.inl h
    · right
      have : ρ ≤ m1 := hρdef ▸ (min_le_right _ _).trans (min_le_left _ _)
      simpa [m1, h] using this
  have hρ2 : (p₀ : Ambient).2 = 0 ∨ ρ ≤ ‖(p₀ : Ambient).2‖ := by
    by_cases h : (p₀ : Ambient).2 = 0
    · exact Or.inl h
    · right
      have : ρ ≤ m2 := hρdef ▸ (min_le_right _ _).trans (min_le_right _ _)
      simpa [m2, h] using this
  let K : Set Ambient := ball (p₀ : Ambient) ρ
  have hKS : K ⊆ FiniteOrientationTransitions.sourceSet i := (ball_subset_ball hρρ₀).trans hball
  let Φ : K → FiniteKinkPlumbing.Space sign :=
    fun k => FiniteOrientationTransitions.chartMap sign i ⟨k, hKS k.2⟩
  have hinc : IsOpenEmbedding (Set.inclusion hKS) :=
    IsOpenEmbedding.of_comp _ (FiniteOrientationTransitions.isOpen_sourceSet i).isOpenEmbedding_subtypeVal
      (isOpen_ball.isOpenEmbedding_subtypeVal)
  have hemb : IsOpenEmbedding Φ := (FiniteOrientationTransitions.isOpenEmbedding_chartMap sign i).comp hinc
  have hKprod : K = ball (p₀ : Ambient).1 ρ ×ˢ ball (p₀ : Ambient).2 ρ := (ball_prod_same _ _ _).symm
  have hconn : IsPathConnected (K \ chartCore i) := by
    cases i with
    | localPiece k =>
      have he : K \ chartCore (FiniteOrientationTransitions.ChartIndex.localPiece k) =
          (ball (p₀ : Ambient).1 ρ \ {0}) ×ˢ (ball (p₀ : Ambient).2 ρ \ {0}) := by
        rw [hKprod]
        ext q
        simp only [chartCore, mem_diff, mem_prod, mem_setOf_eq, mem_singleton_iff, not_or]
        tauto
      rw [he]
      exact (isPathConnected_ball_diff_zero _ hρ hρ1).prod (isPathConnected_ball_diff_zero _ hρ hρ2)
    | outside =>
      have h0 : (p₀ : Ambient).2 = 0 := hp₀
      have he : K \ chartCore (n := n) FiniteOrientationTransitions.ChartIndex.outside =
          ball (p₀ : Ambient).1 ρ ×ˢ (ball (p₀ : Ambient).2 ρ \ {0}) := by
        rw [hKprod]
        ext q
        simp only [chartCore, mem_diff, mem_prod, mem_setOf_eq, mem_singleton_iff]
        tauto
      rw [he]
      exact ((convex_ball _ _).isPathConnected ⟨_, mem_ball_self hρ⟩).prod
        (isPathConnected_ball_diff_zero _ hρ (Or.inl h0))
    | seam a =>
      have h0 : (p₀ : Ambient).2 = 0 := hp₀
      have he : K \ chartCore (FiniteOrientationTransitions.ChartIndex.seam a) =
          ball (p₀ : Ambient).1 ρ ×ˢ (ball (p₀ : Ambient).2 ρ \ {0}) := by
        rw [hKprod]
        ext q
        simp only [chartCore, mem_diff, mem_prod, mem_setOf_eq, mem_singleton_iff]
        tauto
      rw [he]
      exact ((convex_ball _ _).isPathConnected ⟨_, mem_ball_self hρ⟩).prod
        (isPathConnected_ball_diff_zero _ hρ (Or.inl h0))
  have hsub : ∀ q : Ambient, q ∈ chartCore i → q.1 = 0 ∨ q.2 = 0 := by
    intro q hq
    cases i with
    | localPiece k => exact hq
    | outside => exact Or.inr hq
    | seam a => exact Or.inr hq
  refine ⟨⟨K, convex_ball _ _, chartCore i, Φ, hemb, fun k => chartMap_core_iff sign i _, hconn, ?_⟩,
    ⟨⟨p₀, mem_ball_self hρ⟩, rfl⟩, ?_⟩
  · intro y hy r hr
    obtain ⟨q, hqK, hq1, hq2, hqd⟩ := exists_off_axes K isOpen_ball y hy r hr
    exact ⟨q, hqK, fun hq => (hsub q hq).elim hq1 hq2, hqd⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨_, rfl⟩

end Poincare4D.ActualLowSpinePi1Proof
