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
        simp only [chartCore, mem_sdiff, mem_prod, mem_ofPred_eq, mem_singleton_iff, not_or]
        tauto
      rw [he]
      exact (isPathConnected_ball_diff_zero _ hρ hρ1).prod (isPathConnected_ball_diff_zero _ hρ hρ2)
    | outside =>
      have h0 : (p₀ : Ambient).2 = 0 := hp₀
      have he : K \ chartCore (n := n) FiniteOrientationTransitions.ChartIndex.outside =
          ball (p₀ : Ambient).1 ρ ×ˢ (ball (p₀ : Ambient).2 ρ \ {0}) := by
        rw [hKprod]
        ext q
        simp only [chartCore, mem_sdiff, mem_prod, mem_ofPred_eq, mem_singleton_iff]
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
        simp only [chartCore, mem_sdiff, mem_prod, mem_ofPred_eq, mem_singleton_iff]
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


/-! ## Flat pieces at the core boundary circle: the outer band -/

theorem band_flatPiece (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n) (ho : (o.2 : Plane) = 0)
    (hR : ‖(o.1 : Plane)‖ = FiniteKinkPorts.outerRadius n) :
    ∃ F : FlatPiece (FiniteKinkRetraction.coreSet sign) Ambient,
      FiniteKinkPlumbing.outsideInclusion sign o ∈ range F.Φ ∧
      Disjoint (range F.Φ) (ActualReembeddingContract.positiveBoundary sign) ∧
      ∀ a, FiniteCorrectedOuterMark.correctedMark sign a ∈ range F.Φ → ‖(a.2 : Plane)‖ < normalRadius := by
  let ρ : ℝ := 1 / 16
  have hρ : (0 : ℝ) < ρ := by norm_num [ρ]
  have hρn : ρ < normalRadius := by norm_num [ρ, GlobalSelfPlumbing.normalRadius]
  let A : Set Plane := closedBall 0 (FiniteKinkPorts.outerRadius n) ∩ ball (o.1 : Plane) ρ
  let K : Set Ambient := A ×ˢ ball (0 : Plane) ρ
  have hbase : ∀ k : K, (k : Ambient).1 ∈ FiniteKinkPorts.outsideBase n := by
    intro k
    have h1 : ‖(k : Ambient).1‖ ≤ FiniteKinkPorts.outerRadius n := mem_closedBall_zero_iff.mp k.2.1.1
    have h2 : dist (k : Ambient).1 (o.1 : Plane) < ρ := k.2.1.2
    refine FiniteKinkPorts.outer_band_mem_base h1 ?_
    have ht := norm_sub_norm_le (o.1 : Plane) (k : Ambient).1
    rw [← dist_eq_norm, dist_comm] at ht
    dsimp [FiniteKinkPorts.bandRadius]
    norm_num [ρ] at h2
    linarith
  have hnorm : ∀ k : K, (k : Ambient).2 ∈ closedBall (0 : Plane) normalRadius := fun k =>
    mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp k.2.2).le.trans hρn.le)
  let outPt : K → FiniteKinkPorts.Outside n := fun k => (⟨(k : Ambient).1, hbase k⟩, ⟨(k : Ambient).2, hnorm k⟩)
  have hband : ∀ k : K, outPt k ∈ FiniteKinkPlumbing.outerOpen n := by
    intro k
    change FiniteKinkPorts.bandRadius n < ‖(k : Ambient).1‖
    have h2 : dist (k : Ambient).1 (o.1 : Plane) < ρ := k.2.1.2
    have ht := norm_sub_norm_le (o.1 : Plane) (k : Ambient).1
    rw [← dist_eq_norm, dist_comm] at ht
    dsimp [FiniteKinkPorts.bandRadius]
    norm_num [ρ] at h2
    linarith
  let ι : K → FiniteKinkPlumbing.outerOpen n := fun k => ⟨outPt k, hband k⟩
  have hιc : Continuous ι := by
    apply Continuous.subtype_mk
    exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  let coord : FiniteKinkPlumbing.outerOpen n → Ambient := fun x => ((x.1.1 : Plane), (x.1.2 : Plane))
  have hcoord : Continuous coord :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hιemb : IsEmbedding ι := IsEmbedding.of_comp hιc hcoord IsEmbedding.subtypeVal
  have hιrange : range ι = coord ⁻¹' (ball (o.1 : Plane) ρ ×ˢ ball (0 : Plane) ρ) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k.2.1.2, k.2.2⟩
    · intro hx
      have hxK : coord x ∈ K := ⟨⟨x.1.1.2.1, hx.1⟩, hx.2⟩
      exact ⟨⟨coord x, hxK⟩, rfl⟩
  have hιopen : IsOpenEmbedding ι :=
    ⟨hιemb, hιrange ▸ (isOpen_ball.prod isOpen_ball).preimage hcoord⟩
  let Φ : K → FiniteKinkPlumbing.Space sign := FiniteKinkPlumbing.outerOpenMap sign ∘ ι
  have hemb : IsOpenEmbedding Φ := (FiniteKinkPlumbing.isOpenEmbedding_outerOpenMap sign).comp hιopen
  have hcoreK : ∀ k : K, Φ k ∈ FiniteKinkRetraction.coreSet sign ↔ (k : Ambient) ∈ {q : Ambient | q.2 = 0} :=
    fun k => outside_core_iff sign (outPt k)
  have hAconv : Convex ℝ A := (convex_closedBall _ _).inter (convex_ball _ _)
  have hoA : (o.1 : Plane) ∈ A := ⟨o.1.2.1, mem_ball_self hρ⟩
  have hconn : IsPathConnected (K \ {q : Ambient | q.2 = 0}) := by
    have he : K \ {q : Ambient | q.2 = 0} = A ×ˢ (ball (0 : Plane) ρ \ {0}) := by
      ext q
      simp only [K, mem_sdiff, mem_prod, mem_ofPred_eq, mem_singleton_iff]
      tauto
    rw [he]
    exact (hAconv.isPathConnected ⟨_, hoA⟩).prod (isPathConnected_ball_diff_zero 0 hρ (Or.inl rfl))
  have hdense : ∀ y ∈ K, ∀ r > 0, ∃ q ∈ K, q ∉ {q : Ambient | q.2 = 0} ∧ dist q y < r := by
    intro y hy r hr
    obtain ⟨q, hqK, -, hq2, hqd⟩ := exists_off_axes (univ ×ˢ ball (0 : Plane) ρ)
      (isOpen_univ.prod isOpen_ball) y ⟨trivial, hy.2⟩ r hr
    refine ⟨(y.1, q.2), ⟨hy.1, hqK.2⟩, hq2, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact lt_of_le_of_lt (le_max_right _ _) (by rwa [Prod.dist_eq] at hqd)
  let F : FlatPiece (FiniteKinkRetraction.coreSet sign) Ambient :=
    ⟨K, hAconv.prod (convex_ball _ _), {q | q.2 = 0}, Φ, hemb, hcoreK, hconn, hdense⟩
  have hoK : ((o.1 : Plane), (o.2 : Plane)) ∈ K := ⟨hoA, by rw [ho]; exact mem_ball_self hρ⟩
  refine ⟨F, ⟨⟨_, hoK⟩, ?_⟩, ?_, ?_⟩
  · change FiniteKinkPlumbing.outsideInclusion sign (outPt ⟨_, hoK⟩) = _
    rfl
  · apply Disjoint.closure_right _ hemb.isOpen_range
    rw [disjoint_left]
    rintro _ ⟨k, rfl⟩ ⟨hb, hneg⟩
    have hk : outPt k ∈ FiniteKinkBoundary.outsideBoundary := (FiniteKinkBoundary.outsideInclusion_mem_iff sign _).mp hb
    have hk2 : ‖(k : Ambient).2‖ < normalRadius := (mem_ball_zero_iff.mp k.2.2).trans hρn
    have hk1 : ‖(k : Ambient).1‖ = FiniteKinkPorts.outerRadius n := by
      apply le_antisymm (mem_closedBall_zero_iff.mp k.2.1.1)
      by_contra hlt
      exact hk ⟨lt_of_not_ge hlt, hk2⟩
    apply hneg
    let b : FiniteKinkPorts.OuterTorus n :=
      (⟨(k : Ambient).1, mem_sphere_zero_iff_norm.mpr hk1⟩, ⟨(k : Ambient).2, hnorm k⟩)
    refine ⟨(FiniteCorrectedOuterMark.markingTwist sign).symm b, ?_⟩
    change FiniteKinkPlumbing.outerMark sign
      ((FiniteCorrectedOuterMark.markingTwist sign) ((FiniteCorrectedOuterMark.markingTwist sign).symm b)) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  · rintro a ⟨k, hk⟩
    have he : FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist sign a) = outPt k :=
      (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective hk.symm
    have h2 := congrArg (fun x : FiniteKinkPorts.Outside n => ‖(x.2 : Plane)‖) he
    change ‖((FiniteCorrectedOuterMark.markingTwist sign a).2 : Plane)‖ = ‖(k : Ambient).2‖ at h2
    rw [FiniteCorrectedOuterMark.markingTwist_norm] at h2
    rw [h2]
    exact (mem_ball_zero_iff.mp k.2.2).trans hρn


/-! ## Every core point of a block lies in a flat piece -/

theorem positiveBoundary_subset_boundary (sign : Fin n → Bool) :
    ActualReembeddingContract.positiveBoundary sign ⊆ FiniteKinkBoundary.boundarySet sign :=
  closure_minimal sdiff_subset (FiniteKinkBoundary.isClosed_boundarySet sign)

/-- **Flat pieces at every core point.** Each piece avoids the positive boundary, and the corrected attaching marks
it meets have normal strictly inside the normal disk. -/
theorem core_flatPiece (sign : Fin n → Bool) (x : FiniteKinkPlumbing.Space sign)
    (hx : x ∈ FiniteKinkRetraction.coreSet sign) :
    ∃ F : FlatPiece (FiniteKinkRetraction.coreSet sign) Ambient, x ∈ range F.Φ ∧
      Disjoint (range F.Φ) (ActualReembeddingContract.positiveBoundary sign) ∧
      ∀ a, FiniteCorrectedOuterMark.correctedMark sign a ∈ range F.Φ → ‖(a.2 : Plane)‖ < normalRadius := by
  by_cases hb : x ∈ FiniteKinkBoundary.boundarySet sign
  · rcases hx with ⟨o, ho, rfl⟩ | ⟨q, hq, rfl⟩
    · have hob := (FiniteKinkBoundary.outsideInclusion_mem_iff sign o).mp hb
      have ho' : (o.2 : Plane) = 0 := ho
      have hR : ‖(o.1 : Plane)‖ = FiniteKinkPorts.outerRadius n := by
        apply le_antisymm (mem_closedBall_zero_iff.mp o.1.2.1)
        by_contra hlt
        apply hob
        refine ⟨lt_of_not_ge hlt, ?_⟩
        rw [ho', norm_zero]
        norm_num [GlobalSelfPlumbing.normalRadius]
      exact band_flatPiece sign o ho' hR
    · exfalso
      have hqb := (FiniteKinkBoundary.localBoundary_iff sign q).mp
        ((FiniteKinkBoundary.localsInclusion_mem_iff sign q).mp hb)
      have hnr : (0 : ℝ) < normalRadius := by norm_num [GlobalSelfPlumbing.normalRadius]
      rcases hq with h | h
      · have := hqb.1
        rw [h, norm_zero] at this
        linarith
      · have := hqb.2
        rw [h, norm_zero] at this
        linarith
  · obtain ⟨i, p₀, rfl⟩ := FiniteOrientationTransitions.exists_chartMap sign x hb
    have hp₀ := (chartMap_core_iff sign i p₀).mp hx
    obtain ⟨F, hF, hsub⟩ := chart_flatPiece sign i p₀ hp₀
    have hint : ∀ y ∈ range F.Φ, y ∉ FiniteKinkBoundary.boundarySet sign := by
      intro y hy
      obtain ⟨p, rfl⟩ := hsub hy
      exact FiniteOrientationTransitions.chartMap_not_mem_boundary sign i p
    refine ⟨F, hF, ?_, ?_⟩
    · rw [disjoint_left]
      exact fun y hy hpb => hint y hy (positiveBoundary_subset_boundary sign hpb)
    · intro a ha
      exact absurd (ActualStageRetainedBoundary.corrected_mem_boundary sign a) (hint _ ha)

theorem isClosed_coreSet (sign : Fin n → Bool) : IsClosed (FiniteKinkRetraction.coreSet sign) := by
  rw [← FiniteKinkRetraction.range_coreDisk]
  exact (isCompact_range (FiniteKinkCore.coreDisk sign).continuous).isClosed

/-- **(P-S), block-local path pushoff.** In an original finite-kink block, every path with both endpoints off the
core is homotopic rel endpoints to a path off the core. -/
theorem block_path_pushoff (sign : Fin n → Bool) {a b : FiniteKinkPlumbing.Space sign}
    (ha : a ∉ FiniteKinkRetraction.coreSet sign) (hb : b ∉ FiniteKinkRetraction.coreSet sign) (δ : Path a b) :
    ∃ δ' : Path a b, (∀ t, δ' t ∉ FiniteKinkRetraction.coreSet sign) ∧ δ.Homotopic δ' :=
  path_pushoff_of_flat (isClosed_coreSet sign)
    (fun x hx => (core_flatPiece sign x hx).imp fun _ h => h.1) ha hb δ

end Poincare4D.ActualLowSpinePi1Proof
