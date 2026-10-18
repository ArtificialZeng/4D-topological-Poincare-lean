import MatchedManifoldArc
import ActualArcCassonTransport

/-! Genuine radius and complete trace control in an actual manifold chart.
Only the chart source is used, so the compact-radius argument does not
require a Euclidean ambient target. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Metric Topology Filter Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.ManifoldArcRealization
open Poincare4D.CleanArcRealization
open Poincare4D.CoreReembedding.ActualArcCassonTransport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H' M : Type*} [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H' M]
variable {J : ModelWithCorners ℝ E H'}

theorem exists_manifold_matched_radius_data
    (D : PartialDiffeomorph 𝓘(ℝ,FourSpace) J FourSpace M ∞)
    (haxis : ∀ t ∈ Icc (0 : ℝ) 1,axis t∈D.source)
    (g₀ g₁ : Plane → M)
    (hstart : (fun w => D (startAxis w))=ᶠ[𝓝 0] g₀)
    (hexit : (fun z => D (exitAxis z))=ᶠ[𝓝 0] g₁) :
    ∃ R : ℝ,0<R ∧ ∃ r : ℝ,0<r ∧ 4*r<R ∧ r<1 ∧
      (∀ w : Plane,‖w‖≤R → startAxis w∈D.source ∧ D (startAxis w)=g₀ w) ∧
      (∀ z : Plane,‖z‖≤R → exitAxis z∈D.source ∧ D (exitAxis z)=g₁ z) ∧
      (∀ s ∈ Icc (0 : ℝ) (1+r^2),∀ w : Plane,‖w‖≤4*r → ((s : Plane),w)∈D.source) := by
  have hzero : startAxis 0∈D.source := by simpa [startAxis,axis] using haxis 0 (by norm_num)
  have hone : exitAxis 0∈D.source := by simpa [exitAxis,axis] using haxis 1 (by norm_num)
  have hs : ∀ᶠ w : Plane in 𝓝 0,startAxis w∈D.source ∧ D (startAxis w)=g₀ w := by
    filter_upwards [continuous_startAxis.continuousAt.preimage_mem_nhds (D.open_source.mem_nhds hzero),hstart] with w hw he
    exact ⟨hw,he⟩
  have he : ∀ᶠ z : Plane in 𝓝 0,exitAxis z∈D.source ∧ D (exitAxis z)=g₁ z := by
    filter_upwards [continuous_exitAxis.continuousAt.preimage_mem_nhds (D.open_source.mem_nhds hone),hexit] with z hz he
    exact ⟨hz,he⟩
  obtain ⟨δ₀,hδ₀,hs₀⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨δ₁,hδ₁,hs₁⟩ := Metric.mem_nhds_iff.mp he
  let R := min δ₀ δ₁/2
  have hR : 0<R := by dsimp [R]; positivity
  have hR₀ : R<δ₀ := (half_lt_self (lt_min hδ₀ hδ₁)).trans_le (min_le_left _ _)
  have hR₁ : R<δ₁ := (half_lt_self (lt_min hδ₀ hδ₁)).trans_le (min_le_right _ _)
  let K : Set FourSpace := axis '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (Complex.continuous_ofReal.prodMk continuous_const)
  have hKD : K⊆D.source := by rintro p ⟨t,ht,rfl⟩; exact haxis t ht
  obtain ⟨ε,hε,hsub⟩ := hK.exists_cthickening_subset_open D.open_source hKD
  let r := min (R/8) (min (ε/8) (1/8))
  have hr : 0<r := by dsimp [r]; positivity
  have hrR : r≤R/8 := min_le_left _ _
  have hrε : r≤ε/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁ : r≤1/8 := (min_le_right _ _).trans (min_le_right _ _)
  have h4ε : 4*r≤ε := by linarith
  have hr₂ : r^2≤ε := by nlinarith [sq_nonneg r]
  refine ⟨R,hR,r,hr,by linarith,by linarith,?_,?_,?_⟩
  · intro w hw
    apply hs₀
    simpa [Metric.mem_ball,dist_zero_right] using hw.trans_lt hR₀
  · intro z hz
    apply hs₁
    simpa [Metric.mem_ball,dist_zero_right] using hz.trans_lt hR₁
  · intro s hs w hw
    let q := min s 1
    have hq : q∈Icc (0 : ℝ) 1 := ⟨le_min hs.1 (by norm_num),min_le_right _ _⟩
    have hsq : |s-q|≤r^2 := by
      by_cases h : s≤1
      · simp only [q,min_eq_left h,sub_self,abs_zero]
        exact sq_nonneg r
      · have h' : 1≤s := (lt_of_not_ge h).le
        rw [show q=1 from min_eq_right h',abs_of_nonneg (sub_nonneg.mpr h')]
        linarith [hs.2]
    apply hsub
    apply mem_cthickening_of_dist_le ((s : Plane),w) (axis q) ε K ⟨q,hq,rfl⟩
    change max (dist (s : Plane) (q : Plane)) (dist w 0)≤ε
    apply max_le
    · simpa [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hsq.trans hr₂
    · simpa only [dist_zero_right] using hw.trans h4ε

theorem exists_manifold_matched_radius_in_open
    (D : PartialDiffeomorph 𝓘(ℝ,FourSpace) J FourSpace M ∞)
    (haxis : ∀ t∈Icc (0 : ℝ) 1,axis t∈D.source)
    (g₀ g₁ : Plane → M)
    (hstart : (fun w => D (startAxis w))=ᶠ[𝓝 0] g₀)
    (hexit : (fun z => D (exitAxis z))=ᶠ[𝓝 0] g₁)
    (O : Set Plane) (hO : IsOpen O) (hO₀ : (0 : Plane)∈O) :
    ∃ R : ℝ,0<R ∧ ∃ r : ℝ,0<r ∧ 4*r<R ∧ r<1 ∧
      Metric.closedBall (0 : Plane) R⊆O ∧
      (∀ w : Plane,‖w‖≤R → startAxis w∈D.source ∧ D (startAxis w)=g₀ w) ∧
      (∀ z : Plane,‖z‖≤R → exitAxis z∈D.source ∧ D (exitAxis z)=g₁ z) ∧
      (∀ s∈Icc (0 : ℝ) (1+r^2),∀ w : Plane,‖w‖≤4*r → ((s : Plane),w)∈D.source) := by
  obtain ⟨R,hR,r,hr,h4r,hr₁,hDs,hDe,htrace⟩ := exists_manifold_matched_radius_data D haxis g₀ g₁ hstart hexit
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hO₀)
  let R' := min R δ/2
  have hR' : 0<R' := by dsimp [R']; positivity
  have hR'R : R'≤R := (half_le_self (le_of_lt (lt_min hR hδ))).trans (min_le_left _ _)
  have hR'δ : R'<δ := (half_lt_self (lt_min hR hδ)).trans_le (min_le_right _ _)
  let r' := min (r/2) (R'/8)
  have hr' : 0<r' := by dsimp [r']; positivity
  have hr'r : r'≤r := (min_le_left _ _).trans (half_le_self hr.le)
  have hr'R : r'≤R'/8 := min_le_right _ _
  refine ⟨R',hR',r',hr',by linarith,hr'r.trans_lt hr₁,?_,?_,?_,?_⟩
  · intro w hw
    apply hδsub
    simpa [Metric.mem_ball,dist_zero_right] using
      (show ‖w‖<δ from (by simpa using hw : ‖w‖≤R').trans_lt hR'δ)
  · intro w hw; exact hDs w (hw.trans hR'R)
  · intro z hz; exact hDe z (hz.trans hR'R)
  · intro s hs w hw
    apply htrace s ⟨hs.1,?_⟩ w (hw.trans (by linarith))
    nlinarith [hs.2]


end Poincare4D.ManifoldArcRealization
