import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckBeltSeam5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The peeled-slice lift of the final in-chart neck isotopy, factored away
from the three nested changes of upper half. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

def step2_annToEucBelt (x : Euc4) (hx : x ∈ beltAnnDom) : beltEucDom :=
  ⟨x, ⟨by linarith only [hx.2.1], hx.2.2⟩⟩

lemma step2_beltAnn_of_radial (z : beltEucDom)
    (h : (1/4 : ℝ) < z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2) :
    z.1 ∈ beltAnnDom := ⟨h, by linarith only [z.2.1], z.2.2⟩

private lemma step2_beltNorm_sq (z : beltEucDom) :
    ‖(beltEucToBallSphere z).1.1‖ ^ 2 = z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 := by
  change ‖(WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3)‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

def step2_beltPoint {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (g : AnnularCInfFramedSphere M ∅) (c : ℝ) (x : Euc4) : M :=
  let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
  g.extMap (‖Y‖⁻¹ • Y, (2*c*‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)])

section
variable {W_hi M M₁ κ : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
variable (H : RegularUpper3Half5D W_hi M M₁ κ)
  (a : κ) {b : κ} (hb : b ∉ ({a} : Set κ))
  (g : AnnularCInfFramedSphere M ∅) (hg : Function.Injective g.framing)
  {c : ℝ} (hc : 0 < c) (hc4 : 4*c ≤ 1)
  (hTube : ∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
    H.hiTube b (θ,w) = g.framing (θ, ⟨c • w.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      nlinarith [mem_closedBall_zero_iff.mp w.2]⟩))
  (hDisj : ∀ k : κ, k ∉ ({a} : Set κ) → k ≠ b →
    Disjoint (range g.framing) (H.hi.C k))

set_option maxHeartbeats 1500000 in
lemma step2_neckBelt_ann (z : beltEucDom)
    (hz : (1/4 : ℝ) < z.1 0^2 + z.1 1^2 + z.1 2^2) :
    (extendedBeltChartUpperHalfPeeled H {a} hb g hg hc hc4 hTube hDisj
      (beltEucToBallSphere z)).1 = H.hi.botEmb (step2_beltPoint g c z.1) := by
  have hn : (1/2 : ℝ) < ‖(beltEucToBallSphere z).1.1‖ := by
    have hs := step2_beltNorm_sq z
    apply (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp
    linarith only [hs, hz]
  rw [extendedBeltChartUpperHalfPeeled_gt_half H {a} hb g hg hc hc4 hTube hDisj _ hn]
  apply congrArg H.hi.botEmb
  exact (g.extMap_eq _ _).symm

set_option maxHeartbeats 3000000 in
lemma step2_neckBelt_low (z : beltEucDom)
    (hz : z.1 0^2 + z.1 1^2 + z.1 2^2 ≤ (1/4 : ℝ)) :
    (extendedBeltChartUpperHalfPeeled H {a} hb g hg hc hc4 hTube hDisj
      (beltEucToBallSphere z)).1 ∈ H.hi.H3 b := by
  have hn : ‖(beltEucToBallSphere z).1.1‖ ≤ 1/2 := by
    have hs := step2_beltNorm_sq z
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    linarith only [hs,hz]
  have hlt : ‖(beltEucToBallSphere z).1.1‖ < 1 := hn.trans_lt (by norm_num)
  have h2 : ‖(2:ℝ) • (beltEucToBallSphere z).1.1‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith only [hn]
  let p := beltEucToBallSphere z
  let x : Metric.ball (0 : Euc 3) 2 := ⟨(2:ℝ) • p.1.1, mem_ball_zero_iff.mpr (by
    change ‖(2:ℝ) • (beltEucToBallSphere z).1.1‖ < 2
    exact h2.trans_lt (by norm_num))⟩
  have he : extendedBeltChartUpperHalfPeeled H {a} hb g hg hc hc4 hTube hDisj p =
      beltChartUpperHalfPeeled H {a} hb (x,p.2) :=
    extendedBeltChartUpperHalfPeeled_lt_one H {a} hb g hg hc hc4 hTube hDisj p hlt
  have hm : (beltChartUpperHalfPeeled H {a} hb (x,p.2)).1 ∈ H.hi.H3 b :=
    beltChartUpperHalfPeeled_mem_H3_of_le_one H {a} hb x h2 p.2
  exact (congrArg Subtype.val he).symm ▸ hm

include hc hTube in
set_option maxHeartbeats 1200000 in
lemma step2_neckBot_not_H3 {p : M}
    (hp : p ∉ g.framing '' (univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ c})) :
    H.hi.botEmb p ∉ H.hi.H3 b := by
  intro hmem
  let q := H.hi.h3Chart b ⟨H.hi.botEmb p,hmem⟩
  have he := congrArg Subtype.val ((H.hi.h3Chart b).symm_apply_apply ⟨H.hi.botEmb p,hmem⟩)
  obtain ⟨ha,heq⟩ := H.hi_inter_bot_H3 b p q he.symm
  rw [H.hiAtt_eq_hiTube b] at heq
  erw [hTube] at heq
  apply hp
  rw [heq]
  refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
  change ‖c • (modelH3ToDiskCap (H.hi_r₀_pos b) q).2.1‖ ≤ c
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hq : ‖(modelH3ToDiskCap (H.hi_r₀_pos b) q).2.1‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos b) q).2.2
  exact mul_le_of_le_one_right hc.le hq

end

section
variable {W_hi M M₁ κ : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

set_option maxHeartbeats 1500000 in
/-- A pointwise bridge from the chart-endpoint classification to the actual
peeled-slice isotopy endpoint. -/
lemma step2_neckLift_endpoint5D
    (H : RegularUpper3Half5D W_hi M M₁ κ) (a b : κ)
    (φ : beltEucDom → UpperHalfPeeledSlice H {a})
    (hφ : Topology.IsOpenEmbedding φ)
    (f : Euc4 → M)
    (hann : ∀ (z : beltEucDom) (hz : z.1 ∈ beltAnnDom), (φ z).1 = H.hi.botEmb (f z.1))
    (hlow : ∀ z : beltEucDom, z.1 0^2 + z.1 1^2 + z.1 2^2 ≤ (1/4 : ℝ) →
      (φ z).1 ∈ H.hi.H3 b)
    (A : SmoothAmbientIsotopy4D beltEucDom)
    (hout : ∀ t (x : Euc4), ((7 / 4 : ℝ)^2 < x 0^2 + x 1^2 + x 2^2 ∨ Real.pi / 4 < |x 3|) →
      A.toAmbient.homeo t x = x)
    (z : UpperHalfPeeledSlice H {a}) (p₂ p_out : M)
    (hz : z.1 = H.hi.botEmb p₂) (hNoCore : H.hi.botEmb p₂ ∉ H.hi.H3 b)
    (hBridge :
      (p_out = p₂ ∧ ∀ x ∈ beltAnnDom, x 0^2 + x 1^2 + x 2^2 ≤ (7/4 : ℝ)^2 →
        |x 3| ≤ Real.pi/4 → p₂ ≠ f x) ∨
      (∃ x ∈ beltAnnDom, A.toAmbient.homeo 1 x ∈ beltAnnDom ∧
        p₂ = f x ∧ p_out = f (A.toAmbient.homeo 1 x))) :
    ((extendIsotopyOfOpenEmbEuc4 isOpen_beltEucDom Subset.rfl φ hφ A.toAmbient).homeo 1 z).1 =
      H.hi.botEmb p_out := by
  classical
  rcases hBridge with ⟨hr,hNot⟩ | ⟨x,hx,hy,hp,hr⟩
  · rw [hr]
    by_cases hR : z ∈ range φ
    · obtain ⟨x,hx⟩ := hR
      have hxOut : (7/4 : ℝ)^2 < x.1 0^2 + x.1 1^2 + x.1 2^2 ∨ Real.pi/4 < |x.1 3| := by
        by_contra h
        push Not at h
        have he : (φ x).1 = H.hi.botEmb p₂ :=
          (congrArg Subtype.val hx).trans hz
        by_cases hgt : (1/4 : ℝ) < x.1 0^2 + x.1 1^2 + x.1 2^2
        · have ha := step2_beltAnn_of_radial x hgt
          exact hNot x.1 ha h.1 h.2 (injective_botEmb_upperHalf H (he.symm.trans (hann x ha)))
        · have hl := hlow x (le_of_not_gt hgt)
          exact hNoCore (he ▸ hl)
      rw [← hx, extendIsotopyOfOpenEmbEuc4_apply_chart]
      have hm : A.toAmbient.homeo 1 x.1 ∈ beltEucDom := by
        rw [hout 1 x.1 hxOut]
        exact x.2
      have he : (⟨A.toAmbient.homeo 1 x.1,hm⟩ : beltEucDom) = x :=
        Subtype.ext (hout 1 x.1 hxOut)
      -- The proof field of the chart point is irrelevant.
      change (φ ⟨A.toAmbient.homeo 1 x.1,hm⟩).1 = H.hi.botEmb p₂
      rw [he]
      exact (congrArg Subtype.val hx).trans hz
    · rw [extendIsotopyOfOpenEmbEuc4_apply_outside isOpen_beltEucDom Subset.rfl φ hφ A.toAmbient 1
        (fun ⟨x,_,he⟩ => hR ⟨x,he⟩)]
      exact hz
  · let zx := step2_annToEucBelt x hx
    let zy := step2_annToEucBelt (A.toAmbient.homeo 1 x) hy
    have hzx : z = φ zx := Subtype.ext (hz.trans (by rw [hp]; exact (hann zx hx).symm))
    rw [hzx, extendIsotopyOfOpenEmbEuc4_apply_chart]
    have he : (⟨A.toAmbient.homeo 1 zx.1,_⟩ : beltEucDom) = zy := Subtype.ext rfl
    change (φ ⟨A.toAmbient.homeo 1 zx.1,_⟩).1 = H.hi.botEmb p_out
    rw [he, hann zy hy, hr]
    rfl
end

#print axioms step2_neckBelt_ann
#print axioms step2_neckBelt_low
#print axioms step2_neckBot_not_H3
#print axioms step2_neckLift_endpoint5D

end Poincare4DModern.Outer
