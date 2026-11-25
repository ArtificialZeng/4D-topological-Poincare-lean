import H3YModelBMono
/-! # H3YModelBStage — Monotonicity step lemmas & `modelM2_negligible` (MODEL) -/
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y.Model
open Poincare4D.H3Y
open Poincare4D.Section10Skeleton (Pi1Negligible)
open Poincare4D.CompactTriadInterface (Sphere2)
theorem join_Wtop_x2 {S : Set ModelFour} {P Q : Set (ℝ × ℝ)} {s c3 : ℝ}
    (hs : s = 1 ∨ s = -1) (hQc : Convex ℝ Q) (hQs : ∀ q ∈ Q, 0 < s * q.1)
    (hcQ : (s * (5 / 16), c3) ∈ Q) (hmidQ : ∀ q ∈ Q, (s * (5 / 16), q.2) ∈ Q)
    (hS : ∀ y ∈ Wtop ∩ liftOpen P Q, y ∈ S) (hSub : liftOpen P Q ⊆ Kmodelᶜ)
    {x : ModelFour} (hxW : x ∈ Wtop) (hxL : x ∈ liftOpen P Q) :
    JoinedIn S x (toModelFour0 (mk4 (x.val.1 0, x.val.1 1) (s * (5 / 16), c3))) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h516 : |s * (5 / 16 : ℝ)| = 5 / 16 := by rcases hs with rfl | rfl <;> norm_num
  set p := (x.val.1 0, x.val.1 1); set q := (x.val.1 2, x.val.1 3); set t := x.val.2
  have hxEq : x = ⟨(mk4 p q, t), by rw [mk4_eq_self]; exact x.property⟩ := Subtype.ext (Prod.ext (mk4_eq_self _).symm rfl)
  have ht0 : 0 ≤ t := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
  have ht1 : t < 1 := hxL.1
  have hq1_abs : ∀ r : ℝ, 0 < s * r → |r| = s * r := fun r hr => by
    rcases hs with rfl | rfl
    · rw [one_mul] at hr ⊢; exact abs_of_pos hr
    · rw [neg_one_mul] at hr ⊢; exact abs_of_neg (by linarith)
  have hseg1_notU : ∀ u : unitInterval, 0 < t → mk4 p ((1 - u.val) • q + u.val • (s * (5 / 16), q.2)) ∉ U1 := by
    intro u htp hu
    have hnot : mk4 p q ∉ U1 := fun h => by
      rw [mk4_eq_self] at h
      rcases x.property with h0 | h1 | ⟨hn, -, -⟩
      · linarith
      · linarith
      · exact hn h
    apply hnot; refine ⟨hu.1, hu.2.1, ?_, by
      have hq2 := hu.2.2.2; change |(1 - u.val) * q.2 + u.val * q.2| < 1 / 4 at hq2
      rwa [show (1 - u.val) * q.2 + u.val * q.2 = q.2 by ring] at hq2⟩
    have hqu := hu.2.2.1; change |(1 - u.val) * q.1 + u.val * (s * (5 / 16))| < 1 / 4 at hqu
    have hsq : 0 < s * q.1 := hQs q hxL.2.2
    have hsu : s * ((1 - u.val) * q.1 + u.val * (s * (5 / 16))) = (1 - u.val) * (s * q.1) + u.val * (5 / 16) := by
      linear_combination (5 / 16 : ℝ) * u.val * hs2
    have hpos : 0 < s * ((1 - u.val) * q.1 + u.val * (s * (5 / 16))) := by
      rw [hsu]; exact convex_gt (by linarith [u.property.2]) u.property.1 (by ring) hsq (by norm_num)
    rw [hq1_abs _ hpos, hsu] at hqu; rw [show mk4 p q 2 = q.1 from rfl, hq1_abs _ hsq]
    by_contra hge; linarith [u.property.1, mul_le_mul_of_nonneg_left (not_lt.mp hge) (sub_nonneg.mpr u.property.2)]
  have hseg1_notCl : ∀ u : unitInterval, t = 0 → mk4 p ((1 - u.val) • q + u.val • (s * (5 / 16), q.2)) ∉ clU1 := by
    intro u ht0' hc
    have hnot : mk4 p q ∉ clU1 := fun h => by
      rw [mk4_eq_self] at h
      rcases hxW.2 with hp | hn
      · linarith
      · exact hn h
    apply hnot; refine ⟨hc.1, hc.2.1, ?_, by
      have hq2 := hc.2.2.2; change |(1 - u.val) * q.2 + u.val * q.2| ≤ 1 / 4 at hq2
      rwa [show (1 - u.val) * q.2 + u.val * q.2 = q.2 by ring] at hq2⟩
    have hqu := hc.2.2.1; change |(1 - u.val) * q.1 + u.val * (s * (5 / 16))| ≤ 1 / 4 at hqu
    have hsq : 0 < s * q.1 := hQs q hxL.2.2
    have hsu : s * ((1 - u.val) * q.1 + u.val * (s * (5 / 16))) = (1 - u.val) * (s * q.1) + u.val * (5 / 16) := by
      linear_combination (5 / 16 : ℝ) * u.val * hs2
    have hpos : 0 < s * ((1 - u.val) * q.1 + u.val * (s * (5 / 16))) := by
      rw [hsu]; exact convex_gt (by linarith [u.property.2]) u.property.1 (by ring) hsq (by norm_num)
    rw [hq1_abs _ hpos, hsu] at hqu; rw [show mk4 p q 2 = q.1 from rfl, hq1_abs _ hsq]
    by_contra hgt; linarith [convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) (not_le.mp hgt) (by norm_num : (1 / 4 : ℝ) < 5 / 16)]
  have hm1 : ∀ u : unitInterval, (mk4 p ((1 - u.val) • q + u.val • (s * (5 / 16), q.2)), t) ∈ ModelFourSet := fun u =>
    if h : t = 0 then Or.inl h else Or.inr (Or.inr ⟨hseg1_notU u (lt_of_le_of_ne ht0 (Ne.symm h)), ht0, ht1.le⟩)
  have hj1 := seg_q (S := S) p q (s * (5 / 16), q.2) t hm1 fun u => by
    have hL : (⟨(mk4 p ((1 - u.val) • q + u.val • (s * (5 / 16), q.2)), t), hm1 u⟩ : ModelFour) ∈ liftOpen P Q :=
      ⟨ht1, hxL.2.1, hQc hxL.2.2 (hmidQ q hxL.2.2) (by linarith [u.property.2]) u.property.1 (by ring)⟩
    exact hS _ ⟨⟨hSub hL, if h : t = 0 then Or.inr (hseg1_notCl u h) else Or.inl (lt_of_le_of_ne ht0 (Ne.symm h))⟩, hL⟩
  have hm2 : ∀ u : unitInterval, (mk4 p ((1 - u.val) • (s * (5 / 16), q.2) + u.val • (s * (5 / 16), c3)), t) ∈ ModelFourSet := fun u =>
    Or.inr (Or.inr ⟨fun hu => by
      have h1 := hu.2.2.1; change |(1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16))| < 1 / 4 at h1
      rw [show (1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16)) = s * (5 / 16) by ring, h516] at h1; norm_num at h1, ht0, ht1.le⟩)
  have hj2 := seg_q (S := S) p (s * (5 / 16), q.2) (s * (5 / 16), c3) t hm2 fun u => by
    have hL : (⟨(mk4 p ((1 - u.val) • (s * (5 / 16), q.2) + u.val • (s * (5 / 16), c3)), t), hm2 u⟩ : ModelFour) ∈ liftOpen P Q :=
      ⟨ht1, hxL.2.1, hQc (hmidQ q hxL.2.2) hcQ (by linarith [u.property.2]) u.property.1 (by ring)⟩
    exact hS _ ⟨⟨hSub hL, Or.inr fun hc => by
      have h1 := hc.2.2.1; change |(1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16))| ≤ 1 / 4 at h1
      rw [show (1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16)) = s * (5 / 16) by ring, h516] at h1; norm_num at h1⟩, hL⟩
  have hm3 : ∀ u : unitInterval, (mk4 p (s * (5 / 16), c3), (1 - u.val) * t + u.val * 0) ∈ ModelFourSet := fun u =>
    Or.inr (Or.inr ⟨fun hu => by have h1 := hu.2.2.1; change |s * (5 / 16 : ℝ)| < 1 / 4 at h1; rw [h516] at h1; norm_num at h1,
      by nlinarith [u.property.1, u.property.2], by nlinarith [u.property.1, u.property.2]⟩)
  have hj3 := seg_t (S := S) (mk4 p (s * (5 / 16), c3)) t 0 hm3 fun u => by
    have hL : (⟨(mk4 p (s * (5 / 16), c3), (1 - u.val) * t + u.val * 0), hm3 u⟩ : ModelFour) ∈ liftOpen P Q :=
      ⟨by nlinarith [u.property.1, u.property.2], hxL.2.1, hcQ⟩
    exact hS _ ⟨⟨hSub hL, Or.inr fun hc => by have h1 := hc.2.2.1; change |s * (5 / 16 : ℝ)| ≤ 1 / 4 at h1; rw [h516] at h1; norm_num at h1⟩, hL⟩
  rw [hxEq]; exact (hj1.trans hj2).trans (by simpa [toModelFour0] using hj3)
theorem join_Wtop_x3 {S : Set ModelFour} {P Q : Set (ℝ × ℝ)} {s c2 : ℝ}
    (hs : s = 1 ∨ s = -1) (hQc : Convex ℝ Q) (hQs : ∀ q ∈ Q, 0 < s * q.2)
    (hcQ : (c2, s * (5 / 16)) ∈ Q) (hmidQ : ∀ q ∈ Q, (q.1, s * (5 / 16)) ∈ Q)
    (hS : ∀ y ∈ Wtop ∩ liftOpen P Q, y ∈ S) (hSub : liftOpen P Q ⊆ Kmodelᶜ)
    {x : ModelFour} (hxW : x ∈ Wtop) (hxL : x ∈ liftOpen P Q) :
    JoinedIn S x (toModelFour0 (mk4 (x.val.1 0, x.val.1 1) (c2, s * (5 / 16)))) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h516 : |s * (5 / 16 : ℝ)| = 5 / 16 := by rcases hs with rfl | rfl <;> norm_num
  set p := (x.val.1 0, x.val.1 1); set q := (x.val.1 2, x.val.1 3); set t := x.val.2
  have hxEq : x = ⟨(mk4 p q, t), by rw [mk4_eq_self]; exact x.property⟩ := Subtype.ext (Prod.ext (mk4_eq_self _).symm rfl)
  have ht0 : 0 ≤ t := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
  have ht1 : t < 1 := hxL.1
  have hq2_abs : ∀ r : ℝ, 0 < s * r → |r| = s * r := fun r hr => by
    rcases hs with rfl | rfl
    · rw [one_mul] at hr ⊢; exact abs_of_pos hr
    · rw [neg_one_mul] at hr ⊢; exact abs_of_neg (by linarith)
  have hseg1_notU : ∀ u : unitInterval, 0 < t → mk4 p ((1 - u.val) • q + u.val • (q.1, s * (5 / 16))) ∉ U1 := by
    intro u htp hu
    have hnot : mk4 p q ∉ U1 := fun h => by
      rw [mk4_eq_self] at h
      rcases x.property with h0 | h1 | ⟨hn, -, -⟩
      · linarith
      · linarith
      · exact hn h
    apply hnot; refine ⟨hu.1, hu.2.1, by
      have hq1 := hu.2.2.1; change |(1 - u.val) * q.1 + u.val * q.1| < 1 / 4 at hq1
      rwa [show (1 - u.val) * q.1 + u.val * q.1 = q.1 by ring] at hq1, ?_⟩
    have hqu := hu.2.2.2; change |(1 - u.val) * q.2 + u.val * (s * (5 / 16))| < 1 / 4 at hqu
    have hsq : 0 < s * q.2 := hQs q hxL.2.2
    have hsu : s * ((1 - u.val) * q.2 + u.val * (s * (5 / 16))) = (1 - u.val) * (s * q.2) + u.val * (5 / 16) := by
      linear_combination (5 / 16 : ℝ) * u.val * hs2
    have hpos : 0 < s * ((1 - u.val) * q.2 + u.val * (s * (5 / 16))) := by
      rw [hsu]; exact convex_gt (by linarith [u.property.2]) u.property.1 (by ring) hsq (by norm_num)
    rw [hq2_abs _ hpos, hsu] at hqu; rw [show mk4 p q 3 = q.2 from rfl, hq2_abs _ hsq]
    by_contra hge; linarith [u.property.1, mul_le_mul_of_nonneg_left (not_lt.mp hge) (sub_nonneg.mpr u.property.2)]
  have hseg1_notCl : ∀ u : unitInterval, t = 0 → mk4 p ((1 - u.val) • q + u.val • (q.1, s * (5 / 16))) ∉ clU1 := by
    intro u ht0' hc
    have hnot : mk4 p q ∉ clU1 := fun h => by
      rw [mk4_eq_self] at h
      rcases hxW.2 with hp | hn
      · linarith
      · exact hn h
    apply hnot; refine ⟨hc.1, hc.2.1, by
      have hq1 := hc.2.2.1; change |(1 - u.val) * q.1 + u.val * q.1| ≤ 1 / 4 at hq1
      rwa [show (1 - u.val) * q.1 + u.val * q.1 = q.1 by ring] at hq1, ?_⟩
    have hqu := hc.2.2.2; change |(1 - u.val) * q.2 + u.val * (s * (5 / 16))| ≤ 1 / 4 at hqu
    have hsq : 0 < s * q.2 := hQs q hxL.2.2
    have hsu : s * ((1 - u.val) * q.2 + u.val * (s * (5 / 16))) = (1 - u.val) * (s * q.2) + u.val * (5 / 16) := by
      linear_combination (5 / 16 : ℝ) * u.val * hs2
    have hpos : 0 < s * ((1 - u.val) * q.2 + u.val * (s * (5 / 16))) := by
      rw [hsu]; exact convex_gt (by linarith [u.property.2]) u.property.1 (by ring) hsq (by norm_num)
    rw [hq2_abs _ hpos, hsu] at hqu; rw [show mk4 p q 3 = q.2 from rfl, hq2_abs _ hsq]
    by_contra hgt; linarith [convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) (not_le.mp hgt) (by norm_num : (1 / 4 : ℝ) < 5 / 16)]
  have hm1 : ∀ u : unitInterval, (mk4 p ((1 - u.val) • q + u.val • (q.1, s * (5 / 16))), t) ∈ ModelFourSet := fun u =>
    if h : t = 0 then Or.inl h else Or.inr (Or.inr ⟨hseg1_notU u (lt_of_le_of_ne ht0 (Ne.symm h)), ht0, ht1.le⟩)
  have hj1 := seg_q (S := S) p q (q.1, s * (5 / 16)) t hm1 fun u => by
    have hL : (⟨(mk4 p ((1 - u.val) • q + u.val • (q.1, s * (5 / 16))), t), hm1 u⟩ : ModelFour) ∈ liftOpen P Q :=
      ⟨ht1, hxL.2.1, hQc hxL.2.2 (hmidQ q hxL.2.2) (by linarith [u.property.2]) u.property.1 (by ring)⟩
    exact hS _ ⟨⟨hSub hL, if h : t = 0 then Or.inr (hseg1_notCl u h) else Or.inl (lt_of_le_of_ne ht0 (Ne.symm h))⟩, hL⟩
  have hm2 : ∀ u : unitInterval, (mk4 p ((1 - u.val) • (q.1, s * (5 / 16)) + u.val • (c2, s * (5 / 16))), t) ∈ ModelFourSet := fun u =>
    Or.inr (Or.inr ⟨fun hu => by
      have h1 := hu.2.2.2; change |(1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16))| < 1 / 4 at h1
      rw [show (1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16)) = s * (5 / 16) by ring, h516] at h1; norm_num at h1, ht0, ht1.le⟩)
  have hj2 := seg_q (S := S) p (q.1, s * (5 / 16)) (c2, s * (5 / 16)) t hm2 fun u => by
    have hL : (⟨(mk4 p ((1 - u.val) • (q.1, s * (5 / 16)) + u.val • (c2, s * (5 / 16))), t), hm2 u⟩ : ModelFour) ∈ liftOpen P Q :=
      ⟨ht1, hxL.2.1, hQc (hmidQ q hxL.2.2) hcQ (by linarith [u.property.2]) u.property.1 (by ring)⟩
    exact hS _ ⟨⟨hSub hL, Or.inr fun hc => by
      have h1 := hc.2.2.2; change |(1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16))| ≤ 1 / 4 at h1
      rw [show (1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16)) = s * (5 / 16) by ring, h516] at h1; norm_num at h1⟩, hL⟩
  have hm3 : ∀ u : unitInterval, (mk4 p (c2, s * (5 / 16)), (1 - u.val) * t + u.val * 0) ∈ ModelFourSet := fun u =>
    Or.inr (Or.inr ⟨fun hu => by have h1 := hu.2.2.2; change |s * (5 / 16 : ℝ)| < 1 / 4 at h1; rw [h516] at h1; norm_num at h1,
      by nlinarith [u.property.1, u.property.2], by nlinarith [u.property.1, u.property.2]⟩)
  have hj3 := seg_t (S := S) (mk4 p (c2, s * (5 / 16))) t 0 hm3 fun u => by
    have hL : (⟨(mk4 p (c2, s * (5 / 16)), (1 - u.val) * t + u.val * 0), hm3 u⟩ : ModelFour) ∈ liftOpen P Q :=
      ⟨by nlinarith [u.property.1, u.property.2], hxL.2.1, hcQ⟩
    exact hS _ ⟨⟨hSub hL, Or.inr fun hc => by have h1 := hc.2.2.2; change |s * (5 / 16 : ℝ)| ≤ 1 / 4 at h1; rw [h516] at h1; norm_num at h1⟩, hL⟩
  rw [hxEq]; exact (hj1.trans hj2).trans (by simpa [toModelFour0] using hj3)
def BInv (W : Set ModelFour) : Prop :=
  ∀ p q, toModelFour0 (mk4 p q) ∈ W → toModelFour0 (mk4 p q) ∉ Wtop → ∀ q' ∈ Bbox, toModelFour0 (mk4 p q') ∈ W
def X2Mono (W : Set ModelFour) (s : ℝ) : Prop :=
  ∀ p q, toModelFour0 (mk4 p q) ∈ W → toModelFour0 (mk4 p q) ∉ Wtop → 0 < s * q.1 →
    ∀ u : unitInterval, toModelFour0 (mk4 p ((1 - u.val) * q.1 + u.val * (s * (5 / 16)), q.2)) ∈ W
def X3Mono (W : Set ModelFour) (s : ℝ) : Prop :=
  ∀ p q, toModelFour0 (mk4 p q) ∈ W → toModelFour0 (mk4 p q) ∉ Wtop → 0 < s * q.2 →
    ∀ u : unitInterval, toModelFour0 (mk4 p (q.1, (1 - u.val) * q.2 + u.val * (s * (5 / 16)))) ∈ W
theorem step_B {W : Set ModelFour} {P : Set (ℝ × ℝ)}
    (hWo : IsOpen W) (hWsc : SimplyConnectedSet W) (hTop : Wtop ⊆ W) (hB : BInv W)
    (hPo : IsOpen P) (CP : ContractibleSet P) (hSub : liftOpen P Bbox ⊆ Kmodelᶜ) :
    SimplyConnectedSet (W ∪ liftOpen P Bbox) := by
  refine addLift_step hWo hWsc hTop hPo isOpen_Bbox CP convex_Bbox
    (by constructor <;> norm_num : ((5 / 16 : ℝ), (5 / 16 : ℝ)) ∈ Bbox) (Or.inl (by norm_num)) rfl hSub ?_
  intro x hx; by_cases hxw : x ∈ Wtop
  · exact join_Mtop_B (S := W ∩ liftOpen P Bbox) (fun y hy => And.intro (hTop (And.intro (hSub hy.2) hy.1)) hy.2) hxw.2 hx.2
  · have ht0 : x.val.2 = 0 := by
      have hnn : 0 ≤ x.val.2 := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
      by_contra hne; exact hxw ⟨hSub hx.2, Or.inl (lt_of_le_of_ne hnn (Ne.symm hne))⟩
    have hxEq : x = toModelFour0 (mk4 (x.val.1 0, x.val.1 1) (x.val.1 2, x.val.1 3)) := Subtype.ext (Prod.ext (mk4_eq_self _).symm ht0)
    rw [hxEq] at hx hxw ⊢
    exact seg_q (S := W ∩ liftOpen P Bbox) (x.val.1 0, x.val.1 1) (x.val.1 2, x.val.1 3) (5 / 16, 5 / 16) 0 (fun _ => Or.inl rfl) fun u => by
      have hq' : (1 - u.val) • (x.val.1 2, x.val.1 3) + u.val • ((5 / 16 : ℝ), (5 / 16 : ℝ)) ∈ Bbox :=
        convex_Bbox hx.2.2.2 (by constructor <;> norm_num) (by linarith [u.property.2]) u.property.1 (by ring)
      exact And.intro (hB _ _ hx.1 hxw _ hq') (And.intro (by norm_num [toModelFour0]) (And.intro hx.2.2.1 hq'))
theorem step_x2 {W : Set ModelFour} {P Q : Set (ℝ × ℝ)} {s c3 : ℝ}
    (hs : s = 1 ∨ s = -1) (hWo : IsOpen W) (hWsc : SimplyConnectedSet W) (hTop : Wtop ⊆ W)
    (hM : X2Mono W s) (hPo : IsOpen P) (hQo : IsOpen Q) (CP : ContractibleSet P) (hQc : Convex ℝ Q)
    (hQs : ∀ q ∈ Q, 0 < s * q.1) (hcQ : (s * (5 / 16), c3) ∈ Q)
    (hmidQ : ∀ q ∈ Q, (s * (5 / 16), q.2) ∈ Q) (hSub : liftOpen P Q ⊆ Kmodelᶜ) :
    SimplyConnectedSet (W ∪ liftOpen P Q) := by
  have h516 : |s * (5 / 16 : ℝ)| = 5 / 16 := by rcases hs with rfl | rfl <;> norm_num
  refine addLift_step hWo hWsc hTop hPo hQo CP hQc hcQ (Or.inl (by rw [h516]; norm_num)) rfl hSub ?_
  intro x hx; by_cases hxw : x ∈ Wtop
  · exact join_Wtop_x2 (S := W ∩ liftOpen P Q) hs hQc hQs hcQ hmidQ (fun y hy => And.intro (hTop hy.1) hy.2) hSub hxw hx.2
  · have ht0 : x.val.2 = 0 := by
      have hnn : 0 ≤ x.val.2 := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
      by_contra hne; exact hxw ⟨hSub hx.2, Or.inl (lt_of_le_of_ne hnn (Ne.symm hne))⟩
    set p := (x.val.1 0, x.val.1 1); set q := (x.val.1 2, x.val.1 3)
    have hxEq : x = toModelFour0 (mk4 p q) := Subtype.ext (Prod.ext (mk4_eq_self _).symm ht0)
    rw [hxEq] at hx hxw ⊢
    have hj1 := seg_q (S := W ∩ liftOpen P Q) p q (s * (5 / 16), q.2) 0 (fun _ => Or.inl rfl) fun u => by
      have hq' : (1 - u.val) • q + u.val • (s * (5 / 16), q.2) = ((1 - u.val) * q.1 + u.val * (s * (5 / 16)), q.2) := by apply Prod.ext <;> simp; ring
      have hqQ : (1 - u.val) • q + u.val • (s * (5 / 16), q.2) ∈ Q := hQc hx.2.2.2 (hmidQ q hx.2.2.2) (by linarith [u.property.2]) u.property.1 (by ring)
      exact And.intro (by rw [hq']; exact hM p q hx.1 hxw (hQs q hx.2.2.2) u) (And.intro (by norm_num [toModelFour0]) (And.intro hx.2.2.1 hqQ))
    have hj2 := seg_q (S := W ∩ liftOpen P Q) p (s * (5 / 16), q.2) (s * (5 / 16), c3) 0 (fun _ => Or.inl rfl) fun u => by
      have hqQ : (1 - u.val) • (s * (5 / 16), q.2) + u.val • (s * (5 / 16), c3) ∈ Q := hQc (hmidQ q hx.2.2.2) hcQ (by linarith [u.property.2]) u.property.1 (by ring)
      have hL : toModelFour0 (mk4 p ((1 - u.val) • (s * (5 / 16), q.2) + u.val • (s * (5 / 16), c3))) ∈ liftOpen P Q := ⟨by norm_num [toModelFour0], hx.2.2.1, hqQ⟩
      refine And.intro (hTop ⟨hSub hL, Or.inr fun hc => ?_⟩) hL
      have h1 := hc.2.2.1; change |(1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16))| ≤ 1 / 4 at h1
      rw [show (1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16)) = s * (5 / 16) by ring, h516] at h1; norm_num at h1
    exact hj1.trans hj2
theorem step_x3 {W : Set ModelFour} {P Q : Set (ℝ × ℝ)} {s c2 : ℝ}
    (hs : s = 1 ∨ s = -1) (hWo : IsOpen W) (hWsc : SimplyConnectedSet W) (hTop : Wtop ⊆ W)
    (hM : X3Mono W s) (hPo : IsOpen P) (hQo : IsOpen Q) (CP : ContractibleSet P) (hQc : Convex ℝ Q)
    (hQs : ∀ q ∈ Q, 0 < s * q.2) (hcQ : (c2, s * (5 / 16)) ∈ Q)
    (hmidQ : ∀ q ∈ Q, (q.1, s * (5 / 16)) ∈ Q) (hSub : liftOpen P Q ⊆ Kmodelᶜ) :
    SimplyConnectedSet (W ∪ liftOpen P Q) := by
  have h516 : |s * (5 / 16 : ℝ)| = 5 / 16 := by rcases hs with rfl | rfl <;> norm_num
  refine addLift_step hWo hWsc hTop hPo hQo CP hQc hcQ (Or.inr (by rw [h516]; norm_num)) rfl hSub ?_
  intro x hx; by_cases hxw : x ∈ Wtop
  · exact join_Wtop_x3 (S := W ∩ liftOpen P Q) hs hQc hQs hcQ hmidQ (fun y hy => And.intro (hTop hy.1) hy.2) hSub hxw hx.2
  · have ht0 : x.val.2 = 0 := by
      have hnn : 0 ≤ x.val.2 := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
      by_contra hne; exact hxw ⟨hSub hx.2, Or.inl (lt_of_le_of_ne hnn (Ne.symm hne))⟩
    set p := (x.val.1 0, x.val.1 1); set q := (x.val.1 2, x.val.1 3)
    have hxEq : x = toModelFour0 (mk4 p q) := Subtype.ext (Prod.ext (mk4_eq_self _).symm ht0)
    rw [hxEq] at hx hxw ⊢
    have hj1 := seg_q (S := W ∩ liftOpen P Q) p q (q.1, s * (5 / 16)) 0 (fun _ => Or.inl rfl) fun u => by
      have hq' : (1 - u.val) • q + u.val • (q.1, s * (5 / 16)) = (q.1, (1 - u.val) * q.2 + u.val * (s * (5 / 16))) := by apply Prod.ext <;> simp; ring
      have hqQ : (1 - u.val) • q + u.val • (q.1, s * (5 / 16)) ∈ Q := hQc hx.2.2.2 (hmidQ q hx.2.2.2) (by linarith [u.property.2]) u.property.1 (by ring)
      exact And.intro (by rw [hq']; exact hM p q hx.1 hxw (hQs q hx.2.2.2) u) (And.intro (by norm_num [toModelFour0]) (And.intro hx.2.2.1 hqQ))
    have hj2 := seg_q (S := W ∩ liftOpen P Q) p (q.1, s * (5 / 16)) (c2, s * (5 / 16)) 0 (fun _ => Or.inl rfl) fun u => by
      have hqQ : (1 - u.val) • (q.1, s * (5 / 16)) + u.val • (c2, s * (5 / 16)) ∈ Q := hQc (hmidQ q hx.2.2.2) hcQ (by linarith [u.property.2]) u.property.1 (by ring)
      have hL : toModelFour0 (mk4 p ((1 - u.val) • (q.1, s * (5 / 16)) + u.val • (c2, s * (5 / 16)))) ∈ liftOpen P Q := ⟨by norm_num [toModelFour0], hx.2.2.1, hqQ⟩
      refine And.intro (hTop ⟨hSub hL, Or.inr fun hc => ?_⟩) hL
      have h1 := hc.2.2.2; change |(1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16))| ≤ 1 / 4 at h1
      rw [show (1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16)) = s * (5 / 16) by ring, h516] at h1; norm_num at h1
    exact hj1.trans hj2
theorem modelM2_compl_simplyConnected : SimplyConnectedSet (range modelM2Sphere)ᶜ := by
  let S2 := range modelM2Sphere; have hS2cl : IsClosed S2 := modelM2Sphere_closedEmbedding.isClosed_range
  let Atop : Set ModelFour := S2ᶜ ∩ Mtop; let P0 : Set (ℝ × ℝ) := {p | |p.1| < 2 ∧ |p.2| < 2}; let Abot : Set ModelFour := liftOpen P0 Bbox
  have hdisj : Disjoint S2 Abot := disjoint_left.mpr fun x hx1 hx2 => by
    rcases hx1 with ⟨s, rfl⟩; linarith [modelM2Sphere_x0_ge_nine s, (abs_lt.mp hx2.2.1.1).2]
  have hAtop_sc : SimplyConnectedSet Atop := by
    have hS2_snd : ∀ p ∈ S2, p.val.2 = 0 := by rintro _ ⟨s, rfl⟩; rfl
    exact contract_top inter_subset_right
      ⟨fun h => by have := hS2_snd _ h; norm_num [topBase] at this, Or.inl (by norm_num [topBase])⟩
      (fun p _ s hs => by
        have hnn : 0 ≤ p.val.2 := by rcases p.property with h | h | ⟨-, h, -⟩ <;> linarith
        have hp : 0 < (1 - s.val) * p.val.2 + s.val := by nlinarith [s.property.2]
        exact ⟨fun hk => hp.ne' (hS2_snd _ hk), Or.inl hp⟩)
      (fun _ => ⟨fun hk => by have := hS2_snd _ hk; norm_num at this, Or.inl (by norm_num)⟩)
  have hP0o : IsOpen P0 := (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hP0c : Convex ℝ P0 := fun x hx y hy a b ha hb hab =>
    ⟨calc |a * x.1 + b * y.1| ≤ a * |x.1| + b * |y.1| := by simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.1) (b * y.1)
      _ < 2 := convex_lt ha hb hab hx.1 hy.1,
     calc |a * x.2 + b * y.2| ≤ a * |x.2| + b * |y.2| := by simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.2) (b * y.2)
      _ < 2 := convex_lt ha hb hab hx.2 hy.2⟩
  have hCP0 := contractible_of_convex hP0c (by constructor <;> norm_num : ((0 : ℝ), (0 : ℝ)) ∈ P0)
  have hU : Atop ∪ Abot = S2ᶜ := by
    ext x; refine ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => disjoint_right.mp hdisj h2), fun hx => ?_⟩
    by_cases hm : x ∈ Mtop
    · exact Or.inl ⟨hx, hm⟩
    · right
      have h0 : x.val.2 = 0 := by
        have hnn : 0 ≤ x.val.2 := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
        by_contra hne; exact hm (Or.inl (lt_of_le_of_ne hnn (Ne.symm hne)))
      have hcl : x.val.1 ∈ clU1 := by by_contra hn; exact hm (Or.inr hn)
      exact ⟨by linarith, ⟨by linarith [hcl.1], by linarith [hcl.2.1]⟩, ⟨by linarith [hcl.2.2.1], by linarith [hcl.2.2.2]⟩⟩
  rw [← hU]; refine simplyConnected_of_union (hS2cl.isOpen_compl.inter isOpen_Mtop) (isOpen_liftOpen hP0o isOpen_Bbox)
    hAtop_sc (simplyConnected_liftOpen hCP0 convex_Bbox (q0 := (0, 0)) (by constructor <;> norm_num)) ?_
  have hcB : ((5 / 16 : ℝ), (5 / 16 : ℝ)) ∈ Bbox := by constructor <;> norm_num
  have hBaseMem : ∀ p ∈ P0, toModelFour0 (mk4 p (5 / 16, 5 / 16)) ∈ Atop ∩ Abot := fun p hp =>
    have hL : toModelFour0 (mk4 p (5 / 16, 5 / 16)) ∈ Abot := ⟨by norm_num [toModelFour0], hp, hcB⟩
    ⟨⟨disjoint_right.mp hdisj hL, Or.inr (fun h => by have h1 := h.2.2.1; change |(5 / 16 : ℝ)| ≤ 1 / 4 at h1; norm_num at h1)⟩, hL⟩
  refine ⟨toModelFour0 (mk4 (0, 0) (5 / 16, 5 / 16)), hBaseMem _ (by constructor <;> norm_num), fun x hx => ?_⟩
  obtain ⟨γP, hγP⟩ := hCP0.isPathConnected.joinedIn (0, 0) (by constructor <;> norm_num) (x.val.1 0, x.val.1 1) hx.2.2.1
  have hj1 : JoinedIn (Atop ∩ Abot) (toModelFour0 (mk4 (0, 0) (5 / 16, 5 / 16))) (toModelFour0 (mk4 (x.val.1 0, x.val.1 1) (5 / 16, 5 / 16))) :=
    ⟨⟨⟨fun t => toModelFour0 (mk4 (γP t) (5 / 16, 5 / 16)), continuous_toModelFour0.comp (continuous_mk4 γP.continuous continuous_const)⟩,
      by change toModelFour0 (mk4 (γP 0) _) = _; rw [γP.source], by change toModelFour0 (mk4 (γP 1) _) = _; rw [γP.target]⟩, fun t => hBaseMem (γP t) (hγP t)⟩
  exact hj1.trans (join_Mtop_B (fun y hy => And.intro (And.intro (disjoint_right.mp hdisj hy.2) hy.1) hy.2) hx.1.2 hx.2).symm
theorem modelM2_negligible : Pi1Negligible (X := ModelFour) (range modelM2Sphere) :=
  pi1Negligible_of_simplyConnected modelFour_simplyConnected modelM2_compl_simplyConnected
end Poincare4D.H3Y.Model
