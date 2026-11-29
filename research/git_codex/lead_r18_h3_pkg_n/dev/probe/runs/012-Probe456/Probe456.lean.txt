import H3YModelNegligible
noncomputable section
set_option autoImplicit false

-- === BEGIN H3YModelNegChain ===
section Mod_H3YModelNegChain
-- stripped: import H3YModelNegligible

/-! # H3YModelNegChain — 25-set union chain proving `modelB_negligible` & `modelM2_negligible` (MODEL)
Self-contained proof of `Pi1Negligible (X := ModelFour) Kmodel` and
`Pi1Negligible (X := ModelFour) (range modelM2Sphere)` used ONLY for the T2 B-active MODEL
inhabitant (`bActiveModelPackageR5F`). -/
-- stripped: noncomputable section
-- stripped: set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y
open Poincare4D.Section10Skeleton (Pi1Negligible)
open Poincare4D.CompactTriadInterface (Sphere2)

/-! ## 1. `join_Wtop_x3` (exact `x2 ↔ x3` twin of `join_Wtop_x2`) and monotonicity properties -/

theorem join_Wtop_x3 {S : Set ModelFour} {P Q : Set (ℝ × ℝ)} {s c2 : ℝ}
    (hs : s = 1 ∨ s = -1) (hQc : Convex ℝ Q) (hQs : ∀ q ∈ Q, 0 < s * q.2)
    (hcQ : (c2, s * (5 / 16)) ∈ Q) (hmidQ : ∀ q ∈ Q, (q.1, s * (5 / 16)) ∈ Q)
    (hS : ∀ y ∈ Wtop ∩ liftOpen P Q, y ∈ S) (hSub : liftOpen P Q ⊆ Kmodelᶜ)
    {x : ModelFour} (hxW : x ∈ Wtop) (hxL : x ∈ liftOpen P Q) :
    JoinedIn S x (toModelFour0 (mk4 (x.val.1 0, x.val.1 1) (c2, s * (5 / 16)))) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h516 : |s * (5 / 16 : ℝ)| = 5 / 16 := by rcases hs with rfl | rfl <;> norm_num
  set p := (x.val.1 0, x.val.1 1); set q := (x.val.1 2, x.val.1 3); set t := x.val.2
  have hxEq : x = ⟨(mk4 p q, t), by rw [mk4_eq_self]; exact x.property⟩ :=
    Subtype.ext (Prod.ext (mk4_eq_self _).symm rfl)
  have ht0 : 0 ≤ t := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
  have ht1 : t < 1 := hxL.1
  have hq2_abs : ∀ r : ℝ, 0 < s * r → |r| = s * r := fun r hr => by
    rcases hs with rfl | rfl
    · rw [one_mul] at hr ⊢; exact abs_of_pos hr
    · rw [neg_one_mul] at hr ⊢; exact abs_of_neg (by linarith)
  have hseg1_notU : ∀ u : unitInterval, 0 < t → mk4 p ((1 - u.val) • q + u.val • (q.1, s * (5 / 16))) ∉ U1 := by
    intro u htp hu
    have hnot : mk4 p q ∉ U1 := fun h => by
      rcases x.property with h0 | h1 | ⟨hn, -, -⟩
      · linarith
      · linarith
      · exact hn (by rwa [mk4_eq_self] at h)
    apply hnot; refine ⟨hu.1, hu.2.1, by
      have h2 : |(1 - u.val) * q.1 + u.val * q.1| < 1 / 4 := hu.2.2.1
      rwa [show (1 - u.val) * q.1 + u.val * q.1 = q.1 by ring] at h2, ?_⟩
    have hqu := hu.2.2.2; change |(1 - u.val) * q.2 + u.val * (s * (5 / 16))| < 1 / 4 at hqu
    have hsq : 0 < s * q.2 := hQs q hxL.2.2
    have hsu : s * ((1 - u.val) * q.2 + u.val * (s * (5 / 16))) = (1 - u.val) * (s * q.2) + u.val * (5 / 16) := by
      rcases hs with rfl | rfl <;> ring
    have hpos : 0 < s * ((1 - u.val) * q.2 + u.val * (s * (5 / 16))) := by
      rw [hsu]; exact convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) hsq (by norm_num)
    rw [hq2_abs _ hpos, hsu] at hqu; rw [show mk4 p q 3 = q.2 from rfl, hq2_abs _ hsq]
    by_contra hge; push_neg at hge
    have : 1 / 4 ≤ (1 - u.val) * (s * q.2) + u.val * (5 / 16) := by nlinarith [u.property.1, u.property.2]
    linarith
  have hseg1_notCl : ∀ u : unitInterval, t = 0 → mk4 p ((1 - u.val) • q + u.val • (q.1, s * (5 / 16))) ∉ clU1 := by
    intro u ht0' hc
    have hnot : mk4 p q ∉ clU1 := fun h => by
      rcases hxW.2 with hp | hn
      · linarith
      · exact hn (by rwa [mk4_eq_self] at h)
    apply hnot; refine ⟨hc.1, hc.2.1, by
      have h2 : |(1 - u.val) * q.1 + u.val * q.1| ≤ 1 / 4 := hc.2.2.1
      rwa [show (1 - u.val) * q.1 + u.val * q.1 = q.1 by ring] at h2, ?_⟩
    have hqu := hc.2.2.2; change |(1 - u.val) * q.2 + u.val * (s * (5 / 16))| ≤ 1 / 4 at hqu
    have hsq : 0 < s * q.2 := hQs q hxL.2.2
    have hsu : s * ((1 - u.val) * q.2 + u.val * (s * (5 / 16))) = (1 - u.val) * (s * q.2) + u.val * (5 / 16) := by
      rcases hs with rfl | rfl <;> ring
    have hpos : 0 < s * ((1 - u.val) * q.2 + u.val * (s * (5 / 16))) := by
      rw [hsu]; exact convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) hsq (by norm_num)
    rw [hq2_abs _ hpos, hsu] at hqu; rw [show mk4 p q 3 = q.2 from rfl, hq2_abs _ hsq]
    by_contra hgt; push_neg at hgt
    have : 1 / 4 < (1 - u.val) * (s * q.2) + u.val * (5 / 16) :=
      convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) hgt (by norm_num)
    linarith
  have hm1 : ∀ u : unitInterval, (mk4 p ((1 - u.val) • q + u.val • (q.1, s * (5 / 16))), t) ∈ ModelFourSet := fun u =>
    if h : t = 0 then Or.inl h else Or.inr (Or.inr ⟨hseg1_notU u (lt_of_le_of_ne ht0 (Ne.symm h)), ht0, ht1.le⟩)
  have hj1 := seg_q (S := S) p q (q.1, s * (5 / 16)) t hm1 fun u => by
    have hL : (⟨(mk4 p ((1 - u.val) • q + u.val • (q.1, s * (5 / 16))), t), hm1 u⟩ : ModelFour) ∈ liftOpen P Q :=
      ⟨ht1, hxL.2.1, hQc hxL.2.2 (hmidQ q hxL.2.2) (by linarith [u.property.2]) u.property.1 (by ring)⟩
    exact hS _ ⟨⟨hSub hL, if h : t = 0 then Or.inr (hseg1_notCl u h) else Or.inl (lt_of_le_of_ne ht0 (Ne.symm h))⟩, hL⟩
  have hm2 : ∀ u : unitInterval, (mk4 p ((1 - u.val) • (q.1, s * (5 / 16)) + u.val • (c2, s * (5 / 16))), t) ∈ ModelFourSet := fun u =>
    Or.inr (Or.inr ⟨fun hu => by
      have h1 := hu.2.2.2; change |(1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16))| < 1 / 4 at h1
      rw [show (1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16)) = s * (5 / 16) by ring, h516] at h1; norm_num at h1,
      ht0, ht1.le⟩)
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

/-! ## 2. Monotonicity invariants and generic step lemmas -/

def BInv (W : Set ModelFour) : Prop :=
  ∀ p q, toModelFour0 (mk4 p q) ∈ W → toModelFour0 (mk4 p q) ∉ Wtop →
    ∀ q' ∈ Bbox, toModelFour0 (mk4 p q') ∈ W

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
  intro x hx
  by_cases hxw : x ∈ Wtop
  · exact join_Mtop_B (S := W ∩ liftOpen P Bbox) (fun y hy => ⟨hTop ⟨hSub hy.2, hy.1⟩, hy.2⟩) hxw.2 hx.2
  · have ht0 : x.val.2 = 0 := by
      have hnn : 0 ≤ x.val.2 := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
      by_contra hne; exact hxw (And.intro (hSub hx.2) (Or.inl (lt_of_le_of_ne hnn (Ne.symm hne))))
    have hxEq : x = toModelFour0 (mk4 (x.val.1 0, x.val.1 1) (x.val.1 2, x.val.1 3)) :=
      Subtype.ext (Prod.ext (by ext i; fin_cases i <;> rfl) ht0)
    rw [hxEq] at hx hxw ⊢
    exact seg_q (S := W ∩ liftOpen P Bbox) _ _ (5 / 16, 5 / 16) 0 (fun _ => Or.inl rfl) fun u =>
      have hq' : (1 - u.val) • (x.val.1 2, x.val.1 3) + u.val • ((5 / 16 : ℝ), (5 / 16 : ℝ)) ∈ Bbox :=
        convex_Bbox hx.2.2.2 (by constructor <;> norm_num) (by linarith [u.property.2]) u.property.1 (by ring)
      ⟨hB _ _ hx.1 hxw _ hq', ⟨by norm_num [toModelFour0], hx.2.2.1, hq'⟩⟩

theorem step_x2 {W : Set ModelFour} {P Q : Set (ℝ × ℝ)} {s c3 : ℝ}
    (hs : s = 1 ∨ s = -1) (hWo : IsOpen W) (hWsc : SimplyConnectedSet W) (hTop : Wtop ⊆ W)
    (hM : X2Mono W s) (hPo : IsOpen P) (hQo : IsOpen Q) (CP : ContractibleSet P) (hQc : Convex ℝ Q)
    (hQs : ∀ q ∈ Q, 0 < s * q.1) (hcQ : (s * (5 / 16), c3) ∈ Q)
    (hmidQ : ∀ q ∈ Q, (s * (5 / 16), q.2) ∈ Q) (hSub : liftOpen P Q ⊆ Kmodelᶜ) :
    SimplyConnectedSet (W ∪ liftOpen P Q) := by
  have h516 : |s * (5 / 16 : ℝ)| = 5 / 16 := by rcases hs with rfl | rfl <;> norm_num
  refine addLift_step hWo hWsc hTop hPo hQo CP hQc hcQ (Or.inl (by rw [h516]; norm_num)) rfl hSub ?_
  intro x hx
  by_cases hxw : x ∈ Wtop
  · exact join_Wtop_x2 (S := W ∩ liftOpen P Q) hs hQc hQs hcQ hmidQ (fun y hy => ⟨hTop hy.1, hy.2⟩) hSub hxw hx.2
  · have ht0 : x.val.2 = 0 := by
      have hnn : 0 ≤ x.val.2 := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
      by_contra hne; exact hxw (And.intro (hSub hx.2) (Or.inl (lt_of_le_of_ne hnn (Ne.symm hne))))
    set p := (x.val.1 0, x.val.1 1); set q := (x.val.1 2, x.val.1 3)
    have hxEq : x = toModelFour0 (mk4 p q) := Subtype.ext (Prod.ext (by ext i; fin_cases i <;> rfl) ht0)
    rw [hxEq] at hx hxw ⊢
    have hj1 := seg_q (S := W ∩ liftOpen P Q) p q (s * (5 / 16), q.2) 0 (fun _ => Or.inl rfl) fun u => by
      have hq' : (1 - u.val) • q + u.val • (s * (5 / 16), q.2) = ((1 - u.val) * q.1 + u.val * (s * (5 / 16)), q.2) := by
        apply Prod.ext <;> simp <;> ring
      have hqQ : (1 - u.val) • q + u.val • (s * (5 / 16), q.2) ∈ Q :=
        hQc hx.2.2.2 (hmidQ q hx.2.2.2) (by linarith [u.property.2]) u.property.1 (by ring)
      exact ⟨by rw [hq']; exact hM p q hx.1 hxw (hQs q hx.2.2.2) u, ⟨by norm_num [toModelFour0], hx.2.2.1, hqQ⟩⟩
    have hj2 := seg_q (S := W ∩ liftOpen P Q) p (s * (5 / 16), q.2) (s * (5 / 16), c3) 0 (fun _ => Or.inl rfl) fun u => by
      have hqQ : (1 - u.val) • (s * (5 / 16), q.2) + u.val • (s * (5 / 16), c3) ∈ Q :=
        hQc (hmidQ q hx.2.2.2) hcQ (by linarith [u.property.2]) u.property.1 (by ring)
      have hL : toModelFour0 (mk4 p ((1 - u.val) • (s * (5 / 16), q.2) + u.val • (s * (5 / 16), c3))) ∈ liftOpen P Q :=
        ⟨by norm_num [toModelFour0], hx.2.2.1, hqQ⟩
      refine ⟨hTop ⟨hSub hL, Or.inr fun hc => ?_⟩, hL⟩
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
  intro x hx
  by_cases hxw : x ∈ Wtop
  · exact join_Wtop_x3 (S := W ∩ liftOpen P Q) hs hQc hQs hcQ hmidQ (fun y hy => ⟨hTop hy.1, hy.2⟩) hSub hxw hx.2
  · have ht0 : x.val.2 = 0 := by
      have hnn : 0 ≤ x.val.2 := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
      by_contra hne; exact hxw (And.intro (hSub hx.2) (Or.inl (lt_of_le_of_ne hnn (Ne.symm hne))))
    set p := (x.val.1 0, x.val.1 1); set q := (x.val.1 2, x.val.1 3)
    have hxEq : x = toModelFour0 (mk4 p q) := Subtype.ext (Prod.ext (by ext i; fin_cases i <;> rfl) ht0)
    rw [hxEq] at hx hxw ⊢
    have hj1 := seg_q (S := W ∩ liftOpen P Q) p q (q.1, s * (5 / 16)) 0 (fun _ => Or.inl rfl) fun u => by
      have hq' : (1 - u.val) • q + u.val • (q.1, s * (5 / 16)) = (q.1, (1 - u.val) * q.2 + u.val * (s * (5 / 16))) := by
        apply Prod.ext <;> simp <;> ring
      have hqQ : (1 - u.val) • q + u.val • (q.1, s * (5 / 16)) ∈ Q :=
        hQc hx.2.2.2 (hmidQ q hx.2.2.2) (by linarith [u.property.2]) u.property.1 (by ring)
      exact ⟨by rw [hq']; exact hM p q hx.1 hxw (hQs q hx.2.2.2) u, ⟨by norm_num [toModelFour0], hx.2.2.1, hqQ⟩⟩
    have hj2 := seg_q (S := W ∩ liftOpen P Q) p (q.1, s * (5 / 16)) (c2, s * (5 / 16)) 0 (fun _ => Or.inl rfl) fun u => by
      have hqQ : (1 - u.val) • (q.1, s * (5 / 16)) + u.val • (c2, s * (5 / 16)) ∈ Q :=
        hQc (hmidQ q hx.2.2.2) hcQ (by linarith [u.property.2]) u.property.1 (by ring)
      have hL : toModelFour0 (mk4 p ((1 - u.val) • (q.1, s * (5 / 16)) + u.val • (c2, s * (5 / 16)))) ∈ liftOpen P Q :=
        ⟨by norm_num [toModelFour0], hx.2.2.1, hqQ⟩
      refine ⟨hTop ⟨hSub hL, Or.inr fun hc => ?_⟩, hL⟩
      have h1 := hc.2.2.2; change |(1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16))| ≤ 1 / 4 at h1
      rw [show (1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16)) = s * (5 / 16) by ring, h516] at h1; norm_num at h1
    exact hj1.trans hj2

/-! ## 3. Model M2 sphere at `(10, 0, 0, 0, 0)` and 15-line `Pi1Negligible` proof -/

def modelM2Sphere : C(Sphere2, ModelFour) :=
  ⟨fun s => toModelFour0 ![10 + s.val 0, s.val 1, s.val 2, 0],
   continuous_toModelFour0.comp (continuous_pi fun i => by
     have hc (k : Fin 3) : Continuous (fun s : Sphere2 => s.val k) :=
       (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
     fin_cases i
     · exact continuous_const.add (hc 0)
     · exact hc 1
     · exact hc 2
     · exact continuous_const)⟩

theorem modelM2Sphere_closedEmbedding : IsClosedEmbedding modelM2Sphere := by
  have hcomp : IsCompact (univ : Set Sphere2) := by
    simpa [Sphere2] using isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap modelM2Sphere.continuous (fun s1 s2 h => ?_)
    (fun s hs => by
      haveI : CompactSpace Sphere2 := isCompact_univ_iff.mp hcomp
      exact (hs.isCompact.image modelM2Sphere.continuous).isClosed)
  have hv := congrArg (fun p : ModelFour => p.val.1) h
  apply Subtype.ext; ext k; fin_cases k
  · have h0 : 10 + s1.val 0 = 10 + s2.val 0 := congrFun hv 0; exact add_left_cancel h0
  · exact congrFun hv 1
  · exact congrFun hv 2

theorem modelM2Sphere_x0_ge_nine (s : Sphere2) : 9 ≤ (modelM2Sphere s).val.1 0 := by
  have hs := sphere2_sq s; change 9 ≤ 10 + s.val 0; nlinarith

theorem modelM2_compl_simplyConnected : SimplyConnectedSet (range modelM2Sphere)ᶜ := by
  let S2 := range modelM2Sphere
  have hS2cl : IsClosed S2 := modelM2Sphere_closedEmbedding.isClosed_range
  let Atop : Set ModelFour := S2ᶜ ∩ Mtop
  let P0 : Set (ℝ × ℝ) := {p | |p.1| < 2 ∧ |p.2| < 2}
  let Abot : Set ModelFour := liftOpen P0 Bbox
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
    ext x; constructor
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact disjoint_right.mp hdisj h
    · intro hx; by_cases hm : x ∈ Mtop
      · exact Or.inl ⟨hx, hm⟩
      · right
        have h0 : x.val.2 = 0 := by
          have hnn : 0 ≤ x.val.2 := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
          by_contra hne; exact hm (Or.inl (lt_of_le_of_ne hnn (Ne.symm hne)))
        have hcl : x.val.1 ∈ clU1 := by by_contra hn; exact hm (Or.inr hn)
        exact ⟨by linarith, ⟨by linarith [hcl.1], by linarith [hcl.2.1]⟩, ⟨by linarith [hcl.2.2.1], by linarith [hcl.2.2.2]⟩⟩
  rw [← hU]
  refine simplyConnected_of_union (hS2cl.isOpen_compl.inter isOpen_Mtop) (isOpen_liftOpen hP0o isOpen_Bbox)
    hAtop_sc (simplyConnected_liftOpen hCP0 convex_Bbox (q0 := (0, 0)) (by constructor <;> norm_num)) ?_
  have hBaseMem : ∀ p ∈ P0, toModelFour0 (mk4 p (5 / 16, 5 / 16)) ∈ Atop ∩ Abot := fun p hp =>
    have hL : toModelFour0 (mk4 p (5 / 16, 5 / 16)) ∈ Abot :=
      ⟨by norm_num [toModelFour0], hp, (by constructor <;> norm_num : ((5 / 16 : ℝ), (5 / 16 : ℝ)) ∈ Bbox)⟩
    ⟨⟨disjoint_right.mp hdisj hL, Or.inr (fun h => by have := h.2.2.1; change |(5 / 16 : ℝ)| ≤ 1 / 4 at this; norm_num at this)⟩, hL⟩
  refine ⟨toModelFour0 (mk4 (0, 0) (5 / 16, 5 / 16)), hBaseMem _ (by constructor <;> norm_num), fun x hx => ?_⟩
  obtain ⟨γP, hγP⟩ := hCP0.isPathConnected.joinedIn (0, 0) (by constructor <;> norm_num) (x.val.1 0, x.val.1 1) hx.2.2.1
  have hj1 : JoinedIn (Atop ∩ Abot) (toModelFour0 (mk4 (0, 0) (5 / 16, 5 / 16)))
      (toModelFour0 (mk4 (x.val.1 0, x.val.1 1) (5 / 16, 5 / 16))) :=
    ⟨⟨⟨fun t => toModelFour0 (mk4 (γP t) (5 / 16, 5 / 16)), continuous_toModelFour0.comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst.comp γP.continuous
        · exact continuous_snd.comp γP.continuous
        · exact continuous_const
        · exact continuous_const)⟩, congrArg (fun p => toModelFour0 (mk4 p (5 / 16, 5 / 16))) γP.source,
      congrArg (fun p => toModelFour0 (mk4 p (5 / 16, 5 / 16))) γP.target⟩, fun t => hBaseMem (γP t) (hγP t)⟩
  exact hj1.trans (join_Mtop_B (S := Atop ∩ Abot) (fun y hy => ⟨⟨disjoint_right.mp hdisj hy.2, hy.1⟩, hy.2⟩) hx.1.2 hx.2).symm

theorem modelM2_negligible : Pi1Negligible (X := ModelFour) (range modelM2Sphere) :=
  pi1Negligible_of_simplyConnected modelFour_simplyConnected modelM2_compl_simplyConnected

#print axioms step_B
#print axioms step_x2
#print axioms step_x3
#print axioms modelM2_negligible
end Poincare4D.H3Y.Model
end Mod_H3YModelNegChain

-- === BEGIN H3YModelBMono ===
section Mod_H3YModelBMono
-- stripped: import H3YModelNegChain

/-! # H3YModelBMono — Monotonicity propagation & planar domain definitions (MODEL)
Part 1 of the 25-set union chain proving `modelB_negligible` for the T2 B-active MODEL
inhabitant (`bActiveModelPackageR5F`). -/
-- stripped: noncomputable section
-- stripped: set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y

theorem mu_le_half_bounds_mk {a b : ℝ} (h : mu (⟨a, b⟩ - c0) ≤ 1 / 2) :
    1 / 4 ≤ b ∧ a ^ 2 + b ^ 2 ≤ 9 / 16 := mu_le_half_bounds h

theorem liftOpen_sub_Kcompl {P Q : Set (ℝ × ℝ)}
    (hP2 : ∀ p ∈ P, |p.1| < 2 ∧ |p.2| < 2) (hQ2 : ∀ q ∈ Q, |q.1| < 3 / 8 ∧ |q.2| < 3 / 8)
    (hD : ∀ p ∈ P, ∀ q ∈ Q, ¬(p.2 = 0 ∧ q.2 = 0))
    (hA : ∀ p ∈ P, ∀ q ∈ Q, ¬(p.1 ^ 2 + p.2 ^ 2 = 1 ∧ q.1 = 0))
    (hT : ∀ p ∈ P, ∀ q ∈ Q, ¬(mu (⟨p.1, p.2⟩ - c0) ≤ 1 / 2 ∧ |q.1| ≤ 1 / 8 ∧ |q.2| ≤ 1 / 8)) :
    liftOpen P Q ⊆ Kmodelᶜ := by
  intro x hx hk
  have hxU2 : x.val.1 ∈ U2 :=
    ⟨(hP2 _ hx.2.1).1, (hP2 _ hx.2.1).2, (hQ2 _ hx.2.2).1, (hQ2 _ hx.2.2).2⟩
  rcases hk with (⟨s, hs⟩ | ⟨s, hs⟩) | ht
  · have hm := (mem_modelD_iff _).mp ((dStd_mem_U2_iff hxU2).mp ⟨s, congrArg (fun p : ModelFour => p.val.1) hs⟩)
    exact hD _ hx.2.1 _ hx.2.2 ⟨hm.1, hm.2⟩
  · have hm := (mem_modelA_iff _).mp ((aStd_mem_U2_iff hxU2).mp ⟨s, congrArg (fun p : ModelFour => p.val.1) hs⟩)
    exact hA _ hx.2.1 _ hx.2.2 ⟨hm.1, hm.2⟩
  · exact hT _ hx.2.1 _ hx.2.2 ⟨ht.2.1, ht.2.2.1, ht.2.2.2⟩

theorem BInv_Wtop : BInv Wtop := fun _ _ h hn => (hn h).elim
theorem BInv_union {W1 W2 : Set ModelFour} (h1 : BInv W1) (h2 : BInv W2) : BInv (W1 ∪ W2) :=
  fun p q h hn q' hq' => h.elim (fun ha => Or.inl (h1 p q ha hn q' hq')) (fun hb => Or.inr (h2 p q hb hn q' hq'))
theorem BInv_liftB (P : Set (ℝ × ℝ)) : BInv (liftOpen P Bbox) :=
  fun _ _ h _ _ hq' => ⟨by norm_num [toModelFour0], h.2.1, hq'⟩

theorem X2Mono_Wtop (s : ℝ) : X2Mono Wtop s := fun _ _ h hn => (hn h).elim
theorem X2Mono_union {W1 W2 : Set ModelFour} {s : ℝ} (h1 : X2Mono W1 s) (h2 : X2Mono W2 s) :
    X2Mono (W1 ∪ W2) s :=
  fun p q h hn hsq u => h.elim (fun ha => Or.inl (h1 p q ha hn hsq u)) (fun hb => Or.inr (h2 p q hb hn hsq u))
theorem X2Mono_of_BInv {W : Set ModelFour} (hB : BInv W) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hQ : ∀ p q, toModelFour0 (mk4 p q) ∈ W → toModelFour0 (mk4 p q) ∉ Wtop → q ∈ Bbox) : X2Mono W s := by
  intro p q h hn _ u; have hqB := hQ p q h hn
  have h516 : |s * (5 / 16 : ℝ)| < 3 / 8 := by rcases hs with rfl | rfl <;> norm_num
  refine hB p q h hn _ ⟨?_, hqB.2⟩
  calc |(1 - u.val) * q.1 + u.val * (s * (5 / 16))|
      ≤ (1 - u.val) * |q.1| + u.val * |s * (5 / 16)| := by
        simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.property.2), abs_of_nonneg u.property.1] using
          abs_add_le ((1 - u.val) * q.1) (u.val * (s * (5 / 16)))
    _ < 3 / 8 := convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) hqB.1 h516

theorem X2Mono_Qx2 (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hs : s = 1 ∨ s = -1)
    (hlo : s = 1 → 0 ≤ lo ∧ lo < 5 / 16 ∧ hi = 3 / 8)
    (hhi : s = -1 → lo = -3 / 8 ∧ -5 / 16 < hi ∧ hi ≤ 0) :
    X2Mono (liftOpen P (Qx2 lo hi)) s := fun _ q h _ _ u => by
  have hq : lo < q.1 ∧ q.1 < hi ∧ |q.2| < 3 / 8 := h.2.2
  have hu0 : 0 ≤ 1 - u.val := sub_nonneg.mpr u.property.2
  rcases hs with rfl | rfl
  · obtain ⟨_, hlt, rfl⟩ := hlo rfl
    refine ⟨by norm_num [toModelFour0], h.2.1,
      show lo < (1 - u.val) * q.1 + u.val * (1 * (5 / 16)) from convex_gt hu0 u.property.1 (by ring) hq.1 (by linarith),
      show (1 - u.val) * q.1 + u.val * (1 * (5 / 16)) < 3 / 8 from convex_lt hu0 u.property.1 (by ring) hq.2.1 (by norm_num), hq.2.2⟩
  · obtain ⟨rfl, hlt, _⟩ := hhi rfl
    refine ⟨by norm_num [toModelFour0], h.2.1,
      show -3 / 8 < (1 - u.val) * q.1 + u.val * (-1 * (5 / 16)) from convex_gt hu0 u.property.1 (by ring) hq.1 (by norm_num),
      show (1 - u.val) * q.1 + u.val * (-1 * (5 / 16)) < hi from convex_lt hu0 u.property.1 (by ring) hq.2.1 (by linarith), hq.2.2⟩

theorem X2Mono_Qx2_opp (P : Set (ℝ × ℝ)) {lo hi s : ℝ}
    (hopp : ∀ q ∈ Qx2 lo hi, s * q.1 ≤ 0) : X2Mono (liftOpen P (Qx2 lo hi)) s :=
  fun _ q h _ hsq _ => (not_lt.mpr (hopp q h.2.2) hsq).elim

theorem X2Mono_Qx3 (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hs : s = 1 ∨ s = -1) :
    X2Mono (liftOpen P (Qx3 lo hi)) s := fun _ q h _ _ u => by
  have hq : |q.1| < 3 / 8 ∧ lo < q.2 ∧ q.2 < hi := h.2.2
  have h516 : |s * (5 / 16 : ℝ)| < 3 / 8 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨by norm_num [toModelFour0], h.2.1, ?_, hq.2.1, hq.2.2⟩
  change |(1 - u.val) * q.1 + u.val * (s * (5 / 16))| < 3 / 8
  calc |(1 - u.val) * q.1 + u.val * (s * (5 / 16))|
      ≤ (1 - u.val) * |q.1| + u.val * |s * (5 / 16)| := by
        simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.property.2), abs_of_nonneg u.property.1] using
          abs_add_le ((1 - u.val) * q.1) (u.val * (s * (5 / 16)))
    _ < 3 / 8 := convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) hq.1 h516

theorem X3Mono_Wtop (s : ℝ) : X3Mono Wtop s := fun _ _ h hn => (hn h).elim
theorem X3Mono_union {W1 W2 : Set ModelFour} {s : ℝ} (h1 : X3Mono W1 s) (h2 : X3Mono W2 s) :
    X3Mono (W1 ∪ W2) s :=
  fun p q h hn hsq u => h.elim (fun ha => Or.inl (h1 p q ha hn hsq u)) (fun hb => Or.inr (h2 p q hb hn hsq u))
theorem X3Mono_liftB (P : Set (ℝ × ℝ)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    X3Mono (liftOpen P Bbox) s := fun _ q h _ _ u => by
  have hq : |q.1| < 3 / 8 ∧ |q.2| < 3 / 8 := h.2.2
  have h516 : |s * (5 / 16 : ℝ)| < 3 / 8 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨by norm_num [toModelFour0], h.2.1, hq.1, ?_⟩
  change |(1 - u.val) * q.2 + u.val * (s * (5 / 16))| < 3 / 8
  calc |(1 - u.val) * q.2 + u.val * (s * (5 / 16))|
      ≤ (1 - u.val) * |q.2| + u.val * |s * (5 / 16)| := by
        simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.property.2), abs_of_nonneg u.property.1] using
          abs_add_le ((1 - u.val) * q.2) (u.val * (s * (5 / 16)))
    _ < 3 / 8 := convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) hq.2 h516

theorem X3Mono_Qx2 (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hs : s = 1 ∨ s = -1) :
    X3Mono (liftOpen P (Qx2 lo hi)) s := fun _ q h _ _ u => by
  have hq : lo < q.1 ∧ q.1 < hi ∧ |q.2| < 3 / 8 := h.2.2
  have h516 : |s * (5 / 16 : ℝ)| < 3 / 8 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨by norm_num [toModelFour0], h.2.1, hq.1, hq.2.1, ?_⟩
  change |(1 - u.val) * q.2 + u.val * (s * (5 / 16))| < 3 / 8
  calc |(1 - u.val) * q.2 + u.val * (s * (5 / 16))|
      ≤ (1 - u.val) * |q.2| + u.val * |s * (5 / 16)| := by
        simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.property.2), abs_of_nonneg u.property.1] using
          abs_add_le ((1 - u.val) * q.2) (u.val * (s * (5 / 16)))
    _ < 3 / 8 := convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) hq.2.2 h516

theorem X3Mono_Qx3 (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hs : s = 1 ∨ s = -1)
    (hlo : s = 1 → 0 ≤ lo ∧ lo < 5 / 16 ∧ hi = 3 / 8)
    (hhi : s = -1 → lo = -3 / 8 ∧ -5 / 16 < hi ∧ hi ≤ 0) :
    X3Mono (liftOpen P (Qx3 lo hi)) s := fun _ q h _ _ u => by
  have hq : |q.1| < 3 / 8 ∧ lo < q.2 ∧ q.2 < hi := h.2.2
  have hu0 : 0 ≤ 1 - u.val := sub_nonneg.mpr u.property.2
  rcases hs with rfl | rfl
  · obtain ⟨_, hlt, rfl⟩ := hlo rfl
    refine ⟨by norm_num [toModelFour0], h.2.1, hq.1,
      show lo < (1 - u.val) * q.2 + u.val * (1 * (5 / 16)) from convex_gt hu0 u.property.1 (by ring) hq.2.1 (by linarith),
      show (1 - u.val) * q.2 + u.val * (1 * (5 / 16)) < 3 / 8 from convex_lt hu0 u.property.1 (by ring) hq.2.2 (by norm_num)⟩
  · obtain ⟨rfl, hlt, _⟩ := hhi rfl
    refine ⟨by norm_num [toModelFour0], h.2.1, hq.1,
      show -3 / 8 < (1 - u.val) * q.2 + u.val * (-1 * (5 / 16)) from convex_gt hu0 u.property.1 (by ring) hq.2.1 (by norm_num),
      show (1 - u.val) * q.2 + u.val * (-1 * (5 / 16)) < hi from convex_lt hu0 u.property.1 (by ring) hq.2.2 (by linarith)⟩

theorem X3Mono_Qx3_opp (P : Set (ℝ × ℝ)) {lo hi s : ℝ}
    (hopp : ∀ q ∈ Qx3 lo hi, s * q.2 ≤ 0) : X3Mono (liftOpen P (Qx3 lo hi)) s :=
  fun _ q h _ hsq _ => (not_lt.mpr (hopp q h.2.2) hsq).elim

theorem X3Mono_Qquad (P : Set (ℝ × ℝ)) {s2 s3 s : ℝ} (hs : s = 1 ∨ s = -1)
    (hs3 : s3 = 1 ∨ s3 = -1) : X3Mono (liftOpen P (Qquad s2 s3)) s := fun _ q h _ hsq u => by
  have hq : 0 < s2 * q.1 ∧ |q.1| < 3 / 8 ∧ 0 < s3 * q.2 ∧ |q.2| < 3 / 8 := h.2.2
  have hu0 : 0 ≤ 1 - u.val := sub_nonneg.mpr u.property.2
  rcases hs with rfl | rfl <;> rcases hs3 with rfl | rfl
  · have hpos : 0 < (1 - u.val) * q.2 + u.val * (1 * (5 / 16)) :=
      convex_gt hu0 u.property.1 (by ring) (by linarith [hq.2.2.1]) (by norm_num)
    refine ⟨by norm_num [toModelFour0], h.2.1, hq.1, hq.2.1,
      show 0 < 1 * ((1 - u.val) * q.2 + u.val * (1 * (5 / 16))) by linarith,
      show |(1 - u.val) * q.2 + u.val * (1 * (5 / 16))| < 3 / 8 by
        rw [abs_of_pos hpos]; exact convex_lt hu0 u.property.1 (by ring) (abs_lt.mp hq.2.2.2).2 (by norm_num)⟩
  · linarith [hq.2.2.1]
  · linarith [hq.2.2.1]
  · have hneg : (1 - u.val) * q.2 + u.val * (-1 * (5 / 16)) < 0 :=
      convex_lt hu0 u.property.1 (by ring) (by linarith [hq.2.2.1]) (by norm_num)
    refine ⟨by norm_num [toModelFour0], h.2.1, hq.1, hq.2.1,
      show 0 < -1 * ((1 - u.val) * q.2 + u.val * (-1 * (5 / 16))) by linarith,
      show |(1 - u.val) * q.2 + u.val * (-1 * (5 / 16))| < 3 / 8 by
        rw [abs_of_neg hneg]
        have hgt := convex_gt hu0 u.property.1 (by ring) (abs_lt.mp hq.2.2.2).1 (by norm_num : (-(3 / 8) : ℝ) < -1 * (5 / 16))
        linarith⟩

def cToR2 : ℂ ≃ₜ (ℝ × ℝ) :=
  ⟨⟨fun z => (z.re, z.im), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩,
    Complex.continuous_re.prodMk Complex.continuous_im, continuous_complex_mk continuous_fst continuous_snd⟩

def mulIHomeo : ℂ ≃ₜ ℂ :=
  ⟨⟨fun z => Complex.I * z, fun z => -Complex.I * z, fun z => by simp [← mul_assoc], fun z => by simp [← mul_assoc]⟩,
    continuous_const.mul continuous_id, continuous_const.mul continuous_id⟩

def Pshad (rot : Bool) (s : ℝ) : Set (ℝ × ℝ) :=
  ((if rot then mulIHomeo else Homeomorph.refl ℂ).trans (psi.trans cToR2)) '' complexHalfAnnulus s

theorem Pshad_props (rot : Bool) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsOpen (Pshad rot s) ∧ Nonempty (ContractibleSet (Pshad rot s)) ∧
    ∀ p ∈ Pshad rot s, 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1 ∧ 1 / 2 < mu (⟨p.1, p.2⟩ - c0) := by
  let e := (if rot then mulIHomeo else Homeomorph.refl ℂ).trans (psi.trans cToR2)
  refine ⟨e.isOpenMap _ (isOpen_complexHalfAnnulus s), ⟨contractible_homeo_image e (contractible_complexHalfAnnulus hs)⟩, ?_⟩
  rintro p ⟨z, hz, rfl⟩
  have hnorm : ‖(if rot then mulIHomeo else Homeomorph.refl ℂ) z‖ = ‖z‖ := by cases rot <;> simp [mulIHomeo]
  have hmu : mu (⟨(e z).1, (e z).2⟩ - c0) = ‖z‖ / (2 * r0) := by
    change mu (psiFun ((if rot then mulIHomeo else Homeomorph.refl ℂ) z) - c0) = ‖z‖ / (2 * r0)
    rw [psiFun_mu, hnorm]
  have hmu_gt : 1 / 2 < mu (⟨(e z).1, (e z).2⟩ - c0) := by
    rw [hmu]; exact (lt_div_iff₀ (by positivity [r0_pos])).mpr (by linarith [hz.1])
  have hmu_lt : mu (⟨(e z).1, (e z).2⟩ - c0) < 1 := by
    rw [hmu]; exact (div_lt_one (by positivity [r0_pos])).mpr hz.2.1
  have hhd := (mu_lt_iff_halfDisk (⟨(e z).1, (e z).2⟩ - c0)).mp hmu_lt
  rw [sub_add_cancel] at hhd; exact ⟨hhd.1, hhd.2, hmu_gt⟩

theorem convex_halfDisk (lo hi : ℝ) :
    Convex ℝ ({p : ℝ × ℝ | |p.1| < 2 ∧ |p.2| < 2 ∧ lo < p.2 ∧ p.2 < hi ∧ p.1 ^ 2 + p.2 ^ 2 < 1}) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, convex_gt ha hb hab hx.2.2.1 hy.2.2.1, convex_lt ha hb hab hx.2.2.2.1 hy.2.2.2.1, ?_⟩
  · calc |a * x.1 + b * y.1| ≤ a * |x.1| + b * |y.1| := by
          simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.1) (b * y.1)
      _ < 2 := convex_lt ha hb hab hx.1 hy.1
  · calc |a * x.2 + b * y.2| ≤ a * |x.2| + b * |y.2| := by
          simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.2) (b * y.2)
      _ < 2 := convex_lt ha hb hab hx.2.1 hy.2.1
  · change (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 < 1
    have h1 : (a * x.1 + b * y.1) ^ 2 ≤ a * x.1 ^ 2 + b * y.1 ^ 2 := by
      have ha' : a = 1 - b := by linarith
      have : a * x.1 ^ 2 + b * y.1 ^ 2 - (a * x.1 + b * y.1) ^ 2 = a * b * (x.1 - y.1) ^ 2 := by rw [ha']; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x.1 - y.1)]
    have h2 : (a * x.2 + b * y.2) ^ 2 ≤ a * x.2 ^ 2 + b * y.2 ^ 2 := by
      have ha' : a = 1 - b := by linarith
      have : a * x.2 ^ 2 + b * y.2 ^ 2 - (a * x.2 + b * y.2) ^ 2 = a * b * (x.2 - y.2) ^ 2 := by rw [ha']; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x.2 - y.2)]
    have hlt := convex_lt ha hb hab hx.2.2.2.2 hy.2.2.2.2
    linarith

def P_ni : Set (ℝ × ℝ) := {p | |p.1| < 2 ∧ |p.2| < 2 ∧ -2 < p.2 ∧ p.2 < 0 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}
def P_dp : Set (ℝ × ℝ) := {p | |p.1| < 2 ∧ |p.2| < 2 ∧ 0 < p.2 ∧ p.2 < 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}
def P_ci : Set (ℝ × ℝ) := {p | |p.1| < 2 ∧ |p.2| < 2 ∧ -2 < p.2 ∧ p.2 < 1 / 4 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}
def P_cr : Set (ℝ × ℝ) := {p | 1 < p.1 ∧ p.1 < 2 ∧ -2 < p.2 ∧ p.2 < 1 / 4}
def P_cl : Set (ℝ × ℝ) := {p | -2 < p.1 ∧ p.1 < -1 ∧ -2 < p.2 ∧ p.2 < 1 / 4}
def P_ca : Set (ℝ × ℝ) := {p | -2 < p.1 ∧ p.1 < 2 ∧ -2 < p.2 ∧ p.2 < 1 / 4}

theorem openHD (lo hi : ℝ) : IsOpen ({p : ℝ × ℝ | |p.1| < 2 ∧ |p.2| < 2 ∧ lo < p.2 ∧ p.2 < hi ∧ p.1 ^ 2 + p.2 ^ 2 < 1}) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
     ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
       (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const))))
theorem openRect (a b c d : ℝ) : IsOpen ({p : ℝ × ℝ | a < p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 < d}) :=
  (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)))
theorem openQx2 (lo hi : ℝ) : IsOpen (Qx2 lo hi) :=
  (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))
theorem openQx3 (lo hi : ℝ) : IsOpen (Qx3 lo hi) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
theorem openQq (s2 s3 : ℝ) : IsOpen (Qquad s2 s3) :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
    ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
     ((isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)))
theorem convQx2 (lo hi : ℝ) : Convex ℝ (Qx2 lo hi) := by
  have : Qx2 lo hi = {q : ℝ × ℝ | lo < q.1 ∧ q.1 < hi ∧ -3 / 8 < q.2 ∧ q.2 < 3 / 8} := by
    ext q; simp only [Qx2, mem_setOf_eq, abs_lt]; constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [this]; exact convex_Ioo_prod
theorem convQx3 (lo hi : ℝ) : Convex ℝ (Qx3 lo hi) := by
  have : Qx3 lo hi = {q : ℝ × ℝ | -3 / 8 < q.1 ∧ q.1 < 3 / 8 ∧ lo < q.2 ∧ q.2 < hi} := by
    ext q; simp only [Qx3, mem_setOf_eq, abs_lt]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨by linarith, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨by linarith, h2⟩, h3, h4⟩⟩
  rw [this]; exact convex_Ioo_prod
theorem convQq {s2 s3 : ℝ} (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) : Convex ℝ (Qquad s2 s3) := by
  rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
  · have : Qquad 1 1 = {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < 3 / 8 ∧ 0 < q.2 ∧ q.2 < 3 / 8} := by
      ext q; simp only [Qquad, mem_setOf_eq, abs_lt]
      exact ⟨fun ⟨h1, ⟨_, h2b⟩, h3, ⟨_, h4b⟩⟩ => ⟨by linarith, h2b, by linarith, h4b⟩,
        fun ⟨h1, h2, h3, h4⟩ => ⟨by linarith, ⟨by linarith, h2⟩, by linarith, ⟨by linarith, h4⟩⟩⟩
    rw [this]; exact convex_Ioo_prod
  · have : Qquad 1 (-1) = {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < 3 / 8 ∧ -3 / 8 < q.2 ∧ q.2 < 0} := by
      ext q; simp only [Qquad, mem_setOf_eq, abs_lt]
      exact ⟨fun ⟨h1, ⟨_, h2b⟩, h3, ⟨h4a, _⟩⟩ => ⟨by linarith, h2b, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3, h4⟩ => ⟨by linarith, ⟨by linarith, h2⟩, by linarith, ⟨by linarith, by linarith⟩⟩⟩
    rw [this]; exact convex_Ioo_prod
  · have : Qquad (-1) 1 = {q : ℝ × ℝ | -3 / 8 < q.1 ∧ q.1 < 0 ∧ 0 < q.2 ∧ q.2 < 3 / 8} := by
      ext q; simp only [Qquad, mem_setOf_eq, abs_lt]
      exact ⟨fun ⟨h1, ⟨h2a, _⟩, h3, ⟨_, h4b⟩⟩ => ⟨by linarith, by linarith, by linarith, h4b⟩,
        fun ⟨h1, h2, h3, h4⟩ => ⟨by linarith, ⟨by linarith, by linarith⟩, by linarith, ⟨by linarith, h4⟩⟩⟩
    rw [this]; exact convex_Ioo_prod
  · have : Qquad (-1) (-1) = {q : ℝ × ℝ | -3 / 8 < q.1 ∧ q.1 < 0 ∧ -3 / 8 < q.2 ∧ q.2 < 0} := by
      ext q; simp only [Qquad, mem_setOf_eq, abs_lt]
      exact ⟨fun ⟨h1, ⟨h2a, _⟩, h3, ⟨h4a, _⟩⟩ => ⟨by linarith, by linarith, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3, h4⟩ => ⟨by linarith, ⟨by linarith, by linarith⟩, by linarith, ⟨by linarith, by linarith⟩⟩⟩
    rw [this]; exact convex_Ioo_prod

end Poincare4D.H3Y.Model
end Mod_H3YModelBMono

-- === BEGIN H3YModelBStage ===
section Mod_H3YModelBStage
-- stripped: import H3YModelBMono

/-! # H3YModelBStage — Stages A–D simply-connected union `Wfinal` (MODEL)
Part 2 of the 25-set union chain proving `modelB_negligible` for the T2 B-active MODEL
inhabitant (`bActiveModelPackageR5F`). -/
-- stripped: noncomputable section
-- stripped: set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y

def WA : Set ModelFour :=
  Wtop ∪ liftOpen P_ni Bbox ∪ liftOpen (halfAnnulus (-1) 1) Bbox ∪ liftOpen (halfAnnulus 1 1) Bbox ∪
  liftOpen (Pshad false 1) Bbox ∪ liftOpen (Pshad false (-1)) Bbox ∪
  liftOpen (Pshad true 1) Bbox ∪ liftOpen (Pshad true (-1)) Bbox

def WB : Set ModelFour :=
  WA ∪ liftOpen P_dp (Qx2 (1 / 8) (3 / 8)) ∪ liftOpen P_dp (Qx2 (-3 / 8) (-1 / 8)) ∪
  liftOpen P_dp (Qx3 (1 / 8) (3 / 8)) ∪ liftOpen P_dp (Qx3 (-3 / 8) (-1 / 8))

def WC : Set ModelFour :=
  WB ∪ liftOpen (halfAnnulus 1 (3 / 4)) (Qx2 0 (3 / 8)) ∪ liftOpen (halfAnnulus 1 (3 / 4)) (Qx2 (-3 / 8) 0) ∪
  liftOpen (halfAnnulus (-1) (3 / 4)) (Qx2 0 (3 / 8)) ∪ liftOpen (halfAnnulus (-1) (3 / 4)) (Qx2 (-3 / 8) 0)

def WD : Set ModelFour :=
  WC ∪ liftOpen P_ci (Qx3 0 (3 / 8)) ∪ liftOpen P_ci (Qx3 (-3 / 8) 0) ∪
  liftOpen P_cr (Qx3 0 (3 / 8)) ∪ liftOpen P_cr (Qx3 (-3 / 8) 0) ∪
  liftOpen P_cl (Qx3 0 (3 / 8)) ∪ liftOpen P_cl (Qx3 (-3 / 8) 0)

def Wfinal : Set ModelFour :=
  WD ∪ liftOpen P_ca (Qquad 1 1) ∪ liftOpen P_ca (Qquad (-1) 1) ∪
  liftOpen P_ca (Qquad 1 (-1)) ∪ liftOpen P_ca (Qquad (-1) (-1))

theorem hSubA1 : liftOpen P_ni Bbox ⊆ Kmodelᶜ := liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => h)
  (fun _ hp _ _ h => by linarith [hp.2.2.2.1, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2.2, h.1])
  (fun _ hp _ _ h => by linarith [hp.2.2.2.1, (mu_le_half_bounds_mk h.1).1])
theorem hSubA2 : liftOpen (halfAnnulus (-1) 1) Bbox ⊆ Kmodelᶜ := liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => h)
  (fun _ hp _ _ h => by linarith [hp.2.2.1, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2, h.1])
  (fun _ hp _ _ h => by linarith [hp.2.2.1, (mu_le_half_bounds_mk h.1).1])
theorem hSubA3 : liftOpen (halfAnnulus 1 1) Bbox ⊆ Kmodelᶜ := liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => h)
  (fun _ hp _ _ h => by linarith [hp.2.2.1, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2, h.1])
  (fun _ hp _ _ h => by linarith [hp.2.2.2, (mu_le_half_bounds_mk h.1).2])
theorem hSubShad (rot : Bool) {s : ℝ} (hs : s = 1 ∨ s = -1) : liftOpen (Pshad rot s) Bbox ⊆ Kmodelᶜ :=
  have hp := (Pshad_props rot hs).2.2
  liftOpen_sub_Kcompl
    (fun p h => ⟨abs_lt.mpr ⟨by nlinarith [(hp p h).2.1], by nlinarith [(hp p h).2.1]⟩,
                 abs_lt.mpr ⟨by nlinarith [(hp p h).2.1], by nlinarith [(hp p h).2.1]⟩⟩)
    (fun _ h => h) (fun p h _ _ hd => by linarith [(hp p h).1, hd.1])
    (fun p h _ _ ha => by linarith [(hp p h).2.1, ha.1]) (fun p h _ _ ht => by linarith [(hp p h).2.2, ht.1])
theorem hSubB {Q : Set (ℝ × ℝ)} (hQ2 : ∀ q ∈ Q, |q.1| < 3 / 8 ∧ |q.2| < 3 / 8)
    (hQt : ∀ q ∈ Q, 1 / 8 < |q.1| ∨ 1 / 8 < |q.2|) : liftOpen P_dp Q ⊆ Kmodelᶜ :=
  liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) hQ2 (fun _ hp _ _ h => by linarith [hp.2.2.1, h.1])
    (fun _ hp _ _ h => by linarith [hp.2.2.2.2, h.1])
    (fun _ _ q hq h => by rcases hQt q hq with h1 | h2 <;> linarith [h.2.1, h.2.2])
theorem hSubC {s lo hi : ℝ} (hs : s = 1 ∨ s = -1) (hq : ∀ q ∈ Qx2 lo hi, |q.1| < 3 / 8 ∧ q.1 ≠ 0) :
    liftOpen (halfAnnulus s (3 / 4)) (Qx2 lo hi) ⊆ Kmodelᶜ :=
  liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun q h => ⟨(hq q h).1, h.2.2⟩)
    (fun _ hp _ _ h => by rcases hs with rfl | rfl <;> linarith [hp.2.2.1, h.1])
    (fun _ _ q h hA => (hq q h).2 hA.2)
    (fun _ hp _ _ ht => by have := (mu_le_half_bounds_mk ht.1).2; linarith [hp.2.2.2])
theorem hSubQ {s2 s3 : ℝ} (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) :
    liftOpen P_ca (Qquad s2 s3) ⊆ Kmodelᶜ :=
  liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨h.1, h.2.1⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩)
    (fun _ h => ⟨h.2.1, h.2.2.2⟩) (fun _ _ q h hd => by rcases h3 with rfl | rfl <;> linarith [h.2.2.1, hd.2])
    (fun _ _ q h ha => by rcases h2 with rfl | rfl <;> linarith [h.1, ha.2])
    (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_le_half_bounds_mk ht.1).1])

private theorem WA_props :
    IsOpen WA ∧ SimplyConnectedSet WA ∧ Wtop ⊆ WA ∧ X2Mono WA 1 ∧ X2Mono WA (-1) ∧ X3Mono WA 1 ∧ X3Mono WA (-1) := by
  have h1s := step_B isOpen_Wtop Wtop_simplyConnected subset_rfl BInv_Wtop (openHD (-2) 0)
    (contractible_of_convex (convex_halfDisk (-2) 0) (by simp [P_ni]; norm_num : ((0 : ℝ), (-1 / 2 : ℝ)) ∈ P_ni)) hSubA1
  have h1o := isOpen_Wtop.union (isOpen_liftOpen (openHD (-2) 0) isOpen_Bbox)
  have h1b := BInv_union BInv_Wtop (BInv_liftB P_ni)
  have h2s := step_B h1o h1s subset_union_left h1b (isOpen_halfAnnulus (-1) 1)
    (contractible_halfAnnulus (Or.inr rfl) one_pos le_rfl) hSubA2
  have h2o := h1o.union (isOpen_liftOpen (isOpen_halfAnnulus (-1) 1) isOpen_Bbox)
  have h2b := BInv_union h1b (BInv_liftB (halfAnnulus (-1) 1))
  have h3s := step_B h2o h2s (subset_union_left.trans subset_union_left) h2b (isOpen_halfAnnulus 1 1)
    (contractible_halfAnnulus (Or.inl rfl) one_pos le_rfl) hSubA3
  have h3o := h2o.union (isOpen_liftOpen (isOpen_halfAnnulus 1 1) isOpen_Bbox)
  have h3b := BInv_union h2b (BInv_liftB (halfAnnulus 1 1))
  have h4s := step_B h3o h3s (fun _ h => Or.inl (Or.inl (Or.inl h))) h3b
    (Pshad_props false (Or.inl rfl)).1 (Pshad_props false (Or.inl rfl)).2.1.some (hSubShad false (Or.inl rfl))
  have h4o := h3o.union (isOpen_liftOpen (Pshad_props false (Or.inl rfl)).1 isOpen_Bbox)
  have h4b := BInv_union h3b (BInv_liftB (Pshad false 1))
  have h5s := step_B h4o h4s (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h)))) h4b
    (Pshad_props false (Or.inr rfl)).1 (Pshad_props false (Or.inr rfl)).2.1.some (hSubShad false (Or.inr rfl))
  have h5o := h4o.union (isOpen_liftOpen (Pshad_props false (Or.inr rfl)).1 isOpen_Bbox)
  have h5b := BInv_union h4b (BInv_liftB (Pshad false (-1)))
  have h6s := step_B h5o h5s (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))) h5b
    (Pshad_props true (Or.inl rfl)).1 (Pshad_props true (Or.inl rfl)).2.1.some (hSubShad true (Or.inl rfl))
  have h6o := h5o.union (isOpen_liftOpen (Pshad_props true (Or.inl rfl)).1 isOpen_Bbox)
  have h6b := BInv_union h5b (BInv_liftB (Pshad true 1))
  have h7s := step_B h6o h6s (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))) h6b
    (Pshad_props true (Or.inr rfl)).1 (Pshad_props true (Or.inr rfl)).2.1.some (hSubShad true (Or.inr rfl))
  have h7o := h6o.union (isOpen_liftOpen (Pshad_props true (Or.inr rfl)).1 isOpen_Bbox)
  have h7b := BInv_union h6b (BInv_liftB (Pshad true (-1)))
  have hinB : ∀ p q, toModelFour0 (mk4 p q) ∈ WA → toModelFour0 (mk4 p q) ∉ Wtop → q ∈ Bbox := by
    intro p q h hn
    rcases h with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
    · exact (hn h0).elim
    · exact h1.2.2
    · exact h2.2.2
    · exact h3.2.2
    · exact h4.2.2
    · exact h5.2.2
    · exact h6.2.2
    · exact h7.2.2
  have hx3 : ∀ s, (s = 1 ∨ s = -1) → X3Mono WA s := fun s hs =>
    X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_Wtop s)
      (X3Mono_liftB _ hs)) (X3Mono_liftB _ hs)) (X3Mono_liftB _ hs)) (X3Mono_liftB _ hs)) (X3Mono_liftB _ hs))
      (X3Mono_liftB _ hs)) (X3Mono_liftB _ hs)
  exact ⟨h7o, h7s, fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))),
    X2Mono_of_BInv h7b (Or.inl rfl) hinB, X2Mono_of_BInv h7b (Or.inr rfl) hinB,
    hx3 1 (Or.inl rfl), hx3 (-1) (Or.inr rfl)⟩

private theorem WC_props :
    IsOpen WC ∧ SimplyConnectedSet WC ∧ Wtop ⊆ WC ∧ X3Mono WC 1 ∧ X3Mono WC (-1) := by
  obtain ⟨hAo, hAsc, hAt, hAx2p, hAx2m, hAx3p, hAx3m⟩ := WA_props
  have hCP_dp := contractible_of_convex (convex_halfDisk 0 2) (by simp [P_dp]; norm_num : ((0 : ℝ), (1 / 2 : ℝ)) ∈ P_dp)
  have hB1s := step_x2 (Or.inl rfl) hAo hAsc hAt hAx2p (openHD 0 2) (openQx2 (1 / 8) (3 / 8)) hCP_dp (convQx2 (1 / 8) (3 / 8))
    (fun q h => by linarith [h.1]) (by simp [Qx2]; norm_num : ((1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 (1 / 8) (3 / 8))
    (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubB (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, h.2.2⟩) (fun q h => Or.inl (by rw [abs_of_pos (by linarith [h.1])]; exact h.1)))
  have hB1o := hAo.union (isOpen_liftOpen (openHD 0 2) (openQx2 (1 / 8) (3 / 8)))
  have hB2s := step_x2 (Or.inr rfl) hB1o hB1s (hAt.trans subset_union_left)
    (X2Mono_union hAx2m (X2Mono_Qx2_opp P_dp (lo := 1 / 8) (hi := 3 / 8) (fun q h => by linarith [h.1])))
    (openHD 0 2) (openQx2 (-3 / 8) (-1 / 8)) hCP_dp (convQx2 (-3 / 8) (-1 / 8))
    (fun q h => by linarith [h.2.1]) (by simp [Qx2]; norm_num : ((-1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 (-3 / 8) (-1 / 8))
    (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubB (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, h.2.2⟩) (fun q h => Or.inl (by rw [abs_of_neg (by linarith [h.2.1])]; linarith [h.2.1])))
  have hB2o := hB1o.union (isOpen_liftOpen (openHD 0 2) (openQx2 (-3 / 8) (-1 / 8)))
  have hB2x3p := X3Mono_union (X3Mono_union hAx3p (X3Mono_Qx2 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inl rfl)))
    (X3Mono_Qx2 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inl rfl))
  have hB2x3m := X3Mono_union (X3Mono_union hAx3m (X3Mono_Qx2 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inr rfl)))
    (X3Mono_Qx2 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inr rfl))
  have hB3s := step_x3 (Or.inl rfl) hB2o hB2s (hAt.trans (subset_union_left.trans subset_union_left))
    hB2x3p (openHD 0 2) (openQx3 (1 / 8) (3 / 8)) hCP_dp (convQx3 (1 / 8) (3 / 8))
    (fun q h => by linarith [h.2.1]) (by simp [Qx3]; norm_num : ((0 : ℝ), (1 : ℝ) * (5 / 16)) ∈ Qx3 (1 / 8) (3 / 8))
    (fun q h => ⟨h.1, by norm_num, by norm_num⟩)
    (hSubB (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩) (fun q h => Or.inr (by rw [abs_of_pos (by linarith [h.2.1])]; exact h.2.1)))
  have hB3o := hB2o.union (isOpen_liftOpen (openHD 0 2) (openQx3 (1 / 8) (3 / 8)))
  have hBs := step_x3 (Or.inr rfl) hB3o hB3s (hAt.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    (X3Mono_union hB2x3m (X3Mono_Qx3_opp P_dp (lo := 1 / 8) (hi := 3 / 8) (fun q h => by linarith [h.2.1])))
    (openHD 0 2) (openQx3 (-3 / 8) (-1 / 8)) hCP_dp (convQx3 (-3 / 8) (-1 / 8))
    (fun q h => by linarith [h.2.2]) (by simp [Qx3]; norm_num : ((0 : ℝ), (-1 : ℝ) * (5 / 16)) ∈ Qx3 (-3 / 8) (-1 / 8))
    (fun q h => ⟨h.1, by norm_num, by norm_num⟩)
    (hSubB (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩) (fun q h => Or.inr (by rw [abs_of_neg (by linarith [h.2.2])]; linarith [h.2.2])))
  have hBo := hB3o.union (isOpen_liftOpen (openHD 0 2) (openQx3 (-3 / 8) (-1 / 8)))
  have hBt : Wtop ⊆ WB := hAt.trans (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h))))
  have hBx2p : X2Mono WB 1 := X2Mono_union (X2Mono_union (X2Mono_union (X2Mono_union hAx2p
    (X2Mono_Qx2 _ (Or.inl rfl) (fun _ => ⟨by norm_num, by norm_num, rfl⟩) (fun h => by norm_num at h)))
    (X2Mono_Qx2_opp _ (fun q h => by linarith [h.2.1]))) (X2Mono_Qx3 _ (Or.inl rfl))) (X2Mono_Qx3 _ (Or.inl rfl))
  have hBx2m : X2Mono WB (-1) := X2Mono_union (X2Mono_union (X2Mono_union (X2Mono_union hAx2m
    (X2Mono_Qx2_opp _ (fun q h => by linarith [h.1])))
    (X2Mono_Qx2 _ (Or.inr rfl) (fun h => by norm_num at h) (fun _ => ⟨rfl, by norm_num, by norm_num⟩)))
    (X2Mono_Qx3 _ (Or.inr rfl))) (X2Mono_Qx3 _ (Or.inr rfl))
  have hBx3p : X3Mono WB 1 := X3Mono_union (X3Mono_union hB2x3p
    (X3Mono_Qx3 _ (Or.inl rfl) (fun _ => ⟨by norm_num, by norm_num, rfl⟩) (fun h => by norm_num at h)))
    (X3Mono_Qx3_opp _ (fun q h => by linarith [h.2.2]))
  have hBx3m : X3Mono WB (-1) := X3Mono_union (X3Mono_union hB2x3m
    (X3Mono_Qx3_opp _ (fun q h => by linarith [h.2.1])))
    (X3Mono_Qx3 _ (Or.inr rfl) (fun h => by norm_num at h) (fun _ => ⟨rfl, by norm_num, by norm_num⟩))
  have hCP_ap := contractible_halfAnnulus (Or.inl rfl) (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
  have hCP_am := contractible_halfAnnulus (Or.inr rfl) (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
  have hC1s := step_x2 (Or.inl rfl) hBo hBs hBt hBx2p (isOpen_halfAnnulus 1 (3 / 4)) (openQx2 0 (3 / 8)) hCP_ap (convQx2 0 (3 / 8))
    (fun q h => by linarith [h.1]) (by simp [Qx2]; norm_num : ((1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 0 (3 / 8))
    (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubC (Or.inl rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, by linarith [h.1]⟩))
  have hC1o := hBo.union (isOpen_liftOpen (isOpen_halfAnnulus 1 (3 / 4)) (openQx2 0 (3 / 8)))
  have hC2s := step_x2 (Or.inr rfl) hC1o hC1s (hBt.trans subset_union_left)
    (X2Mono_union hBx2m (X2Mono_Qx2_opp (halfAnnulus 1 (3 / 4)) (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.1])))
    (isOpen_halfAnnulus 1 (3 / 4)) (openQx2 (-3 / 8) 0) hCP_ap (convQx2 (-3 / 8) 0)
    (fun q h => by linarith [h.2.1]) (by simp [Qx2]; norm_num : ((-1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 (-3 / 8) 0)
    (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubC (Or.inl rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, by linarith [h.2.1]⟩))
  have hC2o := hC1o.union (isOpen_liftOpen (isOpen_halfAnnulus 1 (3 / 4)) (openQx2 (-3 / 8) 0))
  have hC3s := step_x2 (Or.inl rfl) hC2o hC2s (hBt.trans (subset_union_left.trans subset_union_left))
    (X2Mono_union (X2Mono_union hBx2p (X2Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := 0) (hi := 3 / 8) (Or.inl rfl) (fun _ => ⟨le_rfl, by norm_num, rfl⟩) (fun h => by norm_num at h)))
      (X2Mono_Qx2_opp (halfAnnulus 1 (3 / 4)) (lo := -3 / 8) (hi := 0) (fun q h => by linarith [h.2.1])))
    (isOpen_halfAnnulus (-1) (3 / 4)) (openQx2 0 (3 / 8)) hCP_am (convQx2 0 (3 / 8))
    (fun q h => by linarith [h.1]) (by simp [Qx2]; norm_num : ((1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 0 (3 / 8))
    (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubC (Or.inr rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, by linarith [h.1]⟩))
  have hC3o := hC2o.union (isOpen_liftOpen (isOpen_halfAnnulus (-1) (3 / 4)) (openQx2 0 (3 / 8)))
  have hCs := step_x2 (Or.inr rfl) hC3o hC3s (hBt.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    (X2Mono_union (X2Mono_union (X2Mono_union hBx2m (X2Mono_Qx2_opp (halfAnnulus 1 (3 / 4)) (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.1])))
      (X2Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := -3 / 8) (hi := 0) (Or.inr rfl) (fun h => by norm_num at h) (fun _ => ⟨rfl, by norm_num, le_rfl⟩)))
      (X2Mono_Qx2_opp (halfAnnulus (-1) (3 / 4)) (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.1])))
    (isOpen_halfAnnulus (-1) (3 / 4)) (openQx2 (-3 / 8) 0) hCP_am (convQx2 (-3 / 8) 0)
    (fun q h => by linarith [h.2.1]) (by simp [Qx2]; norm_num : ((-1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 (-3 / 8) 0)
    (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubC (Or.inr rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, by linarith [h.2.1]⟩))
  exact ⟨hC3o.union (isOpen_liftOpen (isOpen_halfAnnulus (-1) (3 / 4)) (openQx2 (-3 / 8) 0)), hCs,
    hBt.trans (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h)))),
    X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union hBx3p (X3Mono_Qx2 _ (Or.inl rfl)))
      (X3Mono_Qx2 _ (Or.inl rfl))) (X3Mono_Qx2 _ (Or.inl rfl))) (X3Mono_Qx2 _ (Or.inl rfl)),
    X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union hBx3m (X3Mono_Qx2 _ (Or.inr rfl)))
      (X3Mono_Qx2 _ (Or.inr rfl))) (X3Mono_Qx2 _ (Or.inr rfl))) (X3Mono_Qx2 _ (Or.inr rfl))⟩

theorem Wfinal_simplyConnected : SimplyConnectedSet Wfinal := by
  obtain ⟨hCo, hCsc, hCt, hCx3p, hCx3m⟩ := WC_props
  have addD3p (W : Set ModelFour) (hWo : IsOpen W) (hWsc : SimplyConnectedSet W) (hWt : Wtop ⊆ W)
      (hM3p : X3Mono W 1) (hM3m : X3Mono W (-1)) {P : Set (ℝ × ℝ)} (hPo : IsOpen P) (CP : ContractibleSet P)
      (hP2 : ∀ p ∈ P, |p.1| < 2 ∧ |p.2| < 2 ∧ p.2 < 1 / 4) (hA : ∀ p ∈ P, p.1 ^ 2 + p.2 ^ 2 ≠ 1) :
      IsOpen (W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0)) ∧
      SimplyConnectedSet (W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0)) ∧
      Wtop ⊆ W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0) ∧
      X3Mono (W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0)) 1 ∧
      X3Mono (W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0)) (-1) := by
    have hsp := liftOpen_sub_Kcompl (P := P) (Q := Qx3 0 (3 / 8)) (fun p h => ⟨(hP2 p h).1, (hP2 p h).2.1⟩)
      (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.1, hd.2]) (fun p hp _ _ ha => hA p hp ha.1)
      (fun p hp _ _ ht => by linarith [(hP2 p hp).2.2, (mu_le_half_bounds_mk ht.1).1])
    have hsm := liftOpen_sub_Kcompl (P := P) (Q := Qx3 (-3 / 8) 0) (fun p h => ⟨(hP2 p h).1, (hP2 p h).2.1⟩)
      (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.2, hd.2]) (fun p hp _ _ ha => hA p hp ha.1)
      (fun p hp _ _ ht => by linarith [(hP2 p hp).2.2, (mu_le_half_bounds_mk ht.1).1])
    have h1 := step_x3 (Or.inl rfl) hWo hWsc hWt hM3p hPo (openQx3 0 (3 / 8)) CP (convQx3 0 (3 / 8))
      (fun q h => by linarith [h.2.1]) (by simp [Qx3]; norm_num : ((0 : ℝ), (1 : ℝ) * (5 / 16)) ∈ Qx3 0 (3 / 8))
      (fun q h => ⟨h.1, by norm_num, by norm_num⟩) hsp
    have h1o := hWo.union (isOpen_liftOpen hPo (openQx3 0 (3 / 8)))
    have h2 := step_x3 (Or.inr rfl) h1o h1 (hWt.trans subset_union_left)
      (X3Mono_union hM3m (X3Mono_Qx3_opp P (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.2.1]))) hPo (openQx3 (-3 / 8) 0) CP (convQx3 (-3 / 8) 0)
      (fun q h => by linarith [h.2.2]) (by simp [Qx3]; norm_num : ((0 : ℝ), (-1 : ℝ) * (5 / 16)) ∈ Qx3 (-3 / 8) 0)
      (fun q h => ⟨h.1, by norm_num, by norm_num⟩) hsm
    exact ⟨h1o.union (isOpen_liftOpen hPo (openQx3 (-3 / 8) 0)), h2, hWt.trans (subset_union_left.trans subset_union_left),
      X3Mono_union (X3Mono_union hM3p (X3Mono_Qx3 P (lo := 0) (hi := 3 / 8) (Or.inl rfl) (fun _ => ⟨le_rfl, by norm_num, rfl⟩) (fun h => by norm_num at h)))
        (X3Mono_Qx3_opp P (lo := -3 / 8) (hi := 0) (fun q h => by linarith [h.2.2])),
      X3Mono_union (X3Mono_union hM3m (X3Mono_Qx3_opp P (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.2.1])))
        (X3Mono_Qx3 P (lo := -3 / 8) (hi := 0) (Or.inr rfl) (fun h => by norm_num at h) (fun _ => ⟨rfl, by norm_num, le_rfl⟩))⟩
  obtain ⟨hD1o, hD1sc, hD1t, hD1p, hD1m⟩ := addD3p WC hCo hCsc hCt hCx3p hCx3m (openHD (-2) (1 / 4))
    (contractible_of_convex (convex_halfDisk (-2) (1 / 4)) (by simp [P_ci] : ((0 : ℝ), (0 : ℝ)) ∈ P_ci))
    (fun _ h => ⟨h.1, h.2.1, h.2.2.2.1⟩) (fun _ h => ne_of_lt h.2.2.2.2)
  obtain ⟨hD2o, hD2sc, hD2t, hD2p, hD2m⟩ := addD3p _ hD1o hD1sc hD1t hD1p hD1m (openRect 1 2 (-2) (1 / 4))
    (contractible_of_convex convex_Ioo_prod (by simp [P_cr]; norm_num : ((3 / 2 : ℝ), (0 : ℝ)) ∈ P_cr))
    (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩, h.2.2.2⟩)
    (fun _ h => ne_of_gt (by nlinarith [h.1]))
  obtain ⟨hD3o, hD3sc, hD3t, hD3p, hD3m⟩ := addD3p _ hD2o hD2sc hD2t hD2p hD2m (openRect (-2) (-1) (-2) (1 / 4))
    (contractible_of_convex convex_Ioo_prod (by simp [P_cl]; norm_num : ((-3 / 2 : ℝ), (0 : ℝ)) ∈ P_cl))
    (fun _ h => ⟨abs_lt.mpr ⟨h.1, by linarith [h.2.1]⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩, h.2.2.2⟩)
    (fun _ h => ne_of_gt (by nlinarith [h.2.1]))
  have hCP_ca := contractible_of_convex (convex_Ioo_prod (a1 := -2) (b1 := 2) (a2 := -2) (b2 := 1 / 4))
    (by simp [P_ca] : ((0 : ℝ), (0 : ℝ)) ∈ P_ca)
  have hQ1 := step_x3 (Or.inl rfl) hD3o hD3sc hD3t hD3p (openRect (-2) 2 (-2) (1 / 4)) (openQq 1 1) hCP_ca
    (convQq (Or.inl rfl) (Or.inl rfl)) (fun _ h => h.2.2.1) (by simp [Qquad]; norm_num : ((5 / 16 : ℝ), (1 : ℝ) * (5 / 16)) ∈ Qquad 1 1)
    (fun q h => ⟨h.1, h.2.1, by norm_num, by norm_num⟩) (hSubQ (Or.inl rfl) (Or.inl rfl))
  have hQ1o := hD3o.union (isOpen_liftOpen (openRect (-2) 2 (-2) (1 / 4)) (openQq 1 1))
  have hQ2 := step_x3 (Or.inl rfl) hQ1o hQ1 (hD3t.trans subset_union_left)
    (X3Mono_union hD3p (X3Mono_Qquad P_ca (s2 := 1) (s3 := 1) (Or.inl rfl) (Or.inl rfl))) (openRect (-2) 2 (-2) (1 / 4)) (openQq (-1) 1) hCP_ca
    (convQq (Or.inr rfl) (Or.inl rfl)) (fun _ h => h.2.2.1) (by simp [Qquad]; norm_num : ((-5 / 16 : ℝ), (1 : ℝ) * (5 / 16)) ∈ Qquad (-1) 1)
    (fun q h => ⟨h.1, h.2.1, by norm_num, by norm_num⟩) (hSubQ (Or.inr rfl) (Or.inl rfl))
  have hQ2o := hQ1o.union (isOpen_liftOpen (openRect (-2) 2 (-2) (1 / 4)) (openQq (-1) 1))
  have hQ3 := step_x3 (Or.inr rfl) hQ2o hQ2 (hD3t.trans (subset_union_left.trans subset_union_left))
    (X3Mono_union (X3Mono_union hD3m (X3Mono_Qquad P_ca (s2 := 1) (s3 := 1) (Or.inr rfl) (Or.inl rfl))) (X3Mono_Qquad P_ca (s2 := -1) (s3 := 1) (Or.inr rfl) (Or.inl rfl)))
    (openRect (-2) 2 (-2) (1 / 4)) (openQq 1 (-1)) hCP_ca
    (convQq (Or.inl rfl) (Or.inr rfl)) (fun _ h => h.2.2.1) (by simp [Qquad]; norm_num : ((5 / 16 : ℝ), (-1 : ℝ) * (5 / 16)) ∈ Qquad 1 (-1))
    (fun q h => ⟨h.1, h.2.1, by norm_num, by norm_num⟩) (hSubQ (Or.inl rfl) (Or.inr rfl))
  have hQ3o := hQ2o.union (isOpen_liftOpen (openRect (-2) 2 (-2) (1 / 4)) (openQq 1 (-1)))
  exact step_x3 (Or.inr rfl) hQ3o hQ3 (hD3t.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    (X3Mono_union (X3Mono_union (X3Mono_union hD3m (X3Mono_Qquad P_ca (s2 := 1) (s3 := 1) (Or.inr rfl) (Or.inl rfl))) (X3Mono_Qquad P_ca (s2 := -1) (s3 := 1) (Or.inr rfl) (Or.inl rfl)))
      (X3Mono_Qquad P_ca (s2 := 1) (s3 := -1) (Or.inr rfl) (Or.inr rfl))) (openRect (-2) 2 (-2) (1 / 4)) (openQq (-1) (-1)) hCP_ca
    (convQq (Or.inr rfl) (Or.inr rfl)) (fun _ h => h.2.2.1) (by simp [Qquad]; norm_num : ((-5 / 16 : ℝ), (-1 : ℝ) * (5 / 16)) ∈ Qquad (-1) (-1))
    (fun q h => ⟨h.1, h.2.1, by norm_num, by norm_num⟩) (hSubQ (Or.inr rfl) (Or.inr rfl))

#print axioms Wfinal_simplyConnected
end Poincare4D.H3Y.Model
end Mod_H3YModelBStage

