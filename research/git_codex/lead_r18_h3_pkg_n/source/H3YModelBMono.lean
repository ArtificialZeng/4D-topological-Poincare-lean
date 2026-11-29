import H3YModelNegChain

/-! # H3YModelBMono — Monotonicity propagation & planar domain definitions (MODEL)
Part 1 of the 25-set union chain proving `modelB_negligible` for the T2 B-active MODEL
inhabitant (`bActiveModelPackageR5F`). -/
noncomputable section
set_option autoImplicit false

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
