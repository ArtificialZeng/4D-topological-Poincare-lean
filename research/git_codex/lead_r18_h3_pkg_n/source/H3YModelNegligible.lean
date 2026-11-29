import H3YModelNegDomains

/-! # H3YModelNegligible — `Pi1Negligible` for `ModelFour` and `M2` half-space (MODEL)
Proves `modelFour_simplyConnected`, `modelFour_compl_simplyConnected`, and
`modelB_negligible : Pi1Negligible (X := ModelFour) Kmodel` via the 23-set simply-connected
union chain (`H3YModelSvK`), plus `modelM2_negligible` for the model `M2` levels.
Used ONLY for the T2 B-active MODEL inhabitant (`bActiveModelPackageR5F`). -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y
open Poincare4D.Section10Skeleton (Pi1Negligible)

/-! ## 1. Box Q domains and Wtop/Mtop corner-joining helpers -/

def Bbox : Set (ℝ × ℝ) := {q | |q.1| < 3 / 8 ∧ |q.2| < 3 / 8}
def Qx2 (lo hi : ℝ) : Set (ℝ × ℝ) := {q | lo < q.1 ∧ q.1 < hi ∧ |q.2| < 3 / 8}
def Qx3 (lo hi : ℝ) : Set (ℝ × ℝ) := {q | |q.1| < 3 / 8 ∧ lo < q.2 ∧ q.2 < hi}
def Qquad (s2 s3 : ℝ) : Set (ℝ × ℝ) := {q | 0 < s2 * q.1 ∧ |q.1| < 3 / 8 ∧ 0 < s3 * q.2 ∧ |q.2| < 3 / 8}

theorem isOpen_Bbox : IsOpen Bbox :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)

theorem convex_Bbox : Convex ℝ Bbox := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩ <;> [have h1 := hx.1; have h1 := hx.2] <;> [have h2 := hy.1; have h2 := hy.2]
  · change |a * x.1 + b * y.1| < 3 / 8
    calc |a * x.1 + b * y.1| ≤ |a * x.1| + |b * y.1| := abs_add_le _ _
      _ = a * |x.1| + b * |y.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < 3 / 8 := convex_lt ha hb hab h1 h2
  · change |a * x.2 + b * y.2| < 3 / 8
    calc |a * x.2 + b * y.2| ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
      _ = a * |x.2| + b * |y.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < 3 / 8 := convex_lt ha hb hab h1 h2

theorem convex_Ioo_prod {a1 b1 a2 b2 : ℝ} :
    Convex ℝ ({q : ℝ × ℝ | a1 < q.1 ∧ q.1 < b1 ∧ a2 < q.2 ∧ q.2 < b2}) := by
  intro x hx y hy a b ha hb hab
  exact ⟨convex_gt ha hb hab hx.1 hy.1, convex_lt ha hb hab hx.2.1 hy.2.1,
    convex_gt ha hb hab hx.2.2.1 hy.2.2.1, convex_lt ha hb hab hx.2.2.2 hy.2.2.2⟩

theorem mk4_eq_self (x : Standard) : mk4 (x 0, x 1) (x 2, x 3) = x := by
  ext i; fin_cases i <;> rfl

theorem join_Mtop_B {S : Set ModelFour} {P : Set (ℝ × ℝ)}
    (hS : ∀ y ∈ Mtop ∩ liftOpen P Bbox, y ∈ S)
    {x : ModelFour} (hxM : x ∈ Mtop) (hxL : x ∈ liftOpen P Bbox) :
    JoinedIn S x (toModelFour0 (mk4 (x.val.1 0, x.val.1 1) (5 / 16, 5 / 16))) := by
  set p := (x.val.1 0, x.val.1 1); set q := (x.val.1 2, x.val.1 3); set t := x.val.2
  have hxMem : (mk4 p q, t) ∈ ModelFourSet := by rw [mk4_eq_self]; exact x.property
  have hxEq : x = ⟨(mk4 p q, t), hxMem⟩ := Subtype.ext (Prod.ext (mk4_eq_self _).symm rfl)
  have ht0 : 0 ≤ t := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
  have ht1 : t < 1 := hxL.1
  have hnotU1 : t > 0 → mk4 p q ∉ U1 := fun htp hu => by
    rcases x.property with h0 | h1 | ⟨hn, -, -⟩
    · linarith
    · linarith
    · exact hn (by rwa [mk4_eq_self] at hu)
  have hcl_or : t = 0 → mk4 p q ∉ clU1 := fun ht0' hc => by
    rcases hxM with hp | hn
    · linarith
    · exact hn (by rwa [mk4_eq_self] at hc)
  have step_down (q' : ℝ × ℝ) (hq' : q' ∈ Bbox) (hout : mk4 p q' ∉ clU1) :
      JoinedIn S ⟨(mk4 p q', t), if h : t = 0 then Or.inl h else Or.inr (Or.inr ⟨fun hu => hout (U1_sub_clU1 hu), ht0, ht1.le⟩)⟩
        (toModelFour0 (mk4 p q')) := by
    have hm : ∀ u : unitInterval, (mk4 p q', (1 - u.val) * t + u.val * 0) ∈ ModelFourSet := fun u =>
      Or.inr (Or.inr ⟨fun hu => hout (U1_sub_clU1 hu), by nlinarith [u.property.1, u.property.2], by nlinarith [u.property.1, u.property.2]⟩)
    simpa [toModelFour0] using seg_t (S := S) (mk4 p q') t 0 hm fun u =>
      hS _ ⟨Or.inr hout, ⟨by nlinarith [u.property.1, u.property.2], hxL.2.1, hq'⟩⟩
  have step_seg (q0 q1 : ℝ × ℝ) (hq0 : q0 ∈ Bbox) (hq1 : q1 ∈ Bbox)
      (hnot : ∀ u : unitInterval, t = 0 → mk4 p ((1 - u.val) • q0 + u.val • q1) ∉ clU1)
      (hnotU : ∀ u : unitInterval, 0 < t → mk4 p ((1 - u.val) • q0 + u.val • q1) ∉ U1) :
      JoinedIn S ⟨(mk4 p q0, t), if h : t = 0 then Or.inl h else Or.inr (Or.inr ⟨by simpa using hnotU 0 (lt_of_le_of_ne ht0 (Ne.symm h)), ht0, ht1.le⟩)⟩
        ⟨(mk4 p q1, t), if h : t = 0 then Or.inl h else Or.inr (Or.inr ⟨by simpa using hnotU 1 (lt_of_le_of_ne ht0 (Ne.symm h)), ht0, ht1.le⟩)⟩ := by
    have hm : ∀ u : unitInterval, (mk4 p ((1 - u.val) • q0 + u.val • q1), t) ∈ ModelFourSet := fun u =>
      if h : t = 0 then Or.inl h else Or.inr (Or.inr ⟨hnotU u (lt_of_le_of_ne ht0 (Ne.symm h)), ht0, ht1.le⟩)
    simpa using seg_q (S := S) p q0 q1 t hm fun u =>
      hS _ ⟨if h : t = 0 then Or.inr (hnot u h) else Or.inl (lt_of_le_of_ne ht0 (Ne.symm h)),
        ⟨ht1, hxL.2.1, convex_Bbox hq0 hq1 (by linarith [u.property.2]) u.property.1 (by ring)⟩⟩
  have hcB : ((5 / 16 : ℝ), (5 / 16 : ℝ)) ∈ Bbox := by constructor <;> norm_num
  have hcOut : mk4 p (5 / 16, 5 / 16) ∉ clU1 := fun h => by have := h.2.2.1; change |(5 / 16 : ℝ)| ≤ 1 / 4 at this; norm_num at this
  rw [hxEq]
  by_cases hpOut : (t = 0 ∧ (5 / 4 < |p.1| ∨ 5 / 4 < |p.2|)) ∨ (0 < t ∧ (5 / 4 ≤ |p.1| ∨ 5 / 4 ≤ |p.2|))
  · refine (step_seg q (5 / 16, 5 / 16) hxL.2.2 hcB (fun _ ht0' hc => ?_) (fun _ htp hu => ?_)).trans (step_down _ hcB hcOut)
    · have hc1 : |p.1| ≤ 5 / 4 := hc.1; have hc2 : |p.2| ≤ 5 / 4 := hc.2.1
      rcases hpOut with ⟨-, h | h⟩ | ⟨hlt, -⟩ <;> linarith
    · have hu1 : |p.1| < 5 / 4 := hu.1; have hu2 : |p.2| < 5 / 4 := hu.2.1
      rcases hpOut with ⟨ht0', -⟩ | ⟨-, h | h⟩ <;> linarith
  · have hqOut : (t = 0 ∧ (1 / 4 < |q.1| ∨ 1 / 4 < |q.2|)) ∨ (0 < t ∧ (1 / 4 ≤ |q.1| ∨ 1 / 4 ≤ |q.2|)) := by
      by_cases ht0' : t = 0
      · left; refine ⟨ht0', ?_⟩; by_contra h; push_neg at h
        have hp1 : |p.1| ≤ 5 / 4 := by by_contra h'; exact hpOut (Or.inl ⟨ht0', Or.inl (not_le.mp h')⟩)
        have hp2 : |p.2| ≤ 5 / 4 := by by_contra h'; exact hpOut (Or.inl ⟨ht0', Or.inr (not_le.mp h')⟩)
        exact hcl_or ht0' ⟨hp1, hp2, h.1, h.2⟩
      · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
        right; refine ⟨htp, ?_⟩; by_contra h; push_neg at h
        have hp1 : |p.1| < 5 / 4 := by by_contra h'; exact hpOut (Or.inr ⟨htp, Or.inl (not_lt.mp h')⟩)
        have hp2 : |p.2| < 5 / 4 := by by_contra h'; exact hpOut (Or.inr ⟨htp, Or.inr (not_lt.mp h')⟩)
        exact hnotU1 htp ⟨hp1, hp2, h.1, h.2⟩
    have hq1_case : (t = 0 ∧ 1 / 4 < |q.1|) ∨ (0 < t ∧ 1 / 4 ≤ |q.1|) →
        JoinedIn S ⟨(mk4 p q, t), hxMem⟩ (toModelFour0 (mk4 p (5 / 16, 5 / 16))) := fun hq1 => by
      have hm1 : (q.1, (5 / 16 : ℝ)) ∈ Bbox := ⟨hxL.2.2.1, by norm_num⟩
      have s1 := step_seg q (q.1, 5 / 16) hxL.2.2 hm1
        (fun u ht0' hc => by
          have heq1 : ((1 - u.val) • q + u.val • (q.1, (5 / 16 : ℝ))).1 = q.1 := by simp; ring
          rcases hq1 with ⟨-, h⟩ | ⟨hlt, -⟩
          · have hc1 := hc.2.2.1; change |((1 - u.val) • q + u.val • (q.1, (5 / 16 : ℝ))).1| ≤ 1 / 4 at hc1; rw [heq1] at hc1; linarith
          · linarith)
        (fun u htp hu => by
          have heq1 : ((1 - u.val) • q + u.val • (q.1, (5 / 16 : ℝ))).1 = q.1 := by simp; ring
          rcases hq1 with ⟨ht0', -⟩ | ⟨-, h⟩
          · linarith
          · have hu1 := hu.2.2.1; change |((1 - u.val) • q + u.val • (q.1, (5 / 16 : ℝ))).1| < 1 / 4 at hu1; rw [heq1] at hu1; linarith)
      have s2 := step_seg (q.1, 5 / 16) (5 / 16, 5 / 16) hm1 hcB
        (fun u _ hc => by
          have h2 : ((1 - u.val) • (q.1, (5 / 16 : ℝ)) + u.val • (5 / 16, 5 / 16)).2 = 5 / 16 := by simp; ring
          have hc2 := hc.2.2.2; change |((1 - u.val) • (q.1, (5 / 16 : ℝ)) + u.val • (5 / 16, 5 / 16)).2| ≤ 1 / 4 at hc2
          rw [h2] at hc2; norm_num at hc2)
        (fun u _ hu => by
          have h2 : ((1 - u.val) • (q.1, (5 / 16 : ℝ)) + u.val • (5 / 16, 5 / 16)).2 = 5 / 16 := by simp; ring
          have hu2 := hu.2.2.2; change |((1 - u.val) • (q.1, (5 / 16 : ℝ)) + u.val • (5 / 16, 5 / 16)).2| < 1 / 4 at hu2
          rw [h2] at hu2; norm_num at hu2)
      exact (s1.trans s2).trans (step_down _ hcB hcOut)
    have hq2_case : (t = 0 ∧ 1 / 4 < |q.2|) ∨ (0 < t ∧ 1 / 4 ≤ |q.2|) →
        JoinedIn S ⟨(mk4 p q, t), hxMem⟩ (toModelFour0 (mk4 p (5 / 16, 5 / 16))) := fun hq2 => by
      have hm1 : ((5 / 16 : ℝ), q.2) ∈ Bbox := ⟨by norm_num, hxL.2.2.2⟩
      have s1 := step_seg q (5 / 16, q.2) hxL.2.2 hm1
        (fun u ht0' hc => by
          have heq2 : ((1 - u.val) • q + u.val • ((5 / 16 : ℝ), q.2)).2 = q.2 := by simp; ring
          rcases hq2 with ⟨-, h⟩ | ⟨hlt, -⟩
          · have hc2 := hc.2.2.2; change |((1 - u.val) • q + u.val • ((5 / 16 : ℝ), q.2)).2| ≤ 1 / 4 at hc2; rw [heq2] at hc2; linarith
          · linarith)
        (fun u htp hu => by
          have heq2 : ((1 - u.val) • q + u.val • ((5 / 16 : ℝ), q.2)).2 = q.2 := by simp; ring
          rcases hq2 with ⟨ht0', -⟩ | ⟨-, h⟩
          · linarith
          · have hu2 := hu.2.2.2; change |((1 - u.val) • q + u.val • ((5 / 16 : ℝ), q.2)).2| < 1 / 4 at hu2; rw [heq2] at hu2; linarith)
      have s2 := step_seg (5 / 16, q.2) (5 / 16, 5 / 16) hm1 hcB
        (fun u _ hc => by
          have h1 : ((1 - u.val) • ((5 / 16 : ℝ), q.2) + u.val • (5 / 16, 5 / 16)).1 = 5 / 16 := by simp; ring
          have hc1 := hc.2.2.1; change |((1 - u.val) • ((5 / 16 : ℝ), q.2) + u.val • (5 / 16, 5 / 16)).1| ≤ 1 / 4 at hc1
          rw [h1] at hc1; norm_num at hc1)
        (fun u _ hu => by
          have h1 : ((1 - u.val) • ((5 / 16 : ℝ), q.2) + u.val • (5 / 16, 5 / 16)).1 = 5 / 16 := by simp; ring
          have hu1 := hu.2.2.1; change |((1 - u.val) • ((5 / 16 : ℝ), q.2) + u.val • (5 / 16, 5 / 16)).1| < 1 / 4 at hu1
          rw [h1] at hu1; norm_num at hu1)
      exact (s1.trans s2).trans (step_down _ hcB hcOut)
    rcases hqOut with ⟨ht0', h1 | h2⟩ | ⟨htp, h1 | h2⟩
    · exact hq1_case (Or.inl ⟨ht0', h1⟩)
    · exact hq2_case (Or.inl ⟨ht0', h2⟩)
    · exact hq1_case (Or.inr ⟨htp, h1⟩)
    · exact hq2_case (Or.inr ⟨htp, h2⟩)

/-- `ModelFour` itself is simply connected (`Mtop ∪ liftOpen (-2, 2)² Bbox = univ`). -/
theorem modelFour_simplyConnected : SimplyConnectedSet (univ : Set ModelFour) := by
  let P0 : Set (ℝ × ℝ) := {p | |p.1| < 2 ∧ |p.2| < 2}
  have hP0o : IsOpen P0 :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hP0c : Convex ℝ P0 := by
    intro x hx y hy a b ha hb hab; refine ⟨?_, ?_⟩
    · calc |a * x.1 + b * y.1| ≤ a * |x.1| + b * |y.1| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.1) (b * y.1)
        _ < 2 := convex_lt ha hb hab hx.1 hy.1
    · calc |a * x.2 + b * y.2| ≤ a * |x.2| + b * |y.2| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.2) (b * y.2)
        _ < 2 := convex_lt ha hb hab hx.2 hy.2
  have hCP0 : ContractibleSet P0 := contractible_of_convex hP0c (by constructor <;> norm_num : ((0 : ℝ), (0 : ℝ)) ∈ P0)
  have hU : Mtop ∪ liftOpen P0 Bbox = univ := by
    ext x; simp only [mem_union, mem_univ, iff_true]
    by_cases hm : x ∈ Mtop
    · exact Or.inl hm
    · right
      have h0 : x.val.2 = 0 := by
        have hnn : 0 ≤ x.val.2 := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
        by_contra hne; exact hm (Or.inl (lt_of_le_of_ne hnn (Ne.symm hne)))
      have hcl : x.val.1 ∈ clU1 := by by_contra hn; exact hm (Or.inr hn)
      exact ⟨by linarith, ⟨by linarith [hcl.1], by linarith [hcl.2.1]⟩, ⟨by linarith [hcl.2.2.1], by linarith [hcl.2.2.2]⟩⟩
  rw [← hU]
  refine simplyConnected_of_union isOpen_Mtop (isOpen_liftOpen hP0o isOpen_Bbox)
    Mtop_simplyConnected (simplyConnected_liftOpen hCP0 convex_Bbox (q0 := (0, 0)) (by constructor <;> norm_num)) ?_
  have hBaseMem : ∀ p ∈ P0, toModelFour0 (mk4 p (5 / 16, 5 / 16)) ∈ Mtop ∩ liftOpen P0 Bbox := fun p hp =>
    ⟨Or.inr (fun h => by have := h.2.2.1; change |(5 / 16 : ℝ)| ≤ 1 / 4 at this; norm_num at this),
     ⟨by norm_num [toModelFour0], hp, (by constructor <;> norm_num : ((5 / 16 : ℝ), (5 / 16 : ℝ)) ∈ Bbox)⟩⟩
  refine ⟨toModelFour0 (mk4 (0, 0) (5 / 16, 5 / 16)), hBaseMem _ (by constructor <;> norm_num), fun x hx => ?_⟩
  obtain ⟨γP, hγP⟩ := hCP0.isPathConnected.joinedIn (0, 0) (by constructor <;> norm_num) (x.val.1 0, x.val.1 1) hx.2.2.1
  have hj1 : JoinedIn (Mtop ∩ liftOpen P0 Bbox) (toModelFour0 (mk4 (0, 0) (5 / 16, 5 / 16)))
      (toModelFour0 (mk4 (x.val.1 0, x.val.1 1) (5 / 16, 5 / 16))) :=
    ⟨⟨⟨fun t => toModelFour0 (mk4 (γP t) (5 / 16, 5 / 16)), continuous_toModelFour0.comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst.comp γP.continuous
        · exact continuous_snd.comp γP.continuous
        · exact continuous_const
        · exact continuous_const)⟩, congrArg (fun p => toModelFour0 (mk4 p (5 / 16, 5 / 16))) γP.source,
      congrArg (fun p => toModelFour0 (mk4 p (5 / 16, 5 / 16))) γP.target⟩, fun t => hBaseMem (γP t) (hγP t)⟩
  exact hj1.trans (join_Mtop_B (fun _ hy => hy) hx.1 hx.2).symm

/-! ## 2. Monotonicity-based joining for Stages A, B, C, D -/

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
      rcases x.property with h0 | h1 | ⟨hn, -, -⟩
      · linarith
      · linarith
      · exact hn (by rwa [mk4_eq_self] at h)
    apply hnot
    refine ⟨hu.1, hu.2.1, ?_, by
      have h3 : |(1 - u.val) * q.2 + u.val * q.2| < 1 / 4 := hu.2.2.2
      rwa [show (1 - u.val) * q.2 + u.val * q.2 = q.2 by ring] at h3⟩
    have hqu := hu.2.2.1; change |(1 - u.val) * q.1 + u.val * (s * (5 / 16))| < 1 / 4 at hqu
    have hsq : 0 < s * q.1 := hQs q hxL.2.2
    have hsu : s * ((1 - u.val) * q.1 + u.val * (s * (5 / 16))) = (1 - u.val) * (s * q.1) + u.val * (5 / 16) := by
      rcases hs with rfl | rfl <;> ring
    have hpos : 0 < s * ((1 - u.val) * q.1 + u.val * (s * (5 / 16))) := by
      rw [hsu]; exact convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) hsq (by norm_num)
    rw [hq1_abs _ hpos, hsu] at hqu
    rw [show mk4 p q 2 = q.1 from rfl, hq1_abs _ hsq]
    by_contra hge; push_neg at hge
    have : 1 / 4 ≤ (1 - u.val) * (s * q.1) + u.val * (5 / 16) := by nlinarith [u.property.1, u.property.2]
    linarith
  have hseg1_notCl : ∀ u : unitInterval, t = 0 → mk4 p ((1 - u.val) • q + u.val • (s * (5 / 16), q.2)) ∉ clU1 := by
    intro u ht0' hc
    have hnot : mk4 p q ∉ clU1 := fun h => by
      rcases hxW.2 with hp | hn
      · linarith
      · exact hn (by rwa [mk4_eq_self] at h)
    apply hnot
    refine ⟨hc.1, hc.2.1, ?_, by
      have h3 : |(1 - u.val) * q.2 + u.val * q.2| ≤ 1 / 4 := hc.2.2.2
      rwa [show (1 - u.val) * q.2 + u.val * q.2 = q.2 by ring] at h3⟩
    have hqu := hc.2.2.1; change |(1 - u.val) * q.1 + u.val * (s * (5 / 16))| ≤ 1 / 4 at hqu
    have hsq : 0 < s * q.1 := hQs q hxL.2.2
    have hsu : s * ((1 - u.val) * q.1 + u.val * (s * (5 / 16))) = (1 - u.val) * (s * q.1) + u.val * (5 / 16) := by
      rcases hs with rfl | rfl <;> ring
    have hpos : 0 < s * ((1 - u.val) * q.1 + u.val * (s * (5 / 16))) := by
      rw [hsu]; exact convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) hsq (by norm_num)
    rw [hq1_abs _ hpos, hsu] at hqu
    rw [show mk4 p q 2 = q.1 from rfl, hq1_abs _ hsq]
    by_contra hgt; push_neg at hgt
    have : 1 / 4 < (1 - u.val) * (s * q.1) + u.val * (5 / 16) :=
      convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) hgt (by norm_num)
    linarith
  have hm1 : ∀ u : unitInterval, (mk4 p ((1 - u.val) • q + u.val • (s * (5 / 16), q.2)), t) ∈ ModelFourSet := fun u =>
    if h : t = 0 then Or.inl h else Or.inr (Or.inr ⟨hseg1_notU u (lt_of_le_of_ne ht0 (Ne.symm h)), ht0, ht1.le⟩)
  have hj1 := seg_q (S := S) p q (s * (5 / 16), q.2) t hm1 fun u => by
    have hL : (⟨(mk4 p ((1 - u.val) • q + u.val • (s * (5 / 16), q.2)), t), hm1 u⟩ : ModelFour) ∈ liftOpen P Q :=
      ⟨ht1, hxL.2.1, hQc hxL.2.2 (hmidQ q hxL.2.2) (by linarith [u.property.2]) u.property.1 (by ring)⟩
    exact hS _ ⟨⟨hSub hL, if h : t = 0 then Or.inr (hseg1_notCl u h) else Or.inl (lt_of_le_of_ne ht0 (Ne.symm h))⟩, hL⟩
  have hm2 : ∀ u : unitInterval, (mk4 p ((1 - u.val) • (s * (5 / 16), q.2) + u.val • (s * (5 / 16), c3)), t) ∈ ModelFourSet := fun u =>
    Or.inr (Or.inr ⟨fun hu => by
      have h1 := hu.2.2.1; change |(1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16))| < 1 / 4 at h1
      rw [show (1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16)) = s * (5 / 16) by ring, h516] at h1; norm_num at h1,
      ht0, ht1.le⟩)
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

#print axioms modelFour_simplyConnected
#print axioms join_Wtop_x2
end Poincare4D.H3Y.Model
