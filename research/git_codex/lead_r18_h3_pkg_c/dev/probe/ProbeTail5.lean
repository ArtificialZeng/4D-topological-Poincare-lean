import H3YModelNegHelper
import H3YModelLift
import H3YChecksR5F
import Lean
-- === BEGIN H3YModelBMono ===
/-! # H3YModelBMono — Product lifting `liftOpen`, `modelFour_simplyConnected`, and `join_Wtop_x2` (MODEL) -/
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y.Model
open Poincare4D.H3Y
def contractible_halfAnnulus {s R : ℝ} (hs : s = 1 ∨ s = -1) (hR0 : 0 < R) (hR1 : R ≤ 1) :
    ContractibleSet (halfAnnulus s R) :=
  ⟨⟨halfBase s, halfBase_mem hs hR0 hR1⟩, halfHmap hs hR0 hR1, halfHmap_zero hs hR0 hR1, halfHmap_one hs hR0 hR1⟩
abbrev complexHalfAnnulus (s : ℝ) : Set ℂ := complexHalfAnnulusP r0 s
theorem isOpen_complexHalfAnnulus (s : ℝ) : IsOpen (complexHalfAnnulus s) := isOpen_complexHalfAnnulusP r0 s
def contractible_complexHalfAnnulus {s : ℝ} (hs : s = 1 ∨ s = -1) : ContractibleSet (complexHalfAnnulus s) :=
  ⟨⟨cHalfBaseP r0 s, cHalfBaseP_mem r0_pos hs⟩, cHalfHmapP r0_pos hs, cHalfHmapP_zero r0_pos hs, cHalfHmapP_one r0_pos hs⟩
def liftOpen (P Q : Set (ℝ × ℝ)) : Set ModelFour :=
  {p | p.val.2 < 1 ∧ (p.val.1 0, p.val.1 1) ∈ P ∧ (p.val.1 2, p.val.1 3) ∈ Q}
theorem isOpen_liftOpen {P Q : Set (ℝ × ℝ)} (hP : IsOpen P) (hQ : IsOpen Q) : IsOpen (liftOpen P Q) := by
  have hfst : Continuous (fun p : ModelFour => p.val.1) := continuous_fst.comp continuous_subtype_val
  exact (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const).inter
    ((hP.preimage (((continuous_apply 0).comp hfst).prodMk ((continuous_apply 1).comp hfst))).inter
     (hQ.preimage (((continuous_apply 2).comp hfst).prodMk ((continuous_apply 3).comp hfst))))
private def liftHval {P Q : Set (ℝ × ℝ)} (CP : ContractibleSet P) (q0 : ℝ × ℝ)
    (sp : unitInterval × liftOpen P Q) : Standard × ℝ :=
  if sp.1.val ≤ 1 / 2 then (sp.2.val.val.1, (1 - 2 * sp.1.val) * sp.2.val.val.2)
  else
    let u : unitInterval := clamp01 (2 * sp.1.val - 1)
    (mk4 (CP.H (u, ⟨(sp.2.val.val.1 0, sp.2.val.val.1 1), sp.2.property.2.1⟩)).val
      ((1 - u.val) • (sp.2.val.val.1 2, sp.2.val.val.1 3) + u.val • q0), 0)
theorem simplyConnected_liftOpen {P Q : Set (ℝ × ℝ)} (CP : ContractibleSet P)
    (hQ : Convex ℝ Q) {q0 : ℝ × ℝ} (hq0 : q0 ∈ Q) : SimplyConnectedSet (liftOpen P Q) := by
  let b : liftOpen P Q := ⟨toModelFour0 (mk4 CP.base.val q0), ⟨by norm_num [toModelFour0], CP.base.property, hq0⟩⟩
  have hmemM : ∀ sp : unitInterval × liftOpen P Q, liftHval CP q0 sp ∈ ModelFourSet := fun sp => by
    unfold liftHval; split_ifs with hs
    · rcases sp.2.val.property with h0 | h1 | ⟨hn, ha, hb⟩
      · exact Or.inl (by rw [h0]; ring)
      · linarith [sp.2.property.1]
      · exact Or.inr (Or.inr ⟨hn, by nlinarith [sp.1.property.1, hs], by nlinarith [sp.1.property.1, hs]⟩)
    · exact Or.inl rfl
  have hmem : ∀ sp : unitInterval × liftOpen P Q, (⟨liftHval CP q0 sp, hmemM sp⟩ : ModelFour) ∈ liftOpen P Q := fun sp => by
    change (liftHval CP q0 sp).2 < 1 ∧ ((liftHval CP q0 sp).1 0, (liftHval CP q0 sp).1 1) ∈ P ∧
      ((liftHval CP q0 sp).1 2, (liftHval CP q0 sp).1 3) ∈ Q
    unfold liftHval; split_ifs with hs
    · refine ⟨?_, sp.2.property.2.1, sp.2.property.2.2⟩
      have hnn : 0 ≤ sp.2.val.val.2 := by rcases sp.2.val.property with h | h | ⟨-, h, -⟩ <;> linarith
      nlinarith [sp.1.property.1, sp.2.property.1, hs]
    · let u := clamp01 (2 * sp.1.val - 1)
      exact ⟨by norm_num, (CP.H (u, _)).property, hQ sp.2.property.2.2 hq0 (by linarith [u.property.2]) u.property.1 (by ring)⟩
  have hcont : Continuous (fun sp : unitInterval × liftOpen P Q => (⟨liftHval CP q0 sp, hmemM sp⟩ : ModelFour)) := by
    have hfst : Continuous (fun sp : unitInterval × liftOpen P Q => sp.2.val.val.1) :=
      continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hc1 : Continuous (fun sp : unitInterval × liftOpen P Q => (sp.2.val.val.1, (1 - 2 * sp.1.val) * sp.2.val.val.2)) :=
      hfst.prodMk ((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
        (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
    have hu : Continuous (fun sp : unitInterval × liftOpen P Q => clamp01 (2 * sp.1.val - 1)) :=
      continuous_clamp01.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)
    have hp' : Continuous (fun sp : unitInterval × liftOpen P Q =>
        (CP.H (clamp01 (2 * sp.1.val - 1), ⟨(sp.2.val.val.1 0, sp.2.val.val.1 1), sp.2.property.2.1⟩)).val) :=
      continuous_subtype_val.comp (CP.H.continuous.comp (hu.prodMk
        ((((continuous_apply 0).comp hfst).prodMk ((continuous_apply 1).comp hfst)).subtype_mk _)))
    have hq' : Continuous (fun sp : unitInterval × liftOpen P Q =>
        (1 - (clamp01 (2 * sp.1.val - 1)).val) • (sp.2.val.val.1 2, sp.2.val.val.1 3) + (clamp01 (2 * sp.1.val - 1)).val • q0) :=
      ((continuous_const.sub (continuous_subtype_val.comp hu)).smul
        (((continuous_apply 2).comp hfst).prodMk ((continuous_apply 3).comp hfst))).add ((continuous_subtype_val.comp hu).smul continuous_const)
    have hc2 : Continuous (fun sp : unitInterval × liftOpen P Q =>
        (mk4 (CP.H (clamp01 (2 * sp.1.val - 1), ⟨(sp.2.val.val.1 0, sp.2.val.val.1 1), sp.2.property.2.1⟩)).val
          ((1 - (clamp01 (2 * sp.1.val - 1)).val) • (sp.2.val.val.1 2, sp.2.val.val.1 3) + (clamp01 (2 * sp.1.val - 1)).val • q0), (0 : ℝ))) :=
      (continuous_mk4 hp' hq').prodMk continuous_const
    refine (Continuous.if_le hc1 hc2 (continuous_subtype_val.comp continuous_fst) continuous_const ?_).subtype_mk hmemM
    intro sp hsp; have hsp' : sp.1.val = 1 / 2 := hsp
    have hu0 : clamp01 (2 * sp.1.val - 1) = 0 := clamp01_of_nonpos (by linarith)
    exact Prod.ext (by ext i; rw [hu0, CP.h0]; fin_cases i <;> simp [mk4]) (by simp [hsp'])
  refine simplyConnected_of_contractible b ⟨fun sp => ⟨⟨liftHval CP q0 sp, hmemM sp⟩, hmem sp⟩, hcont.subtype_mk hmem⟩
    (fun x => Subtype.ext (Subtype.ext (by
      have hle : ((0, x).1 : ℝ) ≤ 1 / 2 := by simp
      have hv : liftHval CP q0 (0, x) = ((0, x).2.val.val.1, (1 - 2 * ((0, x).1 : ℝ)) * (0, x).2.val.val.2) :=
        ite_eq_left_iff.mpr (fun h => absurd hle h)
      have h0v : ((0, x).1 : ℝ) = 0 := by simp
      refine hv.trans (Prod.ext rfl ?_); rw [h0v]; dsimp; ring)))
    (fun x => Subtype.ext (Subtype.ext (by
      have hn : ¬(((1, x).1 : ℝ) ≤ 1 / 2) := by simp; norm_num
      have hv : liftHval CP q0 (1, x) =
          (mk4 (CP.H (clamp01 (2 * ((1, x).1 : ℝ) - 1), ⟨((1, x).2.val.val.1 0, (1, x).2.val.val.1 1), (1, x).2.property.2.1⟩)).val
            ((1 - (clamp01 (2 * ((1, x).1 : ℝ) - 1)).val) • ((1, x).2.val.val.1 2, (1, x).2.val.val.1 3) +
              (clamp01 (2 * ((1, x).1 : ℝ) - 1)).val • q0), 0) := ite_eq_right_iff.mpr (fun h => absurd h hn)
      refine hv.trans ?_
      have hu1 : clamp01 (2 * ((1, x).1 : ℝ) - 1) = 1 := clamp01_of_ge_one (by simp; norm_num)
      rw [hu1, CP.h1]; exact Prod.ext (by ext i; fin_cases i <;> simp [b, toModelFour0, mk4]) rfl)))
theorem addLift_step {W P_lift : Set ModelFour} {P Q : Set (ℝ × ℝ)}
    (hWo : IsOpen W) (hWsc : SimplyConnectedSet W) (hTop : Wtop ⊆ W)
    (hPo : IsOpen P) (hQo : IsOpen Q) (CP : ContractibleSet P)
    (hQc : Convex ℝ Q) {c : ℝ × ℝ} (hcQ : c ∈ Q) (hcOut : 1 / 4 < |c.1| ∨ 1 / 4 < |c.2|)
    (hPlift : P_lift = liftOpen P Q) (hSub : liftOpen P Q ⊆ Kmodelᶜ)
    (hJoin : ∀ x ∈ W ∩ liftOpen P Q, JoinedIn (W ∩ liftOpen P Q) x (toModelFour0 (mk4 (x.val.1 0, x.val.1 1) c))) :
    SimplyConnectedSet (W ∪ P_lift) := by
  rw [hPlift]; refine simplyConnected_of_union hWo (isOpen_liftOpen hPo hQo) hWsc (simplyConnected_liftOpen CP hQc hcQ) ?_
  have hBaseMem : ∀ p ∈ P, toModelFour0 (mk4 p c) ∈ W ∩ liftOpen P Q := fun p hp =>
    ⟨hTop ⟨hSub ⟨by norm_num [toModelFour0], hp, hcQ⟩, Or.inr fun hcl => by
      dsimp [clU1, toModelFour0, mk4] at hcl; rcases hcOut with h1 | h2 <;> linarith [hcl.2.2.1, hcl.2.2.2]⟩,
     ⟨by norm_num [toModelFour0], hp, hcQ⟩⟩
  refine ⟨toModelFour0 (mk4 CP.base.val c), hBaseMem _ CP.base.property, fun x hx => ?_⟩
  obtain ⟨γP, hγP⟩ := CP.isPathConnected.joinedIn CP.base.val CP.base.property (x.val.1 0, x.val.1 1) hx.2.2.1
  have hj1 : JoinedIn (W ∩ liftOpen P Q) (toModelFour0 (mk4 CP.base.val c)) (toModelFour0 (mk4 (x.val.1 0, x.val.1 1) c)) :=
    ⟨⟨⟨fun t => toModelFour0 (mk4 (γP t) c), continuous_toModelFour0.comp (continuous_mk4 γP.continuous continuous_const)⟩,
      by change toModelFour0 (mk4 (γP 0) c) = _; rw [γP.source], by change toModelFour0 (mk4 (γP 1) c) = _; rw [γP.target]⟩,
     fun t => hBaseMem (γP t) (hγP t)⟩
  exact hj1.trans (hJoin x hx).symm
theorem seg_t {S : Set ModelFour} (x : Standard) (t0 t1 : ℝ)
    (hm : ∀ u : unitInterval, (x, (1 - u.val) * t0 + u.val * t1) ∈ ModelFourSet)
    (hS : ∀ u : unitInterval, (⟨(x, (1 - u.val) * t0 + u.val * t1), hm u⟩ : ModelFour) ∈ S) :
    JoinedIn S ⟨(x, t0), by simpa using hm 0⟩ ⟨(x, t1), by simpa using hm 1⟩ :=
  ⟨⟨⟨fun u => ⟨(x, (1 - u.val) * t0 + u.val * t1), hm u⟩,
     (continuous_const.prodMk (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
       (continuous_subtype_val.mul continuous_const))).subtype_mk hm⟩,
    Subtype.ext (Prod.ext rfl (by simp)), Subtype.ext (Prod.ext rfl (by simp))⟩, hS⟩
theorem seg_q {S : Set ModelFour} (p q0 q1 : ℝ × ℝ) (t : ℝ)
    (hm : ∀ u : unitInterval, (mk4 p ((1 - u.val) • q0 + u.val • q1), t) ∈ ModelFourSet)
    (hS : ∀ u : unitInterval, (⟨(mk4 p ((1 - u.val) • q0 + u.val • q1), t), hm u⟩ : ModelFour) ∈ S) :
    JoinedIn S ⟨(mk4 p q0, t), by simpa using hm 0⟩ ⟨(mk4 p q1, t), by simpa using hm 1⟩ :=
  have hcq : Continuous (fun u : unitInterval => (1 - u.val) • q0 + u.val • q1) :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add (continuous_subtype_val.smul continuous_const)
  ⟨⟨⟨fun u => ⟨(mk4 p ((1 - u.val) • q0 + u.val • q1), t), hm u⟩, ((continuous_mk4 continuous_const hcq).prodMk continuous_const).subtype_mk hm⟩,
    Subtype.ext (Prod.ext (by ext i; fin_cases i <;> simp [mk4]) rfl), Subtype.ext (Prod.ext (by ext i; fin_cases i <;> simp [mk4]) rfl)⟩, hS⟩
theorem join_Mtop_B {S : Set ModelFour} {P : Set (ℝ × ℝ)}
    (hS : ∀ y ∈ Mtop ∩ liftOpen P Bbox, y ∈ S) {x : ModelFour} (hxM : x ∈ Mtop) (hxL : x ∈ liftOpen P Bbox) :
    JoinedIn S x (toModelFour0 (mk4 (x.val.1 0, x.val.1 1) (5 / 16, 5 / 16))) := by
  set p := (x.val.1 0, x.val.1 1); set q := (x.val.1 2, x.val.1 3); set t := x.val.2
  have hxMem : (mk4 p q, t) ∈ ModelFourSet := by rw [mk4_eq_self]; exact x.property
  have hxEq : x = ⟨(mk4 p q, t), hxMem⟩ := Subtype.ext (Prod.ext (mk4_eq_self _).symm rfl)
  have ht0 : 0 ≤ t := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
  have ht1 : t < 1 := hxL.1
  have hnotU1 : t > 0 → mk4 p q ∉ U1 := fun htp hu => by
    rw [mk4_eq_self] at hu
    rcases x.property with h0 | h1 | ⟨hn, -, -⟩
    · linarith
    · linarith
    · exact hn hu
  have hcl_or : t = 0 → mk4 p q ∉ clU1 := fun ht0' hc => by
    rw [mk4_eq_self] at hc
    rcases hxM with hp | hn
    · linarith
    · exact hn hc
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
  have hcOut : mk4 p (5 / 16, 5 / 16) ∉ clU1 := fun h => by have h1 := h.2.2.1; change |(5 / 16 : ℝ)| ≤ 1 / 4 at h1; norm_num at h1
  rw [hxEq]
  by_cases hpOut : (t = 0 ∧ (5 / 4 < |p.1| ∨ 5 / 4 < |p.2|)) ∨ (0 < t ∧ (5 / 4 ≤ |p.1| ∨ 5 / 4 ≤ |p.2|))
  · refine (step_seg q (5 / 16, 5 / 16) hxL.2.2 hcB (fun _ _ hc => ?_) (fun _ _ hu => ?_)).trans (step_down _ hcB hcOut)
    · dsimp [clU1, mk4] at hc; rcases hpOut with ⟨-, h | h⟩ | ⟨hlt, -⟩ <;> linarith [hc.1, hc.2.1]
    · dsimp [U1, mk4] at hu; rcases hpOut with ⟨ht0', -⟩ | ⟨-, h | h⟩ <;> linarith [hu.1, hu.2.1]
  · have hqOut : (t = 0 ∧ (1 / 4 < |q.1| ∨ 1 / 4 < |q.2|)) ∨ (0 < t ∧ (1 / 4 ≤ |q.1| ∨ 1 / 4 ≤ |q.2|)) := by
      by_cases ht0' : t = 0
      · left; refine ⟨ht0', ?_⟩; by_contra h
        have h' : |q.1| ≤ 1 / 4 ∧ |q.2| ≤ 1 / 4 := ⟨not_lt.mp (not_or.mp h).1, not_lt.mp (not_or.mp h).2⟩
        have hp1 : |p.1| ≤ 5 / 4 := by by_contra h1; exact hpOut (Or.inl ⟨ht0', Or.inl (not_le.mp h1)⟩)
        have hp2 : |p.2| ≤ 5 / 4 := by by_contra h2; exact hpOut (Or.inl ⟨ht0', Or.inr (not_le.mp h2)⟩)
        exact hcl_or ht0' ⟨hp1, hp2, h'.1, h'.2⟩
      · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
        right; refine ⟨htp, ?_⟩; by_contra h
        have h' : |q.1| < 1 / 4 ∧ |q.2| < 1 / 4 := ⟨not_le.mp (not_or.mp h).1, not_le.mp (not_or.mp h).2⟩
        have hp1 : |p.1| < 5 / 4 := by by_contra h1; exact hpOut (Or.inr ⟨htp, Or.inl (not_lt.mp h1)⟩)
        have hp2 : |p.2| < 5 / 4 := by by_contra h2; exact hpOut (Or.inr ⟨htp, Or.inr (not_lt.mp h2)⟩)
        exact hnotU1 htp ⟨hp1, hp2, h'.1, h'.2⟩
    have hq1_case : (t = 0 ∧ 1 / 4 < |q.1|) ∨ (0 < t ∧ 1 / 4 ≤ |q.1|) →
        JoinedIn S ⟨(mk4 p q, t), hxMem⟩ (toModelFour0 (mk4 p (5 / 16, 5 / 16))) := fun hq1 => by
      have hm1 : (q.1, (5 / 16 : ℝ)) ∈ Bbox := ⟨hxL.2.2.1, by norm_num⟩
      have s1 := step_seg q (q.1, 5 / 16) hxL.2.2 hm1
        (fun u _ hc => by
          have heq1 : ((1 - u.val) • q + u.val • (q.1, (5 / 16 : ℝ))).1 = q.1 := by simp; ring
          rcases hq1 with ⟨-, h⟩ | ⟨hlt, -⟩
          · have hc1 := hc.2.2.1; change |((1 - u.val) • q + u.val • (q.1, (5 / 16 : ℝ))).1| ≤ 1 / 4 at hc1; rw [heq1] at hc1; linarith
          · linarith)
        (fun u _ hu => by
          have heq1 : ((1 - u.val) • q + u.val • (q.1, (5 / 16 : ℝ))).1 = q.1 := by simp; ring
          rcases hq1 with ⟨ht0', -⟩ | ⟨-, h⟩
          · linarith
          · have hu1 := hu.2.2.1; change |((1 - u.val) • q + u.val • (q.1, (5 / 16 : ℝ))).1| < 1 / 4 at hu1; rw [heq1] at hu1; linarith)
      have s2 := step_seg (q.1, 5 / 16) (5 / 16, 5 / 16) hm1 hcB
        (fun u _ hc => by
          have h2 : ((1 - u.val) • (q.1, (5 / 16 : ℝ)) + u.val • (5 / 16, 5 / 16)).2 = 5 / 16 := by simp; ring
          have hc2 := hc.2.2.2; change |((1 - u.val) • (q.1, (5 / 16 : ℝ)) + u.val • (5 / 16, 5 / 16)).2| ≤ 1 / 4 at hc2; rw [h2] at hc2; norm_num at hc2)
        (fun u _ hu => by
          have h2 : ((1 - u.val) • (q.1, (5 / 16 : ℝ)) + u.val • (5 / 16, 5 / 16)).2 = 5 / 16 := by simp; ring
          have hu2 := hu.2.2.2; change |((1 - u.val) • (q.1, (5 / 16 : ℝ)) + u.val • (5 / 16, 5 / 16)).2| < 1 / 4 at hu2; rw [h2] at hu2; norm_num at hu2)
      exact (s1.trans s2).trans (step_down _ hcB hcOut)
    have hq2_case : (t = 0 ∧ 1 / 4 < |q.2|) ∨ (0 < t ∧ 1 / 4 ≤ |q.2|) →
        JoinedIn S ⟨(mk4 p q, t), hxMem⟩ (toModelFour0 (mk4 p (5 / 16, 5 / 16))) := fun hq2 => by
      have hm1 : ((5 / 16 : ℝ), q.2) ∈ Bbox := ⟨by norm_num, hxL.2.2.2⟩
      have s1 := step_seg q (5 / 16, q.2) hxL.2.2 hm1
        (fun u _ hc => by
          have heq2 : ((1 - u.val) • q + u.val • ((5 / 16 : ℝ), q.2)).2 = q.2 := by simp; ring
          rcases hq2 with ⟨-, h⟩ | ⟨hlt, -⟩
          · have hc2 := hc.2.2.2; change |((1 - u.val) • q + u.val • ((5 / 16 : ℝ), q.2)).2| ≤ 1 / 4 at hc2; rw [heq2] at hc2; linarith
          · linarith)
        (fun u _ hu => by
          have heq2 : ((1 - u.val) • q + u.val • ((5 / 16 : ℝ), q.2)).2 = q.2 := by simp; ring
          rcases hq2 with ⟨ht0', -⟩ | ⟨-, h⟩
          · linarith
          · have hu2 := hu.2.2.2; change |((1 - u.val) • q + u.val • ((5 / 16 : ℝ), q.2)).2| < 1 / 4 at hu2; rw [heq2] at hu2; linarith)
      have s2 := step_seg (5 / 16, q.2) (5 / 16, 5 / 16) hm1 hcB
        (fun u _ hc => by
          have h1 : ((1 - u.val) • ((5 / 16 : ℝ), q.2) + u.val • (5 / 16, 5 / 16)).1 = 5 / 16 := by simp; ring
          have hc1 := hc.2.2.1; change |((1 - u.val) • ((5 / 16 : ℝ), q.2) + u.val • (5 / 16, 5 / 16)).1| ≤ 1 / 4 at hc1; rw [h1] at hc1; norm_num at hc1)
        (fun u _ hu => by
          have h1 : ((1 - u.val) • ((5 / 16 : ℝ), q.2) + u.val • (5 / 16, 5 / 16)).1 = 5 / 16 := by simp; ring
          have hu1 := hu.2.2.1; change |((1 - u.val) • ((5 / 16 : ℝ), q.2) + u.val • (5 / 16, 5 / 16)).1| < 1 / 4 at hu1; rw [h1] at hu1; norm_num at hu1)
      exact (s1.trans s2).trans (step_down _ hcB hcOut)
    rcases hqOut with ⟨ht0', h1 | h2⟩ | ⟨htp, h1 | h2⟩
    · exact hq1_case (Or.inl ⟨ht0', h1⟩)
    · exact hq2_case (Or.inl ⟨ht0', h2⟩)
    · exact hq1_case (Or.inr ⟨htp, h1⟩)
    · exact hq2_case (Or.inr ⟨htp, h2⟩)
theorem modelFour_simplyConnected : SimplyConnectedSet (univ : Set ModelFour) := by
  let P0 : Set (ℝ × ℝ) := {p | |p.1| < 2 ∧ |p.2| < 2}
  have hP0o : IsOpen P0 := (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hP0c : Convex ℝ P0 := fun x hx y hy a b ha hb hab =>
    ⟨calc |a * x.1 + b * y.1| ≤ a * |x.1| + b * |y.1| := by simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.1) (b * y.1)
      _ < 2 := convex_lt ha hb hab hx.1 hy.1,
     calc |a * x.2 + b * y.2| ≤ a * |x.2| + b * |y.2| := by simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.2) (b * y.2)
      _ < 2 := convex_lt ha hb hab hx.2 hy.2⟩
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
  rw [← hU]; refine simplyConnected_of_union isOpen_Mtop (isOpen_liftOpen hP0o isOpen_Bbox)
    Mtop_simplyConnected (simplyConnected_liftOpen hCP0 convex_Bbox (q0 := (0, 0)) (by constructor <;> norm_num)) ?_
  have hcB : ((5 / 16 : ℝ), (5 / 16 : ℝ)) ∈ Bbox := by constructor <;> norm_num
  have hBaseMem : ∀ p ∈ P0, toModelFour0 (mk4 p (5 / 16, 5 / 16)) ∈ Mtop ∩ liftOpen P0 Bbox := fun p hp =>
    ⟨Or.inr (fun h => by have h1 := h.2.2.1; change |(5 / 16 : ℝ)| ≤ 1 / 4 at h1; norm_num at h1), ⟨by norm_num [toModelFour0], hp, hcB⟩⟩
  refine ⟨toModelFour0 (mk4 (0, 0) (5 / 16, 5 / 16)), hBaseMem _ (by constructor <;> norm_num), fun x hx => ?_⟩
  obtain ⟨γP, hγP⟩ := hCP0.isPathConnected.joinedIn (0, 0) (by constructor <;> norm_num) (x.val.1 0, x.val.1 1) hx.2.2.1
  have hj1 : JoinedIn (Mtop ∩ liftOpen P0 Bbox) (toModelFour0 (mk4 (0, 0) (5 / 16, 5 / 16))) (toModelFour0 (mk4 (x.val.1 0, x.val.1 1) (5 / 16, 5 / 16))) :=
    ⟨⟨⟨fun t => toModelFour0 (mk4 (γP t) (5 / 16, 5 / 16)), continuous_toModelFour0.comp (continuous_mk4 γP.continuous continuous_const)⟩,
      by change toModelFour0 (mk4 (γP 0) _) = _; rw [γP.source], by change toModelFour0 (mk4 (γP 1) _) = _; rw [γP.target]⟩, fun t => hBaseMem (γP t) (hγP t)⟩
  exact hj1.trans (join_Mtop_B (fun _ hy => hy) hx.1 hx.2).symm
def modelM2Sphere : C(CompactTriadInterface.Sphere2, ModelFour) :=
  ⟨fun s => toModelFour0 ![10 + s.val 0, s.val 1, s.val 2, 0],
   continuous_toModelFour0.comp (continuous_pi fun i => by
     have hc (k : Fin 3) : Continuous (fun s : CompactTriadInterface.Sphere2 => s.val k) :=
       (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
     fin_cases i
     · exact continuous_const.add (hc 0)
     · exact hc 1
     · exact hc 2
     · exact continuous_const)⟩
theorem modelM2Sphere_closedEmbedding : IsClosedEmbedding modelM2Sphere := by
  have hcomp : IsCompact (univ : Set CompactTriadInterface.Sphere2) := by
    simpa [CompactTriadInterface.Sphere2] using isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap modelM2Sphere.continuous (fun s1 s2 h => ?_)
    (fun s hs => by have : CompactSpace CompactTriadInterface.Sphere2 := isCompact_univ_iff.mp hcomp; exact (hs.isCompact.image modelM2Sphere.continuous).isClosed)
  have hv := congrArg (fun p : ModelFour => p.val.1) h
  apply Subtype.ext; ext k; fin_cases k
  · have h0 := congrFun hv 0; change 10 + (s1 : EuclideanSpace ℝ (Fin 3)).ofLp 0 = 10 + (s2 : EuclideanSpace ℝ (Fin 3)).ofLp 0 at h0
    change (s1 : EuclideanSpace ℝ (Fin 3)).ofLp 0 = (s2 : EuclideanSpace ℝ (Fin 3)).ofLp 0; linarith
  · exact congrFun hv 1
  · exact congrFun hv 2
theorem modelM2Sphere_x0_ge_nine (s : CompactTriadInterface.Sphere2) : 9 ≤ (modelM2Sphere s).val.1 0 := by
  have hs := sphere2_sq s; change 9 ≤ 10 + s.val 0; nlinarith
end Poincare4D.H3Y.Model
-- === BEGIN H3YModelBStage ===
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
-- === BEGIN H3YModelBCompl ===
/-! # H3YModelBCompl — Monotonicity propagation & 25-set union `Wfinal_simplyConnected` (MODEL) -/
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y.Model
open Poincare4D.H3Y
theorem liftOpen_sub_Kcompl {P Q : Set (ℝ × ℝ)}
    (hP2 : ∀ p ∈ P, |p.1| < 2 ∧ |p.2| < 2) (hQ2 : ∀ q ∈ Q, |q.1| < 3 / 8 ∧ |q.2| < 3 / 8)
    (hD : ∀ p ∈ P, ∀ q ∈ Q, ¬(p.2 = 0 ∧ q.2 = 0))
    (hA : ∀ p ∈ P, ∀ q ∈ Q, ¬(p.1 ^ 2 + p.2 ^ 2 = 1 ∧ q.1 = 0))
    (hT : ∀ p ∈ P, ∀ q ∈ Q, ¬(mu (⟨p.1, p.2⟩ - c0) ≤ 1 / 2 ∧ |q.1| ≤ 1 / 8 ∧ |q.2| ≤ 1 / 8)) :
    liftOpen P Q ⊆ Kmodelᶜ := by
  intro x hx hk
  have hxU2 : x.val.1 ∈ U2 := ⟨(hP2 _ hx.2.1).1, (hP2 _ hx.2.1).2, (hQ2 _ hx.2.2).1, (hQ2 _ hx.2.2).2⟩
  rcases hk with (⟨s, hs⟩ | ⟨s, hs⟩) | ht
  · have hm := (mem_modelD_iff _).mp ((dStd_mem_U2_iff hxU2).mp ⟨s, congrArg (fun p : ModelFour => p.val.1) hs⟩)
    exact hD _ hx.2.1 _ hx.2.2 ⟨hm.1, hm.2⟩
  · have hm := (mem_modelA_iff _).mp ((aStd_mem_U2_iff hxU2).mp ⟨s, congrArg (fun p : ModelFour => p.val.1) hs⟩)
    exact hA _ hx.2.1 _ hx.2.2 ⟨hm.1, hm.2⟩
  · exact hT _ hx.2.1 _ hx.2.2 ⟨ht.2.1, ht.2.2.1, ht.2.2.2⟩
theorem BInv_Wtop : BInv Wtop := fun _ _ h hn => (hn h).elim
theorem BInv_union {W1 W2 : Set ModelFour} (h1 : BInv W1) (h2 : BInv W2) : BInv (W1 ∪ W2) :=
  fun p q h hn q' hq' => h.elim (fun ha => Or.inl (h1 p q ha hn q' hq')) (fun hb => Or.inr (h2 p q hb hn q' hq'))
theorem BInv_liftB (P : Set (ℝ × ℝ)) : BInv (liftOpen P Bbox) := fun _ _ h _ _ hq' => ⟨by norm_num [toModelFour0], h.2.1, hq'⟩
theorem X2Mono_Wtop (s : ℝ) : X2Mono Wtop s := fun _ _ h hn => (hn h).elim
theorem X2Mono_union {W1 W2 : Set ModelFour} {s : ℝ} (h1 : X2Mono W1 s) (h2 : X2Mono W2 s) : X2Mono (W1 ∪ W2) s :=
  fun p q h hn hsq u => h.elim (fun ha => Or.inl (h1 p q ha hn hsq u)) (fun hb => Or.inr (h2 p q hb hn hsq u))
theorem X2Mono_of_BInv {W : Set ModelFour} (hB : BInv W) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hQ : ∀ p q, toModelFour0 (mk4 p q) ∈ W → toModelFour0 (mk4 p q) ∉ Wtop → q ∈ Bbox) : X2Mono W s := by
  intro p q h hn _ u; have hqB := hQ p q h hn
  have h516 : |s * (5 / 16 : ℝ)| < 3 / 8 := by rcases hs with rfl | rfl <;> norm_num
  refine hB p q h hn _ ⟨?_, hqB.2⟩
  calc |(1 - u.val) * q.1 + u.val * (s * (5 / 16))|
      ≤ (1 - u.val) * |q.1| + u.val * |s * (5 / 16)| := by
        simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.property.2), abs_of_nonneg u.property.1] using abs_add_le ((1 - u.val) * q.1) (u.val * (s * (5 / 16)))
    _ < 3 / 8 := convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) hqB.1 h516
theorem X2Mono_Qx2 (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hs : s = 1 ∨ s = -1)
    (hlo : s = 1 → 0 ≤ lo ∧ lo < 5 / 16 ∧ hi = 3 / 8) (hhi : s = -1 → lo = -3 / 8 ∧ -5 / 16 < hi ∧ hi ≤ 0) :
    X2Mono (liftOpen P (Qx2 lo hi)) s := fun _ _ h _ _ u => by
  dsimp [liftOpen, toModelFour0, mk4, Qx2] at h ⊢; rcases hs with rfl | rfl
  · obtain ⟨_, hlt, rfl⟩ := hlo rfl
    exact ⟨by norm_num, h.2.1, convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.1 (by linarith),
      convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.1 (by norm_num), h.2.2.2.2⟩
  · obtain ⟨rfl, hlt, _⟩ := hhi rfl
    exact ⟨by norm_num, h.2.1, convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.1 (by norm_num),
      convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.1 (by linarith), h.2.2.2.2⟩
theorem X2Mono_Qx2_opp (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hopp : ∀ q ∈ Qx2 lo hi, s * q.1 ≤ 0) : X2Mono (liftOpen P (Qx2 lo hi)) s :=
  fun _ q h _ hsq _ => (not_lt.mpr (hopp q h.2.2) hsq).elim
theorem X2Mono_Qx3 (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hs : s = 1 ∨ s = -1) : X2Mono (liftOpen P (Qx3 lo hi)) s := fun _ q h _ _ u => by
  dsimp [liftOpen, toModelFour0, mk4, Qx3] at h ⊢
  have h516 : |s * (5 / 16 : ℝ)| < 3 / 8 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨by norm_num, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
  calc |(1 - u.val) * q.1 + u.val * (s * (5 / 16))|
      ≤ (1 - u.val) * |q.1| + u.val * |s * (5 / 16)| := by
        simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.property.2), abs_of_nonneg u.property.1] using abs_add_le ((1 - u.val) * q.1) (u.val * (s * (5 / 16)))
    _ < 3 / 8 := convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.1 h516
theorem X3Mono_Wtop (s : ℝ) : X3Mono Wtop s := fun _ _ h hn => (hn h).elim
theorem X3Mono_union {W1 W2 : Set ModelFour} {s : ℝ} (h1 : X3Mono W1 s) (h2 : X3Mono W2 s) : X3Mono (W1 ∪ W2) s :=
  fun p q h hn hsq u => h.elim (fun ha => Or.inl (h1 p q ha hn hsq u)) (fun hb => Or.inr (h2 p q hb hn hsq u))
theorem X3Mono_liftB (P : Set (ℝ × ℝ)) {s : ℝ} (hs : s = 1 ∨ s = -1) : X3Mono (liftOpen P Bbox) s := fun _ q h _ _ u => by
  dsimp [liftOpen, toModelFour0, mk4, Bbox] at h ⊢
  have h516 : |s * (5 / 16 : ℝ)| < 3 / 8 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨by norm_num, h.2.1, h.2.2.1, ?_⟩
  calc |(1 - u.val) * q.2 + u.val * (s * (5 / 16))|
      ≤ (1 - u.val) * |q.2| + u.val * |s * (5 / 16)| := by
        simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.property.2), abs_of_nonneg u.property.1] using abs_add_le ((1 - u.val) * q.2) (u.val * (s * (5 / 16)))
    _ < 3 / 8 := convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2 h516
theorem X3Mono_Qx2 (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hs : s = 1 ∨ s = -1) : X3Mono (liftOpen P (Qx2 lo hi)) s := fun _ q h _ _ u => by
  dsimp [liftOpen, toModelFour0, mk4, Qx2] at h ⊢
  have h516 : |s * (5 / 16 : ℝ)| < 3 / 8 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨by norm_num, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  calc |(1 - u.val) * q.2 + u.val * (s * (5 / 16))|
      ≤ (1 - u.val) * |q.2| + u.val * |s * (5 / 16)| := by
        simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.property.2), abs_of_nonneg u.property.1] using abs_add_le ((1 - u.val) * q.2) (u.val * (s * (5 / 16)))
    _ < 3 / 8 := convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.2 h516
theorem X3Mono_Qx3 (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hs : s = 1 ∨ s = -1)
    (hlo : s = 1 → 0 ≤ lo ∧ lo < 5 / 16 ∧ hi = 3 / 8) (hhi : s = -1 → lo = -3 / 8 ∧ -5 / 16 < hi ∧ hi ≤ 0) :
    X3Mono (liftOpen P (Qx3 lo hi)) s := fun _ _ h _ _ u => by
  dsimp [liftOpen, toModelFour0, mk4, Qx3] at h ⊢; rcases hs with rfl | rfl
  · obtain ⟨_, hlt, rfl⟩ := hlo rfl
    exact ⟨by norm_num, h.2.1, h.2.2.1, convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.1 (by linarith),
      convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.2 (by norm_num)⟩
  · obtain ⟨rfl, hlt, _⟩ := hhi rfl
    exact ⟨by norm_num, h.2.1, h.2.2.1, convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.1 (by norm_num),
      convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.2 (by linarith)⟩
theorem X3Mono_Qx3_opp (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hopp : ∀ q ∈ Qx3 lo hi, s * q.2 ≤ 0) : X3Mono (liftOpen P (Qx3 lo hi)) s :=
  fun _ q h _ hsq _ => (not_lt.mpr (hopp q h.2.2) hsq).elim
theorem X3Mono_Qquad (P : Set (ℝ × ℝ)) {s2 s3 s : ℝ} (hs : s = 1 ∨ s = -1) (hs3 : s3 = 1 ∨ s3 = -1) :
    X3Mono (liftOpen P (Qquad s2 s3)) s := fun _ q h _ hsq u => by
  dsimp [liftOpen, toModelFour0, mk4, Qquad] at h ⊢; rcases hs with rfl | rfl <;> rcases hs3 with rfl | rfl
  · have hp : 0 < (1 - u.val) * q.2 + u.val * (1 * (5 / 16)) :=
      convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) (by linarith [h.2.2.2.2.1]) (by norm_num)
    refine ⟨by norm_num, h.2.1, h.2.2.1, h.2.2.2.1, by linarith, ?_⟩
    rw [abs_of_pos hp]; exact convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) (abs_lt.mp h.2.2.2.2.2).2 (by norm_num)
  · linarith [h.2.2.2.2.1, hsq]
  · linarith [h.2.2.2.2.1, hsq]
  · have hn : (1 - u.val) * q.2 + u.val * (-1 * (5 / 16)) < 0 :=
      convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) (by linarith [h.2.2.2.2.1]) (by norm_num)
    refine ⟨by norm_num, h.2.1, h.2.2.1, h.2.2.2.1, by linarith, ?_⟩
    rw [abs_of_neg hn]
    linarith [convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) (abs_lt.mp h.2.2.2.2.2).1 (by norm_num : -(3 / 8 : ℝ) < -1 * (5 / 16))]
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
    change mu (psiFun ((if rot then mulIHomeo else Homeomorph.refl ℂ) z) - c0) = ‖z‖ / (2 * r0); rw [psiFun_mu, hnorm]
  have hmu_gt : 1 / 2 < mu (⟨(e z).1, (e z).2⟩ - c0) := by rw [hmu]; exact (lt_div_iff₀ (by positivity [r0_pos])).mpr (by linarith [hz.1])
  have hmu_lt : mu (⟨(e z).1, (e z).2⟩ - c0) < 1 := by rw [hmu]; exact (div_lt_one (by positivity [r0_pos])).mpr hz.2.1
  have hhd := (mu_lt_iff_halfDisk (⟨(e z).1, (e z).2⟩ - c0)).mp hmu_lt; rw [sub_add_cancel] at hhd; exact ⟨hhd.1, hhd.2, hmu_gt⟩
theorem mu_half_pair {a b : ℝ} (h : mu (⟨a, b⟩ - c0) ≤ 1 / 2) : 1 / 4 ≤ b ∧ a ^ 2 + b ^ 2 ≤ 9 / 16 := mu_le_half_bounds h
def WA : Set ModelFour := Wtop ∪ liftOpen P_ni Bbox ∪ liftOpen (halfAnnulus (-1) 1) Bbox ∪ liftOpen (halfAnnulus 1 1) Bbox ∪
  liftOpen (Pshad false 1) Bbox ∪ liftOpen (Pshad false (-1)) Bbox ∪ liftOpen (Pshad true 1) Bbox ∪ liftOpen (Pshad true (-1)) Bbox
def WB : Set ModelFour := WA ∪ liftOpen P_dp (Qx2 (1 / 8) (3 / 8)) ∪ liftOpen P_dp (Qx2 (-3 / 8) (-1 / 8)) ∪
  liftOpen P_dp (Qx3 (1 / 8) (3 / 8)) ∪ liftOpen P_dp (Qx3 (-3 / 8) (-1 / 8))
def WC : Set ModelFour := WB ∪ liftOpen (halfAnnulus 1 (3 / 4)) (Qx2 0 (3 / 8)) ∪ liftOpen (halfAnnulus 1 (3 / 4)) (Qx2 (-3 / 8) 0) ∪
  liftOpen (halfAnnulus (-1) (3 / 4)) (Qx2 0 (3 / 8)) ∪ liftOpen (halfAnnulus (-1) (3 / 4)) (Qx2 (-3 / 8) 0)
def WD : Set ModelFour := WC ∪ liftOpen P_ci (Qx3 0 (3 / 8)) ∪ liftOpen P_ci (Qx3 (-3 / 8) 0) ∪
  liftOpen P_cr (Qx3 0 (3 / 8)) ∪ liftOpen P_cr (Qx3 (-3 / 8) 0) ∪ liftOpen P_cl (Qx3 0 (3 / 8)) ∪ liftOpen P_cl (Qx3 (-3 / 8) 0)
def Wfinal : Set ModelFour := WD ∪ liftOpen P_ca (Qquad 1 1) ∪ liftOpen P_ca (Qquad (-1) 1) ∪
  liftOpen P_ca (Qquad 1 (-1)) ∪ liftOpen P_ca (Qquad (-1) (-1))
theorem hSubA1 : liftOpen P_ni Bbox ⊆ Kmodelᶜ := liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => h)
  (fun _ hp _ _ h => by linarith [hp.2.2.2.1, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2.2, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2.1, (mu_half_pair h.1).1])
theorem hSubA2 : liftOpen (halfAnnulus (-1) 1) Bbox ⊆ Kmodelᶜ := liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => h)
  (fun _ hp _ _ h => by linarith [hp.2.2.1, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.1, (mu_half_pair h.1).1])
theorem hSubA3 : liftOpen (halfAnnulus 1 1) Bbox ⊆ Kmodelᶜ := liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => h)
  (fun _ hp _ _ h => by linarith [hp.2.2.1, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2, (mu_half_pair h.1).2])
theorem hSubShad (rot : Bool) {s : ℝ} (hs : s = 1 ∨ s = -1) : liftOpen (Pshad rot s) Bbox ⊆ Kmodelᶜ :=
  have hp := (Pshad_props rot hs).2.2
  liftOpen_sub_Kcompl (fun p h => ⟨abs_lt.mpr ⟨by nlinarith [(hp p h).2.1], by nlinarith [(hp p h).2.1]⟩, abs_lt.mpr ⟨by nlinarith [(hp p h).2.1], by nlinarith [(hp p h).2.1]⟩⟩)
    (fun _ h => h) (fun p h _ _ hd => by linarith [(hp p h).1, hd.1]) (fun p h _ _ ha => by linarith [(hp p h).2.1, ha.1]) (fun p h _ _ ht => by linarith [(hp p h).2.2, ht.1])
theorem hSubB {Q : Set (ℝ × ℝ)} (hQ2 : ∀ q ∈ Q, |q.1| < 3 / 8 ∧ |q.2| < 3 / 8) (hQt : ∀ q ∈ Q, 1 / 8 < |q.1| ∨ 1 / 8 < |q.2|) : liftOpen P_dp Q ⊆ Kmodelᶜ :=
  liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) hQ2 (fun _ hp _ _ h => by linarith [hp.2.2.1, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2.2, h.1])
    (fun _ _ q hq h => by rcases hQt q hq with h1 | h2 <;> linarith [h.2.1, h.2.2])
theorem hSubC {s lo hi : ℝ} (hs : s = 1 ∨ s = -1) (hq : ∀ q ∈ Qx2 lo hi, |q.1| < 3 / 8 ∧ q.1 ≠ 0) : liftOpen (halfAnnulus s (3 / 4)) (Qx2 lo hi) ⊆ Kmodelᶜ :=
  liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun q h => ⟨(hq q h).1, h.2.2⟩) (fun _ hp _ _ h => by rcases hs with rfl | rfl <;> linarith [hp.2.2.1, h.1])
    (fun _ _ q h hA => (hq q h).2 hA.2) (fun _ hp _ _ ht => by have hb := (mu_half_pair ht.1).2; linarith [hp.2.2.2])
theorem hSubQ {s2 s3 : ℝ} (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) : liftOpen P_ca (Qquad s2 s3) ⊆ Kmodelᶜ :=
  liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨h.1, h.2.1⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩) (fun _ h => ⟨h.2.1, h.2.2.2⟩)
    (fun _ _ q h hd => by rcases h3 with rfl | rfl <;> linarith [h.2.2.1, hd.2]) (fun _ _ q h ha => by rcases h2 with rfl | rfl <;> linarith [h.1, ha.2])
    (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_half_pair ht.1).1])
private theorem WA_props : IsOpen WA ∧ SimplyConnectedSet WA ∧ Wtop ⊆ WA ∧ X2Mono WA 1 ∧ X2Mono WA (-1) ∧ X3Mono WA 1 ∧ X3Mono WA (-1) := by
  have h1s := step_B isOpen_Wtop Wtop_simplyConnected subset_rfl BInv_Wtop (openHD (-2) 0)
    (contractible_of_convex (convex_halfDisk (-2) 0) (by dsimp [P_ni]; norm_num : ((0 : ℝ), (-1 / 2 : ℝ)) ∈ P_ni)) hSubA1
  have h1o := isOpen_Wtop.union (isOpen_liftOpen (openHD (-2) 0) isOpen_Bbox); have h1b := BInv_union BInv_Wtop (BInv_liftB P_ni)
  have h2s := step_B h1o h1s subset_union_left h1b (isOpen_halfAnnulus (-1) 1) (contractible_halfAnnulus (Or.inr rfl) one_pos le_rfl) hSubA2
  have h2o := h1o.union (isOpen_liftOpen (isOpen_halfAnnulus (-1) 1) isOpen_Bbox); have h2b := BInv_union h1b (BInv_liftB (halfAnnulus (-1) 1))
  have h3s := step_B h2o h2s (subset_union_left.trans subset_union_left) h2b (isOpen_halfAnnulus 1 1) (contractible_halfAnnulus (Or.inl rfl) one_pos le_rfl) hSubA3
  have h3o := h2o.union (isOpen_liftOpen (isOpen_halfAnnulus 1 1) isOpen_Bbox); have h3b := BInv_union h2b (BInv_liftB (halfAnnulus 1 1))
  have h4s := step_B h3o h3s (fun _ h => Or.inl (Or.inl (Or.inl h))) h3b (Pshad_props false (Or.inl rfl)).1 (Pshad_props false (Or.inl rfl)).2.1.some (hSubShad false (Or.inl rfl))
  have h4o := h3o.union (isOpen_liftOpen (Pshad_props false (Or.inl rfl)).1 isOpen_Bbox); have h4b := BInv_union h3b (BInv_liftB (Pshad false 1))
  have h5s := step_B h4o h4s (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h)))) h4b (Pshad_props false (Or.inr rfl)).1 (Pshad_props false (Or.inr rfl)).2.1.some (hSubShad false (Or.inr rfl))
  have h5o := h4o.union (isOpen_liftOpen (Pshad_props false (Or.inr rfl)).1 isOpen_Bbox); have h5b := BInv_union h4b (BInv_liftB (Pshad false (-1)))
  have h6s := step_B h5o h5s (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))) h5b (Pshad_props true (Or.inl rfl)).1 (Pshad_props true (Or.inl rfl)).2.1.some (hSubShad true (Or.inl rfl))
  have h6o := h5o.union (isOpen_liftOpen (Pshad_props true (Or.inl rfl)).1 isOpen_Bbox); have h6b := BInv_union h5b (BInv_liftB (Pshad true 1))
  have h7s := step_B h6o h6s (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))) h6b (Pshad_props true (Or.inr rfl)).1 (Pshad_props true (Or.inr rfl)).2.1.some (hSubShad true (Or.inr rfl))
  have h7o := h6o.union (isOpen_liftOpen (Pshad_props true (Or.inr rfl)).1 isOpen_Bbox); have h7b := BInv_union h6b (BInv_liftB (Pshad true (-1)))
  have hinB : ∀ p q, toModelFour0 (mk4 p q) ∈ WA → toModelFour0 (mk4 p q) ∉ Wtop → q ∈ Bbox := by
    intro p q h hn; rcases h with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
    · exact (hn h0).elim
    · exact h1.2.2
    · exact h2.2.2
    · exact h3.2.2
    · exact h4.2.2
    · exact h5.2.2
    · exact h6.2.2
    · exact h7.2.2
  have hx3 : ∀ s, (s = 1 ∨ s = -1) → X3Mono WA s := fun s hs =>
    X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_Wtop s) (X3Mono_liftB P_ni hs))
      (X3Mono_liftB (halfAnnulus (-1) 1) hs)) (X3Mono_liftB (halfAnnulus 1 1) hs)) (X3Mono_liftB (Pshad false 1) hs))
      (X3Mono_liftB (Pshad false (-1)) hs)) (X3Mono_liftB (Pshad true 1) hs)) (X3Mono_liftB (Pshad true (-1)) hs)
  exact ⟨h7o, h7s, fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))),
    X2Mono_of_BInv h7b (Or.inl rfl) hinB, X2Mono_of_BInv h7b (Or.inr rfl) hinB, hx3 1 (Or.inl rfl), hx3 (-1) (Or.inr rfl)⟩
private theorem WC_props : IsOpen WC ∧ SimplyConnectedSet WC ∧ Wtop ⊆ WC ∧ X3Mono WC 1 ∧ X3Mono WC (-1) := by
  obtain ⟨hAo, hAsc, hAt, hAx2p, hAx2m, hAx3p, hAx3m⟩ := WA_props
  have hCP_dp := contractible_of_convex (convex_halfDisk 0 2) (by dsimp [P_dp]; norm_num : ((0 : ℝ), (1 / 2 : ℝ)) ∈ P_dp)
  have hB1s := step_x2 (Or.inl rfl) hAo hAsc hAt hAx2p (openHD 0 2) (openQx2 (1 / 8) (3 / 8)) hCP_dp (convQx2 (1 / 8) (3 / 8))
    (fun q h => by linarith [h.1]) (by dsimp [Qx2]; norm_num : ((1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 (1 / 8) (3 / 8)) (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubB (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, h.2.2⟩) (fun q h => Or.inl (by rw [abs_of_pos (by linarith [h.1])]; exact h.1)))
  have hB1o := hAo.union (isOpen_liftOpen (openHD 0 2) (openQx2 (1 / 8) (3 / 8)))
  have hB2s := step_x2 (Or.inr rfl) hB1o hB1s (hAt.trans subset_union_left)
    (X2Mono_union hAx2m (X2Mono_Qx2_opp P_dp (lo := 1 / 8) (hi := 3 / 8) (fun q h => by linarith [h.1])))
    (openHD 0 2) (openQx2 (-3 / 8) (-1 / 8)) hCP_dp (convQx2 (-3 / 8) (-1 / 8))
    (fun q h => by linarith [h.2.1]) (by dsimp [Qx2]; norm_num : ((-1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 (-3 / 8) (-1 / 8)) (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubB (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, h.2.2⟩) (fun q h => Or.inl (by rw [abs_of_neg (by linarith [h.2.1])]; linarith [h.2.1])))
  have hB2o := hB1o.union (isOpen_liftOpen (openHD 0 2) (openQx2 (-3 / 8) (-1 / 8)))
  have hB2x3p := X3Mono_union (X3Mono_union hAx3p (X3Mono_Qx2 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inl rfl))) (X3Mono_Qx2 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inl rfl))
  have hB2x3m := X3Mono_union (X3Mono_union hAx3m (X3Mono_Qx2 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inr rfl))) (X3Mono_Qx2 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inr rfl))
  have hB3s := step_x3 (Or.inl rfl) hB2o hB2s (hAt.trans (subset_union_left.trans subset_union_left)) hB2x3p (openHD 0 2) (openQx3 (1 / 8) (3 / 8)) hCP_dp (convQx3 (1 / 8) (3 / 8))
    (fun q h => by linarith [h.2.1]) (by dsimp [Qx3]; norm_num : ((0 : ℝ), (1 : ℝ) * (5 / 16)) ∈ Qx3 (1 / 8) (3 / 8)) (fun q h => ⟨h.1, by norm_num, by norm_num⟩)
    (hSubB (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩) (fun q h => Or.inr (by rw [abs_of_pos (by linarith [h.2.1])]; exact h.2.1)))
  have hB3o := hB2o.union (isOpen_liftOpen (openHD 0 2) (openQx3 (1 / 8) (3 / 8)))
  have hBs := step_x3 (Or.inr rfl) hB3o hB3s (hAt.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    (X3Mono_union hB2x3m (X3Mono_Qx3_opp P_dp (lo := 1 / 8) (hi := 3 / 8) (fun q h => by linarith [h.2.1])))
    (openHD 0 2) (openQx3 (-3 / 8) (-1 / 8)) hCP_dp (convQx3 (-3 / 8) (-1 / 8))
    (fun q h => by linarith [h.2.2]) (by dsimp [Qx3]; norm_num : ((0 : ℝ), (-1 : ℝ) * (5 / 16)) ∈ Qx3 (-3 / 8) (-1 / 8)) (fun q h => ⟨h.1, by norm_num, by norm_num⟩)
    (hSubB (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩) (fun q h => Or.inr (by rw [abs_of_neg (by linarith [h.2.2])]; linarith [h.2.2])))
  have hBo := hB3o.union (isOpen_liftOpen (openHD 0 2) (openQx3 (-3 / 8) (-1 / 8)))
  have hBt : Wtop ⊆ WB := hAt.trans (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h))))
  have hBx2p : X2Mono WB 1 := X2Mono_union (X2Mono_union (X2Mono_union (X2Mono_union hAx2p
    (X2Mono_Qx2 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inl rfl) (fun _ => ⟨by norm_num, by norm_num, rfl⟩) (fun h => by norm_num at h)))
    (X2Mono_Qx2_opp P_dp (lo := -3 / 8) (hi := -1 / 8) (fun q h => by linarith [h.2.1]))) (X2Mono_Qx3 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inl rfl))) (X2Mono_Qx3 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inl rfl))
  have hBx2m : X2Mono WB (-1) := X2Mono_union (X2Mono_union (X2Mono_union (X2Mono_union hAx2m
    (X2Mono_Qx2_opp P_dp (lo := 1 / 8) (hi := 3 / 8) (fun q h => by linarith [h.1])))
    (X2Mono_Qx2 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inr rfl) (fun h => by norm_num at h) (fun _ => ⟨rfl, by norm_num, by norm_num⟩))) (X2Mono_Qx3 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inr rfl))) (X2Mono_Qx3 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inr rfl))
  have hBx3p : X3Mono WB 1 := X3Mono_union (X3Mono_union hB2x3p
    (X3Mono_Qx3 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inl rfl) (fun _ => ⟨by norm_num, by norm_num, rfl⟩) (fun h => by norm_num at h))) (X3Mono_Qx3_opp P_dp (lo := -3 / 8) (hi := -1 / 8) (fun q h => by linarith [h.2.2]))
  have hBx3m : X3Mono WB (-1) := X3Mono_union (X3Mono_union hB2x3m (X3Mono_Qx3_opp P_dp (lo := 1 / 8) (hi := 3 / 8) (fun q h => by linarith [h.2.1])))
    (X3Mono_Qx3 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inr rfl) (fun h => by norm_num at h) (fun _ => ⟨rfl, by norm_num, by norm_num⟩))
  have hCP_ap := contractible_halfAnnulus (Or.inl rfl) (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
  have hCP_am := contractible_halfAnnulus (Or.inr rfl) (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
  have hC1s := step_x2 (Or.inl rfl) hBo hBs hBt hBx2p (isOpen_halfAnnulus 1 (3 / 4)) (openQx2 0 (3 / 8)) hCP_ap (convQx2 0 (3 / 8))
    (fun q h => by linarith [h.1]) (by dsimp [Qx2]; norm_num : ((1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 0 (3 / 8)) (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubC (lo := 0) (hi := 3 / 8) (Or.inl rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, by linarith [h.1]⟩))
  have hC1o := hBo.union (isOpen_liftOpen (isOpen_halfAnnulus 1 (3 / 4)) (openQx2 0 (3 / 8)))
  have hC2s := step_x2 (Or.inr rfl) hC1o hC1s (hBt.trans subset_union_left)
    (X2Mono_union hBx2m (X2Mono_Qx2_opp (halfAnnulus 1 (3 / 4)) (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.1])))
    (isOpen_halfAnnulus 1 (3 / 4)) (openQx2 (-3 / 8) 0) hCP_ap (convQx2 (-3 / 8) 0)
    (fun q h => by linarith [h.2.1]) (by dsimp [Qx2]; norm_num : ((-1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 (-3 / 8) 0) (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubC (lo := -3 / 8) (hi := 0) (Or.inl rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, by linarith [h.2.1]⟩))
  have hC2o := hC1o.union (isOpen_liftOpen (isOpen_halfAnnulus 1 (3 / 4)) (openQx2 (-3 / 8) 0))
  have hC3s := step_x2 (Or.inl rfl) hC2o hC2s (hBt.trans (subset_union_left.trans subset_union_left))
    (X2Mono_union (X2Mono_union hBx2p (X2Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := 0) (hi := 3 / 8) (Or.inl rfl) (fun _ => ⟨le_rfl, by norm_num, rfl⟩) (fun h => by norm_num at h)))
      (X2Mono_Qx2_opp (halfAnnulus 1 (3 / 4)) (lo := -3 / 8) (hi := 0) (fun q h => by linarith [h.2.1])))
    (isOpen_halfAnnulus (-1) (3 / 4)) (openQx2 0 (3 / 8)) hCP_am (convQx2 0 (3 / 8))
    (fun q h => by linarith [h.1]) (by dsimp [Qx2]; norm_num : ((1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 0 (3 / 8)) (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubC (lo := 0) (hi := 3 / 8) (Or.inr rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, by linarith [h.1]⟩))
  have hC3o := hC2o.union (isOpen_liftOpen (isOpen_halfAnnulus (-1) (3 / 4)) (openQx2 0 (3 / 8)))
  have hCs := step_x2 (Or.inr rfl) hC3o hC3s (hBt.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    (X2Mono_union (X2Mono_union (X2Mono_union hBx2m (X2Mono_Qx2_opp (halfAnnulus 1 (3 / 4)) (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.1])))
      (X2Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := -3 / 8) (hi := 0) (Or.inr rfl) (fun h => by norm_num at h) (fun _ => ⟨rfl, by norm_num, le_rfl⟩)))
      (X2Mono_Qx2_opp (halfAnnulus (-1) (3 / 4)) (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.1])))
    (isOpen_halfAnnulus (-1) (3 / 4)) (openQx2 (-3 / 8) 0) hCP_am (convQx2 (-3 / 8) 0)
    (fun q h => by linarith [h.2.1]) (by dsimp [Qx2]; norm_num : ((-1 : ℝ) * (5 / 16), (0 : ℝ)) ∈ Qx2 (-3 / 8) 0) (fun q h => ⟨by norm_num, by norm_num, h.2.2⟩)
    (hSubC (lo := -3 / 8) (hi := 0) (Or.inr rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, by linarith [h.2.1]⟩))
  exact ⟨hC3o.union (isOpen_liftOpen (isOpen_halfAnnulus (-1) (3 / 4)) (openQx2 (-3 / 8) 0)), hCs, hBt.trans (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h)))),
    X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union hBx3p (X3Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := 0) (hi := 3 / 8) (Or.inl rfl))) (X3Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := -3 / 8) (hi := 0) (Or.inl rfl)))
      (X3Mono_Qx2 (halfAnnulus (-1) (3 / 4)) (lo := 0) (hi := 3 / 8) (Or.inl rfl))) (X3Mono_Qx2 (halfAnnulus (-1) (3 / 4)) (lo := -3 / 8) (hi := 0) (Or.inl rfl)),
    X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union hBx3m (X3Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := 0) (hi := 3 / 8) (Or.inr rfl))) (X3Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := -3 / 8) (hi := 0) (Or.inr rfl)))
      (X3Mono_Qx2 (halfAnnulus (-1) (3 / 4)) (lo := 0) (hi := 3 / 8) (Or.inr rfl))) (X3Mono_Qx2 (halfAnnulus (-1) (3 / 4)) (lo := -3 / 8) (hi := 0) (Or.inr rfl))⟩
theorem Wfinal_simplyConnected : SimplyConnectedSet Wfinal := by
  obtain ⟨hCo, hCsc, hCt, hCx3p, hCx3m⟩ := WC_props
  have addD3p (W : Set ModelFour) (hWo : IsOpen W) (hWsc : SimplyConnectedSet W) (hWt : Wtop ⊆ W)
      (hM3p : X3Mono W 1) (hM3m : X3Mono W (-1)) (P : Set (ℝ × ℝ)) (hPo : IsOpen P) (CP : ContractibleSet P)
      (hP2 : ∀ p ∈ P, |p.1| < 2 ∧ |p.2| < 2 ∧ p.2 < 1 / 4) (hA : ∀ p ∈ P, p.1 ^ 2 + p.2 ^ 2 ≠ 1) :
      IsOpen (W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0)) ∧ SimplyConnectedSet (W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0)) ∧
      Wtop ⊆ W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0) ∧
      X3Mono (W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0)) 1 ∧ X3Mono (W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0)) (-1) := by
    have hsp := liftOpen_sub_Kcompl (P := P) (Q := Qx3 0 (3 / 8)) (fun p h => ⟨(hP2 p h).1, (hP2 p h).2.1⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.1, hd.2]) (fun p hp _ _ ha => hA p hp ha.1) (fun p hp _ _ ht => by linarith [(hP2 p hp).2.2, (mu_half_pair ht.1).1])
    have hsm := liftOpen_sub_Kcompl (P := P) (Q := Qx3 (-3 / 8) 0) (fun p h => ⟨(hP2 p h).1, (hP2 p h).2.1⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.2, hd.2]) (fun p hp _ _ ha => hA p hp ha.1) (fun p hp _ _ ht => by linarith [(hP2 p hp).2.2, (mu_half_pair ht.1).1])
    have h1 := step_x3 (Or.inl rfl) hWo hWsc hWt hM3p hPo (openQx3 0 (3 / 8)) CP (convQx3 0 (3 / 8))
      (fun q h => by linarith [h.2.1]) (by dsimp [Qx3]; norm_num : ((0 : ℝ), (1 : ℝ) * (5 / 16)) ∈ Qx3 0 (3 / 8)) (fun q h => ⟨h.1, by norm_num, by norm_num⟩) hsp
    have h1o := hWo.union (isOpen_liftOpen hPo (openQx3 0 (3 / 8)))
    have h2 := step_x3 (Or.inr rfl) h1o h1 (hWt.trans subset_union_left)
      (X3Mono_union hM3m (X3Mono_Qx3_opp P (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.2.1]))) hPo (openQx3 (-3 / 8) 0) CP (convQx3 (-3 / 8) 0)
      (fun q h => by linarith [h.2.2]) (by dsimp [Qx3]; norm_num : ((0 : ℝ), (-1 : ℝ) * (5 / 16)) ∈ Qx3 (-3 / 8) 0) (fun q h => ⟨h.1, by norm_num, by norm_num⟩) hsm
    exact ⟨h1o.union (isOpen_liftOpen hPo (openQx3 (-3 / 8) 0)), h2, hWt.trans (subset_union_left.trans subset_union_left),
      X3Mono_union (X3Mono_union hM3p (X3Mono_Qx3 P (lo := 0) (hi := 3 / 8) (Or.inl rfl) (fun _ => ⟨le_rfl, by norm_num, rfl⟩) (fun h => by norm_num at h))) (X3Mono_Qx3_opp P (lo := -3 / 8) (hi := 0) (fun q h => by linarith [h.2.2])),
      X3Mono_union (X3Mono_union hM3m (X3Mono_Qx3_opp P (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.2.1]))) (X3Mono_Qx3 P (lo := -3 / 8) (hi := 0) (Or.inr rfl) (fun h => by norm_num at h) (fun _ => ⟨rfl, by norm_num, le_rfl⟩))⟩
  obtain ⟨hD1o, hD1sc, hD1t, hD1p, hD1m⟩ := addD3p WC hCo hCsc hCt hCx3p hCx3m P_ci (openHD (-2) (1 / 4))
    (contractible_of_convex (convex_halfDisk (-2) (1 / 4)) (by dsimp [P_ci]; norm_num : ((0 : ℝ), (0 : ℝ)) ∈ P_ci)) (fun _ h => ⟨h.1, h.2.1, h.2.2.2.1⟩) (fun _ h => ne_of_lt h.2.2.2.2)
  obtain ⟨hD2o, hD2sc, hD2t, hD2p, hD2m⟩ := addD3p _ hD1o hD1sc hD1t hD1p hD1m P_cr (openRect 1 2 (-2) (1 / 4))
    (contractible_of_convex (convex_Ioo_prod (a1 := 1) (b1 := 2) (a2 := -2) (b2 := 1 / 4)) (by dsimp [P_cr]; norm_num : ((3 / 2 : ℝ), (0 : ℝ)) ∈ P_cr))
    (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩, h.2.2.2⟩) (fun _ h => ne_of_gt (by nlinarith [h.1]))
  obtain ⟨hD3o, hD3sc, hD3t, hD3p, hD3m⟩ := addD3p _ hD2o hD2sc hD2t hD2p hD2m P_cl (openRect (-2) (-1) (-2) (1 / 4))
    (contractible_of_convex (convex_Ioo_prod (a1 := -2) (b1 := -1) (a2 := -2) (b2 := 1 / 4)) (by dsimp [P_cl]; norm_num : ((-3 / 2 : ℝ), (0 : ℝ)) ∈ P_cl))
    (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩, h.2.2.2⟩) (fun _ h => ne_of_gt (by nlinarith [h.2.1]))
  have hCP_ca := contractible_of_convex (convex_Ioo_prod (a1 := -2) (b1 := 2) (a2 := -2) (b2 := 1 / 4)) (by dsimp [P_ca]; norm_num : ((0 : ℝ), (0 : ℝ)) ∈ P_ca)
  have hQ1 := step_x3 (Or.inl rfl) hD3o hD3sc hD3t hD3p (openRect (-2) 2 (-2) (1 / 4)) (openQq 1 1) hCP_ca
    (convQq (Or.inl rfl) (Or.inl rfl)) (fun _ h => h.2.2.1) (by dsimp [Qquad]; norm_num : ((5 / 16 : ℝ), (1 : ℝ) * (5 / 16)) ∈ Qquad 1 1) (fun q h => ⟨h.1, h.2.1, by norm_num, by norm_num⟩) (hSubQ (Or.inl rfl) (Or.inl rfl))
  have hQ1o := hD3o.union (isOpen_liftOpen (openRect (-2) 2 (-2) (1 / 4)) (openQq 1 1))
  have hQ2 := step_x3 (Or.inl rfl) hQ1o hQ1 (hD3t.trans subset_union_left) (X3Mono_union hD3p (X3Mono_Qquad P_ca (s2 := 1) (s3 := 1) (Or.inl rfl) (Or.inl rfl)))
    (openRect (-2) 2 (-2) (1 / 4)) (openQq (-1) 1) hCP_ca (convQq (Or.inr rfl) (Or.inl rfl)) (fun _ h => h.2.2.1)
    (by dsimp [Qquad]; norm_num : ((-5 / 16 : ℝ), (1 : ℝ) * (5 / 16)) ∈ Qquad (-1) 1) (fun q h => ⟨h.1, h.2.1, by norm_num, by norm_num⟩) (hSubQ (Or.inr rfl) (Or.inl rfl))
  have hQ2o := hQ1o.union (isOpen_liftOpen (openRect (-2) 2 (-2) (1 / 4)) (openQq (-1) 1))
  have hQ3 := step_x3 (Or.inr rfl) hQ2o hQ2 (hD3t.trans (subset_union_left.trans subset_union_left))
    (X3Mono_union (X3Mono_union hD3m (X3Mono_Qquad P_ca (s2 := 1) (s3 := 1) (Or.inr rfl) (Or.inl rfl))) (X3Mono_Qquad P_ca (s2 := -1) (s3 := 1) (Or.inr rfl) (Or.inl rfl)))
    (openRect (-2) 2 (-2) (1 / 4)) (openQq 1 (-1)) hCP_ca (convQq (Or.inl rfl) (Or.inr rfl)) (fun _ h => h.2.2.1)
    (by dsimp [Qquad]; norm_num : ((5 / 16 : ℝ), (-1 : ℝ) * (5 / 16)) ∈ Qquad 1 (-1)) (fun q h => ⟨h.1, h.2.1, by norm_num, by norm_num⟩) (hSubQ (Or.inl rfl) (Or.inr rfl))
  have hQ3o := hQ2o.union (isOpen_liftOpen (openRect (-2) 2 (-2) (1 / 4)) (openQq 1 (-1)))
  exact step_x3 (Or.inr rfl) hQ3o hQ3 (hD3t.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    (X3Mono_union (X3Mono_union (X3Mono_union hD3m (X3Mono_Qquad P_ca (s2 := 1) (s3 := 1) (Or.inr rfl) (Or.inl rfl)))
      (X3Mono_Qquad P_ca (s2 := -1) (s3 := 1) (Or.inr rfl) (Or.inl rfl))) (X3Mono_Qquad P_ca (s2 := 1) (s3 := -1) (Or.inr rfl) (Or.inr rfl)))
    (openRect (-2) 2 (-2) (1 / 4)) (openQq (-1) (-1)) hCP_ca (convQq (Or.inr rfl) (Or.inr rfl)) (fun _ h => h.2.2.1)
    (by dsimp [Qquad]; norm_num : ((-5 / 16 : ℝ), (-1 : ℝ) * (5 / 16)) ∈ Qquad (-1) (-1)) (fun q h => ⟨h.1, h.2.1, by norm_num, by norm_num⟩) (hSubQ (Or.inr rfl) (Or.inr rfl))
end Poincare4D.H3Y.Model
-- === BEGIN H3YModelMiddleR5F ===
/-! # H3YModelMiddleR5F — `Wfinal = Kmodelᶜ`, `modelB_negligible`, framing lift & `bActiveModelSceneR5F` (MODEL) -/
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y.Model
open Poincare4D.H3Y
open Poincare4D.Section10Skeleton (Pi1Negligible)
open Poincare4D.CompactTriadInterface (Sphere2)
open Poincare4D.CoreCassonTarget (OpenAttachingRegion)
private theorem WA_sub_Kcompl : WA ⊆ Kmodelᶜ := by
  intro x hx; unfold WA at hx; rcases hx with ((((((hx | hx) | hx) | hx) | hx) | hx) | hx) | hx
  · exact hx.1
  · exact hSubA1 hx
  · exact hSubA2 hx
  · exact hSubA3 hx
  · exact hSubShad false (Or.inl rfl) hx
  · exact hSubShad false (Or.inr rfl) hx
  · exact hSubShad true (Or.inl rfl) hx
  · exact hSubShad true (Or.inr rfl) hx
private theorem WB_sub_Kcompl : WB ⊆ Kmodelᶜ := by
  intro x hx; unfold WB at hx; rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact WA_sub_Kcompl hx
  · exact hSubB (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, h.2.2⟩) (fun q h => Or.inl (by rw [abs_of_pos (by linarith [h.1])]; exact h.1)) hx
  · exact hSubB (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, h.2.2⟩) (fun q h => Or.inl (by rw [abs_of_neg (by linarith [h.2.1])]; linarith [h.2.1])) hx
  · exact hSubB (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩) (fun q h => Or.inr (by rw [abs_of_pos (by linarith [h.2.1])]; exact h.2.1)) hx
  · exact hSubB (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩) (fun q h => Or.inr (by rw [abs_of_neg (by linarith [h.2.2])]; linarith [h.2.2])) hx
private theorem WC_sub_Kcompl : WC ⊆ Kmodelᶜ := by
  intro x hx; unfold WC at hx; rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact WB_sub_Kcompl hx
  · exact hSubC (lo := 0) (hi := 3 / 8) (Or.inl rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, by linarith [h.1]⟩) hx
  · exact hSubC (lo := -3 / 8) (hi := 0) (Or.inl rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, by linarith [h.2.1]⟩) hx
  · exact hSubC (lo := 0) (hi := 3 / 8) (Or.inr rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, by linarith [h.1]⟩) hx
  · exact hSubC (lo := -3 / 8) (hi := 0) (Or.inr rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, by linarith [h.2.1]⟩) hx
private theorem WD_sub_Kcompl : WD ⊆ Kmodelᶜ := by
  intro x hx; unfold WD at hx; rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx) | hx
  · exact WC_sub_Kcompl hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩) (fun _ _ q h hd => by linarith [h.2.1, hd.2]) (fun _ hp _ _ ha => by linarith [hp.2.2.2.2, ha.1]) (fun _ hp _ _ ht => by linarith [hp.2.2.2.1, (mu_half_pair ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩) (fun _ _ q h hd => by linarith [h.2.2, hd.2]) (fun _ hp _ _ ha => by linarith [hp.2.2.2.2, ha.1]) (fun _ hp _ _ ht => by linarith [hp.2.2.2.1, (mu_half_pair ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩) (fun _ _ q h hd => by linarith [h.2.1, hd.2]) (fun _ hp _ _ ha => by nlinarith [hp.1, ha.1]) (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_half_pair ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩) (fun _ _ q h hd => by linarith [h.2.2, hd.2]) (fun _ hp _ _ ha => by nlinarith [hp.1, ha.1]) (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_half_pair ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩) (fun _ _ q h hd => by linarith [h.2.1, hd.2]) (fun _ hp _ _ ha => by nlinarith [hp.2.1, ha.1]) (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_half_pair ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩) (fun _ _ q h hd => by linarith [h.2.2, hd.2]) (fun _ hp _ _ ha => by nlinarith [hp.2.1, ha.1]) (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_half_pair ht.1).1]) hx
theorem Wfinal_eq_Kcompl : Wfinal = Kmodelᶜ := by
  ext x; constructor
  · intro hx; unfold Wfinal at hx; rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact WD_sub_Kcompl hx
    · exact hSubQ (Or.inl rfl) (Or.inl rfl) hx
    · exact hSubQ (Or.inr rfl) (Or.inl rfl) hx
    · exact hSubQ (Or.inl rfl) (Or.inr rfl) hx
    · exact hSubQ (Or.inr rfl) (Or.inr rfl) hx
  · intro hxK
    have inWD : ∀ y ∈ WD, y ∈ Wfinal := fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h)))
    have inWC : ∀ y ∈ WC, y ∈ Wfinal := fun _ h => inWD _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
    have inWB : ∀ y ∈ WB, y ∈ Wfinal := fun _ h => inWC _ (Or.inl (Or.inl (Or.inl (Or.inl h))))
    have inWA : ∀ y ∈ WA, y ∈ Wfinal := fun _ h => inWB _ (Or.inl (Or.inl (Or.inl (Or.inl h))))
    by_cases hm : x ∈ Mtop
    · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hxK, hm⟩)))))))
    · have ht0 : x.val.2 = 0 := by
        have hnn : 0 ≤ x.val.2 := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
        by_contra hne; exact hm (Or.inl (lt_of_le_of_ne hnn (Ne.symm hne)))
      have hcl : x.val.1 ∈ clU1 := by by_contra hn; exact hm (Or.inr hn)
      have hU2 : x.val.1 ∈ U2 := ⟨by linarith [hcl.1], by linarith [hcl.2.1], by linarith [hcl.2.2.1], by linarith [hcl.2.2.2]⟩
      have hB : (x.val.1 2, x.val.1 3) ∈ Bbox := ⟨hU2.2.2.1, hU2.2.2.2⟩
      have hnotD : ¬(x.val.1 1 = 0 ∧ x.val.1 3 = 0) := fun hd => hxK (Or.inl (Or.inl (by
        obtain ⟨s, hs⟩ := (dStd_mem_U2_iff hU2).mpr ((mem_modelD_iff _).mpr ⟨hd.1, hd.2⟩); exact ⟨s, Subtype.ext (Prod.ext hs ht0.symm)⟩)))
      have hnotA : ¬(x.val.1 0 ^ 2 + x.val.1 1 ^ 2 = 1 ∧ x.val.1 2 = 0) := fun ha => hxK (Or.inl (Or.inr (by
        obtain ⟨s, hs⟩ := (aStd_mem_U2_iff hU2).mpr ((mem_modelA_iff _).mpr ⟨ha.1, ha.2⟩); exact ⟨s, Subtype.ext (Prod.ext hs ht0.symm)⟩)))
      have hnotT : ¬(mu (⟨x.val.1 0, x.val.1 1⟩ - c0) ≤ 1 / 2 ∧ |x.val.1 2| ≤ 1 / 8 ∧ |x.val.1 3| ≤ 1 / 8) := fun ht => hxK (Or.inr ⟨ht0, ht.1, ht.2.1, ht.2.2⟩)
      rcases lt_trichotomy (x.val.1 1) 0 with h1n | h1z | h1p
      · rcases lt_trichotomy (x.val.1 0 ^ 2 + x.val.1 1 ^ 2) 1 with hrn | hrz | hrp
        · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, (abs_lt.mp hU2.2.1).1, h1n, hrn⟩, hB⟩)))))))
        · rcases lt_or_gt_of_ne (fun h => hnotA ⟨hrz, h⟩ : x.val.1 2 ≠ 0) with h2n | h2p
          · exact inWC x (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, ⟨by linarith [(abs_lt.mp hU2.2.2.1).1], h2n, hU2.2.2.2⟩⟩)
          · exact inWC x (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, ⟨h2p, (abs_lt.mp hU2.2.2.1).2, hU2.2.2.2⟩⟩))
        · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, hB⟩))))))
      · have hx3ne : x.val.1 3 ≠ 0 := fun h => hnotD ⟨h1z, h⟩
        rcases lt_trichotomy (x.val.1 0 ^ 2 + x.val.1 1 ^ 2) 1 with hrn | hrz | hrp
        · rcases lt_or_gt_of_ne hx3ne with h3n | h3p
          · exact inWD x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith, hrn⟩, ⟨hU2.2.2.1, by linarith [(abs_lt.mp hU2.2.2.2).1], h3n⟩⟩)))))
          · exact inWD x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith, hrn⟩, ⟨hU2.2.2.1, h3p, (abs_lt.mp hU2.2.2.2).2⟩⟩))))))
        · have hx2ne : x.val.1 2 ≠ 0 := fun h => hnotA ⟨hrz, h⟩
          have hca : (x.val.1 0, x.val.1 1) ∈ P_ca := ⟨(abs_lt.mp hU2.1).1, (abs_lt.mp hU2.1).2, by linarith, by linarith⟩
          rcases lt_or_gt_of_ne hx2ne with h2n | h2p <;> rcases lt_or_gt_of_ne hx3ne with h3n | h3p
          · exact Or.inr ⟨by linarith, hca, ⟨by linarith, hU2.2.2.1, by linarith, hU2.2.2.2⟩⟩
          · exact Or.inl (Or.inl (Or.inr ⟨by linarith, hca, ⟨by linarith, hU2.2.2.1, by linarith, hU2.2.2.2⟩⟩))
          · exact Or.inl (Or.inr ⟨by linarith, hca, ⟨by linarith, hU2.2.2.1, by linarith, hU2.2.2.2⟩⟩)
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, hca, ⟨by linarith, hU2.2.2.1, by linarith, hU2.2.2.2⟩⟩)))
        · have hx0gt : 1 < |x.val.1 0| := by rw [h1z] at hrp; nlinarith [sq_abs (x.val.1 0), abs_nonneg (x.val.1 0)]
          rcases lt_or_gt_of_ne (by intro h; rw [h] at hx0gt; norm_num at hx0gt : x.val.1 0 ≠ 0) with h0n | h0p
          · have hcl' : (x.val.1 0, x.val.1 1) ∈ P_cl := ⟨(abs_lt.mp hU2.1).1, by rw [abs_of_neg h0n] at hx0gt; linarith, by linarith, by linarith⟩
            rcases lt_or_gt_of_ne hx3ne with h3n | h3p
            · exact inWD x (Or.inr ⟨by linarith, hcl', ⟨hU2.2.2.1, by linarith [(abs_lt.mp hU2.2.2.2).1], h3n⟩⟩)
            · exact inWD x (Or.inl (Or.inr ⟨by linarith, hcl', ⟨hU2.2.2.1, h3p, (abs_lt.mp hU2.2.2.2).2⟩⟩))
          · have hcr' : (x.val.1 0, x.val.1 1) ∈ P_cr := ⟨by rw [abs_of_pos h0p] at hx0gt; linarith, (abs_lt.mp hU2.1).2, by linarith, by linarith⟩
            rcases lt_or_gt_of_ne hx3ne with h3n | h3p
            · exact inWD x (Or.inl (Or.inl (Or.inr ⟨by linarith, hcr', ⟨hU2.2.2.1, by linarith [(abs_lt.mp hU2.2.2.2).1], h3n⟩⟩)))
            · exact inWD x (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, hcr', ⟨hU2.2.2.1, h3p, (abs_lt.mp hU2.2.2.2).2⟩⟩))))
      · rcases lt_trichotomy (x.val.1 0 ^ 2 + x.val.1 1 ^ 2) 1 with hrn | hrz | hrp
        · by_cases hmu : mu (⟨x.val.1 0, x.val.1 1⟩ - c0) ≤ 1 / 2
          · have hdp : (x.val.1 0, x.val.1 1) ∈ P_dp := ⟨hU2.1, hU2.2.1, h1p, (abs_lt.mp hU2.2.1).2, hrn⟩
            have hout : 1 / 8 < |x.val.1 2| ∨ 1 / 8 < |x.val.1 3| := by by_contra h; exact hnotT ⟨hmu, not_lt.mp (not_or.mp h).1, not_lt.mp (not_or.mp h).2⟩
            rcases hout with h2 | h3
            · rcases lt_or_gt_of_ne (by intro h; rw [h] at h2; norm_num at h2 : x.val.1 2 ≠ 0) with h2n | h2p
              · exact inWB x (Or.inl (Or.inl (Or.inr ⟨by linarith, hdp, ⟨by linarith [(abs_lt.mp hU2.2.2.1).1], by rw [abs_of_neg h2n] at h2; linarith, hU2.2.2.2⟩⟩)))
              · exact inWB x (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, hdp, ⟨by rw [abs_of_pos h2p] at h2; linarith, (abs_lt.mp hU2.2.2.1).2, hU2.2.2.2⟩⟩))))
            · rcases lt_or_gt_of_ne (by intro h; rw [h] at h3; norm_num at h3 : x.val.1 3 ≠ 0) with h3n | h3p
              · exact inWB x (Or.inr ⟨by linarith, hdp, ⟨hU2.2.2.1, by linarith [(abs_lt.mp hU2.2.2.2).1], by rw [abs_of_neg h3n] at h3; linarith⟩⟩)
              · exact inWB x (Or.inl (Or.inr ⟨by linarith, hdp, ⟨hU2.2.2.1, by rw [abs_of_pos h3p] at h3; linarith, (abs_lt.mp hU2.2.2.2).2⟩⟩))
          · have hmu' : 1 / 2 < mu (⟨x.val.1 0, x.val.1 1⟩ - c0) := not_le.mp hmu
            let z := psi.symm ⟨x.val.1 0, x.val.1 1⟩
            have hzn : ‖z‖ = 2 * r0 * mu (⟨x.val.1 0, x.val.1 1⟩ - c0) := psiInv_norm _
            have hmu_lt : mu (⟨x.val.1 0, x.val.1 1⟩ - c0) < 1 := (mu_lt_iff_halfDisk _).mpr (by rw [sub_add_cancel]; exact ⟨h1p, hrn⟩)
            have hz1 : r0 < ‖z‖ := by rw [hzn]; nlinarith [r0_pos, hmu']
            have hz2 : ‖z‖ < 2 * r0 := by rw [hzn]; nlinarith [r0_pos]
            have hzne : z ≠ 0 := norm_pos_iff.mp (lt_trans r0_pos hz1)
            have hcoord : z.im ≠ 0 ∨ z.re ≠ 0 := by by_contra h; exact hzne (Complex.ext (not_ne_iff.mp (not_or.mp h).2) (not_ne_iff.mp (not_or.mp h).1))
            have hps : (x.val.1 0, x.val.1 1) = cToR2 (psi z) := by simp [z, cToR2]
            rcases hcoord with him | hre
            · rcases lt_or_gt_of_ne him with hn | hp
              · exact inWA x (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨z, ⟨hz1, hz2, by linarith⟩, hps.symm⟩, hB⟩)))
              · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨z, ⟨hz1, hz2, by linarith⟩, hps.symm⟩, hB⟩))))
            · let z' := -Complex.I * z
              have hz'n : ‖z'‖ = ‖z‖ := by simp [z']
              have hz'im : z'.im = -z.re := by simp [z']
              have hps' : (x.val.1 0, x.val.1 1) = cToR2 (psi (mulIHomeo z')) := by
                have hmI : mulIHomeo z' = z := by simp [mulIHomeo, z', ← mul_assoc]
                rw [hmI]; exact hps
              rcases lt_or_gt_of_ne hre with hn | hp
              · exact inWA x (Or.inl (Or.inr ⟨by linarith, ⟨z', ⟨by rw [hz'n]; exact hz1, by rw [hz'n]; exact hz2, by rw [hz'im]; linarith⟩, hps'.symm⟩, hB⟩))
              · exact inWA x (Or.inr ⟨by linarith, ⟨z', ⟨by rw [hz'n]; exact hz1, by rw [hz'n]; exact hz2, by rw [hz'im]; linarith⟩, hps'.symm⟩, hB⟩)
        · rcases lt_or_gt_of_ne (fun h => hnotA ⟨hrz, h⟩ : x.val.1 2 ≠ 0) with h2n | h2p
          · exact inWC x (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, ⟨by linarith [(abs_lt.mp hU2.2.2.1).1], h2n, hU2.2.2.2⟩⟩)))
          · exact inWC x (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, ⟨h2p, (abs_lt.mp hU2.2.2.1).2, hU2.2.2.2⟩⟩))))
        · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, hB⟩)))))
theorem modelFour_compl_simplyConnected : SimplyConnectedSet Kmodelᶜ := Wfinal_eq_Kcompl ▸ Wfinal_simplyConnected
theorem modelB_negligible : Pi1Negligible (X := ModelFour) Kmodel :=
  pi1Negligible_of_simplyConnected modelFour_simplyConnected modelFour_compl_simplyConnected
theorem simplyConnected_homeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set X} (hA : SimplyConnectedSet A) : SimplyConnectedSet (e '' A) := by
  refine ⟨hA.1.image e.continuous, fun y γ => ?_⟩
  have hmem : ∀ z : (e '' A : Set Y), e.symm z.val ∈ A := fun z => by rcases z.property with ⟨a, ha, he⟩; rwa [← he, e.symm_apply_apply]
  let x : A := ⟨e.symm y.val, hmem y⟩
  let f : C((e '' A : Set Y), A) := ⟨fun z => ⟨e.symm z.val, hmem z⟩, (e.symm.continuous.comp continuous_subtype_val).subtype_mk hmem⟩
  let g : C(A, (e '' A : Set Y)) := ⟨fun z => ⟨e z.val, mem_image_of_mem e z.property⟩, (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hgf : ∀ z : (e '' A : Set Y), g (f z) = z := fun z => Subtype.ext (e.apply_symm_apply z.val)
  have hm := (hA.2 x (γ.map f.continuous)).map g
  have hp_eq : (γ.map f.continuous).map g.continuous = γ.cast (hgf y) (hgf y) := by ext t; exact congrArg Subtype.val (hgf (γ t))
  have hq_eq : (Path.refl x).map g.continuous = (Path.refl y).cast (hgf y) (hgf y) := by ext t; exact congrArg Subtype.val (hgf y)
  rw [hp_eq, hq_eq] at hm; rcases hm with ⟨F⟩
  exact mkPathHomotopy ⟨fun st => F st, F.continuous⟩ (fun t => F.map_zero_left t) (fun t => F.map_one_left t)
    (fun s => (F.prop' s 0 (Or.inl rfl)).trans (by simp [Path.cast, γ.source]))
    (fun s => (F.prop' s 1 (Or.inr rfl)).trans (by simp [Path.cast, γ.target]))
theorem pi1Negligible_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {K : Set X} (hX : SimplyConnectedSet (univ : Set X)) (hC : SimplyConnectedSet Kᶜ) : Pi1Negligible (e '' K) := by
  have hY : SimplyConnectedSet (univ : Set Y) := by
    have hu : e '' (univ : Set X) = univ := e.surjective.range_eq ▸ image_univ; rw [← hu]; exact simplyConnected_homeo e hX
  have hCY : SimplyConnectedSet (e '' K)ᶜ := by
    have hc : e '' Kᶜ = (e '' K)ᶜ := by
      ext y; exact ⟨fun ⟨x, hx, he⟩ ⟨x', hx', he'⟩ => hx (e.injective (he.trans he'.symm) ▸ hx'),
        fun hy => ⟨e.symm y, fun hk => hy ⟨e.symm y, hk, e.apply_symm_apply y⟩, e.apply_symm_apply y⟩⟩
    rw [← hc]; exact simplyConnected_homeo e hC
  exact pi1Negligible_of_simplyConnected hY hCY
theorem pi1Negligible_empty_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : SimplyConnectedSet (univ : Set X)) : Pi1Negligible (∅ : Set Y) := by
  simpa using pi1Negligible_homeo e (K := ∅) hX (by simpa using hX)
theorem r0_half_lt : r0 / 2 < rootR unaryTree := by change r0 / 2 < r0; linarith [r0_pos]
def modelFraming_mapHomeo {L : Type} [TopologicalSpace L] (e : ModelFour ≃ₜ L) :
    GenericSourceFramingRead r0_half_lt ((homeoCM e).comp modelTargetFrame) rModel rModel_ok
      ((homeoCM e).comp modelGluedDisk) (range ((e ∘ toModelFour0) ∘ dStd)) (range ((e ∘ toModelFour0) ∘ aStd)) where
  outer :=
    { reference := modelRef, collar := modelCollar.trans e.toOpenPartialHomeomorph
      center_domain := fun z => ⟨trivial, ⟨(modelOuterRay.center_domain z).2, trivial⟩⟩, center_read := fun _ => rfl
      sample_domain := fun z => ⟨trivial, ⟨(modelOuterRay.sample_domain z).2, trivial⟩⟩, sample_normal := modelOuterRay.sample_normal
      d_read := fun x hx => by rw [← modelOuterRay.d_read x hx.1]; exact ⟨fun ⟨s, hs⟩ => ⟨s, e.injective hs⟩, fun ⟨s, hs⟩ => ⟨s, congrArg e hs⟩⟩
      a_read := fun x hx => by rw [← modelOuterRay.a_read x hx.1]; exact ⟨fun ⟨s, hs⟩ => ⟨s, e.injective hs⟩, fun ⟨s, hs⟩ => ⟨s, congrArg e hs⟩⟩ }
  tube := modelTube.trans e.toOpenPartialHomeomorph
  center_read := fun z => ⟨⟨(modelFramingRead.center_read z).1, trivial⟩, rfl⟩
  seam_in := fun z => ⟨trivial, by change e.symm (e (collarSeamProbe r0_half_lt modelTargetFrame rModel rModel_ok z)) ∈ modelTube.target; rw [e.symm_apply_apply]; exact modelFramingRead.seam_in z⟩
  outer_in := fun z => ⟨trivial, by change e.symm (e (modelOuterRay.sample z)) ∈ modelTube.target; rw [e.symm_apply_apply]; exact modelFramingRead.outer_in z⟩
  seam_base := fun z => by change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelTargetFrame _))))).1 = z.val; rw [e.symm_apply_apply]; exact modelFramingRead.seam_base z
  outer_base := fun z => by change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelOuterRay.sample z))))).1 = 2 * z.val; rw [e.symm_apply_apply]; exact modelFramingRead.outer_base z
  seam_nonzero := fun z => by change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelTargetFrame _))))).2 ≠ 0; rw [e.symm_apply_apply]; exact modelFramingRead.seam_nonzero z
  outer_nonzero := fun z => by change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelOuterRay.sample z))))).2 ≠ 0; rw [e.symm_apply_apply]; exact modelFramingRead.outer_nonzero z
theorem modelFraming_mapHomeo_defect_zero {L : Type} [TopologicalSpace L] (e : ModelFour ≃ₜ L) :
    (modelFraming_mapHomeo e).defect = 0 := by
  unfold GenericSourceFramingRead.defect
  have heq : (modelFraming_mapHomeo e).outerGauge = (modelFraming_mapHomeo e).seamGauge := by
    ext z
    have h1 : normalValue (modelFraming_mapHomeo e).tube (modelFraming_mapHomeo e).outer.sample (modelFraming_mapHomeo e).outer_in z = normalProbe rModel := by
      change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelOuterRay.sample z))))).2 = normalProbe rModel
      rw [e.symm_apply_apply]; change (modelRefHomeo.symm (modelRefHomeo (2 * z.val, normalProbe rModel))).2 = _; simp
    have h2 : normalValue (modelFraming_mapHomeo e).tube (collarSeamProbe r0_half_lt ((homeoCM e).comp modelTargetFrame) rModel rModel_ok) (modelFraming_mapHomeo e).seam_in z = normalProbe rModel := by
      change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelTargetFrame _))))).2 = normalProbe rModel
      rw [e.symm_apply_apply]; change (modelRefHomeo.symm (modelRefHomeo (z.val, normalProbe rModel))).2 = _; simp
    change normalValue (modelFraming_mapHomeo e).tube (modelFraming_mapHomeo e).outer.sample (modelFraming_mapHomeo e).outer_in z /
        ((‖normalValue (modelFraming_mapHomeo e).tube (modelFraming_mapHomeo e).outer.sample (modelFraming_mapHomeo e).outer_in z‖ : ℝ) : ℂ) =
      normalValue (modelFraming_mapHomeo e).tube (collarSeamProbe r0_half_lt ((homeoCM e).comp modelTargetFrame) rModel rModel_ok) (modelFraming_mapHomeo e).seam_in z /
        ((‖normalValue (modelFraming_mapHomeo e).tube (collarSeamProbe r0_half_lt ((homeoCM e).comp modelTargetFrame) rModel rModel_ok) (modelFraming_mapHomeo e).seam_in z‖ : ℝ) : ℂ)
    rw [h1, h2]
  rw [heq, sub_self]
private theorem modelRoot_mem (t : unitInterval) :
    (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t)) ∈ sphere (0 : ℂ) (rootR unaryTree) := by
  rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  change (1 / 2 : ℝ) * ‖psiInv (loopC t)‖ = r0; rw [psiInv_norm, loopC_mu]; ring
def modelRoot : C(unitInterval, OpenAttachingRegion unaryTree) :=
  ⟨fun t => (⟨((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), modelRoot_mem t⟩,
    ⟨0, by rw [mem_ball_zero_iff, norm_zero]; unfold GlobalSelfPlumbing.normalRadius; norm_num⟩),
   ((continuous_const.mul (psi.symm.continuous.comp loopC.continuous)).subtype_mk modelRoot_mem).prodMk continuous_const⟩
theorem modelRoot_covers (z : OpenAttachingRegion unaryTree) (hz : (z.2 : ℂ) = 0) : ∃ t, modelRoot t = z := by
  have hz1 : ‖z.1.val‖ = r0 := mem_sphere_zero_iff_norm.mp z.1.property
  have hmu : mu (psi (2 * z.1.val) - c0) = 1 := by
    change mu (psiFun (2 * z.1.val) - c0) = 1; rw [psiFun_mu, norm_mul, Complex.norm_ofNat, hz1]
    exact div_self (mul_pos two_pos r0_pos).ne'
  obtain ⟨t, ht⟩ := loopC_surj hmu
  refine ⟨t, Prod.ext (Subtype.ext ?_) (Subtype.ext hz.symm)⟩
  change ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t) = z.1.val; rw [ht, psi.symm_apply_apply]; push_cast; ring
theorem modelTargetRoot_in_tower (z : OpenAttachingRegion unaryTree) : modelTargetRoot z ∈ modelTowerCarrier := by
  have hz1 : ‖z.1.val‖ = r0 := mem_sphere_zero_iff_norm.mp z.1.property
  exact ⟨rfl, by change mu (psiFun z.1.val - c0) ≤ 1 / 2; rw [psiFun_mu, hz1]; exact (div_le_iff₀ (mul_pos two_pos r0_pos)).mpr (by linarith [r0_pos]),
    le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property)),
    le_of_lt (lt_of_le_of_lt (Complex.abs_im_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property))⟩
def modelShadow : C(unitInterval × unitInterval, ModelFour) :=
  ⟨fun st => toModelFour0 (modelRef ((((1 + st.1.val) / 2 : ℝ) : ℂ) * psi.symm (loopC st.2), 0)),
   continuous_toModelFour0.comp (modelRefHomeo.continuous.comp
     (((Complex.continuous_ofReal.comp ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const 2)).mul
       (psi.symm.continuous.comp (loopC.continuous.comp continuous_snd))).prodMk continuous_const))⟩
theorem modelShadow_mu (st : unitInterval × unitInterval) :
    mu (⟨(modelShadow st).val.1 0, (modelShadow st).val.1 1⟩ - c0) = (1 + st.1.val) / 2 := by
  change mu (psiFun ((((1 + st.1.val) / 2 : ℝ) : ℂ) * psi.symm (loopC st.2)) - c0) = (1 + st.1.val) / 2
  rw [psiFun_mu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [st.1.property.1])]
  change (1 + st.1.val) / 2 * ‖psiInv (loopC st.2)‖ / (2 * r0) = (1 + st.1.val) / 2
  rw [psiInv_norm, loopC_mu]; field_simp [r0_pos.ne']
theorem modelShadow_x0_le_one (st : unitInterval × unitInterval) : |(modelShadow st).val.1 0| ≤ 1 := by
  have hle : mu (⟨(modelShadow st).val.1 0, (modelShadow st).val.1 1⟩ - c0) ≤ 1 := by rw [modelShadow_mu]; linarith [st.1.property.2]
  have hhd := (mu_le_iff_halfDisk _).mp hle; rw [sub_add_cancel] at hhd; dsimp at hhd; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
theorem modelShadow_injective : InjOn modelShadow {st : unitInterval × unitInterval | st.2.val < 1} := by
  intro st1 h1 st2 h2 heq
  have hs : st1.1 = st2.1 := Subtype.ext (by have hm1 := modelShadow_mu st1; have hm2 := modelShadow_mu st2; rw [heq] at hm1; linarith)
  have hre : modelRef ((((1 + st1.1.val) / 2 : ℝ) : ℂ) * psi.symm (loopC st1.2), 0) = modelRef ((((1 + st2.1.val) / 2 : ℝ) : ℂ) * psi.symm (loopC st2.2), 0) :=
    congrArg (fun p : ModelFour => p.val.1) heq
  have hz := congrArg Prod.fst (modelRefHomeo.injective hre); rw [hs] at hz
  have hne : (((1 + st2.1.val) / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith [st2.1.property.1] : (1 + st2.1.val) / 2 ≠ 0)
  exact Prod.ext hs (loopC_injOn h1 h2 (psi.symm.injective (mul_left_cancel₀ hne hz)))
abbrev lvl (h : ℝ) : ModelFour ≃ₜ ({p : ℝ × ModelFour | p.1 = h} : Set (ℝ × ModelFour)) := lvlGen h
theorem lvl_pathConnected (h : ℝ) : PathConnectedSpace {p : ℝ × ModelFour | p.1 = h} :=
  lvlGen_pathConnected h modelFour_simplyConnected.1
instance instNeZero_mB2_one : NeZero (mB2 1) := ⟨by decide⟩
instance instNeZero_mB3_one : NeZero (mB3 1) := ⟨by decide⟩
instance instNeZero_mBcount_one : NeZero (mBcount 1) := ⟨by decide⟩
instance instNeZero_mX3_zero : NeZero (mX3 0) := ⟨by decide⟩
instance instNeZero_mX3_one : NeZero (mX3 1) := ⟨by decide⟩
instance instSubsingleton_fin_mBcount (i : ℕ) : Subsingleton (Fin (mBcount i)) :=
  ⟨fun a b => by rcases i with _ | _ | k; exact a.elim0; exact Subsingleton.elim (α := Fin 1) a b; exact a.elim0⟩
end Poincare4D.H3Y.Model
namespace Poincare4D.H3Y
open Poincare4D.H3Y.Model
/-- The coherent B-active **MODEL** scene `bActiveModelSceneR5F : H3SceneR5F` (MODEL ONLY). -/
@[reducible] def bActiveModelSceneR5F : H3SceneR5F :=
  { Amb := ℝ × ModelFour, topAmb := inferInstance, t2Amb := inferInstance, height := fun p => p.1
    flowMap := fun t p => (p.1 + t, p.2), flowDom := univ, critical := ∅
    flow_zero := fun w => ⟨trivial, Prod.ext (add_zero _) rfl⟩, flow_strict := fun w _ _ ht _ => lt_add_of_pos_right w.1 ht
    Boffset := fun i => mBHeight i - H3.dir i * (1 / 2), Bscale := fun _ => 1, Bscale_pos := fun _ => one_pos, Bcut1 := fun _ => 1 / 2
    Xoffset := fun i => mXHeight i - H3.dir i * (1 / 2), Xscale := fun _ => 1, Xscale_pos := fun _ => one_pos, Xcut1 := fun _ => 1 / 2
    FixedCharB := fun _ => PUnit, FixedCharX := fun _ => PUnit
    charBVal := fun i _ => (mBHeight i, topBase), charXVal := fun i _ => (mXHeight i, topBase)
    charBHeight := fun _ _ => 1 / 2, charXHeight := fun _ _ => 1 / 2
    B_height := fun i _ => by dsimp [mBHeight]; ring, X_height := fun i _ => by dsimp [mXHeight]; ring
    slabCount := 6, slabCarrier := fun i s => {p : ℝ × ModelFour | p.1 = mBHeight i + (s.val : ℝ) / 10}
    Bcarrier := fun i => {p | p.1 = mBHeight i}, Xcarrier := fun i => {p | p.1 = mXHeight i}
    Bmiddle := fun i => {p | p.1 = mBHeight i}, Xmiddle := fun i => {p | p.1 = mXHeight i}, Xlower := fun i => {p | p.1 = mXHeight i}
    N1 := fun i => {p | p.1 = mBHeight i}, N7 := fun i => {p | p.1 = mBHeight i}
    M1 := fun i => {p | p.1 = mXHeight i}, M2 := fun i => {p | p.1 = mXHeight i}
    N1_sub_N7 := fun _ => subset_rfl, Bmiddle_sub_N7 := fun _ => subset_rfl, M1_sub_M2 := fun _ => subset_rfl
    charB_in_Bmiddle := fun _ _ => rfl, charX_in_Xmiddle := fun _ _ => rfl, N1_bdry := fun _ => ∅, N7_bdry := fun _ => ∅
    B2 := mB2, B3 := mB3, X2 := mX2, X3 := mX3, AIndex := fun i => Fin (mX3 i)
    unverifiedMap := fun _ => LinearMap.id, cellularBoundary := fun i => (LinearEquiv.funCongrLeft ℤ ℤ (exchEquiv i).symm).toLinearMap
    excision := fun i => (LinearEquiv.funCongrLeft ℤ ℤ (exchEquiv i).symm).bijective
    origD := fun i _ => (homeoCM (lvl (mXHeight i))).comp modelM2Sphere
    augA := fun i _ => range ((homeoCM (lvl (mXHeight i))).comp modelM2Sphere)
    Bcount := mBcount, Btree := fun _ _ => unaryTree
    BtowerCarrier := fun i _ => lvl (mBHeight i) '' modelTowerCarrier, BplusCarrier := fun i _ => lvl (mXHeight i) '' modelTowerCarrier
    BtargetRoot := fun i _ => (homeoCM (lvl (mBHeight i))).comp modelTargetRoot
    BplusRoot := fun i _ => (homeoCM (lvl (mXHeight i))).comp modelTargetRoot
    BtargetRoot_in := fun _ _ z => ⟨modelTargetRoot z, modelTargetRoot_in_tower z, rfl⟩
    BplusRoot_in := fun _ _ z => ⟨modelTargetRoot z, modelTargetRoot_in_tower z, rfl⟩ }
end Poincare4D.H3Y
-- === BEGIN H3YModelPackageR5F ===
/-! # H3YModelPackageR5F — B-active MODEL inhabitant & obstruction-free check (MODEL)
HONESTY LABEL: this is a MODEL in `ModelFour` (`ℝ × ModelFour`). It shows that the contract R5F is
not contradictory on a B-active configuration. It is NOT the anchored H2/H3 object and closes no leaf of H3. -/
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y
open Poincare4D.H3Y.Model
open Poincare4D.Section10Skeleton (Pi1Negligible)
open Poincare4D.CompactTriadInterface (Sphere2)
abbrev MS := bActiveModelSceneR5F
def mBd (i : ℕ) : Fin (MS.B3 i) → C(Sphere2, MS.N7 i) :=
  fun _ => (homeoCM (lvl (mBHeight i))).comp ⟨toModelFour0 ∘ dStd, continuous_toModelFour0.comp dStd.continuous⟩
def mBa (i : ℕ) : Fin (MS.B2 i) → C(Sphere2, MS.N7 i) :=
  fun _ => (homeoCM (lvl (mBHeight i))).comp ⟨toModelFour0 ∘ aStd, continuous_toModelFour0.comp aStd.continuous⟩
def mBpair1 : SceneSheetPair (S := MS) (mBd 1) (mBa 1) :=
  { k := 0, j := 0
    first := ⟨dHit1, aHit1, congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) dStd_aStd_hit1⟩
    second := ⟨dHit2, aHit2, congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) dStd_aStd_hit2⟩
    distinct := fun h => by
      have hx := congrArg (fun p : SceneSheetHit (S := MS) (mBd 1) (mBa 1) 0 0 => p.x.val 0) h
      change (-1 / 3 : ℝ) = 1 / 3 at hx; norm_num at hx
    signFirst := 1, signSecond := -1, sign_unit := Or.inl rfl, opposite := by norm_num
    dArc := dArc, aArc := aArc, d_start := dArc_endpoints.1, d_end := dArc_endpoints.2
    a_start := aArc_endpoints.1, a_end := aArc_endpoints.2
    d_embedded := dArc_isEmbedding, a_embedded := aArc_isEmbedding
    d_clean := fun _ h0 h1 _ y heq => dArc_clean h0 h1 y (congrArg (fun p : MS.N7 1 => p.val.2.val.1) heq)
    a_clean := fun _ h0 h1 _ x heq => aArc_clean h0 h1 x (congrArg (fun p : MS.N7 1 => p.val.2.val.1) heq) }
def mBpair : ∀ i, Fin (MS.Bcount i) → SceneSheetPair (S := MS) (mBd i) (mBa i)
  | 0, j => j.elim0 | 1, _ => mBpair1 | _ + 2, j => j.elim0
def mBcov1 : (Fin (MS.Bcount 1) × Bool) ≃ SceneSheetEvent (S := MS) (mBd 1) (mBa 1) :=
  Equiv.ofBijective (fun jb => (mBpair 1 jb.1).event jb.2) ⟨by
    rintro ⟨j1, b1⟩ ⟨j2, b2⟩ heq
    refine Prod.ext (Subsingleton.elim _ _) ?_
    cases b1 <;> cases b2 <;> try rfl
    · exact (mBpair1.distinct (by simpa [SceneSheetPair.event, mBpair] using heq)).elim
    · exact (mBpair1.distinct (by simpa [SceneSheetPair.event, mBpair] using heq.symm)).elim, by
    rintro ⟨k, j, h⟩
    have hEqStd : dStd h.x = aStd h.y := congrArg (fun p : MS.N7 1 => p.val.2.val.1) h.equal
    rcases k with ⟨k', hk'⟩; rcases j with ⟨j', hj'⟩
    have hk0 : k' = 0 := Nat.lt_one_iff.mp hk'; have hj0 : j' = 0 := Nat.lt_one_iff.mp hj'
    subst hk0; subst hj0
    rcases (dStd_eq_aStd_iff h.x h.y).mp hEqStd with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨(0, false), ?_⟩; change (⟨0, 0, mBpair1.first⟩ : SceneSheetEvent (S := MS) (mBd 1) (mBa 1)) = ⟨0, 0, h⟩
      rcases h with ⟨x, y, eq⟩; dsimp at hx hy; subst hx; subst hy; rfl
    · refine ⟨(0, true), ?_⟩; change (⟨0, 0, mBpair1.second⟩ : SceneSheetEvent (S := MS) (mBd 1) (mBa 1)) = ⟨0, 0, h⟩
      rcases h with ⟨x, y, eq⟩; dsimp at hx hy; subst hx; subst hy; rfl⟩
def mBcoverage : ∀ i, (Fin (MS.Bcount i) × Bool) ≃ SceneSheetEvent (S := MS) (mBd i) (mBa i)
  | 0 => { toFun := fun jb => jb.1.elim0, invFun := fun e => e.1.elim0, left_inv := fun jb => jb.1.elim0, right_inv := fun e => e.1.elim0 }
  | 1 => mBcov1
  | _ + 2 => { toFun := fun jb => jb.1.elim0, invFun := fun e => e.1.elim0, left_inv := fun jb => jb.1.elim0, right_inv := fun e => e.1.elim0 }
def mCollarFrame (h : ℝ) : SceneCollarFrame (S := MS) ({p : ℝ × ModelFour | p.1 = h}) unaryTree (lvl h '' modelTowerCarrier) :=
  { cut := r0 / 2, cut_pos := by positivity [r0_pos], cut_lt := by change r0 / 2 < r0; linarith [r0_pos]
    frame := (homeoCM (lvl h)).comp modelTargetFrame, frame_embedding := (lvl h).isEmbedding.comp modelTargetFrame_isEmbedding
    frame_in_tower := by rintro _ ⟨z, rfl⟩; exact ⟨modelTargetFrame z, modelTargetFrame_in_tower z, rfl⟩
    closedCut := r0 / 4, closedCut_pos := by positivity [r0_pos], closedCut_lt := by linarith [r0_pos] }
def mCleanAtt1 (j : Fin (MS.Bcount 1)) : SceneCleanAttachment (S := MS) (mBpair 1 j) j where
  root := modelRoot
  root_closed := Prod.ext (Subtype.ext (by change ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC 0) = ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC 1); rw [loopC_closed])) rfl
  root_normal_zero _ := rfl
  root_covers := modelRoot_covers
  root_simple t1 h1 t2 h2 heq := by
    have hz : ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t1) = ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t2) := congrArg (fun z : CoreCassonTarget.OpenAttachingRegion unaryTree => z.1.val) heq
    exact loopC_injOn h1 h2 (psi.symm.injective (mul_left_cancel₀ (by norm_num : (((1 / 2 : ℝ) : ℂ) ≠ 0)) hz))
  loop := (homeoCM (lvl (mBHeight 1))).comp ⟨fun t => toModelFour0 (modelRef (psi.symm (loopC t), 0)),
    continuous_toModelFour0.comp (modelRefHomeo.continuous.comp ((psi.symm.continuous.comp loopC.continuous).prodMk continuous_const))⟩
  d_half t := congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) <| by
    change modelRef (psi.symm (loopC ⟨t.val / 2, _⟩), 0) = dStd (dArc t)
    have hle : (⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ : unitInterval).val ≤ 1 / 2 := by dsimp; linarith [t.property.2]
    have hlc : loopC ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ = ⟨2 * t.val - 1, 0⟩ := by
      change loopCFun _ = _; rw [loopCFun, ite_eq_left_iff.mpr (fun h => absurd hle h)]; apply Complex.ext <;> simp <;> ring
    have hpsi : psi (psi.symm (loopC ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩)) = ⟨2 * t.val - 1, 0⟩ := by
      rw [psi.apply_symm_apply, hlc]
    ext k; fin_cases k
    · change (psi (psi.symm _)).re = 3 * ((2 * t.val - 1) / 3); rw [hpsi]; dsimp; ring
    · change (psi (psi.symm _)).im = 0; rw [hpsi]
    · change (0 : ℝ) = 3 * 0; ring
    · change (0 : ℝ) = max 0 (1 - 2 * Real.sqrt (1 - ((2 * t.val - 1) / 3) ^ 2))
      have hb : ((2 * t.val - 1) / 3) ^ 2 ≤ 1 / 9 := by nlinarith [t.property.1, t.property.2]
      have hsq : 1 / 2 < Real.sqrt (1 - ((2 * t.val - 1) / 3) ^ 2) := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      exact (max_eq_left (by linarith)).symm
  a_half t := congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) <| by
    change modelRef (psi.symm (loopC ⟨(t.val + 1) / 2, _⟩), 0) = aStd (aArc t)
    have hlc : loopC ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ = ⟨Real.cos (Real.pi * t.val), Real.sin (Real.pi * t.val)⟩ := by
      change loopCFun _ = _; unfold loopCFun; split_ifs with hle
      · have ht0 : t.val = 0 := by linarith [t.property.1]
        apply Complex.ext <;> simp [ht0] <;> ring
      · rw [show 2 * ((t.val + 1) / 2) - 1 = t.val by ring]
    have hpsi : psi (psi.symm (loopC ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩)) = ⟨Real.cos (Real.pi * t.val), Real.sin (Real.pi * t.val)⟩ := by
      rw [psi.apply_symm_apply, hlc]
    ext k; fin_cases k
    · change (psi (psi.symm _)).re = rhoA 0 * Real.cos (Real.pi * t.val); rw [hpsi]; simp [rhoA]
    · change (psi (psi.symm _)).im = rhoA 0 * Real.sin (Real.pi * t.val); rw [hpsi]; simp [rhoA]
    · rfl
    · rfl
  shadow := (homeoCM (lvl (mBHeight 1))).comp modelShadow
  shadow_root t := congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) <| by
    change modelRef ((((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0); norm_num
  shadow_loop t := congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) <| by
    change modelRef ((((1 + (1 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (psi.symm (loopC t), 0); norm_num
  shadow_closed s := congrArg (fun c => lvl (mBHeight 1) (toModelFour0 (modelRef ((((1 + s.val) / 2 : ℝ) : ℂ) * psi.symm c, 0)))) loopC_closed
  shadow_injective _ h1 _ h2 heq := modelShadow_injective h1 h2 ((lvl _).injective heq)
  shadow_off_sheets s t hs := by
    have hmu : mu (⟨(modelShadow (s, t)).val.1 0, (modelShadow (s, t)).val.1 1⟩ - c0) < 1 := by rw [modelShadow_mu]; linarith
    have hhd := (mu_lt_iff_halfDisk _).mp hmu; rw [sub_add_cancel] at hhd; dsimp at hhd
    have hU2 : (modelShadow (s, t)).val.1 ∈ U2 := ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
      by simp [modelShadow, toModelFour0, modelRef, modelRefHomeo, complexToStd], by simp [modelShadow, toModelFour0, modelRef, modelRefHomeo, complexToStd]⟩
    refine ⟨fun _ ⟨sp, hsp⟩ => ?_, fun _ ⟨sp, hsp⟩ => ?_⟩
    · have hm := (mem_modelD_iff _).mp ((dStd_mem_U2_iff hU2).mp ⟨sp, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hsp⟩); linarith [hm.1, hhd.1]
    · have hm := (mem_modelA_iff _).mp ((aStd_mem_U2_iff hU2).mp ⟨sp, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hsp⟩); linarith [hm.1, hhd.2]
  shadow_off_towers s t hs _ := by rintro ⟨x, hx, heq⟩; have hmu := modelShadow_mu (s, t); rw [← (lvl (mBHeight 1)).injective heq] at hmu; dsimp at hmu; linarith [hx.2.1, hs]
def bActiveModelMiddleR5F : MiddleR5F MS where
  slab := Fin.castLE (by decide : 5 ≤ 6)
  slab_injective := Fin.castLE_injective _
  N_in _ _ hx := Or.inl (Or.inl hx)
  N_middle _ := inter_self _
  M1_in _ _ hx := Or.inl (Or.inl hx)
  M1_middle _ := inter_self _
  M2_in _ _ hx := Or.inl (Or.inl (Or.inl (Or.inl hx)))
  lower_connected i := lvl_pathConnected (mXHeight i)
  middle_connected i := lvl_pathConnected (mXHeight i)
  bare_ascending_closed i := by
    rcases i with _ | _ | k
    · have hEq : {x : MS.Xmiddle 0 | ∃ α, x.val ∈ Subtype.val '' MS.augA 0 α} = lvl (mXHeight 0) '' range modelM2Sphere := by
        ext x; exact ⟨fun ⟨_, _, ⟨s, rfl⟩, he⟩ => ⟨modelM2Sphere s, mem_range_self s, Subtype.ext he⟩,
          fun ⟨_, ⟨s, rfl⟩, hxl⟩ => ⟨⟨0, by decide⟩, lvl (mXHeight 0) (modelM2Sphere s), ⟨s, rfl⟩, congrArg Subtype.val hxl⟩⟩
      rw [hEq]; exact (lvl (mXHeight 0)).isClosedMap _ modelM2Sphere_closedEmbedding.isClosed_range
    · have hEq : {x : MS.Xmiddle 1 | ∃ α, x.val ∈ Subtype.val '' MS.augA 1 α} = lvl (mXHeight 1) '' range modelM2Sphere := by
        ext x; exact ⟨fun ⟨_, _, ⟨s, rfl⟩, he⟩ => ⟨modelM2Sphere s, mem_range_self s, Subtype.ext he⟩,
          fun ⟨_, ⟨s, rfl⟩, hxl⟩ => ⟨⟨0, by decide⟩, lvl (mXHeight 1) (modelM2Sphere s), ⟨s, rfl⟩, congrArg Subtype.val hxl⟩⟩
      rw [hEq]; exact (lvl (mXHeight 1)).isClosedMap _ modelM2Sphere_closedEmbedding.isClosed_range
    · have hEq : {x : MS.Xmiddle (k + 2) | ∃ α, x.val ∈ Subtype.val '' MS.augA (k + 2) α} = ∅ := by
        ext x; exact ⟨fun ⟨α, _⟩ => α.elim0, False.elim⟩
      rw [hEq]; exact isClosed_empty
  bare_ascending_complement_connected i := by
    rcases i with _ | _ | k
    · have hEq : ({x : MS.Xmiddle 0 | ∃ α, x.val ∈ Subtype.val '' MS.augA 0 α}ᶜ : Set (MS.Xmiddle 0)) = lvl (mXHeight 0) '' (range modelM2Sphere)ᶜ := by
        ext x; exact ⟨fun hx => ⟨(lvl (mXHeight 0)).symm x, fun ⟨s, hs⟩ => hx ⟨⟨0, by decide⟩, lvl (mXHeight 0) (modelM2Sphere s), ⟨s, rfl⟩,
            congrArg Subtype.val ((congrArg (lvl (mXHeight 0)) hs).trans ((lvl (mXHeight 0)).apply_symm_apply x))⟩, (lvl (mXHeight 0)).apply_symm_apply x⟩,
          fun ⟨y, hy, hxy⟩ ⟨_, _, ⟨s, rfl⟩, he⟩ => hy ⟨s, (lvl (mXHeight 0)).injective (Subtype.ext (he.trans (congrArg Subtype.val hxy).symm))⟩⟩
      rw [hEq]; exact isPathConnected_iff_pathConnectedSpace.mp (simplyConnected_homeo (lvl (mXHeight 0)) modelM2_compl_simplyConnected).1
    · have hEq : ({x : MS.Xmiddle 1 | ∃ α, x.val ∈ Subtype.val '' MS.augA 1 α}ᶜ : Set (MS.Xmiddle 1)) = lvl (mXHeight 1) '' (range modelM2Sphere)ᶜ := by
        ext x; exact ⟨fun hx => ⟨(lvl (mXHeight 1)).symm x, fun ⟨s, hs⟩ => hx ⟨⟨0, by decide⟩, lvl (mXHeight 1) (modelM2Sphere s), ⟨s, rfl⟩,
            congrArg Subtype.val ((congrArg (lvl (mXHeight 1)) hs).trans ((lvl (mXHeight 1)).apply_symm_apply x))⟩, (lvl (mXHeight 1)).apply_symm_apply x⟩,
          fun ⟨y, hy, hxy⟩ ⟨_, _, ⟨s, rfl⟩, he⟩ => hy ⟨s, (lvl (mXHeight 1)).injective (Subtype.ext (he.trans (congrArg Subtype.val hxy).symm))⟩⟩
      rw [hEq]; exact isPathConnected_iff_pathConnectedSpace.mp (simplyConnected_homeo (lvl (mXHeight 1)) modelM2_compl_simplyConnected).1
    · have hEq : ({x : MS.Xmiddle (k + 2) | ∃ α, x.val ∈ Subtype.val '' MS.augA (k + 2) α}ᶜ : Set (MS.Xmiddle (k + 2))) = lvl (mXHeight (k + 2)) '' univ := by
        ext x; exact ⟨fun _ => ⟨(lvl (mXHeight (k + 2))).symm x, trivial, (lvl (mXHeight (k + 2))).apply_symm_apply x⟩, fun _ ⟨α, _⟩ => α.elim0⟩
      rw [hEq]; exact isPathConnected_iff_pathConnectedSpace.mp (simplyConnected_homeo (lvl (mXHeight (k + 2))) modelFour_simplyConnected).1
  N7_height := mBHeight
  M_height := mXHeight
  N7_level _ x := x.property
  M2_level _ x := x.property
  N7_height_eq i := by dsimp [MS, bActiveModelSceneR5F, mBHeight]; ring
  M_height_eq i := by dsimp [MS, bActiveModelSceneR5F, mXHeight]; ring
  Bd := mBd
  Ba := mBa
  Bpair := mBpair
  Bcoverage := mBcoverage
  Bcoverage_eq i j _ := by rcases i with _ | _ | k; exact j.elim0; rfl; exact j.elim0
  Btowers_off_sheets i j x hx := by
    rcases i with _ | _ | k
    · exact j.elim0
    · rcases hx with ⟨y, hy, rfl⟩; have hbd := mu_half_pair hy.2.1
      have hU2 : y.val.1 ∈ U2 := ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩
      exact ⟨fun _ ⟨s, hs⟩ => by have hm := (mem_modelD_iff _).mp ((dStd_mem_U2_iff hU2).mp ⟨s, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hs⟩); linarith [hm.1, hbd.1],
             fun _ ⟨s, hs⟩ => by have hm := (mem_modelA_iff _).mp ((aStd_mem_U2_iff hU2).mp ⟨s, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hs⟩); linarith [hm.1, hbd.2]⟩
    · exact j.elim0
  Bnegligible i := by
    rcases i with _ | _ | k
    · have hE : ({x : MS.N7 0 | (∃ k, x ∈ range (mBd 0 k)) ∨ ∃ j, x ∈ range (mBa 0 j)} ∪ ⋃ j, MS.BtowerCarrier 0 j) = ∅ := by
        ext x; exact ⟨fun h => h.elim (fun h1 => h1.elim (fun ⟨k, _⟩ => k.elim0) (fun ⟨j, _⟩ => j.elim0)) (fun h2 => by obtain ⟨_, ⟨j, _⟩, _⟩ := h2; exact j.elim0), False.elim⟩
      rw [hE]; exact pi1Negligible_empty_homeo (lvl (mBHeight 0)) modelFour_simplyConnected
    · have hEq : ({x : MS.N7 1 | (∃ k, x ∈ range (mBd 1 k)) ∨ ∃ j, x ∈ range (mBa 1 j)} ∪ ⋃ j, MS.BtowerCarrier 1 j) = lvl (mBHeight 1) '' Kmodel := by
        ext x; constructor
        · rintro ((⟨k, s, rfl⟩ | ⟨j, s, rfl⟩) | ⟨_, ⟨j, rfl⟩, ⟨y, hy, rfl⟩⟩)
          · exact ⟨toModelFour0 (dStd s), Or.inl (Or.inl ⟨s, rfl⟩), rfl⟩
          · exact ⟨toModelFour0 (aStd s), Or.inl (Or.inr ⟨s, rfl⟩), rfl⟩
          · exact ⟨y, Or.inr hy, rfl⟩
        · rintro ⟨y, (⟨s, rfl⟩ | ⟨s, rfl⟩) | hy, rfl⟩
          · exact Or.inl (Or.inl ⟨0, s, rfl⟩)
          · exact Or.inl (Or.inr ⟨0, s, rfl⟩)
          · exact Or.inr (mem_iUnion.mpr ⟨0, y, hy, rfl⟩)
      rw [hEq]; exact pi1Negligible_homeo (lvl (mBHeight 1)) modelFour_simplyConnected modelFour_compl_simplyConnected
    · have hE : ({x : MS.N7 (k + 2) | (∃ k', x ∈ range (mBd (k + 2) k')) ∨ ∃ j, x ∈ range (mBa (k + 2) j)} ∪ ⋃ j, MS.BtowerCarrier (k + 2) j) = ∅ := by
        ext x; exact ⟨fun h => h.elim (fun h1 => h1.elim (fun ⟨k', _⟩ => k'.elim0) (fun ⟨j, _⟩ => j.elim0)) (fun h2 => by obtain ⟨_, ⟨j, _⟩, _⟩ := h2; exact j.elim0), False.elim⟩
      rw [hE]; exact pi1Negligible_empty_homeo (lvl (mBHeight (k + 2))) modelFour_simplyConnected
  casson _ _ := Homeomorph.refl _
  casson_N7_shell _ _ := image_id _
  casson_N7_boundary _ _ _ _ := rfl
  aIndexEquiv := exchEquiv
  BminusCarrier i _ := lvl (mXHeight i) '' modelTowerCarrier
  BminusRoot i _ := (homeoCM (lvl (mXHeight i))).comp modelTargetRoot
  BminusRoot_in _ _ z := ⟨modelTargetRoot z, modelTargetRoot_in_tower z, rfl⟩
  BplusCollar i _ := mCollarFrame (mXHeight i)
  BtargetCollar i _ := mCollarFrame (mBHeight i)
  BminusCollar i _ := mCollarFrame (mXHeight i)
  Bradius _ _ := rModel
  Bradius_ok _ _ := rModel_ok
  minusRadius _ _ := rModel
  minusRadius_ok _ _ := rModel_ok
  Battachment i j := match i, j with | 0, j => j.elim0 | 1, j => mCleanAtt1 j | _ + 2, j => j.elim0
  Bshadows_disjoint _ j j' hne := (hne (Subsingleton.elim j j')).elim
  plus_pushed i j := match i, j with
    | 0, j => j.elim0
    | 1, _ =>
      { collar := (homeoCM (lvl (mXHeight 1))).comp (modelShadow.comp ⟨Subtype.val, continuous_subtype_val⟩)
        collar_root := fun t => congrArg (fun x => lvl (mXHeight 1) (toModelFour0 x)) <| by
          change modelRef ((((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0); norm_num
        along_time := ContinuousMap.const _ (1 : ℝ)
        along_arrive := fun _ => Prod.ext (by change mXHeight 1 = mBHeight 1 + 1; unfold mBHeight mXHeight; push_cast; ring) rfl }
    | _ + 2, j => j.elim0
  minus_attachment i j := match i, j with | 0, j => mCleanAtt1 j | _ + 1, j => j.elim0
  minus_shadows_disjoint _ j j' hne := (hne (Subsingleton.elim j j')).elim
  minus_pushed i j := match i, j with
    | 0, _ =>
      { collar := (homeoCM (lvl (mXHeight 0))).comp (modelShadow.comp ⟨Subtype.val, continuous_subtype_val⟩)
        collar_root := fun t => congrArg (fun x => lvl (mXHeight 0) (toModelFour0 x)) <| by
          change modelRef ((((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0); norm_num
        along_time := ContinuousMap.const _ (-1 : ℝ)
        along_arrive := fun _ => Prod.ext (by change mXHeight 0 = mBHeight 1 + (-1); unfold mBHeight mXHeight; push_cast; ring) rfl }
    | _ + 1, j => j.elim0
  origD_off_plus_collar i j st _ := by
    rcases i with _ | _ | k; · exact j.elim0
    · rintro ⟨_, ⟨s, rfl⟩, he⟩; have hx0 : (modelM2Sphere s).val.1 0 = (modelShadow st.val).val.1 0 := congrArg (fun p : ℝ × ModelFour => p.2.val.1 0) he
      linarith [modelM2Sphere_x0_ge_nine s, (abs_le.mp (modelShadow_x0_le_one st.val)).2, hx0]
    · exact j.elim0
  origD_off_minus_collar i j st _ := by
    rcases i with _ | k
    · rintro ⟨_, ⟨s, rfl⟩, he⟩; have hx0 : (modelM2Sphere s).val.1 0 = (modelShadow st.val).val.1 0 := congrArg (fun p : ℝ × ModelFour => p.2.val.1 0) he
      linarith [modelM2Sphere_x0_ge_nine s, (abs_le.mp (modelShadow_x0_le_one st.val)).2, hx0]
    · exact j.elim0
def bActiveModelPassR5F : PassR5F MS bActiveModelMiddleR5F :=
  { basis := fun _ => LinearEquiv.refl ℤ _, matching := fun _ => Equiv.refl _, delta := fun _ _ _ => rfl
    descending := MS.origD, embedded := fun i _ => (lvl (mXHeight i)).isClosedEmbedding.comp modelM2Sphere_closedEmbedding
    pass_off_plus_collar := bActiveModelMiddleR5F.origD_off_plus_collar, pass_off_minus_collar := bActiveModelMiddleR5F.origD_off_minus_collar
    pass_negligible := fun i => by
      rcases i with _ | _ | k
      · have hE : {x : MS.M2 0 | (∃ k, x ∈ range (MS.origD 0 k)) ∨ ∃ α, x ∈ MS.augA 0 α} = lvl (mXHeight 0) '' range modelM2Sphere := by
          ext x; exact ⟨fun h => h.elim (fun ⟨_, s, hs⟩ => hs ▸ ⟨modelM2Sphere s, mem_range_self s, rfl⟩) (fun ⟨_, s, hs⟩ => hs ▸ ⟨modelM2Sphere s, mem_range_self s, rfl⟩),
            fun ⟨_, ⟨s, rfl⟩, hxl⟩ => hxl ▸ Or.inl ⟨0, s, rfl⟩⟩
        rw [hE]; exact pi1Negligible_homeo (lvl (mXHeight 0)) modelFour_simplyConnected modelM2_compl_simplyConnected
      · have hE : {x : MS.M2 1 | (∃ k, x ∈ range (MS.origD 1 k)) ∨ ∃ α, x ∈ MS.augA 1 α} = lvl (mXHeight 1) '' range modelM2Sphere := by
          ext x; exact ⟨fun h => h.elim (fun ⟨_, s, hs⟩ => hs ▸ ⟨modelM2Sphere s, mem_range_self s, rfl⟩) (fun ⟨_, s, hs⟩ => hs ▸ ⟨modelM2Sphere s, mem_range_self s, rfl⟩),
            fun ⟨_, ⟨s, rfl⟩, hxl⟩ => hxl ▸ Or.inl ⟨0, s, rfl⟩⟩
        rw [hE]; exact pi1Negligible_homeo (lvl (mXHeight 1)) modelFour_simplyConnected modelM2_compl_simplyConnected
      · have hE : {x : MS.M2 (k + 2) | (∃ k', x ∈ range (MS.origD (k + 2) k')) ∨ ∃ α, x ∈ MS.augA (k + 2) α} = ∅ := by
          ext x; exact ⟨fun h => h.elim (fun ⟨k', _⟩ => k'.elim0) (fun ⟨α, _⟩ => α.elim0), False.elim⟩
        rw [hE]; exact pi1Negligible_empty_homeo (lvl (mXHeight (k + 2))) modelFour_simplyConnected }
def bActiveModelTowersR5F : TowersR5F MS bActiveModelMiddleR5F bActiveModelPassR5F :=
  { Xcount := fun _ => 0, Xtree := fun _ j => j.elim0, XtowerCarrier := fun _ j => j.elim0
    Xcollar := fun _ j => j.elim0, Xradius := fun _ j => j.elim0, Xradius_ok := fun _ j => j.elim0
    negligible := fun i => by
      have hEq : {x : MS.M2 i | (∃ k, x ∈ range (bActiveModelPassR5F.descending i k)) ∨ (∃ α, x ∈ MS.augA i α) ∨ ∃ t : Fin 0, x ∈ (t.elim0 : Set (MS.M2 i))} =
          {x : MS.M2 i | (∃ k, x ∈ range (bActiveModelPassR5F.descending i k)) ∨ ∃ α, x ∈ MS.augA i α} := by
        ext x; exact ⟨fun h => h.elim Or.inl (fun h2 => h2.elim Or.inr (fun ⟨t, _⟩ => t.elim0)), fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))⟩
      rw [hEq]; exact bActiveModelPassR5F.pass_negligible i
    X_off_D := fun _ t => t.elim0, X_off_A := fun _ t => t.elim0, X_off_plus := fun _ t => t.elim0
    X_off_minus := fun _ t => t.elim0, X_off_plus_collar := fun _ _ _ t => t.elim0, X_off_minus_collar := fun _ _ _ t => t.elim0
    minusSourceFraming := fun i j => match i, j with
      | 0, _ => ⟨(homeoCM (lvl (mXHeight 0))).comp modelGluedDisk, _, _, modelFraming_mapHomeo (lvl (mXHeight 0)), modelFraming_mapHomeo_defect_zero (lvl (mXHeight 0))⟩
      | _ + 1, j => j.elim0
    minusTargetFraming := fun i j => match i, j with
      | 0, _ => ⟨(homeoCM (lvl (mBHeight 1))).comp modelGluedDisk, modelFraming_mapHomeo (lvl (mBHeight 1)), modelFraming_mapHomeo_defect_zero (lvl (mBHeight 1))⟩
      | _ + 1, j => j.elim0
    Xframing := fun _ j => j.elim0 }
def bActiveModelPackageR5F : PackageR5F bActiveModelSceneR5F :=
  { middle := bActiveModelMiddleR5F, ident := fun i v α => by change v α = v ((exchEquiv i).symm ((exchEquiv i) α)); rw [Equiv.symm_apply_apply]
    pass := bActiveModelPassR5F, towers := bActiveModelTowersR5F }
theorem bActiveModel_is_active : ActivePackageR5F bActiveModelSceneR5F := ⟨⟨0, by decide⟩, ⟨bActiveModelPackageR5F⟩⟩
theorem activePackageR5F_inhabited : ∃ S : Poincare4D.H3Y.H3SceneR5F, Poincare4D.H3Y.ActivePackageR5F S :=
  ⟨bActiveModelSceneR5F, bActiveModel_is_active⟩
theorem bActiveModel_obstruction_free :
    5 ≤ bActiveModelSceneR5F.slabCount ∧ (0 < bActiveModelSceneR5F.Bcount 1) ∧
    (∀ i, PathConnectedSpace (bActiveModelSceneR5F.Xmiddle i)) ∧
    (bActiveModelPackageR5F.middle.Bpair 1 0).first ≠ (bActiveModelPackageR5F.middle.Bpair 1 0).second ∧
    (∀ i x, bActiveModelSceneR5F.charBHeight i x = bActiveModelSceneR5F.Bcut1 i) ∧
    (∀ i x, bActiveModelSceneR5F.charXHeight i x = bActiveModelSceneR5F.Xcut1 i) ∧
    (∀ i, Bijective (bActiveModelSceneR5F.unverifiedMap i)) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _) (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.seamGauge
      (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.outerGauge) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _) (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.seamGauge
      (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.outerGauge) ∧
    (∀ i j, range (bActiveModelPackageR5F.middle.BminusCollar i j).frame ⊆ bActiveModelPackageR5F.middle.BminusCarrier i j) :=
  ⟨sceneR5F_slabCount_ge_five bActiveModelPackageR5F.middle, by decide, bActiveModelPackageR5F.middle.middle_connected,
   (bActiveModelPackageR5F.middle.Bpair 1 0).distinct, sceneR5F_blocks_nonconstant_characteristic_B bActiveModelPackageR5F.middle,
   sceneR5F_blocks_nonconstant_characteristic_X bActiveModelPackageR5F.middle, sceneR5F_nonsingular_of_ident bActiveModelPackageR5F,
   (sceneR5F_framing_gauge_extension bActiveModelPackageR5F).1, (sceneR5F_framing_gauge_extension bActiveModelPackageR5F).2.1,
   (sceneR5F_blocks_offTower_frames bActiveModelPackageR5F).2.1⟩
end Poincare4D.H3Y

/-! # AuditModelR18 — Gate-root, constant, and axiom audit for `LEAD-R18-C` (MODEL)
HONESTY LABEL: this audits a MODEL in `ModelFour` (`ℝ × ModelFour`) showing that the R5F
contract is coherent on a B-active configuration. It is NOT the anchored H2/H3 object and
closes no leaf of H3. -/

section GateRootChecks
open Set Function
open Poincare4D.H3Y

-- T1: exact inhabitedness signature
example : ∃ S : Poincare4D.H3Y.H3SceneR5F, Poincare4D.H3Y.ActivePackageR5F S :=
  Poincare4D.H3Y.activePackageR5F_inhabited

-- T2: closed terms with no hypotheses
example : Poincare4D.H3Y.H3SceneR5F :=
  Poincare4D.H3Y.bActiveModelSceneR5F

example : Poincare4D.H3Y.PackageR5F Poincare4D.H3Y.bActiveModelSceneR5F :=
  Poincare4D.H3Y.bActiveModelPackageR5F

example : Poincare4D.H3Y.ActivePackageR5F Poincare4D.H3Y.bActiveModelSceneR5F :=
  Poincare4D.H3Y.bActiveModel_is_active

-- T3: exact non-degeneracy / obstruction-free statement from brief
example :
    5 ≤ bActiveModelSceneR5F.slabCount ∧
    (0 < bActiveModelSceneR5F.Bcount 1) ∧
    (∀ i, PathConnectedSpace (bActiveModelSceneR5F.Xmiddle i)) ∧
    (bActiveModelPackageR5F.middle.Bpair 1 0).first ≠ (bActiveModelPackageR5F.middle.Bpair 1 0).second ∧
    (∀ i x, bActiveModelSceneR5F.charBHeight i x = bActiveModelSceneR5F.Bcut1 i) ∧
    (∀ i x, bActiveModelSceneR5F.charXHeight i x = bActiveModelSceneR5F.Xcut1 i) ∧
    (∀ i, Bijective (bActiveModelSceneR5F.unverifiedMap i)) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _)
      (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.seamGauge
      (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.outerGauge) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _)
      (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.seamGauge
      (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.outerGauge) ∧
    (∀ i j, range (bActiveModelPackageR5F.middle.BminusCollar i j).frame ⊆
      bActiveModelPackageR5F.middle.BminusCarrier i j) :=
  Poincare4D.H3Y.bActiveModel_obstruction_free

end GateRootChecks

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let localList := env.constants.map₂.toList
  for (n, ci) in localList do
    if ci.isAxiom || ci.isUnsafe || ci.isPartial then
      throwError "Prohibited local decl flag on {n}"
    if (n.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Generated recursion companion {n}"
  logInfo m!"ProbeTail5 local constant check passed: local_consts={localList.length}"

#print axioms Poincare4D.H3Y.activePackageR5F_inhabited
#print axioms Poincare4D.H3Y.bActiveModel_is_active
#print axioms Poincare4D.H3Y.bActiveModel_obstruction_free
