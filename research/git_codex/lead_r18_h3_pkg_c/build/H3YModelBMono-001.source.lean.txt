import H3YModelNegHelper
import H3YModelLift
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
