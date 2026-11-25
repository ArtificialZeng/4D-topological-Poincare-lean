import H3YModelNegHelper

/-! # H3YModelNegLift — Product lifting `liftOpen`, `addLift_step`, and segment helpers (MODEL)
Self-contained lifting and straight-line segment helpers used ONLY for proving `Pi1Negligible`
in the T2 B-active MODEL inhabitant (`bActiveModelPackageR5F`). -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y

def mk4 (p q : ℝ × ℝ) : Standard := ![p.1, p.2, q.1, q.2]

theorem continuous_mk4 {X : Type*} [TopologicalSpace X] {f g : X → ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => mk4 (f x) (g x)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst.comp hf
  · exact continuous_snd.comp hf
  · exact continuous_fst.comp hg
  · exact continuous_snd.comp hg

def liftOpen (P Q : Set (ℝ × ℝ)) : Set ModelFour :=
  {p | p.val.2 < 1 ∧ (p.val.1 0, p.val.1 1) ∈ P ∧ (p.val.1 2, p.val.1 3) ∈ Q}

theorem isOpen_liftOpen {P Q : Set (ℝ × ℝ)} (hP : IsOpen P) (hQ : IsOpen Q) :
    IsOpen (liftOpen P Q) := by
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
      exact ⟨by norm_num, (CP.H (u, _)).property,
        hQ sp.2.property.2.2 hq0 (by linarith [u.property.2]) u.property.1 (by ring)⟩
  have hcont : Continuous (fun sp : unitInterval × liftOpen P Q => (⟨liftHval CP q0 sp, hmemM sp⟩ : ModelFour)) := by
    have hfst : Continuous (fun sp : unitInterval × liftOpen P Q => sp.2.val.val.1) :=
      continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hc1 : Continuous (fun sp : unitInterval × liftOpen P Q =>
        (sp.2.val.val.1, (1 - 2 * sp.1.val) * sp.2.val.val.2)) :=
      hfst.prodMk ((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
        (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
    have hu : Continuous (fun sp : unitInterval × liftOpen P Q => clamp01 (2 * sp.1.val - 1)) :=
      continuous_clamp01.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)
    have hp' : Continuous (fun sp : unitInterval × liftOpen P Q =>
        (CP.H (clamp01 (2 * sp.1.val - 1), ⟨(sp.2.val.val.1 0, sp.2.val.val.1 1), sp.2.property.2.1⟩)).val) :=
      continuous_subtype_val.comp (CP.H.continuous.comp (hu.prodMk
        ((((continuous_apply 0).comp hfst).prodMk ((continuous_apply 1).comp hfst)).subtype_mk _)))
    have hq' : Continuous (fun sp : unitInterval × liftOpen P Q =>
        (1 - (clamp01 (2 * sp.1.val - 1)).val) • (sp.2.val.val.1 2, sp.2.val.val.1 3) +
        (clamp01 (2 * sp.1.val - 1)).val • q0) :=
      ((continuous_const.sub (continuous_subtype_val.comp hu)).smul
        (((continuous_apply 2).comp hfst).prodMk ((continuous_apply 3).comp hfst))).add
       ((continuous_subtype_val.comp hu).smul continuous_const)
    have hc2 : Continuous (fun sp : unitInterval × liftOpen P Q =>
        (mk4 (CP.H (clamp01 (2 * sp.1.val - 1), ⟨(sp.2.val.val.1 0, sp.2.val.val.1 1), sp.2.property.2.1⟩)).val
          ((1 - (clamp01 (2 * sp.1.val - 1)).val) • (sp.2.val.val.1 2, sp.2.val.val.1 3) +
          (clamp01 (2 * sp.1.val - 1)).val • q0), (0 : ℝ))) :=
      (continuous_mk4 hp' hq').prodMk continuous_const
    refine (Continuous.if_le hc1 hc2 (continuous_subtype_val.comp continuous_fst) continuous_const ?_).subtype_mk hmemM
    intro sp hsp; have hsp' : sp.1.val = 1 / 2 := hsp
    have hu0 : clamp01 (2 * sp.1.val - 1) = 0 := clamp01_of_nonpos (by linarith)
    exact Prod.ext (by ext i; rw [hu0, CP.h0]; fin_cases i <;> simp [mk4]) (by simp [hsp'])
  refine simplyConnected_of_contractible b
    ⟨fun sp => ⟨⟨liftHval CP q0 sp, hmemM sp⟩, hmem sp⟩, hcont.subtype_mk hmem⟩
    (fun x => Subtype.ext (Subtype.ext (by
      have hv : liftHval CP q0 (0, x) = ((0, x).2.val.val.1, (1 - 2 * ((0, x).1 : ℝ)) * (0, x).2.val.val.2) :=
        if_pos (by simp)
      have h0v : ((0, x).1 : ℝ) = 0 := by simp
      refine hv.trans (Prod.ext rfl ?_)
      rw [h0v]; dsimp; ring)))
    (fun x => Subtype.ext (Subtype.ext (by
      have hv : liftHval CP q0 (1, x) =
          (mk4 (CP.H (clamp01 (2 * ((1, x).1 : ℝ) - 1),
              ⟨((1, x).2.val.val.1 0, (1, x).2.val.val.1 1), (1, x).2.property.2.1⟩)).val
            ((1 - (clamp01 (2 * ((1, x).1 : ℝ) - 1)).val) • ((1, x).2.val.val.1 2, (1, x).2.val.val.1 3) +
              (clamp01 (2 * ((1, x).1 : ℝ) - 1)).val • q0), 0) :=
        if_neg (by simp; norm_num)
      refine hv.trans ?_
      have hu1 : clamp01 (2 * ((1, x).1 : ℝ) - 1) = 1 := clamp01_of_ge_one (by simp)
      rw [hu1, CP.h1]
      exact Prod.ext (by ext i; fin_cases i <;> simp [b, toModelFour0, mk4]) rfl)))

theorem addLift_step {W P_lift : Set ModelFour} {P Q : Set (ℝ × ℝ)}
    (hWo : IsOpen W) (hWsc : SimplyConnectedSet W) (hTop : Wtop ⊆ W)
    (hPo : IsOpen P) (hQo : IsOpen Q) (CP : ContractibleSet P)
    (hQc : Convex ℝ Q) {c : ℝ × ℝ} (hcQ : c ∈ Q) (hcOut : 1 / 4 < |c.1| ∨ 1 / 4 < |c.2|)
    (hPlift : P_lift = liftOpen P Q) (hSub : liftOpen P Q ⊆ Kmodelᶜ)
    (hJoin : ∀ x ∈ W ∩ liftOpen P Q,
      JoinedIn (W ∩ liftOpen P Q) x (toModelFour0 (mk4 (x.val.1 0, x.val.1 1) c))) :
    SimplyConnectedSet (W ∪ P_lift) := by
  rw [hPlift]
  refine simplyConnected_of_union hWo (isOpen_liftOpen hPo hQo) hWsc (simplyConnected_liftOpen CP hQc hcQ) ?_
  have hBaseMem : ∀ p ∈ P, toModelFour0 (mk4 p c) ∈ W ∩ liftOpen P Q := fun p hp =>
    ⟨hTop ⟨hSub ⟨by norm_num [toModelFour0], hp, hcQ⟩, Or.inr fun hcl => by
      dsimp [clU1, toModelFour0, mk4] at hcl
      rcases hcOut with h1 | h2 <;> linarith [hcl.2.2.1, hcl.2.2.2]⟩, ⟨by norm_num [toModelFour0], hp, hcQ⟩⟩
  refine ⟨toModelFour0 (mk4 CP.base.val c), hBaseMem _ CP.base.property, fun x hx => ?_⟩
  obtain ⟨γP, hγP⟩ := CP.isPathConnected.joinedIn CP.base.val CP.base.property (x.val.1 0, x.val.1 1) hx.2.2.1
  have hj1 : JoinedIn (W ∩ liftOpen P Q) (toModelFour0 (mk4 CP.base.val c))
      (toModelFour0 (mk4 (x.val.1 0, x.val.1 1) c)) :=
    ⟨⟨⟨fun t => toModelFour0 (mk4 (γP t) c), continuous_toModelFour0.comp (continuous_mk4 γP.continuous continuous_const)⟩,
      by change toModelFour0 (mk4 (γP 0) c) = _; rw [γP.source],
      by change toModelFour0 (mk4 (γP 1) c) = _; rw [γP.target]⟩, fun t => hBaseMem (γP t) (hγP t)⟩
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
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  ⟨⟨⟨fun u => ⟨(mk4 p ((1 - u.val) • q0 + u.val • q1), t), hm u⟩,
     ((continuous_mk4 continuous_const hcq).prodMk continuous_const).subtype_mk hm⟩,
    Subtype.ext (Prod.ext (by ext i; fin_cases i <;> simp [mk4]) rfl),
    Subtype.ext (Prod.ext (by ext i; fin_cases i <;> simp [mk4]) rfl)⟩, hS⟩

end Poincare4D.H3Y.Model
