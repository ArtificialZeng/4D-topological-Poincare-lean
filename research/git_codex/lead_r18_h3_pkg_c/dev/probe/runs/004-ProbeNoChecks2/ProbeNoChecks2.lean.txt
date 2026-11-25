import H3YModelTower
import Lean
noncomputable section
set_option autoImplicit false
set_option maxErrors 500

-- === BEGIN H3YModelNegHelper ===

/-! # H3YModelNegHelper — Contractibility and `Wtop` helpers (MODEL)
Self-contained helpers used ONLY for proving `Pi1Negligible` in the T2 B-active MODEL
inhabitant (`bActiveModelPackageR5F`). -/

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y

theorem convex_lt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    rw [ha0, hb1]; linarith
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx hap
    have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * c + b * c = c := by linear_combination c * hab
    linarith

theorem convex_gt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c < x) (hy : c < y) : c < a * x + b * y := by
  have h := convex_lt ha hb hab (neg_lt_neg hx) (neg_lt_neg hy); linarith

def clU1 : Set Standard :=
  {x | |x 0| ≤ 5 / 4 ∧ |x 1| ≤ 5 / 4 ∧ |x 2| ≤ 1 / 4 ∧ |x 3| ≤ 1 / 4}

theorem isClosed_clU1 : IsClosed clU1 :=
  (isClosed_le (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
   ((isClosed_le (continuous_abs.comp (continuous_apply 1)) continuous_const).inter
    ((isClosed_le (continuous_abs.comp (continuous_apply 2)) continuous_const).inter
     (isClosed_le (continuous_abs.comp (continuous_apply 3)) continuous_const)))

theorem U1_sub_clU1 : U1 ⊆ clU1 := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

def Kmodel : Set ModelFour :=
  range (toModelFour0 ∘ dStd) ∪ range (toModelFour0 ∘ aStd) ∪ modelTowerCarrier

theorem Kmodel_snd_zero {p : ModelFour} (hp : p ∈ Kmodel) : p.val.2 = 0 := by
  rcases hp with (⟨_, rfl⟩ | ⟨_, rfl⟩) | h
  · rfl
  · rfl
  · exact h.1

theorem isClosed_Kmodel : IsClosed Kmodel := by
  have hcS : IsCompact (univ : Set CompactTriadInterface.Sphere2) := by
    simpa [CompactTriadInterface.Sphere2] using
      isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have h1 : IsClosed (range (toModelFour0 ∘ dStd)) := by
    rw [← image_univ]; exact (hcS.image (continuous_toModelFour0.comp dStd.continuous)).isClosed
  have h2 : IsClosed (range (toModelFour0 ∘ aStd)) := by
    rw [← image_univ]; exact (hcS.image (continuous_toModelFour0.comp aStd.continuous)).isClosed
  have h3 : IsClosed modelTowerCarrier := by
    have hfst : Continuous (fun p : ModelFour => p.val.1) := continuous_fst.comp continuous_subtype_val
    have hsnd : Continuous (fun p : ModelFour => p.val.2) := continuous_snd.comp continuous_subtype_val
    have hmu : Continuous (fun p : ModelFour => mu (⟨p.val.1 0, p.val.1 1⟩ - c0)) :=
      continuous_mu.comp ((continuous_complex_mk
        ((continuous_apply 0).comp hfst) ((continuous_apply 1).comp hfst)).sub continuous_const)
    exact (isClosed_eq hsnd continuous_const).inter
      ((isClosed_le hmu continuous_const).inter
       ((isClosed_le (continuous_abs.comp ((continuous_apply 2).comp hfst)) continuous_const).inter
        (isClosed_le (continuous_abs.comp ((continuous_apply 3).comp hfst)) continuous_const)))
  exact (h1.union h2).union h3

def Mtop : Set ModelFour := {p | 0 < p.val.2 ∨ p.val.1 ∉ clU1}
def Wtop : Set ModelFour := Kmodelᶜ ∩ Mtop

theorem isOpen_Mtop : IsOpen Mtop := by
  have hcl : IsClosed {p : ModelFour | p.val.2 = 0 ∧ p.val.1 ∈ clU1} :=
    (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const).inter
      (isClosed_clU1.preimage (continuous_fst.comp continuous_subtype_val))
  have heq : Mtop = ({p : ModelFour | p.val.2 = 0 ∧ p.val.1 ∈ clU1})ᶜ := by
    ext p
    have hnn : 0 ≤ p.val.2 := by rcases p.property with h | h | ⟨-, h, -⟩ <;> linarith
    change (0 < p.val.2 ∨ p.val.1 ∉ clU1) ↔ ¬(p.val.2 = 0 ∧ p.val.1 ∈ clU1)
    constructor
    · rintro (hp | hnot) ⟨h0, hmem⟩
      · linarith
      · exact hnot hmem
    · intro h
      by_cases h0 : p.val.2 = 0
      · exact Or.inr (fun hmem => h ⟨h0, hmem⟩)
      · exact Or.inl (lt_of_le_of_ne hnn (Ne.symm h0))
  rw [heq]; exact hcl.isOpen_compl

theorem isOpen_Wtop : IsOpen Wtop := isClosed_Kmodel.isOpen_compl.inter isOpen_Mtop

def topBase : ModelFour := ⟨(0, 1), Or.inr (Or.inl rfl)⟩

theorem topBase_mem_Wtop : topBase ∈ Wtop :=
  ⟨fun h => by have := Kmodel_snd_zero h; norm_num [topBase] at this, Or.inl (by norm_num [topBase])⟩

private def topHval {S : Set ModelFour} (sp : unitInterval × S) : Standard × ℝ :=
  if sp.1.val ≤ 1 / 2 then (sp.2.val.val.1, (1 - 2 * sp.1.val) * sp.2.val.val.2 + 2 * sp.1.val)
  else ((2 - 2 * sp.1.val) • sp.2.val.val.1, 1)

theorem contract_top {S : Set ModelFour} (hSub : S ⊆ Mtop) (hTop : topBase ∈ S)
    (hLift : ∀ (p : ModelFour) (hp : p ∈ S) (s : unitInterval), 0 < s.val →
      (⟨(p.val.1, (1 - s.val) * p.val.2 + s.val), by
        rcases p.property with h0 | h1 | ⟨hn, ha, hb⟩
        · have hnot : p.val.1 ∉ U1 := fun hu =>
            (hSub hp).elim (fun hp0 => by linarith) (fun hc => hc (U1_sub_clU1 hu))
          exact Or.inr (Or.inr ⟨hnot, by nlinarith [s.property.1, s.property.2], by nlinarith [s.property.1, s.property.2]⟩)
        · exact Or.inr (Or.inl (by rw [h1]; ring))
        · exact Or.inr (Or.inr ⟨hn, by nlinarith [s.property.1, s.property.2], by nlinarith [s.property.1, s.property.2]⟩)⟩ : ModelFour) ∈ S)
    (hSlide : ∀ (x : Standard), (⟨(x, 1), Or.inr (Or.inl rfl)⟩ : ModelFour) ∈ S) :
    SimplyConnectedSet S := by
  have hmemM : ∀ sp : unitInterval × S, topHval sp ∈ ModelFourSet := fun sp => by
    unfold topHval; split_ifs with hs
    · rcases sp.2.val.property with h0 | h1 | ⟨hn, ha, hb⟩
      · by_cases hs0 : sp.1.val = 0
        · exact Or.inl (by rw [h0, hs0]; ring)
        · have hnot : sp.2.val.val.1 ∉ U1 := fun hu =>
            (hSub sp.2.property).elim (fun hp0 => by linarith) (fun hc => hc (U1_sub_clU1 hu))
          exact Or.inr (Or.inr ⟨hnot, by nlinarith [sp.1.property.1, hs], by nlinarith [sp.1.property.1, hs]⟩)
      · exact Or.inr (Or.inl (by rw [h1]; ring))
      · exact Or.inr (Or.inr ⟨hn, by nlinarith [sp.1.property.1, hs], by nlinarith [sp.1.property.1, hs]⟩)
    · exact Or.inr (Or.inl rfl)
  have hmem : ∀ sp : unitInterval × S, (⟨topHval sp, hmemM sp⟩ : ModelFour) ∈ S := fun sp => by
    by_cases hs : sp.1.val ≤ 1 / 2
    · by_cases hs0 : sp.1.val = 0
      · have heq : (⟨topHval sp, hmemM sp⟩ : ModelFour) = sp.2.val :=
          Subtype.ext (by unfold topHval; rw [ite_eq_left_iff.mpr (fun h => absurd hs h)]; exact Prod.ext rfl (by rw [hs0]; ring))
        rw [heq]; exact sp.2.property
      · have heq : (⟨topHval sp, hmemM sp⟩ : ModelFour) = ⟨(sp.2.val.val.1, (1 - 2 * sp.1.val) * sp.2.val.val.2 + 2 * sp.1.val), _⟩ :=
          Subtype.ext (by unfold topHval; rw [ite_eq_left_iff.mpr (fun h => absurd hs h)])
        rw [heq]; exact hLift sp.2.val sp.2.property ⟨2 * sp.1.val, by linarith [sp.1.property.1], by linarith⟩
          (by linarith [lt_of_le_of_ne sp.1.property.1 (Ne.symm hs0)])
    · have heq : (⟨topHval sp, hmemM sp⟩ : ModelFour) = ⟨((2 - 2 * sp.1.val) • sp.2.val.val.1, 1), Or.inr (Or.inl rfl)⟩ :=
        Subtype.ext (by unfold topHval; rw [ite_eq_right_iff.mpr (fun h => absurd h hs)])
      rw [heq]; exact hSlide _
  have hcont : Continuous (fun sp : unitInterval × S => (⟨topHval sp, hmemM sp⟩ : ModelFour)) := by
    have hc1 : Continuous (fun sp : unitInterval × S =>
        (sp.2.val.val.1, (1 - 2 * sp.1.val) * sp.2.val.val.2 + 2 * sp.1.val)) :=
      (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).prodMk
        (((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
          (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).add
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))
    have hc2 : Continuous (fun sp : unitInterval × S =>
        ((2 - 2 * sp.1.val) • sp.2.val.val.1, (1 : ℝ))) :=
      ((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).smul
        (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
        continuous_const
    refine (Continuous.if_le hc1 hc2 (continuous_subtype_val.comp continuous_fst) continuous_const ?_).subtype_mk hmemM
    intro sp hsp; have hsp' : sp.1.val = 1 / 2 := hsp
    exact Prod.ext (by rw [hsp']; norm_num) (by rw [hsp']; ring)
  refine simplyConnected_of_contractible ⟨topBase, hTop⟩
    ⟨fun sp => ⟨⟨topHval sp, hmemM sp⟩, hmem sp⟩, hcont.subtype_mk hmem⟩ (fun x => ?_) (fun x => ?_)
  · exact Subtype.ext (Subtype.ext (by
      change topHval (0, x) = x.val.val; unfold topHval
      rw [ite_eq_left_iff.mpr (fun h => absurd (by norm_num : (0 : ℝ) ≤ 1 / 2) h)]
      exact Prod.ext rfl (by dsimp; ring)))
  · exact Subtype.ext (Subtype.ext (by
      change topHval (1, x) = topBase.val; unfold topHval
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by norm_num : ¬((1 : ℝ) ≤ 1 / 2)))]
      exact Prod.ext (by dsimp [topBase]; norm_num) rfl))

theorem Mtop_simplyConnected : SimplyConnectedSet Mtop :=
  contract_top subset_rfl (Or.inl (by norm_num [topBase]))
    (fun p _ s hs => Or.inl (by
      have hnn : 0 ≤ p.val.2 := by rcases p.property with h | h | ⟨-, h, -⟩ <;> linarith
      nlinarith [s.property.2]))
    (fun _ => Or.inl (by norm_num))

theorem Wtop_simplyConnected : SimplyConnectedSet Wtop :=
  contract_top inter_subset_right topBase_mem_Wtop
    (fun p _ s hs => by
      have hnn : 0 ≤ p.val.2 := by rcases p.property with h | h | ⟨-, h, -⟩ <;> linarith
      have hpos : 0 < (1 - s.val) * p.val.2 + s.val := by nlinarith [s.property.2]
      exact ⟨fun hk => hpos.ne' (Kmodel_snd_zero hk), Or.inl hpos⟩)
    (fun _ => ⟨fun hk => by have := Kmodel_snd_zero hk; norm_num at this, Or.inl (by norm_num)⟩)

structure ContractibleSet {α : Type*} [TopologicalSpace α] (S : Set α) where
  base : S
  H : C(unitInterval × S, S)
  h0 : ∀ x : S, H (0, x) = x
  h1 : ∀ x : S, H (1, x) = base

theorem ContractibleSet.isPathConnected {α : Type*} [TopologicalSpace α] {S : Set α}
    (C : ContractibleSet S) : IsPathConnected S :=
  (simplyConnected_of_contractible C.base C.H C.h0 C.h1).1

def contractible_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {S : Set E} (hC : Convex ℝ S) {p : E} (hp : p ∈ S) :
    ContractibleSet S where
  base := ⟨p, hp⟩
  H := ⟨fun sx => ⟨(1 - sx.1.val) • sx.2.val + sx.1.val • p,
      hC sx.2.property hp (by linarith [sx.1.property.2]) sx.1.property.1 (by ring)⟩,
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add
     ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).subtype_mk _⟩
  h0 x := Subtype.ext (by simp)
  h1 x := Subtype.ext (by simp)

def contractible_homeo_image {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) {S : Set α} (C : ContractibleSet S) : ContractibleSet (e '' S) :=
  have hpre : ∀ y : (e '' S : Set β), e.symm y.val ∈ S := fun y => by
    rcases y.property with ⟨a, ha, he⟩; rwa [← he, e.symm_apply_apply]
  { base := ⟨e C.base.val, mem_image_of_mem e C.base.property⟩
    H := ⟨fun sy => ⟨e (C.H (sy.1, ⟨e.symm sy.2.val, hpre sy.2⟩)).val, mem_image_of_mem e (C.H _).property⟩,
      (e.continuous.comp (continuous_subtype_val.comp (C.H.continuous.comp
        (continuous_fst.prodMk ((e.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
          (fun sy => hpre sy.2)))))).subtype_mk _⟩
    h0 := fun y => Subtype.ext (by dsimp; rw [C.h0]; exact e.apply_symm_apply y.val)
    h1 := fun y => Subtype.ext (by dsimp; rw [C.h1]) }

end Poincare4D.H3Y.Model

-- === BEGIN H3YModelNegLift ===

/-! # H3YModelNegLift — Product lifting `liftOpen`, `addLift_step`, and segment helpers (MODEL)
Self-contained lifting and straight-line segment helpers used ONLY for proving `Pi1Negligible`
in the T2 B-active MODEL inhabitant (`bActiveModelPackageR5F`). -/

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
      change liftHval CP q0 (0, x) = x.val.val; unfold liftHval
      rw [ite_eq_left_iff.mpr (fun h => absurd (by norm_num : (0 : ℝ) ≤ 1 / 2) h)]
      exact Prod.ext rfl (by dsimp; ring))))
    (fun x => Subtype.ext (Subtype.ext (by
      change liftHval CP q0 (1, x) = b.val.val; unfold liftHval
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by norm_num : ¬((1 : ℝ) ≤ 1 / 2)))]
      dsimp [b, toModelFour0]
      have hu1 : clamp01 (2 * (1 : ℝ) - 1) = 1 := clamp01_of_ge_one (by norm_num)
      rw [hu1, CP.h1]
      exact Prod.ext (by ext i; fin_cases i <;> simp [mk4]) rfl)))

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

-- === BEGIN H3YModelNegDomains ===

/-! # H3YModelNegDomains — Contractible planar half-annulus & complex half-annulus (MODEL)
Self-contained planar domain helpers for the 25-set cover of `ModelFour \ Kmodel` used ONLY in
the T2 B-active MODEL inhabitant (`bActiveModelPackageR5F`). -/

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y

def halfAnnulus (s : ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| < 2 ∧ |p.2| < 2 ∧ 0 < s * p.2 ∧ R ^ 2 < p.1 ^ 2 + p.2 ^ 2}

theorem isOpen_halfAnnulus (s R : ℝ) : IsOpen (halfAnnulus s R) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
   ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
     (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2)))))

private theorem halfRho_pos {s R : ℝ} {p : ℝ × ℝ} (hp : p ∈ halfAnnulus s R) :
    0 < max |p.1| |p.2| := by
  have hsq : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_le_of_lt (sq_nonneg R) hp.2.2.2
  by_contra h
  have hle : max |p.1| |p.2| ≤ 0 := not_lt.mp h
  have h1 : p.1 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) hle) (abs_nonneg _))
  have h2 : p.2 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) hle) (abs_nonneg _))
  rw [h1, h2] at hsq; norm_num at hsq

private def hStep1 (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (((1 - u) + u * (3 / (2 * max |p.1| |p.2|))) * p.1,
   ((1 - u) + u * (3 / (2 * max |p.1| |p.2|))) * p.2)

private def hStep2 (s u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, (1 - u) * p.2 + u * (s * (3 / 2)))

private def hStep3 (s u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - u) * p.1, s * (3 / 2))

private def halfHfun (s : ℝ) {R : ℝ} (sp : unitInterval × halfAnnulus s R) : ℝ × ℝ :=
  if sp.1.val ≤ 1 / 2 then hStep1 (2 * sp.1.val) sp.2.val
  else if sp.1.val ≤ 3 / 4 then hStep2 s (4 * sp.1.val - 2) (hStep1 1 sp.2.val)
  else hStep3 s (4 * sp.1.val - 3) (hStep1 1 sp.2.val)

private theorem hStep1_mem {s R : ℝ} (u : ℝ) (hR0 : 0 < R) (hR1 : R ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ halfAnnulus s R) : hStep1 u p ∈ halfAnnulus s R := by
  have hRsq : R ^ 2 ≤ 1 := by nlinarith
  have hρ := halfRho_pos hp
  have hρlt : max |p.1| |p.2| < 2 := max_lt hp.1 hp.2.1
  let α := (1 - u) + u * (3 / (2 * max |p.1| |p.2|))
  have hαpos : 0 < α := by
    have h1 : 0 < 3 / (2 * max |p.1| |p.2|) := by positivity
    by_cases hu : u = 0
    · dsimp [α]; rw [hu]; norm_num
    · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
      dsimp [α]; linarith [mul_pos hup h1]
  have hαρ : α * max |p.1| |p.2| = (1 - u) * max |p.1| |p.2| + u * (3 / 2) := by
    dsimp [α]; field_simp [hρ.ne']
  have hαρ_lt : α * max |p.1| |p.2| < 2 := by
    rw [hαρ]; exact convex_lt (by linarith) hu0 (by ring) hρlt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change |α * p.1| < 2
    rw [abs_mul, abs_of_pos hαpos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) hαpos.le) hαρ_lt
  · change |α * p.2| < 2
    rw [abs_mul, abs_of_pos hαpos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) hαpos.le) hαρ_lt
  · change 0 < s * (α * p.2)
    rw [show s * (α * p.2) = α * (s * p.2) by ring]; exact mul_pos hαpos hp.2.2.1
  · change R ^ 2 < (α * p.1) ^ 2 + (α * p.2) ^ 2
    by_cases hle : max |p.1| |p.2| ≤ 3 / 2
    · have h13 : 1 ≤ 3 / (2 * max |p.1| |p.2|) := (one_le_div (by positivity)).mpr (by linarith)
      have hα1 : 1 ≤ α := by dsimp [α]; linarith [mul_le_mul_of_nonneg_left h13 hu0]
      have hαsq : 1 ≤ α ^ 2 := by nlinarith
      rw [show (α * p.1) ^ 2 + (α * p.2) ^ 2 = α ^ 2 * (p.1 ^ 2 + p.2 ^ 2) by ring]
      linarith [hp.2.2.2, mul_le_mul_of_nonneg_right hαsq (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)]
    · have hgt : 3 / 2 < max |p.1| |p.2| := not_le.mp hle
      have hαρ_ge : 3 / 2 ≤ α * max |p.1| |p.2| := by
        rw [hαρ]; linarith [mul_le_mul_of_nonneg_left hgt.le (sub_nonneg.mpr hu1)]
      have hmax_sq : (α * max |p.1| |p.2|) ^ 2 ≤ (α * p.1) ^ 2 + (α * p.2) ^ 2 := by
        rcases le_total |p.1| |p.2| with h | h
        · rw [max_eq_right h, mul_pow, sq_abs]; linarith [sq_nonneg (α * p.1)]
        · rw [max_eq_left h, mul_pow, sq_abs]; linarith [sq_nonneg (α * p.2)]
      have h94 : (9 / 4 : ℝ) ≤ (α * max |p.1| |p.2|) ^ 2 := by
        have := sq_le_sq' (by linarith) hαρ_ge; linarith
      linarith

private theorem hStep1_one_max {s R : ℝ} {p : ℝ × ℝ} (hp : p ∈ halfAnnulus s R) :
    max |(hStep1 1 p).1| |(hStep1 1 p).2| = 3 / 2 := by
  have hρ := halfRho_pos hp
  have hα : (1 - (1 : ℝ)) + 1 * (3 / (2 * max |p.1| |p.2|)) = 3 / (2 * max |p.1| |p.2|) := by ring
  unfold hStep1; rw [hα, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 3 / (2 * max |p.1| |p.2|)),
    ← mul_max_of_nonneg _ _ (by positivity)]
  field_simp [hρ.ne']

private theorem halfHfun_mem {s R : ℝ} (hs : s = 1 ∨ s = -1) (hR0 : 0 < R) (hR1 : R ≤ 1)
    (sp : unitInterval × halfAnnulus s R) : halfHfun s sp ∈ halfAnnulus s R := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hRsq : R ^ 2 ≤ 1 := by nlinarith
  unfold halfHfun; split_ifs with h1 h2
  · exact hStep1_mem (2 * sp.1.val) hR0 hR1 (by linarith [sp.1.property.1]) (by linarith) sp.2.property
  · have hq := hStep1_mem 1 hR0 hR1 zero_le_one le_rfl sp.2.property
    have hm := hStep1_one_max sp.2.property
    let q := hStep1 1 sp.2.val
    let u := 4 * sp.1.val - 2
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hq1 : |q.1| ≤ 3 / 2 := hm ▸ le_max_left _ _
    have hq2 : |q.2| ≤ 3 / 2 := hm ▸ le_max_right _ _
    have hsy_pos : 0 < s * q.2 := hq.2.2.1
    have hsy_le : s * q.2 ≤ 3 / 2 := by
      rcases hs with rfl | rfl
      · linarith [(abs_le.mp hq2).2]
      · linarith [(abs_le.mp hq2).1]
    have hsy_new : s * ((1 - u) * q.2 + u * (s * (3 / 2))) = (1 - u) * (s * q.2) + u * (3 / 2) := by
      linear_combination (3 / 2 : ℝ) * u * hs2
    have hpos : 0 < s * ((1 - u) * q.2 + u * (s * (3 / 2))) := by
      rw [hsy_new]; exact convex_gt (by linarith) hu0 (by ring) hsy_pos (by norm_num)
    refine ⟨by change |q.1| < 2; linarith, ?_, hpos, ?_⟩
    · change |(1 - u) * q.2 + u * (s * (3 / 2))| < 2
      have habs : |(1 - u) * q.2 + u * (s * (3 / 2))| = s * ((1 - u) * q.2 + u * (s * (3 / 2))) := by
        rcases hs with rfl | rfl
        · have hp' : 0 < (1 - u) * q.2 + u * (1 * (3 / 2)) := by linarith
          rw [abs_of_pos hp']; ring
        · have hn' : (1 - u) * q.2 + u * (-1 * (3 / 2)) < 0 := by linarith
          rw [abs_of_neg hn']; ring
      rw [habs, hsy_new]
      linarith [mul_le_mul_of_nonneg_left hsy_le (sub_nonneg.mpr hu1)]
    · change R ^ 2 < q.1 ^ 2 + ((1 - u) * q.2 + u * (s * (3 / 2))) ^ 2
      have hsq_eq : ((1 - u) * q.2 + u * (s * (3 / 2))) ^ 2 = ((1 - u) * (s * q.2) + u * (3 / 2)) ^ 2 := by
        have h := congrArg (· ^ 2) hsy_new; rw [mul_pow, hs2, one_mul] at h; exact h
      rw [hsq_eq]
      have hle2 : s * q.2 ≤ (1 - u) * (s * q.2) + u * (3 / 2) := by
        linarith [mul_le_mul_of_nonneg_right hsy_le hu0]
      have hq2sq : q.2 ^ 2 = (s * q.2) ^ 2 := by rw [mul_pow, hs2, one_mul]
      have hsq_le : (s * q.2) ^ 2 ≤ ((1 - u) * (s * q.2) + u * (3 / 2)) ^ 2 := sq_le_sq' (by linarith) hle2
      linarith [hq.2.2.2]
  · have hm := hStep1_one_max sp.2.property
    let u := 4 * sp.1.val - 3
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith [sp.1.property.2]
    have hq1 : |(hStep1 1 sp.2.val).1| ≤ 3 / 2 := hm ▸ le_max_left _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · change |(1 - u) * (hStep1 1 sp.2.val).1| < 2
      rw [abs_mul, abs_of_nonneg (by linarith)]
      linarith [mul_le_mul_of_nonneg_left hq1 (sub_nonneg.mpr hu1)]
    · change |s * (3 / 2)| < 2; rcases hs with rfl | rfl <;> norm_num
    · change 0 < s * (s * (3 / 2)); rw [← mul_assoc, show s * s = s ^ 2 by ring, hs2]; norm_num
    · change R ^ 2 < ((1 - u) * (hStep1 1 sp.2.val).1) ^ 2 + (s * (3 / 2)) ^ 2
      have hnn := sq_nonneg ((1 - u) * (hStep1 1 sp.2.val).1)
      rw [show (s * (3 / 2)) ^ 2 = s ^ 2 * (9 / 4) by ring, hs2]; linarith

private theorem halfHfun_cont (s R : ℝ) : Continuous (halfHfun s (R := R)) := by
  have hp : Continuous (fun sp : unitInterval × halfAnnulus s R => sp.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hρ : Continuous (fun sp : unitInterval × halfAnnulus s R => max |sp.2.val.1| |sp.2.val.2|) :=
    (continuous_abs.comp (continuous_fst.comp hp)).max (continuous_abs.comp (continuous_snd.comp hp))
  have hc1 : Continuous (fun sp : unitInterval × halfAnnulus s R => hStep1 (2 * sp.1.val) sp.2.val) := by
    have hα : Continuous (fun sp : unitInterval × halfAnnulus s R =>
        (1 - 2 * sp.1.val) + 2 * sp.1.val * (3 / (2 * max |sp.2.val.1| |sp.2.val.2|))) :=
      (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).add
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_const.div (continuous_const.mul hρ) (fun sp => (mul_pos two_pos (halfRho_pos sp.2.property)).ne')))
    exact (hα.mul (continuous_fst.comp hp)).prodMk (hα.mul (continuous_snd.comp hp))
  have hs1 : Continuous (fun sp : unitInterval × halfAnnulus s R => hStep1 1 sp.2.val) := by
    have hα : Continuous (fun sp : unitInterval × halfAnnulus s R =>
        (1 - (1 : ℝ)) + 1 * (3 / (2 * max |sp.2.val.1| |sp.2.val.2|))) :=
      continuous_const.add (continuous_const.mul
        (continuous_const.div (continuous_const.mul hρ) (fun sp => (mul_pos two_pos (halfRho_pos sp.2.property)).ne')))
    exact (hα.mul (continuous_fst.comp hp)).prodMk (hα.mul (continuous_snd.comp hp))
  have hc2 : Continuous (fun sp : unitInterval × halfAnnulus s R => hStep2 s (4 * sp.1.val - 2) (hStep1 1 sp.2.val)) :=
    (continuous_fst.comp hs1).prodMk
      (((continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
        (continuous_snd.comp hs1)).add
       (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).mul continuous_const))
  have hc3 : Continuous (fun sp : unitInterval × halfAnnulus s R => hStep3 s (4 * sp.1.val - 3) (hStep1 1 sp.2.val)) :=
    ((continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
      (continuous_fst.comp hs1)).prodMk continuous_const
  exact Continuous.if_le hc1 (Continuous.if_le hc2 hc3 (continuous_subtype_val.comp continuous_fst) continuous_const
    (fun sp hsp => by
      have hsp' : sp.1.val = 3 / 4 := hsp
      exact Prod.ext (by dsimp [hStep2, hStep3]; rw [hsp']; ring) (by dsimp [hStep2, hStep3]; rw [hsp']; ring)))
    (continuous_subtype_val.comp continuous_fst) continuous_const
    (fun sp hsp => by
      have hsp' : sp.1.val = 1 / 2 := hsp
      rw [ite_eq_left_iff.mpr (fun h => absurd (by linarith : sp.1.val ≤ 3 / 4) h)]
      exact Prod.ext (by dsimp [hStep1, hStep2]; rw [hsp']; ring) (by dsimp [hStep1, hStep2]; rw [hsp']; ring))

def contractible_halfAnnulus {s R : ℝ} (hs : s = 1 ∨ s = -1) (hR0 : 0 < R) (hR1 : R ≤ 1) :
    ContractibleSet (halfAnnulus s R) where
  base := ⟨(0, s * (3 / 2)), by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hRsq : R ^ 2 ≤ 1 := by nlinarith
    refine ⟨by norm_num, by rcases hs with rfl | rfl <;> norm_num,
      by change 0 < s * (s * (3 / 2)); rw [← mul_assoc, show s * s = s ^ 2 by ring, hs2]; norm_num,
      by change R ^ 2 < 0 ^ 2 + (s * (3 / 2)) ^ 2; rw [mul_pow, hs2]; linarith⟩⟩
  H := ⟨fun sp => ⟨halfHfun s sp, halfHfun_mem hs hR0 hR1 sp⟩, (halfHfun_cont s R).subtype_mk _⟩
  h0 x := Subtype.ext (by
    change halfHfun s (0, x) = x.val; unfold halfHfun
    rw [ite_eq_left_iff.mpr (fun h => absurd (by norm_num : (0 : ℝ) ≤ 1 / 2) h)]
    exact Prod.ext (by dsimp [hStep1]; ring) (by dsimp [hStep1]; ring))
  h1 x := Subtype.ext (by
    change halfHfun s (1, x) = (0, s * (3 / 2)); unfold halfHfun
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by norm_num : ¬((1 : ℝ) ≤ 1 / 2))),
        ite_eq_right_iff.mpr (fun h => absurd h (by norm_num : ¬((1 : ℝ) ≤ 3 / 4)))]
    exact Prod.ext (by dsimp [hStep3]; ring) rfl)

def complexHalfAnnulus (s : ℝ) : Set ℂ :=
  {z | r0 < ‖z‖ ∧ ‖z‖ < 2 * r0 ∧ 0 < s * z.im}

theorem isOpen_complexHalfAnnulus (s : ℝ) : IsOpen (complexHalfAnnulus s) :=
  (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
     (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)))

private def cSt1 (u : ℝ) (z : ℂ) : ℂ :=
  ((((1 - u) + u * ((3 / 2 : ℝ) * r0 / ‖z‖) : ℝ) : ℂ) * z)

private def cSt2 (s u : ℝ) (z : ℂ) : ℂ :=
  ⟨(1 - u) * z.re, s * Real.sqrt (max 0 (((3 / 2 : ℝ) * r0) ^ 2 - ((1 - u) * z.re) ^ 2))⟩

private def cHalfHfun (s : ℝ) (sp : unitInterval × complexHalfAnnulus s) : ℂ :=
  if sp.1.val ≤ 1 / 2 then cSt1 (2 * sp.1.val) sp.2.val
  else cSt2 s (2 * sp.1.val - 1) (cSt1 1 sp.2.val)

private theorem cSt1_norm {s : ℝ} (u : ℝ) (hu0 : 0 ≤ u) (_ : u ≤ 1) {z : ℂ} (hz : z ∈ complexHalfAnnulus s) :
    ‖cSt1 u z‖ = (1 - u) * ‖z‖ + u * ((3 / 2 : ℝ) * r0) ∧ 0 < s * (cSt1 u z).im := by
  have hRmid : 0 < (3 / 2 : ℝ) * r0 := by positivity [r0_pos]
  have hzn : 0 < ‖z‖ := lt_trans r0_pos hz.1
  have hα : 0 < (1 - u) + u * ((3 / 2 : ℝ) * r0 / ‖z‖) := by
    have hr : 0 < (3 / 2 : ℝ) * r0 / ‖z‖ := div_pos hRmid hzn
    by_cases hu : u = 0
    · rw [hu]; norm_num
    · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
      linarith [mul_pos hup hr]
  constructor
  · unfold cSt1; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]; field_simp [hzn.ne']
  · have him : (cSt1 u z).im = ((1 - u) + u * ((3 / 2 : ℝ) * r0 / ‖z‖)) * z.im := by simp [cSt1]
    rw [him, show s * (((1 - u) + u * ((3 / 2 : ℝ) * r0 / ‖z‖)) * z.im) =
        ((1 - u) + u * ((3 / 2 : ℝ) * r0 / ‖z‖)) * (s * z.im) by ring]
    exact mul_pos hα hz.2.2

private theorem cHalfHfun_mem {s : ℝ} (hs : s = 1 ∨ s = -1)
    (sp : unitInterval × complexHalfAnnulus s) : cHalfHfun s sp ∈ complexHalfAnnulus s := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hRmid : 0 < (3 / 2 : ℝ) * r0 := by positivity [r0_pos]
  unfold cHalfHfun; split_ifs with h1
  · obtain ⟨hn, hi⟩ := cSt1_norm (2 * sp.1.val) (by linarith [sp.1.property.1]) (by linarith) sp.2.property
    exact ⟨by rw [hn]; exact convex_gt (by linarith) (by linarith [sp.1.property.1]) (by ring) sp.2.property.1 (by linarith [r0_pos]),
      by rw [hn]; exact convex_lt (by linarith) (by linarith [sp.1.property.1]) (by ring) sp.2.property.2.1 (by linarith [r0_pos]), hi⟩
  · obtain ⟨hn1, hi1⟩ := cSt1_norm 1 zero_le_one le_rfl sp.2.property
    simp only [sub_self, zero_mul, one_mul, zero_add] at hn1
    let w := cSt1 1 sp.2.val
    let u := 2 * sp.1.val - 1
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith [sp.1.property.2]
    have hre_sq : w.re ^ 2 + w.im ^ 2 = ((3 / 2 : ℝ) * r0) ^ 2 := by
      rw [← hn1, Complex.sq_norm, Complex.normSq_apply]; ring
    have him_pos : 0 < w.im ^ 2 := by
      have hp : (s * w.im) ^ 2 > 0 := sq_pos_of_pos hi1
      rw [mul_pow, hs2, one_mul] at hp; exact hp
    have h1u : (1 - u) ^ 2 ≤ 1 := by nlinarith
    have hmul : (1 - u) ^ 2 * w.re ^ 2 ≤ 1 * w.re ^ 2 := mul_le_mul_of_nonneg_right h1u (sq_nonneg _)
    have hrad_pos : 0 < ((3 / 2 : ℝ) * r0) ^ 2 - ((1 - u) * w.re) ^ 2 := by rw [mul_pow]; linarith
    have hmx : max 0 (((3 / 2 : ℝ) * r0) ^ 2 - ((1 - u) * w.re) ^ 2) =
        ((3 / 2 : ℝ) * r0) ^ 2 - ((1 - u) * w.re) ^ 2 := max_eq_right hrad_pos.le
    have hn2 : ‖cSt2 s u w‖ = (3 / 2 : ℝ) * r0 := by
      unfold cSt2; rw [hmx, Complex.norm_def, Complex.normSq_apply]; dsimp
      rw [show (s * Real.sqrt (((3 / 2 : ℝ) * r0) ^ 2 - ((1 - u) * w.re) ^ 2)) *
              (s * Real.sqrt (((3 / 2 : ℝ) * r0) ^ 2 - ((1 - u) * w.re) ^ 2)) =
            s ^ 2 * (Real.sqrt (((3 / 2 : ℝ) * r0) ^ 2 - ((1 - u) * w.re) ^ 2)) ^ 2 by ring,
        hs2, one_mul, Real.sq_sqrt hrad_pos.le]
      have heq : (1 - u) * w.re * ((1 - u) * w.re) + (((3 / 2 : ℝ) * r0) ^ 2 - ((1 - u) * w.re) ^ 2) =
          ((3 / 2 : ℝ) * r0) ^ 2 := by ring
      rw [heq, Real.sqrt_sq hRmid.le]
    refine ⟨by rw [hn2]; linarith [r0_pos], by rw [hn2]; linarith [r0_pos], ?_⟩
    change 0 < s * (s * Real.sqrt (max 0 (((3 / 2 : ℝ) * r0) ^ 2 - ((1 - u) * w.re) ^ 2)))
    rw [hmx, ← mul_assoc, show s * s = s ^ 2 by ring, hs2, one_mul]
    exact Real.sqrt_pos.mpr hrad_pos

private theorem cHalfHfun_cont {s : ℝ} (hs : s = 1 ∨ s = -1) : Continuous (cHalfHfun s) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hz : Continuous (fun sp : unitInterval × complexHalfAnnulus s => sp.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hc1 : Continuous (fun sp : unitInterval × complexHalfAnnulus s => cSt1 (2 * sp.1.val) sp.2.val) :=
    (Complex.continuous_ofReal.comp ((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).add
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_const.div (continuous_norm.comp hz) (fun sp => (lt_trans r0_pos sp.2.property.1).ne'))))).mul hz
  have hw : Continuous (fun sp : unitInterval × complexHalfAnnulus s => cSt1 1 sp.2.val) :=
    (Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
      (continuous_const.div (continuous_norm.comp hz) (fun sp => (lt_trans r0_pos sp.2.property.1).ne'))))).mul hz
  have hc2 : Continuous (fun sp : unitInterval × complexHalfAnnulus s => cSt2 s (2 * sp.1.val - 1) (cSt1 1 sp.2.val)) :=
    continuous_complex_mk
      ((continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
        (Complex.continuous_re.comp hw))
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub
        (((continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
          (Complex.continuous_re.comp hw)).pow 2)))))
  refine Continuous.if_le hc1 hc2 (continuous_subtype_val.comp continuous_fst) continuous_const fun sp hsp => ?_
  have hsp' : sp.1.val = 1 / 2 := hsp
  obtain ⟨hn1, hi1⟩ := cSt1_norm 1 zero_le_one le_rfl sp.2.property
  simp only [sub_self, zero_mul, one_mul, zero_add] at hn1
  let w := cSt1 1 sp.2.val
  have hre_sq : w.re ^ 2 + w.im ^ 2 = ((3 / 2 : ℝ) * r0) ^ 2 := by rw [← hn1, Complex.sq_norm, Complex.normSq_apply]; ring
  apply Complex.ext
  · simp [cSt1, cSt2, hsp']
  · have h1 : ((3 / 2 : ℝ) * r0) ^ 2 - w.re ^ 2 = (s * w.im) ^ 2 := by
      linear_combination hre_sq - w.im ^ 2 * hs2
    change (cSt1 (2 * sp.1.val) sp.2.val).im =
      s * Real.sqrt (max 0 (((3 / 2 : ℝ) * r0) ^ 2 - ((1 - (2 * sp.1.val - 1)) * w.re) ^ 2))
    rw [hsp', show (2 * (1 / 2 : ℝ)) = 1 by norm_num, show (1 - ((1 : ℝ) - 1)) * w.re = w.re by ring,
      h1, max_eq_right (sq_nonneg _), Real.sqrt_sq hi1.le]
    change w.im = s * (s * w.im); linear_combination -w.im * hs2

def contractible_complexHalfAnnulus {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ContractibleSet (complexHalfAnnulus s) where
  base := ⟨⟨0, s * ((3 / 2 : ℝ) * r0)⟩, by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hRmid : 0 < (3 / 2 : ℝ) * r0 := by positivity [r0_pos]
    have hn : ‖(⟨0, s * ((3 / 2 : ℝ) * r0)⟩ : ℂ)‖ = (3 / 2 : ℝ) * r0 := by
      rw [Complex.norm_def, Complex.normSq_apply]; dsimp
      rw [show 0 * 0 + s * ((3 / 2 : ℝ) * r0) * (s * ((3 / 2 : ℝ) * r0)) = ((3 / 2 : ℝ) * r0) ^ 2 by
        linear_combination ((3 / 2 : ℝ) * r0) ^ 2 * hs2, Real.sqrt_sq hRmid.le]
    exact ⟨by rw [hn]; linarith [r0_pos], by rw [hn]; linarith [r0_pos],
      by change 0 < s * (s * ((3 / 2 : ℝ) * r0)); rw [← mul_assoc, show s * s = s ^ 2 by ring, hs2]; linarith⟩⟩
  H := ⟨fun sp => ⟨cHalfHfun s sp, cHalfHfun_mem hs sp⟩, (cHalfHfun_cont hs).subtype_mk _⟩
  h0 x := Subtype.ext (by
    change cHalfHfun s (0, x) = x.val; unfold cHalfHfun
    rw [ite_eq_left_iff.mpr (fun h => absurd (by norm_num : (0 : ℝ) ≤ 1 / 2) h)]
    simp [cSt1])
  h1 x := Subtype.ext (by
    have hRmid : 0 ≤ (3 / 2 : ℝ) * r0 := by positivity [r0_pos]
    change cHalfHfun s (1, x) = ⟨0, s * ((3 / 2 : ℝ) * r0)⟩; unfold cHalfHfun
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by norm_num : ¬((1 : ℝ) ≤ 1 / 2)))]
    unfold cSt2; apply Complex.ext <;> dsimp
    · ring
    · rw [show (1 - (2 * (1 : ℝ) - 1)) * (cSt1 1 x.val).re = 0 by ring,
        zero_pow (by norm_num), sub_zero, max_eq_right (sq_nonneg _), Real.sqrt_sq hRmid])

end Poincare4D.H3Y.Model

-- === BEGIN H3YModelNegligible ===

/-! # H3YModelNegligible — `Pi1Negligible` helpers for `ModelFour` and `M2` (MODEL)
Proves `modelFour_simplyConnected`, box convexity helpers, and `join_Wtop_x2`.
Used ONLY for the T2 B-active MODEL inhabitant (`bActiveModelPackageR5F`). -/

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y
open Poincare4D.Section10Skeleton (Pi1Negligible)

def Bbox : Set (ℝ × ℝ) := {q | |q.1| < 3 / 8 ∧ |q.2| < 3 / 8}
def Qx2 (lo hi : ℝ) : Set (ℝ × ℝ) := {q | lo < q.1 ∧ q.1 < hi ∧ |q.2| < 3 / 8}
def Qx3 (lo hi : ℝ) : Set (ℝ × ℝ) := {q | |q.1| < 3 / 8 ∧ lo < q.2 ∧ q.2 < hi}
def Qquad (s2 s3 : ℝ) : Set (ℝ × ℝ) := {q | 0 < s2 * q.1 ∧ |q.1| < 3 / 8 ∧ 0 < s3 * q.2 ∧ |q.2| < 3 / 8}

theorem isOpen_Bbox : IsOpen Bbox :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)

theorem convex_Bbox : Convex ℝ Bbox := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · change |a * x.1 + b * y.1| < 3 / 8
    calc |a * x.1 + b * y.1| ≤ a * |x.1| + b * |y.1| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.1) (b * y.1)
      _ < 3 / 8 := convex_lt ha hb hab hx.1 hy.1
  · change |a * x.2 + b * y.2| < 3 / 8
    calc |a * x.2 + b * y.2| ≤ a * |x.2| + b * |y.2| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x.2) (b * y.2)
      _ < 3 / 8 := convex_lt ha hb hab hx.2 hy.2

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
  · refine (step_seg q (5 / 16, 5 / 16) hxL.2.2 hcB (fun _ ht0' hc => ?_) (fun _ htp hu => ?_)).trans (step_down _ hcB hcOut)
    · dsimp [clU1, mk4] at hc
      rcases hpOut with ⟨-, h | h⟩ | ⟨hlt, -⟩
      · linarith [hc.1]
      · linarith [hc.2.1]
      · linarith
    · dsimp [U1, mk4] at hu
      rcases hpOut with ⟨ht0', -⟩ | ⟨-, h | h⟩
      · linarith
      · linarith [hu.1]
      · linarith [hu.2.1]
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
    ⟨Or.inr (fun h => by have h1 := h.2.2.1; change |(5 / 16 : ℝ)| ≤ 1 / 4 at h1; norm_num at h1),
     ⟨by norm_num [toModelFour0], hp, by constructor <;> norm_num⟩⟩
  refine ⟨toModelFour0 (mk4 (0, 0) (5 / 16, 5 / 16)), hBaseMem _ (by constructor <;> norm_num), fun x hx => ?_⟩
  obtain ⟨γP, hγP⟩ := hCP0.isPathConnected.joinedIn (0, 0) (by constructor <;> norm_num) (x.val.1 0, x.val.1 1) hx.2.2.1
  have hj1 : JoinedIn (Mtop ∩ liftOpen P0 Bbox) (toModelFour0 (mk4 (0, 0) (5 / 16, 5 / 16)))
      (toModelFour0 (mk4 (x.val.1 0, x.val.1 1) (5 / 16, 5 / 16))) :=
    ⟨⟨⟨fun t => toModelFour0 (mk4 (γP t) (5 / 16, 5 / 16)), continuous_toModelFour0.comp (continuous_mk4 γP.continuous continuous_const)⟩,
      by change toModelFour0 (mk4 (γP 0) _) = _; rw [γP.source],
      by change toModelFour0 (mk4 (γP 1) _) = _; rw [γP.target]⟩, fun t => hBaseMem (γP t) (hγP t)⟩
  exact hj1.trans (join_Mtop_B (fun _ hy => hy) hx.1 hx.2).symm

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
    apply hnot
    refine ⟨hu.1, hu.2.1, ?_, by
      have hq2 := hu.2.2.2; change |(1 - u.val) * q.2 + u.val * q.2| < 1 / 4 at hq2
      rwa [show (1 - u.val) * q.2 + u.val * q.2 = q.2 by ring] at hq2⟩
    have hqu := hu.2.2.1; change |(1 - u.val) * q.1 + u.val * (s * (5 / 16))| < 1 / 4 at hqu
    have hsq : 0 < s * q.1 := hQs q hxL.2.2
    have hsu : s * ((1 - u.val) * q.1 + u.val * (s * (5 / 16))) = (1 - u.val) * (s * q.1) + u.val * (5 / 16) := by
      linear_combination (5 / 16 : ℝ) * u.val * hs2
    have hpos : 0 < s * ((1 - u.val) * q.1 + u.val * (s * (5 / 16))) := by
      rw [hsu]; exact convex_gt (by linarith [u.property.2]) u.property.1 (by ring) hsq (by norm_num)
    rw [hq1_abs _ hpos, hsu] at hqu
    rw [show mk4 p q 2 = q.1 from rfl, hq1_abs _ hsq]
    by_contra hge
    have hle := mul_le_mul_of_nonneg_left (not_lt.mp hge) (sub_nonneg.mpr u.property.2)
    linarith [u.property.1]
  have hseg1_notCl : ∀ u : unitInterval, t = 0 → mk4 p ((1 - u.val) • q + u.val • (s * (5 / 16), q.2)) ∉ clU1 := by
    intro u ht0' hc
    have hnot : mk4 p q ∉ clU1 := fun h => by
      rw [mk4_eq_self] at h
      rcases hxW.2 with hp | hn
      · linarith
      · exact hn h
    apply hnot
    refine ⟨hc.1, hc.2.1, ?_, by
      have hq2 := hc.2.2.2; change |(1 - u.val) * q.2 + u.val * q.2| ≤ 1 / 4 at hq2
      rwa [show (1 - u.val) * q.2 + u.val * q.2 = q.2 by ring] at hq2⟩
    have hqu := hc.2.2.1; change |(1 - u.val) * q.1 + u.val * (s * (5 / 16))| ≤ 1 / 4 at hqu
    have hsq : 0 < s * q.1 := hQs q hxL.2.2
    have hsu : s * ((1 - u.val) * q.1 + u.val * (s * (5 / 16))) = (1 - u.val) * (s * q.1) + u.val * (5 / 16) := by
      linear_combination (5 / 16 : ℝ) * u.val * hs2
    have hpos : 0 < s * ((1 - u.val) * q.1 + u.val * (s * (5 / 16))) := by
      rw [hsu]; exact convex_gt (by linarith [u.property.2]) u.property.1 (by ring) hsq (by norm_num)
    rw [hq1_abs _ hpos, hsu] at hqu
    rw [show mk4 p q 2 = q.1 from rfl, hq1_abs _ hsq]
    by_contra hgt
    have hgt' := convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) (not_le.mp hgt) (by norm_num : (1 / 4 : ℝ) < 5 / 16)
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

end Poincare4D.H3Y.Model

-- === BEGIN H3YModelNegChain ===

/-! # H3YModelNegChain — Monotonicity step lemmas & `modelM2_negligible` (MODEL)
Self-contained step helpers for `modelB_negligible` and proof of
`Pi1Negligible (X := ModelFour) (range modelM2Sphere)` used ONLY for the T2 B-active MODEL. -/

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y
open Poincare4D.Section10Skeleton (Pi1Negligible)
open Poincare4D.CompactTriadInterface (Sphere2)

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
    by_contra hge
    have hle := mul_le_mul_of_nonneg_left (not_lt.mp hge) (sub_nonneg.mpr u.property.2)
    linarith [u.property.1]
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
    by_contra hgt
    have hgt' := convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) (not_le.mp hgt) (by norm_num : (1 / 4 : ℝ) < 5 / 16)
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
  · exact join_Mtop_B (fun y hy => ⟨hTop ⟨hSub hy.2, hy.1⟩, hy.2⟩) hxw.2 hx.2
  · have ht0 : x.val.2 = 0 := by
      have hnn : 0 ≤ x.val.2 := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
      by_contra hne; exact hxw ⟨hSub hx.2, Or.inl (lt_of_le_of_ne hnn (Ne.symm hne))⟩
    have hxEq : x = toModelFour0 (mk4 (x.val.1 0, x.val.1 1) (x.val.1 2, x.val.1 3)) :=
      Subtype.ext (Prod.ext (mk4_eq_self _).symm ht0)
    rw [hxEq] at hx hxw ⊢
    exact seg_q (S := W ∩ liftOpen P Bbox) (x.val.1 0, x.val.1 1) (x.val.1 2, x.val.1 3) (5 / 16, 5 / 16) 0
      (fun _ => Or.inl rfl) fun u => by
      have hq' : (1 - u.val) • (x.val.1 2, x.val.1 3) + u.val • ((5 / 16 : ℝ), (5 / 16 : ℝ)) ∈ Bbox :=
        convex_Bbox hx.2.2.2 (by constructor <;> norm_num) (by linarith [u.property.2]) u.property.1 (by ring)
      exact And.intro (hB _ _ hx.1 hxw _ hq') ⟨by norm_num [toModelFour0], hx.2.2.1, hq'⟩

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
  · exact join_Wtop_x2 hs hQc hQs hcQ hmidQ (fun y hy => ⟨hTop hy.1, hy.2⟩) hSub hxw hx.2
  · have ht0 : x.val.2 = 0 := by
      have hnn : 0 ≤ x.val.2 := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
      by_contra hne; exact hxw ⟨hSub hx.2, Or.inl (lt_of_le_of_ne hnn (Ne.symm hne))⟩
    set p := (x.val.1 0, x.val.1 1); set q := (x.val.1 2, x.val.1 3)
    have hxEq : x = toModelFour0 (mk4 p q) := Subtype.ext (Prod.ext (mk4_eq_self _).symm ht0)
    rw [hxEq] at hx hxw ⊢
    have hj1 := seg_q (S := W ∩ liftOpen P Q) p q (s * (5 / 16), q.2) 0 (fun _ => Or.inl rfl) fun u => by
      have hq' : (1 - u.val) • q + u.val • (s * (5 / 16), q.2) = ((1 - u.val) * q.1 + u.val * (s * (5 / 16)), q.2) := by
        apply Prod.ext <;> simp <;> ring
      have hqQ : (1 - u.val) • q + u.val • (s * (5 / 16), q.2) ∈ Q :=
        hQc hx.2.2.2 (hmidQ q hx.2.2.2) (by linarith [u.property.2]) u.property.1 (by ring)
      exact And.intro (by rw [hq']; exact hM p q hx.1 hxw (hQs q hx.2.2.2) u) ⟨by norm_num [toModelFour0], hx.2.2.1, hqQ⟩
    have hj2 := seg_q (S := W ∩ liftOpen P Q) p (s * (5 / 16), q.2) (s * (5 / 16), c3) 0 (fun _ => Or.inl rfl) fun u => by
      have hqQ : (1 - u.val) • (s * (5 / 16), q.2) + u.val • (s * (5 / 16), c3) ∈ Q :=
        hQc (hmidQ q hx.2.2.2) hcQ (by linarith [u.property.2]) u.property.1 (by ring)
      have hL : toModelFour0 (mk4 p ((1 - u.val) • (s * (5 / 16), q.2) + u.val • (s * (5 / 16), c3))) ∈ liftOpen P Q :=
        ⟨by norm_num [toModelFour0], hx.2.2.1, hqQ⟩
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
  intro x hx
  by_cases hxw : x ∈ Wtop
  · exact join_Wtop_x3 hs hQc hQs hcQ hmidQ (fun y hy => ⟨hTop hy.1, hy.2⟩) hSub hxw hx.2
  · have ht0 : x.val.2 = 0 := by
      have hnn : 0 ≤ x.val.2 := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
      by_contra hne; exact hxw ⟨hSub hx.2, Or.inl (lt_of_le_of_ne hnn (Ne.symm hne))⟩
    set p := (x.val.1 0, x.val.1 1); set q := (x.val.1 2, x.val.1 3)
    have hxEq : x = toModelFour0 (mk4 p q) := Subtype.ext (Prod.ext (mk4_eq_self _).symm ht0)
    rw [hxEq] at hx hxw ⊢
    have hj1 := seg_q (S := W ∩ liftOpen P Q) p q (q.1, s * (5 / 16)) 0 (fun _ => Or.inl rfl) fun u => by
      have hq' : (1 - u.val) • q + u.val • (q.1, s * (5 / 16)) = (q.1, (1 - u.val) * q.2 + u.val * (s * (5 / 16))) := by
        apply Prod.ext <;> simp <;> ring
      have hqQ : (1 - u.val) • q + u.val • (q.1, s * (5 / 16)) ∈ Q :=
        hQc hx.2.2.2 (hmidQ q hx.2.2.2) (by linarith [u.property.2]) u.property.1 (by ring)
      exact And.intro (by rw [hq']; exact hM p q hx.1 hxw (hQs q hx.2.2.2) u) ⟨by norm_num [toModelFour0], hx.2.2.1, hqQ⟩
    have hj2 := seg_q (S := W ∩ liftOpen P Q) p (q.1, s * (5 / 16)) (c2, s * (5 / 16)) 0 (fun _ => Or.inl rfl) fun u => by
      have hqQ : (1 - u.val) • (q.1, s * (5 / 16)) + u.val • (c2, s * (5 / 16)) ∈ Q :=
        hQc (hmidQ q hx.2.2.2) hcQ (by linarith [u.property.2]) u.property.1 (by ring)
      have hL : toModelFour0 (mk4 p ((1 - u.val) • (q.1, s * (5 / 16)) + u.val • (c2, s * (5 / 16)))) ∈ liftOpen P Q :=
        ⟨by norm_num [toModelFour0], hx.2.2.1, hqQ⟩
      refine And.intro (hTop ⟨hSub hL, Or.inr fun hc => ?_⟩) hL
      have h1 := hc.2.2.2; change |(1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16))| ≤ 1 / 4 at h1
      rw [show (1 - u.val) * (s * (5 / 16)) + u.val * (s * (5 / 16)) = s * (5 / 16) by ring, h516] at h1; norm_num at h1
    exact hj1.trans hj2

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
      have : CompactSpace Sphere2 := isCompact_univ_iff.mp hcomp
      exact (hs.isCompact.image modelM2Sphere.continuous).isClosed)
  have hv := congrArg (fun p : ModelFour => p.val.1) h
  apply Subtype.ext; ext k; fin_cases k
  · have h0 := congrFun hv 0
    change 10 + (s1 : EuclideanSpace ℝ (Fin 3)).ofLp 0 = 10 + (s2 : EuclideanSpace ℝ (Fin 3)).ofLp 0 at h0
    change (s1 : EuclideanSpace ℝ (Fin 3)).ofLp 0 = (s2 : EuclideanSpace ℝ (Fin 3)).ofLp 0
    linarith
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
    have hL : toModelFour0 (mk4 p (5 / 16, 5 / 16)) ∈ Abot := ⟨by norm_num [toModelFour0], hp, by constructor <;> norm_num⟩
    ⟨⟨disjoint_right.mp hdisj hL, Or.inr (fun h => by have h1 := h.2.2.1; change |(5 / 16 : ℝ)| ≤ 1 / 4 at h1; norm_num at h1)⟩, hL⟩
  refine ⟨toModelFour0 (mk4 (0, 0) (5 / 16, 5 / 16)), hBaseMem _ (by constructor <;> norm_num), fun x hx => ?_⟩
  obtain ⟨γP, hγP⟩ := hCP0.isPathConnected.joinedIn (0, 0) (by constructor <;> norm_num) (x.val.1 0, x.val.1 1) hx.2.2.1
  have hj1 : JoinedIn (Atop ∩ Abot) (toModelFour0 (mk4 (0, 0) (5 / 16, 5 / 16)))
      (toModelFour0 (mk4 (x.val.1 0, x.val.1 1) (5 / 16, 5 / 16))) :=
    ⟨⟨⟨fun t => toModelFour0 (mk4 (γP t) (5 / 16, 5 / 16)), continuous_toModelFour0.comp (continuous_mk4 γP.continuous continuous_const)⟩,
      by change toModelFour0 (mk4 (γP 0) _) = _; rw [γP.source],
      by change toModelFour0 (mk4 (γP 1) _) = _; rw [γP.target]⟩, fun t => hBaseMem (γP t) (hγP t)⟩
  exact hj1.trans (join_Mtop_B (fun y hy => ⟨⟨disjoint_right.mp hdisj hy.2, hy.1⟩, hy.2⟩) hx.1.2 hx.2).symm

theorem modelM2_negligible : Pi1Negligible (X := ModelFour) (range modelM2Sphere) :=
  pi1Negligible_of_simplyConnected modelFour_simplyConnected modelM2_compl_simplyConnected

end Poincare4D.H3Y.Model

-- === BEGIN H3YModelBMono ===

/-! # H3YModelBMono — Monotonicity propagation & planar domain definitions (MODEL)
Part 1 of the 25-set union chain proving `modelB_negligible` for the T2 B-active MODEL
inhabitant (`bActiveModelPackageR5F`). -/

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
    X2Mono (liftOpen P (Qx2 lo hi)) s := fun p q h _ _ u => by
  dsimp [liftOpen, toModelFour0, mk4, Qx2] at h ⊢
  rcases hs with rfl | rfl
  · obtain ⟨_, hlt, rfl⟩ := hlo rfl
    exact ⟨by norm_num, h.2.1,
      convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.1 (by linarith),
      convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.1 (by norm_num),
      h.2.2.2.2⟩
  · obtain ⟨rfl, hlt, _⟩ := hhi rfl
    exact ⟨by norm_num, h.2.1,
      convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.1 (by norm_num),
      convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.1 (by linarith),
      h.2.2.2.2⟩

theorem X2Mono_Qx2_opp (P : Set (ℝ × ℝ)) {lo hi s : ℝ}
    (hopp : ∀ q ∈ Qx2 lo hi, s * q.1 ≤ 0) : X2Mono (liftOpen P (Qx2 lo hi)) s :=
  fun _ q h _ hsq _ => (not_lt.mpr (hopp q h.2.2) hsq).elim

theorem X2Mono_Qx3 (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hs : s = 1 ∨ s = -1) :
    X2Mono (liftOpen P (Qx3 lo hi)) s := fun _ q h _ _ u => by
  dsimp [liftOpen, toModelFour0, mk4, Qx3] at h ⊢
  have h516 : |s * (5 / 16 : ℝ)| < 3 / 8 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨by norm_num, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2⟩
  calc |(1 - u.val) * q.1 + u.val * (s * (5 / 16))|
      ≤ (1 - u.val) * |q.1| + u.val * |s * (5 / 16)| := by
        simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.property.2), abs_of_nonneg u.property.1] using
          abs_add_le ((1 - u.val) * q.1) (u.val * (s * (5 / 16)))
    _ < 3 / 8 := convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.1 h516

theorem X3Mono_Wtop (s : ℝ) : X3Mono Wtop s := fun _ _ h hn => (hn h).elim
theorem X3Mono_union {W1 W2 : Set ModelFour} {s : ℝ} (h1 : X3Mono W1 s) (h2 : X3Mono W2 s) :
    X3Mono (W1 ∪ W2) s :=
  fun p q h hn hsq u => h.elim (fun ha => Or.inl (h1 p q ha hn hsq u)) (fun hb => Or.inr (h2 p q hb hn hsq u))
theorem X3Mono_liftB (P : Set (ℝ × ℝ)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    X3Mono (liftOpen P Bbox) s := fun _ q h _ _ u => by
  dsimp [liftOpen, toModelFour0, mk4, Bbox] at h ⊢
  have h516 : |s * (5 / 16 : ℝ)| < 3 / 8 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨by norm_num, h.2.1, h.2.2.1, ?_⟩
  calc |(1 - u.val) * q.2 + u.val * (s * (5 / 16))|
      ≤ (1 - u.val) * |q.2| + u.val * |s * (5 / 16)| := by
        simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.property.2), abs_of_nonneg u.property.1] using
          abs_add_le ((1 - u.val) * q.2) (u.val * (s * (5 / 16)))
    _ < 3 / 8 := convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2 h516

theorem X3Mono_Qx2 (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hs : s = 1 ∨ s = -1) :
    X3Mono (liftOpen P (Qx2 lo hi)) s := fun _ q h _ _ u => by
  dsimp [liftOpen, toModelFour0, mk4, Qx2] at h ⊢
  have h516 : |s * (5 / 16 : ℝ)| < 3 / 8 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨by norm_num, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  calc |(1 - u.val) * q.2 + u.val * (s * (5 / 16))|
      ≤ (1 - u.val) * |q.2| + u.val * |s * (5 / 16)| := by
        simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.property.2), abs_of_nonneg u.property.1] using
          abs_add_le ((1 - u.val) * q.2) (u.val * (s * (5 / 16)))
    _ < 3 / 8 := convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.2 h516

theorem X3Mono_Qx3 (P : Set (ℝ × ℝ)) {lo hi s : ℝ} (hs : s = 1 ∨ s = -1)
    (hlo : s = 1 → 0 ≤ lo ∧ lo < 5 / 16 ∧ hi = 3 / 8)
    (hhi : s = -1 → lo = -3 / 8 ∧ -5 / 16 < hi ∧ hi ≤ 0) :
    X3Mono (liftOpen P (Qx3 lo hi)) s := fun _ _ h _ _ u => by
  dsimp [liftOpen, toModelFour0, mk4, Qx3] at h ⊢
  rcases hs with rfl | rfl
  · obtain ⟨_, hlt, rfl⟩ := hlo rfl
    exact ⟨by norm_num, h.2.1, h.2.2.1,
      convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.1 (by linarith),
      convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.2 (by norm_num)⟩
  · obtain ⟨rfl, hlt, _⟩ := hhi rfl
    exact ⟨by norm_num, h.2.1, h.2.2.1,
      convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.1 (by norm_num),
      convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) h.2.2.2.2 (by linarith)⟩

theorem X3Mono_Qx3_opp (P : Set (ℝ × ℝ)) {lo hi s : ℝ}
    (hopp : ∀ q ∈ Qx3 lo hi, s * q.2 ≤ 0) : X3Mono (liftOpen P (Qx3 lo hi)) s :=
  fun _ q h _ hsq _ => (not_lt.mpr (hopp q h.2.2) hsq).elim

theorem X3Mono_Qquad (P : Set (ℝ × ℝ)) {s2 s3 s : ℝ} (hs : s = 1 ∨ s = -1)
    (hs3 : s3 = 1 ∨ s3 = -1) : X3Mono (liftOpen P (Qquad s2 s3)) s := fun _ q h _ hsq u => by
  dsimp [liftOpen, toModelFour0, mk4, Qquad] at h ⊢
  rcases hs with rfl | rfl <;> rcases hs3 with rfl | rfl
  · have hp : 0 < (1 - u.val) * q.2 + u.val * (1 * (5 / 16)) :=
      convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) (by linarith [h.2.2.2.2.1]) (by norm_num)
    refine ⟨by norm_num, h.2.1, h.2.2.1, h.2.2.2.1, by linarith, ?_⟩
    rw [abs_of_pos hp]
    exact convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) (abs_lt.mp h.2.2.2.2.2).2 (by norm_num)
  · linarith [h.2.2.2.2.1, hsq]
  · linarith [h.2.2.2.2.1, hsq]
  · have hn : (1 - u.val) * q.2 + u.val * (-1 * (5 / 16)) < 0 :=
      convex_lt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) (by linarith [h.2.2.2.2.1]) (by norm_num)
    refine ⟨by norm_num, h.2.1, h.2.2.1, h.2.2.2.1, by linarith, ?_⟩
    rw [abs_of_neg hn]
    have hgt := convex_gt (sub_nonneg.mpr u.property.2) u.property.1 (by ring) (abs_lt.mp h.2.2.2.2.2).1 (by norm_num : (-3 / 8 : ℝ) < -1 * (5 / 16))
    linarith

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
      have hid : a * x.1 ^ 2 + b * y.1 ^ 2 - (a * x.1 + b * y.1) ^ 2 = a * b * (x.1 - y.1) ^ 2 := by
        have ha' : a = 1 - b := by linarith
        subst ha'; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x.1 - y.1)]
    have h2 : (a * x.2 + b * y.2) ^ 2 ≤ a * x.2 ^ 2 + b * y.2 ^ 2 := by
      have hid : a * x.2 ^ 2 + b * y.2 ^ 2 - (a * x.2 + b * y.2) ^ 2 = a * b * (x.2 - y.2) ^ 2 := by
        have ha' : a = 1 - b := by linarith
        subst ha'; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x.2 - y.2)]
    have h3 := convex_lt ha hb hab hx.2.2.2.2 hy.2.2.2.2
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
  have heq : Qx2 lo hi = {q : ℝ × ℝ | lo < q.1 ∧ q.1 < hi ∧ -(3 / 8) < q.2 ∧ q.2 < 3 / 8} := by ext q; simp [Qx2, abs_lt]
  rw [heq]; exact convex_Ioo_prod
theorem convQx3 (lo hi : ℝ) : Convex ℝ (Qx3 lo hi) := by
  have heq : Qx3 lo hi = {q : ℝ × ℝ | -(3 / 8) < q.1 ∧ q.1 < 3 / 8 ∧ lo < q.2 ∧ q.2 < hi} := by
    ext q; simp [Qx3, abs_lt, and_assoc]
  rw [heq]; exact convex_Ioo_prod
theorem convQq {s2 s3 : ℝ} (_ : s2 = 1 ∨ s2 = -1) (_ : s3 = 1 ∨ s3 = -1) : Convex ℝ (Qquad s2 s3) := by
  intro x hx y hy a b ha hb hab
  have hB := convex_Bbox ⟨hx.2.1, hx.2.2.2⟩ ⟨hy.2.1, hy.2.2.2⟩ ha hb hab
  refine ⟨?_, hB.1, ?_, hB.2⟩
  · change 0 < s2 * (a * x.1 + b * y.1)
    rw [show s2 * (a * x.1 + b * y.1) = a * (s2 * x.1) + b * (s2 * y.1) by ring]
    exact convex_gt ha hb hab hx.1 hy.1
  · change 0 < s3 * (a * x.2 + b * y.2)
    rw [show s3 * (a * x.2 + b * y.2) = a * (s3 * x.2) + b * (s3 * y.2) by ring]
    exact convex_gt ha hb hab hx.2.2.1 hy.2.2.1

end Poincare4D.H3Y.Model

-- === BEGIN H3YModelBStage ===

/-! # H3YModelBStage — Stages A–D simply-connected union `Wfinal` (MODEL)
Part 2 of the 25-set union chain proving `modelB_negligible` for the T2 B-active MODEL
inhabitant (`bActiveModelPackageR5F`). -/

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y

theorem mu_half_pair {a b : ℝ} (h : mu (⟨a, b⟩ - c0) ≤ 1 / 2) :
    1 / 4 ≤ b ∧ a ^ 2 + b ^ 2 ≤ 9 / 16 := mu_le_half_bounds h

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
  (fun _ hp _ _ h => by linarith [hp.2.2.2.1, (mu_half_pair h.1).1])
theorem hSubA2 : liftOpen (halfAnnulus (-1) 1) Bbox ⊆ Kmodelᶜ := liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => h)
  (fun _ hp _ _ h => by linarith [hp.2.2.1, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2, h.1])
  (fun _ hp _ _ h => by linarith [hp.2.2.1, (mu_half_pair h.1).1])
theorem hSubA3 : liftOpen (halfAnnulus 1 1) Bbox ⊆ Kmodelᶜ := liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => h)
  (fun _ hp _ _ h => by linarith [hp.2.2.1, h.1]) (fun _ hp _ _ h => by linarith [hp.2.2.2, h.1])
  (fun _ hp _ _ h => by linarith [hp.2.2.2, (mu_half_pair h.1).2])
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
    (fun _ hp _ _ ht => by have hb := (mu_half_pair ht.1).2; linarith [hp.2.2.2])
theorem hSubQ {s2 s3 : ℝ} (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) :
    liftOpen P_ca (Qquad s2 s3) ⊆ Kmodelᶜ :=
  liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨h.1, h.2.1⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩)
    (fun _ h => ⟨h.2.1, h.2.2.2⟩) (fun _ _ q h hd => by rcases h3 with rfl | rfl <;> linarith [h.2.2.1, hd.2])
    (fun _ _ q h ha => by rcases h2 with rfl | rfl <;> linarith [h.1, ha.2])
    (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_half_pair ht.1).1])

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
      (X3Mono_liftB P_ni hs)) (X3Mono_liftB (halfAnnulus (-1) 1) hs)) (X3Mono_liftB (halfAnnulus 1 1) hs))
      (X3Mono_liftB (Pshad false 1) hs)) (X3Mono_liftB (Pshad false (-1)) hs))
      (X3Mono_liftB (Pshad true 1) hs)) (X3Mono_liftB (Pshad true (-1)) hs)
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
    (hSubB (fun q h => ⟨abs_lt.mpr ⟨h.1, by linarith [h.2.1]⟩, h.2.2⟩) (fun q h => Or.inl (by rw [abs_of_neg (by linarith [h.2.1])]; linarith [h.2.1])))
  have hB2o := hB1o.union (isOpen_liftOpen (openHD 0 2) (openQx2 (-3 / 8) (-1 / 8)))
  have hB2x3p := X3Mono_union (X3Mono_union hAx3p
    (X3Mono_Qx2 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inl rfl)))
    (X3Mono_Qx2 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inl rfl))
  have hB2x3m := X3Mono_union (X3Mono_union hAx3m
    (X3Mono_Qx2 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inr rfl)))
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
    (hSubB (fun q h => ⟨h.1, abs_lt.mpr ⟨h.2.1, by linarith [h.2.2]⟩⟩) (fun q h => Or.inr (by rw [abs_of_neg (by linarith [h.2.2])]; linarith [h.2.2])))
  have hBo := hB3o.union (isOpen_liftOpen (openHD 0 2) (openQx3 (-3 / 8) (-1 / 8)))
  have hBt : Wtop ⊆ WB := hAt.trans (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h))))
  have hBx2p : X2Mono WB 1 := X2Mono_union (X2Mono_union (X2Mono_union (X2Mono_union hAx2p
    (X2Mono_Qx2 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inl rfl) (fun _ => ⟨by norm_num, by norm_num, rfl⟩) (fun h => by norm_num at h)))
    (X2Mono_Qx2_opp P_dp (lo := -3 / 8) (hi := -1 / 8) (fun q h => by linarith [h.2.1])))
    (X2Mono_Qx3 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inl rfl)))
    (X2Mono_Qx3 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inl rfl))
  have hBx2m : X2Mono WB (-1) := X2Mono_union (X2Mono_union (X2Mono_union (X2Mono_union hAx2m
    (X2Mono_Qx2_opp P_dp (lo := 1 / 8) (hi := 3 / 8) (fun q h => by linarith [h.1])))
    (X2Mono_Qx2 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inr rfl) (fun h => by norm_num at h) (fun _ => ⟨rfl, by norm_num, by norm_num⟩)))
    (X2Mono_Qx3 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inr rfl)))
    (X2Mono_Qx3 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inr rfl))
  have hBx3p : X3Mono WB 1 := X3Mono_union (X3Mono_union hB2x3p
    (X3Mono_Qx3 P_dp (lo := 1 / 8) (hi := 3 / 8) (Or.inl rfl) (fun _ => ⟨by norm_num, by norm_num, rfl⟩) (fun h => by norm_num at h)))
    (X3Mono_Qx3_opp P_dp (lo := -3 / 8) (hi := -1 / 8) (fun q h => by linarith [h.2.2]))
  have hBx3m : X3Mono WB (-1) := X3Mono_union (X3Mono_union hB2x3m
    (X3Mono_Qx3_opp P_dp (lo := 1 / 8) (hi := 3 / 8) (fun q h => by linarith [h.2.1])))
    (X3Mono_Qx3 P_dp (lo := -3 / 8) (hi := -1 / 8) (Or.inr rfl) (fun h => by norm_num at h) (fun _ => ⟨rfl, by norm_num, by norm_num⟩))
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
    (hSubC (Or.inl rfl) (fun q h => ⟨abs_lt.mpr ⟨h.1, by linarith [h.2.1]⟩, by linarith [h.2.1]⟩))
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
    (hSubC (Or.inr rfl) (fun q h => ⟨abs_lt.mpr ⟨h.1, by linarith [h.2.1]⟩, by linarith [h.2.1]⟩))
  exact ⟨hC3o.union (isOpen_liftOpen (isOpen_halfAnnulus (-1) (3 / 4)) (openQx2 (-3 / 8) 0)), hCs,
    hBt.trans (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h)))),
    X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union hBx3p
      (X3Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := 0) (hi := 3 / 8) (Or.inl rfl)))
      (X3Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := -3 / 8) (hi := 0) (Or.inl rfl)))
      (X3Mono_Qx2 (halfAnnulus (-1) (3 / 4)) (lo := 0) (hi := 3 / 8) (Or.inl rfl)))
      (X3Mono_Qx2 (halfAnnulus (-1) (3 / 4)) (lo := -3 / 8) (hi := 0) (Or.inl rfl)),
    X3Mono_union (X3Mono_union (X3Mono_union (X3Mono_union hBx3m
      (X3Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := 0) (hi := 3 / 8) (Or.inr rfl)))
      (X3Mono_Qx2 (halfAnnulus 1 (3 / 4)) (lo := -3 / 8) (hi := 0) (Or.inr rfl)))
      (X3Mono_Qx2 (halfAnnulus (-1) (3 / 4)) (lo := 0) (hi := 3 / 8) (Or.inr rfl)))
      (X3Mono_Qx2 (halfAnnulus (-1) (3 / 4)) (lo := -3 / 8) (hi := 0) (Or.inr rfl))⟩

theorem Wfinal_simplyConnected : SimplyConnectedSet Wfinal := by
  obtain ⟨hCo, hCsc, hCt, hCx3p, hCx3m⟩ := WC_props
  have addD3p (W : Set ModelFour) (hWo : IsOpen W) (hWsc : SimplyConnectedSet W) (hWt : Wtop ⊆ W)
      (hM3p : X3Mono W 1) (hM3m : X3Mono W (-1)) (P : Set (ℝ × ℝ)) (hPo : IsOpen P) (CP : ContractibleSet P)
      (hP2 : ∀ p ∈ P, |p.1| < 2 ∧ |p.2| < 2 ∧ p.2 < 1 / 4) (hA : ∀ p ∈ P, p.1 ^ 2 + p.2 ^ 2 ≠ 1) :
      IsOpen (W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0)) ∧
      SimplyConnectedSet (W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0)) ∧
      Wtop ⊆ W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0) ∧
      X3Mono (W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0)) 1 ∧
      X3Mono (W ∪ liftOpen P (Qx3 0 (3 / 8)) ∪ liftOpen P (Qx3 (-3 / 8) 0)) (-1) := by
    have hsp := liftOpen_sub_Kcompl (fun p h => ⟨(hP2 p h).1, (hP2 p h).2.1⟩)
      (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.1, hd.2]) (fun p hp _ _ ha => hA p hp ha.1)
      (fun p hp _ _ ht => by linarith [(hP2 p hp).2.2, (mu_half_pair ht.1).1])
    have hsm := liftOpen_sub_Kcompl (fun p h => ⟨(hP2 p h).1, (hP2 p h).2.1⟩)
      (fun q h => ⟨h.1, abs_lt.mpr ⟨h.2.1, by linarith [h.2.2]⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.2, hd.2]) (fun p hp _ _ ha => hA p hp ha.1)
      (fun p hp _ _ ht => by linarith [(hP2 p hp).2.2, (mu_half_pair ht.1).1])
    have h1 := step_x3 (Or.inl rfl) hWo hWsc hWt hM3p hPo (openQx3 0 (3 / 8)) CP (convQx3 0 (3 / 8))
      (fun q h => by linarith [h.2.1]) (by simp [Qx3]; norm_num : ((0 : ℝ), (1 : ℝ) * (5 / 16)) ∈ Qx3 0 (3 / 8))
      (fun q h => ⟨h.1, by norm_num, by norm_num⟩) hsp
    have h1o := hWo.union (isOpen_liftOpen hPo (openQx3 0 (3 / 8)))
    have h2 := step_x3 (Or.inr rfl) h1o h1 (hWt.trans subset_union_left)
      (X3Mono_union hM3m (X3Mono_Qx3_opp P (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.2.1])))
      hPo (openQx3 (-3 / 8) 0) CP (convQx3 (-3 / 8) 0)
      (fun q h => by linarith [h.2.2]) (by simp [Qx3]; norm_num : ((0 : ℝ), (-1 : ℝ) * (5 / 16)) ∈ Qx3 (-3 / 8) 0)
      (fun q h => ⟨h.1, by norm_num, by norm_num⟩) hsm
    exact ⟨h1o.union (isOpen_liftOpen hPo (openQx3 (-3 / 8) 0)), h2, hWt.trans (subset_union_left.trans subset_union_left),
      X3Mono_union (X3Mono_union hM3p (X3Mono_Qx3 P (lo := 0) (hi := 3 / 8) (Or.inl rfl) (fun _ => ⟨le_rfl, by norm_num, rfl⟩) (fun h => by norm_num at h)))
        (X3Mono_Qx3_opp P (lo := -3 / 8) (hi := 0) (fun q h => by linarith [h.2.2])),
      X3Mono_union (X3Mono_union hM3m (X3Mono_Qx3_opp P (lo := 0) (hi := 3 / 8) (fun q h => by linarith [h.2.1])))
        (X3Mono_Qx3 P (lo := -3 / 8) (hi := 0) (Or.inr rfl) (fun h => by norm_num at h) (fun _ => ⟨rfl, by norm_num, le_rfl⟩))⟩
  obtain ⟨hD1o, hD1sc, hD1t, hD1p, hD1m⟩ := addD3p WC hCo hCsc hCt hCx3p hCx3m P_ci (openHD (-2) (1 / 4))
    (contractible_of_convex (convex_halfDisk (-2) (1 / 4)) (by simp [P_ci]; norm_num : ((0 : ℝ), (0 : ℝ)) ∈ P_ci))
    (fun _ h => ⟨h.1, h.2.1, h.2.2.2.1⟩) (fun _ h => ne_of_lt h.2.2.2.2)
  obtain ⟨hD2o, hD2sc, hD2t, hD2p, hD2m⟩ := addD3p _ hD1o hD1sc hD1t hD1p hD1m P_cr (openRect 1 2 (-2) (1 / 4))
    (contractible_of_convex convex_Ioo_prod (by simp [P_cr]; norm_num : ((3 / 2 : ℝ), (0 : ℝ)) ∈ P_cr))
    (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩, h.2.2.2⟩)
    (fun _ h => ne_of_gt (by nlinarith [h.1]))
  obtain ⟨hD3o, hD3sc, hD3t, hD3p, hD3m⟩ := addD3p _ hD2o hD2sc hD2t hD2p hD2m P_cl (openRect (-2) (-1) (-2) (1 / 4))
    (contractible_of_convex convex_Ioo_prod (by simp [P_cl]; norm_num : ((-3 / 2 : ℝ), (0 : ℝ)) ∈ P_cl))
    (fun _ h => ⟨abs_lt.mpr ⟨h.1, by linarith [h.2.1]⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩, h.2.2.2⟩)
    (fun _ h => ne_of_gt (by nlinarith [h.2.1]))
  have hCP_ca := contractible_of_convex (convex_Ioo_prod (a1 := -2) (b1 := 2) (a2 := -2) (b2 := 1 / 4))
    (by simp [P_ca]; norm_num : ((0 : ℝ), (0 : ℝ)) ∈ P_ca)
  have hQ1 := step_x3 (Or.inl rfl) hD3o hD3sc hD3t hD3p (openRect (-2) 2 (-2) (1 / 4)) (openQq 1 1) hCP_ca
    (convQq (Or.inl rfl) (Or.inl rfl)) (fun _ h => h.2.2.1) (by simp [Qquad]; norm_num : ((5 / 16 : ℝ), (1 : ℝ) * (5 / 16)) ∈ Qquad 1 1)
    (fun q h => ⟨h.1, h.2.1, by norm_num, by norm_num⟩) (hSubQ (Or.inl rfl) (Or.inl rfl))
  have hQ1o := hD3o.union (isOpen_liftOpen (openRect (-2) 2 (-2) (1 / 4)) (openQq 1 1))
  have hQ2 := step_x3 (Or.inl rfl) hQ1o hQ1 (hD3t.trans subset_union_left)
    (X3Mono_union hD3p (X3Mono_Qquad P_ca (s2 := 1) (s3 := 1) (Or.inl rfl) (Or.inl rfl)))
    (openRect (-2) 2 (-2) (1 / 4)) (openQq (-1) 1) hCP_ca
    (convQq (Or.inr rfl) (Or.inl rfl)) (fun _ h => h.2.2.1) (by simp [Qquad]; norm_num : ((-5 / 16 : ℝ), (1 : ℝ) * (5 / 16)) ∈ Qquad (-1) 1)
    (fun q h => ⟨h.1, h.2.1, by norm_num, by norm_num⟩) (hSubQ (Or.inr rfl) (Or.inl rfl))
  have hQ2o := hQ1o.union (isOpen_liftOpen (openRect (-2) 2 (-2) (1 / 4)) (openQq (-1) 1))
  have hQ3 := step_x3 (Or.inr rfl) hQ2o hQ2 (hD3t.trans (subset_union_left.trans subset_union_left))
    (X3Mono_union (X3Mono_union hD3m (X3Mono_Qquad P_ca (s2 := 1) (s3 := 1) (Or.inr rfl) (Or.inl rfl)))
      (X3Mono_Qquad P_ca (s2 := -1) (s3 := 1) (Or.inr rfl) (Or.inl rfl)))
    (openRect (-2) 2 (-2) (1 / 4)) (openQq 1 (-1)) hCP_ca
    (convQq (Or.inl rfl) (Or.inr rfl)) (fun _ h => h.2.2.1) (by simp [Qquad]; norm_num : ((5 / 16 : ℝ), (-1 : ℝ) * (5 / 16)) ∈ Qquad 1 (-1))
    (fun q h => ⟨h.1, h.2.1, by norm_num, by norm_num⟩) (hSubQ (Or.inl rfl) (Or.inr rfl))
  have hQ3o := hQ2o.union (isOpen_liftOpen (openRect (-2) 2 (-2) (1 / 4)) (openQq 1 (-1)))
  exact step_x3 (Or.inr rfl) hQ3o hQ3 (hD3t.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    (X3Mono_union (X3Mono_union (X3Mono_union hD3m (X3Mono_Qquad P_ca (s2 := 1) (s3 := 1) (Or.inr rfl) (Or.inl rfl)))
      (X3Mono_Qquad P_ca (s2 := -1) (s3 := 1) (Or.inr rfl) (Or.inl rfl)))
      (X3Mono_Qquad P_ca (s2 := 1) (s3 := -1) (Or.inr rfl) (Or.inr rfl)))
    (openRect (-2) 2 (-2) (1 / 4)) (openQq (-1) (-1)) hCP_ca
    (convQq (Or.inr rfl) (Or.inr rfl)) (fun _ h => h.2.2.1) (by simp [Qquad]; norm_num : ((-5 / 16 : ℝ), (-1 : ℝ) * (5 / 16)) ∈ Qquad (-1) (-1))
    (fun q h => ⟨h.1, h.2.1, by norm_num, by norm_num⟩) (hSubQ (Or.inr rfl) (Or.inr rfl))

end Poincare4D.H3Y.Model

-- === BEGIN H3YModelBCompl ===

/-! # H3YModelBCompl — Exact coverage `Wfinal = Kmodelᶜ` and `modelB_negligible` (MODEL)
Part 3 of the 25-set union chain proving `modelB_negligible : Pi1Negligible (X := ModelFour) Kmodel`
for the T2 B-active MODEL inhabitant (`bActiveModelPackageR5F`). -/

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y
open Poincare4D.Section10Skeleton (Pi1Negligible)

private theorem WA_sub_Kcompl : WA ⊆ Kmodelᶜ := by
  intro x hx; unfold WA at hx
  rcases hx with ((((((hx | hx) | hx) | hx) | hx) | hx) | hx) | hx
  · exact hx.1
  · exact hSubA1 hx
  · exact hSubA2 hx
  · exact hSubA3 hx
  · exact hSubShad false (Or.inl rfl) hx
  · exact hSubShad false (Or.inr rfl) hx
  · exact hSubShad true (Or.inl rfl) hx
  · exact hSubShad true (Or.inr rfl) hx

private theorem WB_sub_Kcompl : WB ⊆ Kmodelᶜ := by
  intro x hx; unfold WB at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact WA_sub_Kcompl hx
  · exact hSubB (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, h.2.2⟩) (fun q h => Or.inl (by rw [abs_of_pos (by linarith [h.1])]; exact h.1)) hx
  · exact hSubB (fun q h => ⟨abs_lt.mpr ⟨h.1, by linarith [h.2.1]⟩, h.2.2⟩) (fun q h => Or.inl (by rw [abs_of_neg (by linarith [h.2.1])]; linarith [h.2.1])) hx
  · exact hSubB (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩) (fun q h => Or.inr (by rw [abs_of_pos (by linarith [h.2.1])]; exact h.2.1)) hx
  · exact hSubB (fun q h => ⟨h.1, abs_lt.mpr ⟨h.2.1, by linarith [h.2.2]⟩⟩) (fun q h => Or.inr (by rw [abs_of_neg (by linarith [h.2.2])]; linarith [h.2.2])) hx

private theorem WC_sub_Kcompl : WC ⊆ Kmodelᶜ := by
  intro x hx; unfold WC at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact WB_sub_Kcompl hx
  · exact hSubC (Or.inl rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, by linarith [h.1]⟩) hx
  · exact hSubC (Or.inl rfl) (fun q h => ⟨abs_lt.mpr ⟨h.1, by linarith [h.2.1]⟩, by linarith [h.2.1]⟩) hx
  · exact hSubC (Or.inr rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, by linarith [h.1]⟩) hx
  · exact hSubC (Or.inr rfl) (fun q h => ⟨abs_lt.mpr ⟨h.1, by linarith [h.2.1]⟩, by linarith [h.2.1]⟩) hx

private theorem WD_sub_Kcompl : WD ⊆ Kmodelᶜ := by
  intro x hx; unfold WD at hx
  rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx) | hx
  · exact WC_sub_Kcompl hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.1, hd.2]) (fun _ hp _ _ ha => by linarith [hp.2.2.2.2, ha.1])
      (fun _ hp _ _ ht => by linarith [hp.2.2.2.1, (mu_half_pair ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨h.2.1, by linarith [h.2.2]⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.2, hd.2]) (fun _ hp _ _ ha => by linarith [hp.2.2.2.2, ha.1])
      (fun _ hp _ _ ht => by linarith [hp.2.2.2.1, (mu_half_pair ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩)
      (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.1, hd.2]) (fun _ hp _ _ ha => by nlinarith [hp.1, ha.1])
      (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_half_pair ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩)
      (fun q h => ⟨h.1, abs_lt.mpr ⟨h.2.1, by linarith [h.2.2]⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.2, hd.2]) (fun _ hp _ _ ha => by nlinarith [hp.1, ha.1])
      (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_half_pair ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨h.1, by linarith [h.2.1]⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩)
      (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.1, hd.2]) (fun _ hp _ _ ha => by nlinarith [hp.2.1, ha.1])
      (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_half_pair ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨h.1, by linarith [h.2.1]⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩)
      (fun q h => ⟨h.1, abs_lt.mpr ⟨h.2.1, by linarith [h.2.2]⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.2, hd.2]) (fun _ hp _ _ ha => by nlinarith [hp.2.1, ha.1])
      (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_half_pair ht.1).1]) hx

theorem Wfinal_eq_Kcompl : Wfinal = Kmodelᶜ := by
  ext x; constructor
  · intro hx; unfold Wfinal at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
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
        obtain ⟨s, hs⟩ := (dStd_mem_U2_iff hU2).mpr ((mem_modelD_iff _).mpr ⟨hd.1, hd.2⟩)
        exact ⟨s, Subtype.ext (Prod.ext hs ht0.symm)⟩)))
      have hnotA : ¬(x.val.1 0 ^ 2 + x.val.1 1 ^ 2 = 1 ∧ x.val.1 2 = 0) := fun ha => hxK (Or.inl (Or.inr (by
        obtain ⟨s, hs⟩ := (aStd_mem_U2_iff hU2).mpr ((mem_modelA_iff _).mpr ⟨ha.1, ha.2⟩)
        exact ⟨s, Subtype.ext (Prod.ext hs ht0.symm)⟩)))
      have hnotT : ¬(mu (⟨x.val.1 0, x.val.1 1⟩ - c0) ≤ 1 / 2 ∧ |x.val.1 2| ≤ 1 / 8 ∧ |x.val.1 3| ≤ 1 / 8) :=
        fun ht => hxK (Or.inr ⟨ht0, ht.1, ht.2.1, ht.2.2⟩)
      rcases lt_trichotomy (x.val.1 1) 0 with h1n | h1z | h1p
      · rcases lt_trichotomy (x.val.1 0 ^ 2 + x.val.1 1 ^ 2) 1 with hrn | hrz | hrp
        · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, (abs_lt.mp hU2.2.1).1, h1n, hrn⟩, hB⟩)))))))
        · have hx2ne : x.val.1 2 ≠ 0 := fun h => hnotA ⟨hrz, h⟩
          rcases lt_or_gt_of_ne hx2ne with h2n | h2p
          · exact inWC x (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, ⟨(abs_lt.mp hU2.2.2.1).1, h2n, hU2.2.2.2⟩⟩)
          · exact inWC x (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, ⟨h2p, (abs_lt.mp hU2.2.2.1).2, hU2.2.2.2⟩⟩))
        · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, hB⟩))))))
      · have hx3ne : x.val.1 3 ≠ 0 := fun h => hnotD ⟨h1z, h⟩
        rcases lt_trichotomy (x.val.1 0 ^ 2 + x.val.1 1 ^ 2) 1 with hrn | hrz | hrp
        · rcases lt_or_gt_of_ne hx3ne with h3n | h3p
          · exact inWD x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith, hrn⟩, ⟨hU2.2.2.1, (abs_lt.mp hU2.2.2.2).1, h3n⟩⟩)))))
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
            · exact inWD x (Or.inr ⟨by linarith, hcl', ⟨hU2.2.2.1, (abs_lt.mp hU2.2.2.2).1, h3n⟩⟩)
            · exact inWD x (Or.inl (Or.inr ⟨by linarith, hcl', ⟨hU2.2.2.1, h3p, (abs_lt.mp hU2.2.2.2).2⟩⟩))
          · have hcr' : (x.val.1 0, x.val.1 1) ∈ P_cr := ⟨by rw [abs_of_pos h0p] at hx0gt; linarith, (abs_lt.mp hU2.1).2, by linarith, by linarith⟩
            rcases lt_or_gt_of_ne hx3ne with h3n | h3p
            · exact inWD x (Or.inl (Or.inl (Or.inr ⟨by linarith, hcr', ⟨hU2.2.2.1, (abs_lt.mp hU2.2.2.2).1, h3n⟩⟩)))
            · exact inWD x (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, hcr', ⟨hU2.2.2.1, h3p, (abs_lt.mp hU2.2.2.2).2⟩⟩))))
      · rcases lt_trichotomy (x.val.1 0 ^ 2 + x.val.1 1 ^ 2) 1 with hrn | hrz | hrp
        · by_cases hmu : mu (⟨x.val.1 0, x.val.1 1⟩ - c0) ≤ 1 / 2
          · have hdp : (x.val.1 0, x.val.1 1) ∈ P_dp := ⟨hU2.1, hU2.2.1, h1p, (abs_lt.mp hU2.2.1).2, hrn⟩
            have hout : 1 / 8 < |x.val.1 2| ∨ 1 / 8 < |x.val.1 3| := by by_contra h; push_neg at h; exact hnotT ⟨hmu, h.1, h.2⟩
            rcases hout with h2 | h3
            · rcases lt_or_gt_of_ne (by intro h; rw [h] at h2; norm_num at h2 : x.val.1 2 ≠ 0) with h2n | h2p
              · exact inWB x (Or.inl (Or.inl (Or.inr ⟨by linarith, hdp, ⟨(abs_lt.mp hU2.2.2.1).1, by rw [abs_of_neg h2n] at h2; linarith, hU2.2.2.2⟩⟩)))
              · exact inWB x (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, hdp, ⟨by rw [abs_of_pos h2p] at h2; linarith, (abs_lt.mp hU2.2.2.1).2, hU2.2.2.2⟩⟩))))
            · rcases lt_or_gt_of_ne (by intro h; rw [h] at h3; norm_num at h3 : x.val.1 3 ≠ 0) with h3n | h3p
              · exact inWB x (Or.inr ⟨by linarith, hdp, ⟨hU2.2.2.1, (abs_lt.mp hU2.2.2.2).1, by rw [abs_of_neg h3n] at h3; linarith⟩⟩)
              · exact inWB x (Or.inl (Or.inr ⟨by linarith, hdp, ⟨hU2.2.2.1, by rw [abs_of_pos h3p] at h3; linarith, (abs_lt.mp hU2.2.2.2).2⟩⟩))
          · push_neg at hmu
            let z := psi.symm ⟨x.val.1 0, x.val.1 1⟩
            have hzn : ‖z‖ = 2 * r0 * mu (⟨x.val.1 0, x.val.1 1⟩ - c0) := psiInv_norm _
            have hmu_lt : mu (⟨x.val.1 0, x.val.1 1⟩ - c0) < 1 := (mu_lt_iff_halfDisk _).mpr (by rw [sub_add_cancel]; exact ⟨h1p, hrn⟩)
            have hz1 : r0 < ‖z‖ := by rw [hzn]; nlinarith [r0_pos]
            have hz2 : ‖z‖ < 2 * r0 := by rw [hzn]; nlinarith [r0_pos]
            have hzne : z ≠ 0 := norm_pos_iff.mp (lt_trans r0_pos hz1)
            have hcoord : z.im ≠ 0 ∨ z.re ≠ 0 := by by_contra h; push_neg at h; exact hzne (Complex.ext h.2 h.1)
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
        · have hx2ne : x.val.1 2 ≠ 0 := fun h => hnotA ⟨hrz, h⟩
          rcases lt_or_gt_of_ne hx2ne with h2n | h2p
          · exact inWC x (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, ⟨(abs_lt.mp hU2.2.2.1).1, h2n, hU2.2.2.2⟩⟩)))
          · exact inWC x (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, ⟨h2p, (abs_lt.mp hU2.2.2.1).2, hU2.2.2.2⟩⟩))))
        · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, hB⟩)))))

theorem modelFour_compl_simplyConnected : SimplyConnectedSet Kmodelᶜ :=
  Wfinal_eq_Kcompl ▸ Wfinal_simplyConnected

theorem modelB_negligible : Pi1Negligible (X := ModelFour) Kmodel :=
  pi1Negligible_of_simplyConnected modelFour_simplyConnected modelFour_compl_simplyConnected

end Poincare4D.H3Y.Model

-- === BEGIN H3YModelLift ===

/-! # H3YModelLift — Level transport, shadow annulus, framing lift, and `bActiveModelSceneR5F` (MODEL)
Constructs the coherent B-active **MODEL** scene `bActiveModelSceneR5F : H3SceneR5F`
(ambient `ℝ × ModelFour`, `slabCount = 6`, `minActive4` counts, connected levels, Point 1
constant heights pinned to `cuts 1`, B1 tower carrier and roots) and the homeomorphism
transport helpers used by `H3YModelPackageR5F`. This is a MODEL — not the actual anchored H2/H3 object. -/

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y
open Poincare4D.Section10Skeleton (Pi1Negligible)
open Poincare4D.CompactTriadInterface (Sphere2)
open Poincare4D.CoreCassonTarget (OpenAttachingRegion)

theorem simplyConnected_homeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set X} (hA : SimplyConnectedSet A) : SimplyConnectedSet (e '' A) := by
  refine ⟨hA.1.image e.continuous, fun y γ => ?_⟩
  let x : A := ⟨e.symm y.val, by rcases y.property with ⟨a, ha, he⟩; rwa [← he, e.symm_apply_apply]⟩
  let f : C((e '' A : Set Y), A) :=
    ⟨fun z => ⟨e.symm z.val, by rcases z.property with ⟨a, ha, he⟩; rwa [← he, e.symm_apply_apply]⟩,
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(A, (e '' A : Set Y)) :=
    ⟨fun z => ⟨e z.val, mem_image_of_mem e z.property⟩,
      (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hgf : ∀ z : (e '' A : Set Y), g (f z) = z := fun z => Subtype.ext (e.apply_symm_apply z.val)
  let γA : Path x x := γ.map f.continuous
  have hnull := (hA.2 x γA).map g
  have h1 : γA.map g.continuous = γ := by ext t; exact congrArg Subtype.val (hgf (γ t))
  have h2 : (Path.refl x).map g.continuous = Path.refl y := by ext t; exact congrArg Subtype.val (hgf y)
  simpa [h1, h2] using hnull

theorem pi1Negligible_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {K : Set X} (hX : SimplyConnectedSet (univ : Set X))
    (hC : SimplyConnectedSet Kᶜ) : Pi1Negligible (e '' K) := by
  have hY : SimplyConnectedSet (univ : Set Y) := by
    have hu : e '' (univ : Set X) = univ := e.surjective.range_eq ▸ image_univ
    rw [← hu]; exact simplyConnected_homeo e hX
  have hCY : SimplyConnectedSet (e '' K)ᶜ := by
    have hc : e '' Kᶜ = (e '' K)ᶜ := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩ ⟨x', hx', he⟩; exact hx (e.injective he ▸ hx')
      · intro hy; exact ⟨e.symm y, fun hk => hy ⟨e.symm y, hk, e.apply_symm_apply y⟩, e.apply_symm_apply y⟩
    rw [← hc]; exact simplyConnected_homeo e hC
  exact pi1Negligible_of_simplyConnected hY hCY

def modelFraming_mapHomeo {L : Type} [TopologicalSpace L] (e : ModelFour ≃ₜ L) :
    GenericSourceFramingRead (by linarith [r0_pos] : r0 / 2 < r0)
      (e.toContinuousMap.comp modelTargetFrame) rModel rModel_ok
      (e.toContinuousMap.comp modelGluedDisk)
      (range ((e ∘ toModelFour0) ∘ dStd)) (range ((e ∘ toModelFour0) ∘ aStd)) where
  outer :=
    { reference := modelRef
      collar := modelCollar.trans e.toOpenPartialHomeomorph
      center_domain := fun z => ⟨trivial, ⟨(modelOuterRay.center_domain z).2, trivial⟩⟩
      center_read := fun _ => rfl
      sample_domain := fun z => ⟨trivial, ⟨(modelOuterRay.sample_domain z).2, trivial⟩⟩
      sample_normal := modelOuterRay.sample_normal
      d_read := fun x hx => by
        rw [← modelOuterRay.d_read x hx.1]
        constructor
        · rintro ⟨s, hs⟩; exact ⟨s, e.injective hs⟩
        · rintro ⟨s, hs⟩; exact ⟨s, congrArg e hs⟩
      a_read := fun x hx => by
        rw [← modelOuterRay.a_read x hx.1]
        constructor
        · rintro ⟨s, hs⟩; exact ⟨s, e.injective hs⟩
        · rintro ⟨s, hs⟩; exact ⟨s, congrArg e hs⟩ }
  tube := modelTube.trans e.toOpenPartialHomeomorph
  center_read := fun z => ⟨⟨(modelFramingRead.center_read z).1, trivial⟩, rfl⟩
  seam_in := fun z => ⟨trivial, by
    change e.symm (e (collarSeamProbe _ modelTargetFrame rModel rModel_ok z)) ∈ modelTube.target
    rw [e.symm_apply_apply]; exact modelFramingRead.seam_in z⟩
  outer_in := fun z => ⟨trivial, by
    change e.symm (e (modelOuterRay.sample z)) ∈ modelTube.target
    rw [e.symm_apply_apply]; exact modelFramingRead.outer_in z⟩
  seam_base := fun z => by
    change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelTargetFrame _))))).1 = z.val
    rw [e.symm_apply_apply]; exact modelFramingRead.seam_base z
  outer_base := fun z => by
    change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelOuterRay.sample z))))).1 = 2 * z.val
    rw [e.symm_apply_apply]; exact modelFramingRead.outer_base z
  seam_nonzero := fun z => by
    change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelTargetFrame _))))).2 ≠ 0
    rw [e.symm_apply_apply]; exact modelFramingRead.seam_nonzero z
  outer_nonzero := fun z => by
    change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelOuterRay.sample z))))).2 ≠ 0
    rw [e.symm_apply_apply]; exact modelFramingRead.outer_nonzero z

theorem modelFraming_mapHomeo_defect_zero {L : Type} [TopologicalSpace L] (e : ModelFour ≃ₜ L) :
    (modelFraming_mapHomeo e).defect = 0 := by
  have heq : (modelFraming_mapHomeo e).outerGauge = (modelFraming_mapHomeo e).seamGauge := by
    ext z; apply Subtype.ext
    have h1 : normalValue (modelFraming_mapHomeo e).tube (modelFraming_mapHomeo e).outer.sample
        (modelFraming_mapHomeo e).outer_in z = normalProbe rModel := by
      change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelOuterRay.sample z))))).2 = normalProbe rModel
      rw [e.symm_apply_apply]; change (modelRefHomeo.symm (modelRefHomeo (2 * z.val, normalProbe rModel))).2 = _; simp
    have h2 : normalValue (modelFraming_mapHomeo e).tube
        (collarSeamProbe _ (e.toContinuousMap.comp modelTargetFrame) rModel rModel_ok)
        (modelFraming_mapHomeo e).seam_in z = normalProbe rModel := by
      change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelTargetFrame _))))).2 = normalProbe rModel
      rw [e.symm_apply_apply]; change (modelRefHomeo.symm (modelRefHomeo (z.val, normalProbe rModel))).2 = _; simp
    simp [GenericSourceFramingRead.outerGauge, GenericSourceFramingRead.seamGauge, normalizePhase, h1, h2]
  unfold GenericSourceFramingRead.defect; rw [heq, sub_self]

def modelRoot : C(unitInterval, OpenAttachingRegion unaryTree) :=
  ⟨fun t => (⟨((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      change (1 / 2 : ℝ) * ‖psiInv (loopC t)‖ = r0
      rw [psiInv_norm, loopC_mu]; ring⟩,
    ⟨0, by rw [mem_ball_zero_iff, norm_zero]; unfold GlobalSelfPlumbing.normalRadius; norm_num⟩),
   ((continuous_const.mul (psi.symm.continuous.comp loopC.continuous)).subtype_mk _).prodMk continuous_const⟩

theorem modelRoot_covers (z : OpenAttachingRegion unaryTree) (hz : (z.2 : ℂ) = 0) :
    ∃ t, modelRoot t = z := by
  have hmu : mu (psi (2 * z.1.val) - c0) = 1 := by
    change mu (psiFun (2 * z.1.val) - c0) = 1
    rw [psiFun_mu, norm_mul, Complex.norm_ofNat, mem_sphere_zero_iff_norm.mp z.1.property]
    exact div_self (by positivity [r0_pos])
  obtain ⟨t, ht⟩ := loopC_surj hmu
  refine ⟨t, Prod.ext (Subtype.ext ?_) (Subtype.ext hz.symm)⟩
  change ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t) = z.1.val
  rw [ht, psi.symm_apply_apply]; ring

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

theorem modelShadow_x0_le_one (st : unitInterval × unitInterval) :
    |(modelShadow st).val.1 0| ≤ 1 := by
  have hle : mu (⟨(modelShadow st).val.1 0, (modelShadow st).val.1 1⟩ - c0) ≤ 1 := by
    rw [modelShadow_mu]; linarith [st.1.property.2]
  have hhd := (mu_le_iff_halfDisk _).mp hle
  rw [sub_add_cancel] at hhd; dsimp at hhd; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem modelShadow_injective : InjOn modelShadow {st : unitInterval × unitInterval | st.2.val < 1} := by
  intro st1 h1 st2 h2 heq
  have hs : st1.1 = st2.1 := Subtype.ext (by
    have hm1 := modelShadow_mu st1; have hm2 := modelShadow_mu st2
    rw [heq] at hm1; linarith)
  have hre : modelRef ((((1 + st1.1.val) / 2 : ℝ) : ℂ) * psi.symm (loopC st1.2), 0) =
      modelRef ((((1 + st2.1.val) / 2 : ℝ) : ℂ) * psi.symm (loopC st2.2), 0) :=
    congrArg (fun p : ModelFour => p.val.1) heq
  have hz := congrArg Prod.fst (modelRefHomeo.injective hre)
  rw [hs] at hz
  have hne : (((1 + st2.1.val) / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith [st2.1.property.1] : (1 + st2.1.val) / 2 ≠ 0)
  have hloop : loopC st1.2 = loopC st2.2 := psi.symm.injective (mul_left_cancel₀ hne hz)
  exact Prod.ext hs (loopC_injOn h1 h2 hloop)

def mB2 : ℕ → ℕ | 1 => 1 | _ => 0
def mB3 : ℕ → ℕ | 1 => 1 | _ => 0
def mX2 (_ : ℕ) : ℕ := 0
def mX3 : ℕ → ℕ | 0 => 1 | 1 => 1 | _ => 0
def mBcount : ℕ → ℕ | 1 => 1 | _ => 0

def exchEquiv : ∀ i, Fin (mX3 i) ≃ Fin (mX2 i) ⊕ (Fin (mB2 i) ⊕ Fin (mB3 (i + 1)))
  | 0 => { toFun := fun j => Sum.inr (Sum.inr j), invFun := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j.elim0 | Sum.inr (Sum.inr j) => j,
           left_inv := fun _ => rfl, right_inv := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j.elim0 | Sum.inr (Sum.inr _) => rfl }
  | 1 => { toFun := fun j => Sum.inr (Sum.inl j), invFun := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j | Sum.inr (Sum.inr j) => j.elim0,
           left_inv := fun _ => rfl, right_inv := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl _) => rfl | Sum.inr (Sum.inr j) => j.elim0 }
  | _ + 2 => { toFun := fun j => j.elim0, invFun := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j.elim0 | Sum.inr (Sum.inr j) => j.elim0,
               left_inv := fun j => j.elim0, right_inv := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j.elim0 | Sum.inr (Sum.inr j) => j.elim0 }

def mBHeight (i : ℕ) : ℝ := 2 * (i : ℝ)
def mXHeight (i : ℕ) : ℝ := 2 * (i : ℝ) + 1

def lvl (h : ℝ) : ModelFour ≃ₜ ({p : ℝ × ModelFour | p.1 = h} : Set (ℝ × ModelFour)) where
  toFun x := ⟨(h, x), rfl⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext p.property.symm rfl)
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

end Poincare4D.H3Y.Model

namespace Poincare4D.H3Y
open Poincare4D.H3Y.Model

/-- The coherent B-active **MODEL** scene `bActiveModelSceneR5F : H3SceneR5F`.
MODEL ONLY: lives in `ℝ × ModelFour`, not the actual anchored `W U`. -/
def bActiveModelSceneR5F : H3SceneR5F where
  Amb := ℝ × ModelFour
  topAmb := inferInstance
  t2Amb := inferInstance
  height p := p.1
  flowMap t p := (p.1 + t, p.2)
  flowDom := univ
  critical := ∅
  flow_zero w := ⟨trivial, Prod.ext (add_zero _) rfl⟩
  flow_strict w t _ ht _ := lt_add_of_pos_right w.1 ht
  Boffset i := mBHeight i - H3.dir i * (1 / 2)
  Bscale _ := 1
  Bscale_pos _ := one_pos
  Bcut1 _ := 1 / 2
  Xoffset i := mXHeight i - H3.dir i * (1 / 2)
  Xscale _ := 1
  Xscale_pos _ := one_pos
  Xcut1 _ := 1 / 2
  FixedCharB _ := PUnit
  FixedCharX _ := PUnit
  charBVal i _ := (mBHeight i, topBase)
  charXVal i _ := (mXHeight i, topBase)
  charBHeight _ _ := 1 / 2
  charXHeight _ _ := 1 / 2
  B_height i _ := by dsimp [mBHeight]; ring
  X_height i _ := by dsimp [mXHeight]; ring
  slabCount := 6
  slabCarrier i s := {p : ℝ × ModelFour | p.1 = mBHeight i + (s.val : ℝ) / 10}
  Bcarrier i := {p | p.1 = mBHeight i}
  Xcarrier i := {p | p.1 = mXHeight i}
  Bmiddle i := {p | p.1 = mBHeight i}
  Xmiddle i := {p | p.1 = mXHeight i}
  Xlower i := {p | p.1 = mXHeight i}
  N1 i := {p | p.1 = mBHeight i}
  N7 i := {p | p.1 = mBHeight i}
  M1 i := {p | p.1 = mXHeight i}
  M2 i := {p | p.1 = mXHeight i}
  N1_sub_N7 _ := subset_rfl
  Bmiddle_sub_N7 _ := subset_rfl
  M1_sub_M2 _ := subset_rfl
  charB_in_Bmiddle _ _ := rfl
  charX_in_Xmiddle _ _ := rfl
  N1_bdry _ := ∅
  N7_bdry _ := ∅
  B2 := mB2
  B3 := mB3
  X2 := mX2
  X3 := mX3
  AIndex i := Fin (mX3 i)
  unverifiedMap _ := LinearMap.id
  cellularBoundary i := (LinearEquiv.funCongrLeft ℤ ℤ (exchEquiv i).symm).toLinearMap
  excision i := (LinearEquiv.funCongrLeft ℤ ℤ (exchEquiv i).symm).bijective
  origD i _ := (lvl (mXHeight i)).toContinuousMap.comp modelM2Sphere
  augA i _ := range ((lvl (mXHeight i)).toContinuousMap.comp modelM2Sphere)
  Bcount := mBcount
  Btree _ _ := unaryTree
  BtowerCarrier i _ := lvl (mBHeight i) '' modelTowerCarrier
  BplusCarrier i _ := lvl (mXHeight i) '' modelTowerCarrier
  BtargetRoot i _ := (lvl (mBHeight i)).toContinuousMap.comp modelTargetRoot
  BplusRoot i _ := (lvl (mXHeight i)).toContinuousMap.comp modelTargetRoot
  BtargetRoot_in i _ z := ⟨modelTargetRoot z, ⟨rfl, by
    change mu (psiFun z.1.val - c0) ≤ 1 / 2
    rw [psiFun_mu, mem_sphere_zero_iff_norm.mp z.1.property]
    exact (div_le_iff₀ (by positivity [r0_pos])).mpr (by linarith),
    le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property)),
    le_of_lt (lt_of_le_of_lt (Complex.abs_im_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property))⟩, rfl⟩
  BplusRoot_in i _ z := ⟨modelTargetRoot z, ⟨rfl, by
    change mu (psiFun z.1.val - c0) ≤ 1 / 2
    rw [psiFun_mu, mem_sphere_zero_iff_norm.mp z.1.property]
    exact (div_le_iff₀ (by positivity [r0_pos])).mpr (by linarith),
    le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property)),
    le_of_lt (lt_of_le_of_lt (Complex.abs_im_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property))⟩, rfl⟩

end Poincare4D.H3Y

-- === BEGIN H3YModelMiddleR5F ===
/-! # H3YModelMiddleR5F — Coherent B-active MODEL middle phase (`MiddleR5F`) (MODEL)
Part 1 of the T2 B-active MODEL package (`bActiveModelMiddleR5F`). MODEL ONLY: lives in
`ℝ × ModelFour`, not the actual anchored `W U`. -/
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y
open Poincare4D.H3Y.Model
open Poincare4D.Section10Skeleton (Pi1Negligible pi1Negligible_empty)
open Poincare4D.CompactTriadInterface (Sphere2)
abbrev MS := bActiveModelSceneR5F

def mBd (i : ℕ) : Fin (MS.B3 i) → C(Sphere2, MS.N7 i) :=
  fun _ => (lvl (mBHeight i)).toContinuousMap.comp ⟨toModelFour0 ∘ dStd, continuous_toModelFour0.comp dStd.continuous⟩

def mBa (i : ℕ) : Fin (MS.B2 i) → C(Sphere2, MS.N7 i) :=
  fun _ => (lvl (mBHeight i)).toContinuousMap.comp ⟨toModelFour0 ∘ aStd, continuous_toModelFour0.comp aStd.continuous⟩

def mBpair1 : SceneSheetPair (S := MS) (mBd 1) (mBa 1) where
  k := 0
  j := 0
  first := ⟨dHit1, aHit1, congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) dStd_aStd_hit1⟩
  second := ⟨dHit2, aHit2, congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) dStd_aStd_hit2⟩
  distinct := fun h => by
    have hx := congrArg (fun p : SceneSheetHit (S := MS) (mBd 1) (mBa 1) 0 0 => p.x.val 0) h
    change (-1 / 3 : ℝ) = 1 / 3 at hx; norm_num at hx
  signFirst := 1
  signSecond := -1
  sign_unit := Or.inl rfl
  opposite := by norm_num
  dArc := dArc
  aArc := aArc
  d_start := dArc_endpoints.1
  d_end := dArc_endpoints.2
  a_start := aArc_endpoints.1
  a_end := aArc_endpoints.2
  d_embedded := dArc_isEmbedding
  a_embedded := aArc_isEmbedding
  d_clean t h0 h1 _ y heq := dArc_clean h0 h1 y (congrArg (fun p : MS.N7 1 => p.val.2.val.1) heq)
  a_clean t h0 h1 _ x heq := aArc_clean h0 h1 x (congrArg (fun p : MS.N7 1 => p.val.2.val.1) heq)

def mBpair : ∀ i, Fin (MS.Bcount i) → SceneSheetPair (S := MS) (mBd i) (mBa i)
  | 0, j => j.elim0
  | 1, _ => mBpair1
  | _ + 2, j => j.elim0

def mBcov1 : (Fin (MS.Bcount 1) × Bool) ≃ SceneSheetEvent (S := MS) (mBd 1) (mBa 1) :=
  Equiv.ofBijective (fun jb => (mBpair 1 jb.1).event jb.2) ⟨by
    rintro ⟨j1, b1⟩ ⟨j2, b2⟩ heq
    have hj : j1 = j2 := Subsingleton.elim _ _
    have hb : b1 = b2 := by
      cases b1 <;> cases b2 <;> try rfl
      · exact (mBpair1.distinct (by simpa [SceneSheetPair.event, mBpair] using heq)).elim
      · exact (mBpair1.distinct (by simpa [SceneSheetPair.event, mBpair] using heq.symm)).elim
    exact Prod.ext hj hb, by
    rintro ⟨k, j, h⟩
    have hEqStd : dStd h.x = aStd h.y := congrArg (fun p : MS.N7 1 => p.val.2.val.1) h.equal
    have hk : k = 0 := Subsingleton.elim _ _; have hj : j = 0 := Subsingleton.elim _ _
    subst hk; subst hj
    rcases (dStd_eq_aStd_iff h.x h.y).mp hEqStd with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨(0, false), ?_⟩
      change (⟨0, 0, mBpair1.first⟩ : SceneSheetEvent (S := MS) (mBd 1) (mBa 1)) = ⟨0, 0, h⟩
      rcases h with ⟨x, y, eq⟩; dsimp at hx hy; subst hx; subst hy; rfl
    · refine ⟨(0, true), ?_⟩
      change (⟨0, 0, mBpair1.second⟩ : SceneSheetEvent (S := MS) (mBd 1) (mBa 1)) = ⟨0, 0, h⟩
      rcases h with ⟨x, y, eq⟩; dsimp at hx hy; subst hx; subst hy; rfl⟩

def mBcoverage : ∀ i, (Fin (MS.Bcount i) × Bool) ≃ SceneSheetEvent (S := MS) (mBd i) (mBa i)
  | 0 => { toFun := fun jb => jb.1.elim0, invFun := fun e => e.1.elim0, left_inv := fun jb => jb.1.elim0, right_inv := fun e => e.1.elim0 }
  | 1 => mBcov1
  | _ + 2 => { toFun := fun jb => jb.1.elim0, invFun := fun e => e.1.elim0, left_inv := fun jb => jb.1.elim0, right_inv := fun e => e.1.elim0 }

def mCollarFrame (h : ℝ) :
    SceneCollarFrame (S := MS) ({p : ℝ × ModelFour | p.1 = h}) unaryTree (lvl h '' modelTowerCarrier) where
  cut := r0 / 2
  cut_pos := by positivity [r0_pos]
  cut_lt := by change r0 / 2 < r0; linarith [r0_pos]
  frame := (lvl h).toContinuousMap.comp modelTargetFrame
  frame_embedding := (lvl h).isEmbedding.comp modelTargetFrame_isEmbedding
  frame_in_tower := by rintro _ ⟨z, rfl⟩; exact ⟨modelTargetFrame z, modelTargetFrame_in_tower z, rfl⟩
  closedCut := r0 / 4
  closedCut_pos := by positivity [r0_pos]
  closedCut_lt := by linarith [r0_pos]

def mCleanAtt1 (j : Fin (MS.Bcount 1)) : SceneCleanAttachment (S := MS) (mBpair 1 j) j where
  root := modelRoot
  root_closed := Prod.ext (Subtype.ext (by change ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC 0) = _; rw [loopC_closed])) rfl
  root_normal_zero _ := rfl
  root_covers := modelRoot_covers
  root_simple t1 h1 t2 h2 heq := by
    have hz : ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t1) = ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t2) :=
      congrArg (fun z : CoreCassonTarget.OpenAttachingRegion unaryTree => z.1.val) heq
    exact loopC_injOn h1 h2 (psi.symm.injective (mul_left_cancel₀ (by norm_num : (((1 / 2 : ℝ) : ℂ) ≠ 0)) hz))
  loop := (lvl (mBHeight 1)).toContinuousMap.comp
    ⟨fun t => toModelFour0 (modelRef (psi.symm (loopC t), 0)),
     continuous_toModelFour0.comp (modelRefHomeo.continuous.comp ((psi.symm.continuous.comp loopC.continuous).prodMk continuous_const))⟩
  d_half t := congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) <| by
    change modelRef (psi.symm (loopC ⟨t.val / 2, _⟩), 0) = dStd (dArc t)
    have hlc : loopC ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ = ⟨2 * t.val - 1, 0⟩ := by
      change loopCFun _ = _; rw [loopCFun, if_pos (by linarith [t.property.2])]; apply Complex.ext <;> simp <;> ring
    have hpsi : psi (psi.symm (loopC ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩)) = ⟨2 * t.val - 1, 0⟩ := by
      rw [psi.apply_symm_apply, hlc]
    ext k; fin_cases k
    · change (psi (psi.symm _)).re = 3 * ((2 * t.val - 1) / 3); rw [hpsi]; dsimp; ring
    · change (psi (psi.symm _)).im = 0; rw [hpsi]; rfl
    · change (0 : ℝ) = 3 * 0; ring
    · change (0 : ℝ) = max 0 (1 - 2 * Real.sqrt (1 - ((2 * t.val - 1) / 3) ^ 2))
      have hb : ((2 * t.val - 1) / 3) ^ 2 ≤ 1 / 9 := by nlinarith [t.property.1, t.property.2]
      have hsq : 1 / 2 < Real.sqrt (1 - ((2 * t.val - 1) / 3) ^ 2) := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      exact (max_eq_left (by linarith)).symm
  a_half t := congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) <| by
    change modelRef (psi.symm (loopC ⟨(t.val + 1) / 2, _⟩), 0) = aStd (aArc t)
    have hlc : loopC ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ =
        ⟨Real.cos (Real.pi * t.val), Real.sin (Real.pi * t.val)⟩ := by
      change loopCFun _ = _; unfold loopCFun; split_ifs with hle
      · have ht0 : t.val = 0 := by linarith [t.property.1]
        apply Complex.ext <;> simp [ht0] <;> ring
      · have h2t : 2 * ((t.val + 1) / 2) - 1 = t.val := by ring
        rw [h2t]
    have hpsi : psi (psi.symm (loopC ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩)) =
        ⟨Real.cos (Real.pi * t.val), Real.sin (Real.pi * t.val)⟩ := by rw [psi.apply_symm_apply, hlc]
    ext k; fin_cases k
    · change (psi (psi.symm _)).re = rhoA 0 * Real.cos (Real.pi * t.val); rw [hpsi]; simp [rhoA]
    · change (psi (psi.symm _)).im = rhoA 0 * Real.sin (Real.pi * t.val); rw [hpsi]; simp [rhoA]
    · rfl
    · rfl
  shadow := (lvl (mBHeight 1)).toContinuousMap.comp modelShadow
  shadow_root t := congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) <| by
    change modelRef ((((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) =
      modelRef (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0); norm_num
  shadow_loop t := congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) <| by
    change modelRef ((((1 + (1 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (psi.symm (loopC t), 0); norm_num
  shadow_closed s := congrArg (fun c => lvl (mBHeight 1) (toModelFour0 (modelRef ((((1 + s.val) / 2 : ℝ) : ℂ) * psi.symm c, 0)))) loopC_closed
  shadow_injective _ h1 _ h2 heq := modelShadow_injective h1 h2 ((lvl _).injective heq)
  shadow_off_sheets s t hs := by
    have hmu : mu (⟨(modelShadow (s, t)).val.1 0, (modelShadow (s, t)).val.1 1⟩ - c0) < 1 := by rw [modelShadow_mu]; linarith
    have hhd := (mu_lt_iff_halfDisk _).mp hmu; rw [sub_add_cancel] at hhd; dsimp at hhd
    have hU2 : (modelShadow (s, t)).val.1 ∈ U2 :=
      ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
       by simp [modelShadow, modelRef, modelRefHomeo, complexToStd]; norm_num,
       by simp [modelShadow, modelRef, modelRefHomeo, complexToStd]; norm_num⟩
    refine ⟨fun _ ⟨sp, hsp⟩ => ?_, fun _ ⟨sp, hsp⟩ => ?_⟩
    · have hm := (mem_modelD_iff _).mp ((dStd_mem_U2_iff hU2).mp ⟨sp, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hsp⟩)
      linarith [hm.1, hhd.1]
    · have hm := (mem_modelA_iff _).mp ((aStd_mem_U2_iff hU2).mp ⟨sp, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hsp⟩)
      linarith [hm.1, hhd.2]
  shadow_off_towers s t hs _ ⟨x, hx, heq⟩ := by
    have hmu := modelShadow_mu (s, t); rw [(lvl _).injective heq] at hmu; linarith [hx.2.1]

/-- Coherent B-active **MODEL** middle phase `MiddleR5F bActiveModelSceneR5F`. -/
def bActiveModelMiddleR5F : MiddleR5F MS where
  slab := Fin.castLE (by decide : 5 ≤ 6)
  slab_injective := Fin.castLE_injective _
  N_in _ _ hx := Or.inl (Or.inl hx)
  N_middle _ := inter_self _
  M1_in _ _ hx := Or.inl (Or.inl hx)
  M1_middle _ := inter_self _
  M2_in _ _ hx := Or.inl (Or.inl (Or.inl (Or.inl hx)))
  lower_connected i := isPathConnected_iff_pathConnectedSpace.mp (simplyConnected_homeo (lvl (mXHeight i)) modelFour_simplyConnected).1
  middle_connected i := isPathConnected_iff_pathConnectedSpace.mp (simplyConnected_homeo (lvl (mXHeight i)) modelFour_simplyConnected).1
  bare_ascending_closed i := by
    rcases i with _ | _ | k
    · have hEq : {x : MS.Xmiddle 0 | ∃ α, x.val ∈ Subtype.val '' MS.augA 0 α} = lvl (mXHeight 0) '' range modelM2Sphere := by
        ext x; constructor
        · rintro ⟨_, _, ⟨s, rfl⟩, he⟩; exact ⟨modelM2Sphere s, mem_range_self s, Subtype.ext he⟩
        · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨0, _, ⟨s, rfl⟩, rfl⟩
      rw [hEq]; exact (lvl (mXHeight 0)).isClosedMap _ modelM2Sphere_closedEmbedding.isClosed_range
    · have hEq : {x : MS.Xmiddle 1 | ∃ α, x.val ∈ Subtype.val '' MS.augA 1 α} = lvl (mXHeight 1) '' range modelM2Sphere := by
        ext x; constructor
        · rintro ⟨_, _, ⟨s, rfl⟩, he⟩; exact ⟨modelM2Sphere s, mem_range_self s, Subtype.ext he⟩
        · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨0, _, ⟨s, rfl⟩, rfl⟩
      rw [hEq]; exact (lvl (mXHeight 1)).isClosedMap _ modelM2Sphere_closedEmbedding.isClosed_range
    · have hEq : {x : MS.Xmiddle (k + 2) | ∃ α, x.val ∈ Subtype.val '' MS.augA (k + 2) α} = ∅ := by
        ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_exists]; intro α; exact α.elim0
      rw [hEq]; exact isClosed_empty
  bare_ascending_complement_connected i := by
    rcases i with _ | _ | k
    · have hEq : ({x : MS.Xmiddle 0 | ∃ α, x.val ∈ Subtype.val '' MS.augA 0 α}ᶜ : Set (MS.Xmiddle 0)) = lvl (mXHeight 0) '' (range modelM2Sphere)ᶜ := by
        ext x; constructor
        · intro hx; exact ⟨(lvl (mXHeight 0)).symm x, fun ⟨s, hs⟩ => hx ⟨0, _, ⟨s, rfl⟩, congrArg Subtype.val (by simpa using congrArg (lvl (mXHeight 0)) hs)⟩, (lvl (mXHeight 0)).apply_symm_apply x⟩
        · rintro ⟨y, hy, rfl⟩ ⟨_, _, ⟨s, rfl⟩, he⟩; exact hy ⟨s, (lvl (mXHeight 0)).injective (Subtype.ext he)⟩
      rw [hEq]; exact isPathConnected_iff_pathConnectedSpace.mp (simplyConnected_homeo (lvl (mXHeight 0)) modelM2_compl_simplyConnected).1
    · have hEq : ({x : MS.Xmiddle 1 | ∃ α, x.val ∈ Subtype.val '' MS.augA 1 α}ᶜ : Set (MS.Xmiddle 1)) = lvl (mXHeight 1) '' (range modelM2Sphere)ᶜ := by
        ext x; constructor
        · intro hx; exact ⟨(lvl (mXHeight 1)).symm x, fun ⟨s, hs⟩ => hx ⟨0, _, ⟨s, rfl⟩, congrArg Subtype.val (by simpa using congrArg (lvl (mXHeight 1)) hs)⟩, (lvl (mXHeight 1)).apply_symm_apply x⟩
        · rintro ⟨y, hy, rfl⟩ ⟨_, _, ⟨s, rfl⟩, he⟩; exact hy ⟨s, (lvl (mXHeight 1)).injective (Subtype.ext he)⟩
      rw [hEq]; exact isPathConnected_iff_pathConnectedSpace.mp (simplyConnected_homeo (lvl (mXHeight 1)) modelM2_compl_simplyConnected).1
    · have hEq : ({x : MS.Xmiddle (k + 2) | ∃ α, x.val ∈ Subtype.val '' MS.augA (k + 2) α}ᶜ : Set (MS.Xmiddle (k + 2))) = univ := by
        ext x; simp only [mem_compl_iff, mem_setOf_eq, mem_univ, iff_true, not_exists]; intro α; exact α.elim0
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
  Bcoverage_eq i j b := by
    rcases i with _ | _ | k
    · exact j.elim0
    · rfl
    · exact j.elim0
  Btowers_off_sheets i j x hx := by
    rcases i with _ | _ | k
    · exact j.elim0
    · rcases hx with ⟨y, hy, rfl⟩
      have hbd := mu_half_pair hy.2.1
      have hU2 : y.val.1 ∈ U2 := ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
        by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩
      refine ⟨fun _ ⟨s, hs⟩ => ?_, fun _ ⟨s, hs⟩ => ?_⟩
      · have hm := (mem_modelD_iff _).mp ((dStd_mem_U2_iff hU2).mp ⟨s, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hs⟩)
        linarith [hm.1, hbd.1]
      · have hm := (mem_modelA_iff _).mp ((aStd_mem_U2_iff hU2).mp ⟨s, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hs⟩)
        linarith [hm.1, hbd.2]
    · exact j.elim0
  Bnegligible i := by
    rcases i with _ | _ | k
    · have hE : ({x : MS.N7 0 | (∃ k, x ∈ range (mBd 0 k)) ∨ ∃ j, x ∈ range (mBa 0 j)} ∪ ⋃ j, MS.BtowerCarrier 0 j) = ∅ := by
        ext x; simp only [mem_union, mem_setOf_eq, mem_iUnion, mem_empty_iff_false, iff_false, not_or, not_exists]
        exact ⟨⟨fun k => k.elim0, fun j => j.elim0⟩, fun j => j.elim0⟩
      rw [hE]; exact pi1Negligible_empty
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
        ext x; simp only [mem_union, mem_setOf_eq, mem_iUnion, mem_empty_iff_false, iff_false, not_or, not_exists]
        exact ⟨⟨fun k' => k'.elim0, fun j => j.elim0⟩, fun j => j.elim0⟩
      rw [hE]; exact pi1Negligible_empty
  casson _ _ := Homeomorph.refl _
  casson_N7_shell _ _ := image_id _
  casson_N7_boundary _ _ _ _ := rfl
  aIndexEquiv := exchEquiv
  BminusCarrier i _ := lvl (mXHeight i) '' modelTowerCarrier
  BminusRoot i _ := (lvl (mXHeight i)).toContinuousMap.comp modelTargetRoot
  BminusRoot_in i j z := ⟨modelTargetRoot z, ⟨rfl, by
    change mu (psiFun z.1.val - c0) ≤ 1 / 2
    rw [psiFun_mu, mem_sphere_zero_iff_norm.mp z.1.property]
    exact (div_le_iff₀ (by positivity [r0_pos])).mpr (by linarith),
    le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property)),
    le_of_lt (lt_of_le_of_lt (Complex.abs_im_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property))⟩, rfl⟩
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
      { collar := (lvl (mXHeight 1)).toContinuousMap.comp (modelShadow.comp ⟨Subtype.val, continuous_subtype_val⟩)
        collar_root := fun t => congrArg (fun x => lvl (mXHeight 1) (toModelFour0 x)) <| by
          change modelRef ((((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0); norm_num
        along_time := ContinuousMap.const _ (1 : ℝ)
        along_arrive := fun _ => Prod.ext (by dsimp [MS, bActiveModelSceneR5F, mBHeight, mXHeight]; norm_num) rfl }
    | _ + 2, j => j.elim0
  minus_attachment i j := match i, j with | 0, j => mCleanAtt1 j | _ + 1, j => j.elim0
  minus_shadows_disjoint _ j j' hne := (hne (Subsingleton.elim j j')).elim
  minus_pushed i j := match i, j with
    | 0, _ =>
      { collar := (lvl (mXHeight 0)).toContinuousMap.comp (modelShadow.comp ⟨Subtype.val, continuous_subtype_val⟩)
        collar_root := fun t => congrArg (fun x => lvl (mXHeight 0) (toModelFour0 x)) <| by
          change modelRef ((((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0); norm_num
        along_time := ContinuousMap.const _ (-1 : ℝ)
        along_arrive := fun _ => Prod.ext (by dsimp [MS, bActiveModelSceneR5F, mBHeight, mXHeight]; norm_num) rfl }
    | _ + 1, j => j.elim0
  origD_off_plus_collar i j st _ := by
    rcases i with _ | _ | k
    · exact j.elim0
    · rintro ⟨_, ⟨s, rfl⟩, he⟩
      have h1 := congrArg (fun p : ℝ × ModelFour => p.2.val.1 0) he
      linarith [modelM2Sphere_x0_ge_nine s, (abs_le.mp (modelShadow_x0_le_one st.val)).2]
    · exact j.elim0
  origD_off_minus_collar i j st _ := by
    rcases i with _ | k
    · rintro ⟨_, ⟨s, rfl⟩, he⟩
      have h1 := congrArg (fun p : ℝ × ModelFour => p.2.val.1 0) he
      linarith [modelM2Sphere_x0_ge_nine s, (abs_le.mp (modelShadow_x0_le_one st.val)).2]
    · exact j.elim0

end Poincare4D.H3Y

-- === BEGIN H3YModelPackageR5F (core) ===

/-! # H3YModelPackageR5F — B-active MODEL inhabitant & obstruction-free check (MODEL)
Exhibits the single coherent B-active **MODEL** package:
- Gate root T1: `Poincare4D.H3Y.activePackageR5F_inhabited`
- Gate roots T2: `Poincare4D.H3Y.bActiveModelSceneR5F`, `Poincare4D.H3Y.bActiveModelPackageR5F`,
  `Poincare4D.H3Y.bActiveModel_is_active`
end Poincare4D.H3Y

end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut bad : Array Name := #[]
  for (n, ci) in env.constants.map₂ do
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      bad := bad.push n
    if (n.toString.splitOn "_unsafe_rec").length > 1 then
      bad := bad.push n
  if !bad.isEmpty then
    throwError m!"Bad local constants: {bad}"
  logInfo m!"Local constant hygiene OK: {env.constants.map₂.size} local constants clean"

#print axioms Poincare4D.H3Y.activePackageR5F_inhabited
#print axioms Poincare4D.H3Y.bActiveModelSceneR5F
#print axioms Poincare4D.H3Y.bActiveModelPackageR5F
#print axioms Poincare4D.H3Y.bActiveModel_is_active

