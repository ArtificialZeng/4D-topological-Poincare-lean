import H3YModelTower

/-! # H3YModelNegHelper — Contractibility and `Wtop` helpers (MODEL)
Self-contained helpers used ONLY for proving `Pi1Negligible` in the T2 B-active MODEL
inhabitant (`bActiveModelPackageR5F`). -/
noncomputable section
set_option autoImplicit false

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

private theorem mem_of_val_eq {S : Set ModelFour} {a b : ModelFour} (h : a.val = b.val) (hb : b ∈ S) :
    a ∈ S := Subtype.ext h ▸ hb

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
    · have hv : topHval sp = (sp.2.val.val.1, (1 - 2 * sp.1.val) * sp.2.val.val.2 + 2 * sp.1.val) :=
        if_pos hs
      by_cases hs0 : sp.1.val = 0
      · exact mem_of_val_eq (hv.trans (Prod.ext rfl (by rw [hs0]; ring))) sp.2.property
      · exact mem_of_val_eq hv (hLift sp.2.val sp.2.property
          ⟨2 * sp.1.val, by linarith [sp.1.property.1], by linarith⟩
          (by dsimp; linarith [lt_of_le_of_ne sp.1.property.1 (Ne.symm hs0)]))
    · have hv : topHval sp = ((2 - 2 * sp.1.val) • sp.2.val.val.1, 1) := if_neg hs
      exact mem_of_val_eq hv (hSlide _)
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
  · refine Subtype.ext (Subtype.ext ?_)
    have hv : topHval (0, x) = ((0, x).2.val.val.1, (1 - 2 * ((0, x).1 : ℝ)) * (0, x).2.val.val.2 + 2 * ((0, x).1 : ℝ)) :=
      if_pos (by simp)
    have h0v : ((0, x).1 : ℝ) = 0 := by simp
    refine hv.trans (Prod.ext rfl ?_)
    rw [h0v]; dsimp; ring
  · refine Subtype.ext (Subtype.ext ?_)
    have hv : topHval (1, x) = ((2 - 2 * ((1, x).1 : ℝ)) • (1, x).2.val.val.1, 1) :=
      if_neg (by simp; norm_num)
    have h1v : ((1, x).1 : ℝ) = 1 := by simp
    refine hv.trans (Prod.ext ?_ rfl)
    rw [h1v, show (2 - 2 * (1 : ℝ)) = 0 by ring, zero_smul]; rfl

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
