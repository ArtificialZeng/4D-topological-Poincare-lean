import H3YModelTower
noncomputable section
set_option autoImplicit false

-- === BEGIN H3YModelNegHelper ===
section Mod_H3YModelNegHelper
-- stripped: import H3YModelTower
/-! # H3YModelNegHelper — Contractibility, `Wtop`, `liftOpen`, and union step helpers (MODEL) -/
-- stripped: noncomputable section
-- stripped: set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y.Model
open Poincare4D.H3Y
theorem convex_lt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul, zero_add]; rwa [show b = 1 by linarith, one_mul]
  · have h1 : 0 < a * (c - x) := mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (sub_pos.mpr hx)
    have h2 : 0 ≤ b * (c - y) := mul_nonneg hb (sub_pos.mpr hy).le
    have h3 : a * (c - x) + b * (c - y) = (a + b) * c - (a * x + b * y) := by ring
    rw [hab, one_mul] at h3; linarith
theorem convex_gt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c < x) (hy : c < y) : c < a * x + b * y := by
  linarith [convex_lt ha hb hab (neg_lt_neg hx) (neg_lt_neg hy)]
def clU1 : Set Standard :=
  {x | |x 0| ≤ 5 / 4 ∧ |x 1| ≤ 5 / 4 ∧ |x 2| ≤ 1 / 4 ∧ |x 3| ≤ 1 / 4}
theorem isClosed_clU1 : IsClosed clU1 :=
  (isClosed_le (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
   ((isClosed_le (continuous_abs.comp (continuous_apply 1)) continuous_const).inter
    ((isClosed_le (continuous_abs.comp (continuous_apply 2)) continuous_const).inter
     (isClosed_le (continuous_abs.comp (continuous_apply 3)) continuous_const)))
theorem U1_sub_clU1 : U1 ⊆ clU1 := fun _ h =>
  ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
def Kmodel : Set ModelFour :=
  range (toModelFour0 ∘ dStd) ∪ range (toModelFour0 ∘ aStd) ∪ modelTowerCarrier
theorem Kmodel_snd_zero {p : ModelFour} (hp : p ∈ Kmodel) : p.val.2 = 0 := by
  rcases hp with (⟨_, rfl⟩ | ⟨_, rfl⟩) | h <;> [rfl; rfl; exact h.1]
theorem isClosed_Kmodel : IsClosed Kmodel := by
  have hcS : IsCompact (univ : Set CompactTriadInterface.Sphere2) := by
    have : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := isCompact_sphere 0 1
    simpa [CompactTriadInterface.Sphere2] using isCompact_iff_isCompact_univ.mp this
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
    ext p; simp only [Mtop, mem_compl_iff, mem_setOf_eq, not_and]
    have hnn : 0 ≤ p.val.2 := by rcases p.property with h | h | ⟨-, h, -⟩ <;> linarith
    constructor
    · rintro (hp | hcl) h0
      · linarith
      · exact hcl
    · intro h
      by_cases h0 : p.val.2 = 0
      · exact Or.inr (h h0)
      · exact Or.inl (lt_of_le_of_ne hnn (Ne.symm h0))
  rw [heq]; exact hcl.isOpen_compl
theorem isOpen_Wtop : IsOpen Wtop := isClosed_Kmodel.isOpen_compl.inter isOpen_Mtop
def topBase : ModelFour := ⟨(0, 1), Or.inr (Or.inl rfl)⟩
theorem topBase_mem_Wtop : topBase ∈ Wtop :=
  ⟨fun h => by have := Kmodel_snd_zero h; norm_num [topBase] at this, Or.inl (by norm_num [topBase])⟩
theorem contract_top {S : Set ModelFour} (hSub : S ⊆ Mtop)
    (hTop : topBase ∈ S)
    (hLift : ∀ p (hp : p ∈ S), ∀ s : unitInterval, 0 < s.val →
      (⟨(p.val.1, (1 - s.val) * p.val.2 + s.val), by
        rcases p.property with h0 | h1 | ⟨hn, ha, hb⟩
        · have hnot : p.val.1 ∉ U1 := fun hu => by
            rcases hSub hp with hp' | hc
            · linarith
            · exact hc (U1_sub_clU1 hu)
          exact Or.inr (Or.inr ⟨hnot, by nlinarith [s.property.1, s.property.2], by nlinarith [s.property.1, s.property.2]⟩)
        · exact Or.inr (Or.inl (by rw [h1]; ring))
        · exact Or.inr (Or.inr ⟨hn, by nlinarith [s.property.1, s.property.2], by nlinarith [s.property.1, s.property.2]⟩)⟩ : ModelFour) ∈ S)
    (hSlide : ∀ (x : Standard), (⟨(x, 1), Or.inr (Or.inl rfl)⟩ : ModelFour) ∈ S) :
    SimplyConnectedSet S := by
  let Hval : unitInterval × S → Standard × ℝ := fun sp =>
    if sp.1.val ≤ 1 / 2 then (sp.2.val.val.1, (1 - 2 * sp.1.val) * sp.2.val.val.2 + 2 * sp.1.val)
    else ((2 - 2 * sp.1.val) • sp.2.val.val.1, 1)
  have hHval_mem : ∀ sp, Hval sp ∈ ModelFourSet := fun sp => by
    dsimp [Hval]; by_cases hle : sp.1.val ≤ 1 / 2
    · rw [if_pos hle]
      rcases sp.2.val.property with h0 | h1 | ⟨hn, ha, hb⟩
      · by_cases hs0 : sp.1.val = 0
        · exact Or.inl (by change (1 - 2 * sp.1.val) * sp.2.val.val.2 + 2 * sp.1.val = 0; rw [h0, hs0]; ring)
        · have hnot : sp.2.val.val.1 ∉ U1 := fun hu => by
            rcases hSub sp.2.property with hp | hc
            · linarith
            · exact hc (U1_sub_clU1 hu)
          exact Or.inr (Or.inr ⟨hnot, by change 0 ≤ _; nlinarith [sp.1.property.1], by change _ ≤ 1; nlinarith [sp.1.property.1]⟩)
      · exact Or.inr (Or.inl (by change (1 - 2 * sp.1.val) * sp.2.val.val.2 + 2 * sp.1.val = 1; rw [h1]; ring))
      · exact Or.inr (Or.inr ⟨hn, by change 0 ≤ _; nlinarith [sp.1.property.1], by change _ ≤ 1; nlinarith [sp.1.property.1]⟩)
    · rw [if_neg hle]; exact Or.inr (Or.inl rfl)
  let Hfun : unitInterval × S → ModelFour := fun sp => ⟨Hval sp, hHval_mem sp⟩
  have hmem : ∀ sp, Hfun sp ∈ S := fun sp => by
    by_cases hs : sp.1.val ≤ 1 / 2
    · by_cases hs0 : sp.1.val = 0
      · convert sp.2.property using 1
        apply Subtype.ext; change Hval sp = sp.2.val.val; dsimp [Hval]; rw [if_pos hs]
        exact Prod.ext rfl (by simp [hs0])
      · convert hLift sp.2.val sp.2.property ⟨2 * sp.1.val, by linarith [sp.1.property.1], by linarith⟩
          (by linarith [lt_of_le_of_ne sp.1.property.1 (Ne.symm hs0)]) using 1
        apply Subtype.ext; change Hval sp = (sp.2.val.val.1, (1 - 2 * sp.1.val) * sp.2.val.val.2 + 2 * sp.1.val)
        dsimp [Hval]; rw [if_pos hs]
    · convert hSlide ((2 - 2 * sp.1.val) • sp.2.val.val.1) using 1
      apply Subtype.ext; change Hval sp = ((2 - 2 * sp.1.val) • sp.2.val.val.1, 1)
      dsimp [Hval]; rw [if_neg hs]
  have hcont : Continuous Hfun := by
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
    refine Continuous.subtype_mk ?_ _
    apply Continuous.if_le hc1 hc2 (continuous_subtype_val.comp continuous_fst) continuous_const
    intro sp hsp; have hsp' : sp.1.val = 1 / 2 := hsp
    apply Prod.ext
    · simp [hsp']; norm_num
    · simp [hsp']; ring
  refine simplyConnected_of_contractible ⟨topBase, hTop⟩
    ⟨fun sp => ⟨Hfun sp, hmem sp⟩, hcont.subtype_mk hmem⟩ (fun x => ?_) (fun x => ?_)
  · apply Subtype.ext; apply Subtype.ext; change Hval (0, x) = x.val.val
    dsimp [Hval]; rw [if_pos (by norm_num)]; exact Prod.ext rfl (by simp)
  · apply Subtype.ext; apply Subtype.ext; change Hval (1, x) = topBase.val
    dsimp [Hval]; rw [if_neg (by norm_num)]; apply Prod.ext <;> simp [topBase]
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
/-! ## Product lifting `liftOpen P Q` and contractibility building blocks -/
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
    (e : α ≃ₜ β) {S : Set α} (C : ContractibleSet S) : ContractibleSet (e '' S) where
  base := ⟨e C.base.val, mem_image_of_mem e C.base.property⟩
  H := ⟨fun sy => ⟨e (C.H (sy.1, ⟨e.symm sy.2.val, by
        rcases sy.2.property with ⟨a, ha, he⟩; rwa [← he, e.symm_apply_apply]⟩)).val,
      mem_image_of_mem e (C.H _).property⟩,
    (e.continuous.comp (continuous_subtype_val.comp (C.H.continuous.comp
      (continuous_fst.prodMk ((e.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
        (fun sy => by change e.symm sy.2.val ∈ S; rcases sy.2.property with ⟨a, ha, he⟩; rwa [← he, e.symm_apply_apply])))))).subtype_mk _⟩
  h0 y := Subtype.ext (by dsimp; rw [C.h0]; exact e.apply_symm_apply y.val)
  h1 y := Subtype.ext (by dsimp; rw [C.h1])
def mk4 (p q : ℝ × ℝ) : Standard := ![p.1, p.2, q.1, q.2]
def liftOpen (P Q : Set (ℝ × ℝ)) : Set ModelFour :=
  {p | p.val.2 < 1 ∧ (p.val.1 0, p.val.1 1) ∈ P ∧ (p.val.1 2, p.val.1 3) ∈ Q}
theorem isOpen_liftOpen {P Q : Set (ℝ × ℝ)} (hP : IsOpen P) (hQ : IsOpen Q) :
    IsOpen (liftOpen P Q) := by
  have hfst : Continuous (fun p : ModelFour => p.val.1) := continuous_fst.comp continuous_subtype_val
  exact (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const).inter
    ((hP.preimage (((continuous_apply 0).comp hfst).prodMk ((continuous_apply 1).comp hfst))).inter
     (hQ.preimage (((continuous_apply 2).comp hfst).prodMk ((continuous_apply 3).comp hfst))))
theorem simplyConnected_liftOpen {P Q : Set (ℝ × ℝ)} (CP : ContractibleSet P)
    (hQ : Convex ℝ Q) {q0 : ℝ × ℝ} (hq0 : q0 ∈ Q) : SimplyConnectedSet (liftOpen P Q) := by
  let b : liftOpen P Q := ⟨toModelFour0 (mk4 CP.base.val q0), ⟨by norm_num [toModelFour0], CP.base.property, hq0⟩⟩
  let Hval : unitInterval × liftOpen P Q → Standard × ℝ := fun sp =>
    if sp.1.val ≤ 1 / 2 then (sp.2.val.val.1, (1 - 2 * sp.1.val) * sp.2.val.val.2)
    else
      let u : unitInterval := clamp01 (2 * sp.1.val - 1)
      let p' := (CP.H (u, ⟨(sp.2.val.val.1 0, sp.2.val.val.1 1), sp.2.property.2.1⟩)).val
      let q' := (1 - u.val) • (sp.2.val.val.1 2, sp.2.val.val.1 3) + u.val • q0
      (mk4 p' q', 0)
  have hHval_mem : ∀ sp, Hval sp ∈ ModelFourSet := fun sp => by
    dsimp [Hval]; by_cases hle : sp.1.val ≤ 1 / 2
    · rw [if_pos hle]
      rcases sp.2.val.property with h0 | h1 | ⟨hn, ha, hb⟩
      · exact Or.inl (by change (1 - 2 * sp.1.val) * sp.2.val.val.2 = 0; rw [h0]; ring)
      · linarith [sp.2.property.1]
      · exact Or.inr (Or.inr ⟨hn, by change 0 ≤ _; nlinarith [sp.1.property.1], by change _ ≤ 1; nlinarith [sp.1.property.1]⟩)
    · rw [if_neg hle]; exact Or.inl rfl
  let Hfun : unitInterval × liftOpen P Q → ModelFour := fun sp => ⟨Hval sp, hHval_mem sp⟩
  have hmem : ∀ sp, Hfun sp ∈ liftOpen P Q := fun sp => by
    by_cases hs : sp.1.val ≤ 1 / 2
    · have hEq : Hval sp = (sp.2.val.val.1, (1 - 2 * sp.1.val) * sp.2.val.val.2) := by dsimp [Hval]; rw [if_pos hs]
      change (Hval sp).2 < 1 ∧ ((Hval sp).1 0, (Hval sp).1 1) ∈ P ∧ ((Hval sp).1 2, (Hval sp).1 3) ∈ Q
      rw [hEq]
      refine ⟨?_, sp.2.property.2.1, sp.2.property.2.2⟩
      have hnn : 0 ≤ sp.2.val.val.2 := by rcases sp.2.val.property with h | h | ⟨-, h, -⟩ <;> linarith
      change (1 - 2 * sp.1.val) * sp.2.val.val.2 < 1; nlinarith [sp.1.property.1, sp.2.property.1]
    · have hEq : Hval sp = (mk4 (CP.H (clamp01 (2 * sp.1.val - 1), ⟨(sp.2.val.val.1 0, sp.2.val.val.1 1), sp.2.property.2.1⟩)).val
          ((1 - (clamp01 (2 * sp.1.val - 1)).val) • (sp.2.val.val.1 2, sp.2.val.val.1 3) + (clamp01 (2 * sp.1.val - 1)).val • q0), 0) := by
        dsimp [Hval]; rw [if_neg hs]
      change (Hval sp).2 < 1 ∧ ((Hval sp).1 0, (Hval sp).1 1) ∈ P ∧ ((Hval sp).1 2, (Hval sp).1 3) ∈ Q
      rw [hEq]
      exact ⟨by norm_num, (CP.H _).property,
        hQ sp.2.property.2.2 hq0 (by linarith [(clamp01 (2 * sp.1.val - 1)).property.2]) (clamp01 (2 * sp.1.val - 1)).property.1 (by ring)⟩
  have hcont : Continuous Hfun := by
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
      (continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst.comp hp'
        · exact continuous_snd.comp hp'
        · exact continuous_fst.comp hq'
        · exact continuous_snd.comp hq').prodMk continuous_const
    refine Continuous.subtype_mk ?_ _
    apply Continuous.if_le hc1 hc2 (continuous_subtype_val.comp continuous_fst) continuous_const
    intro sp hsp; have hsp' : sp.1.val = 1 / 2 := hsp
    have hu0 : clamp01 (2 * sp.1.val - 1) = 0 := clamp01_of_nonpos (by linarith)
    exact Prod.ext (by ext i; rw [hu0, CP.h0]; fin_cases i <;> simp [mk4]) (by simp [hsp'])
  refine simplyConnected_of_contractible b ⟨fun sp => ⟨Hfun sp, hmem sp⟩, hcont.subtype_mk hmem⟩
    (fun x => Subtype.ext (Subtype.ext (by change Hval (0, x) = x.val.val; dsimp [Hval]; rw [if_pos (by norm_num)]; exact Prod.ext rfl (by simp))))
    (fun x => Subtype.ext (Subtype.ext (by
      change Hval (1, x) = b.val.val; dsimp [Hval]; rw [if_neg (by norm_num)]
      have hu1 : clamp01 (2 * (1 : ℝ) - 1) = 1 := clamp01_of_ge_one (by norm_num)
      exact Prod.ext (by ext i; change mk4 (CP.H (clamp01 (2 * (1 : ℝ) - 1), _)).val _ i = mk4 CP.base.val q0 i
                         rw [hu1, CP.h1]; fin_cases i <;> simp [mk4]) rfl)))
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
      have h1' : |c.1| ≤ 1 / 4 := hcl.2.2.1; have h2' : |c.2| ≤ 1 / 4 := hcl.2.2.2; rcases hcOut with h1 | h2 <;> linarith⟩, ⟨by norm_num [toModelFour0], hp, hcQ⟩⟩
  refine ⟨toModelFour0 (mk4 CP.base.val c), hBaseMem _ CP.base.property, fun x hx => ?_⟩
  obtain ⟨γP, hγP⟩ := CP.isPathConnected.joinedIn CP.base.val CP.base.property (x.val.1 0, x.val.1 1) hx.2.2.1
  have hj1 : JoinedIn (W ∩ liftOpen P Q) (toModelFour0 (mk4 CP.base.val c))
      (toModelFour0 (mk4 (x.val.1 0, x.val.1 1) c)) :=
    ⟨⟨⟨fun t => toModelFour0 (mk4 (γP t) c), continuous_toModelFour0.comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst.comp γP.continuous
        · exact continuous_snd.comp γP.continuous
        · exact continuous_const
        · exact continuous_const)⟩, congrArg (fun p => toModelFour0 (mk4 p c)) γP.source,
      congrArg (fun p => toModelFour0 (mk4 p c)) γP.target⟩, fun t => hBaseMem (γP t) (hγP t)⟩
  exact hj1.trans (hJoin x hx).symm
end Poincare4D.H3Y.Model
end Mod_H3YModelNegHelper

-- === BEGIN H3YModelNegDomains ===
section Mod_H3YModelNegDomains
-- stripped: import H3YModelNegHelper
/-! # H3YModelNegDomains — Contractible planar domains & straight-line path helpers (MODEL)
Self-contained helpers for the 23-set cover of `ModelFour \ Kmodel` used ONLY in the T2
B-active MODEL inhabitant (`bActiveModelPackageR5F`). -/
-- stripped: noncomputable section
-- stripped: set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y.Model
open Poincare4D.H3Y
/-! ## 1. Contractibility of planar half-annuli & complex half-annuli (zero trig!) -/
def halfAnnulus (s : ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| < 2 ∧ |p.2| < 2 ∧ 0 < s * p.2 ∧ R ^ 2 < p.1 ^ 2 + p.2 ^ 2}
theorem isOpen_halfAnnulus (s R : ℝ) : IsOpen (halfAnnulus s R) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
   ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
     (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2)))))
def contractible_halfAnnulus {s R : ℝ} (hs : s = 1 ∨ s = -1) (hR0 : 0 < R) (hR1 : R ≤ 1) :
    ContractibleSet (halfAnnulus s R) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hbase : ((0 : ℝ), s * (3 / 2 : ℝ)) ∈ halfAnnulus s R := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · rcases hs with rfl | rfl <;> norm_num
    · rw [← mul_assoc, show s * s = s ^ 2 by ring, hs2]; norm_num
    · rw [zero_pow (by norm_num), mul_pow, hs2]; nlinarith
  have hrho_pos : ∀ p ∈ halfAnnulus s R, 0 < max |p.1| |p.2| := fun p hp => by
    have : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_le_of_lt (sq_nonneg R) hp.2.2.2
    by_contra h; push_neg at h
    have h1 : p.1 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) h) (abs_nonneg _))
    have h2 : p.2 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) h) (abs_nonneg _))
    rw [h1, h2] at this; norm_num at this
  let step1 (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
    let ρ := max |p.1| |p.2|
    let α := (1 - u) + u * (3 / (2 * ρ))
    (α * p.1, α * p.2)
  let step2 (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
    (p.1, (1 - u) * p.2 + u * (s * (3 / 2)))
  let step3 (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
    ((1 - u) * p.1, s * (3 / 2))
  let Hfun : unitInterval × halfAnnulus s R → ℝ × ℝ := fun sp =>
    if sp.1.val ≤ 1 / 2 then step1 (2 * sp.1.val) sp.2.val
    else if sp.1.val ≤ 3 / 4 then step2 (4 * sp.1.val - 2) (step1 1 sp.2.val)
    else step3 (4 * sp.1.val - 3) (step2 1 (step1 1 sp.2.val))
  have hstep1_mem : ∀ (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (p : ℝ × ℝ) (hp : p ∈ halfAnnulus s R),
      step1 u p ∈ halfAnnulus s R := by
    intro u hu0 hu1 p hp
    have hρ := hrho_pos p hp; set ρ := max |p.1| |p.2|; set α := (1 - u) + u * (3 / (2 * ρ))
    have hρlt : ρ < 2 := max_lt hp.1 hp.2.1
    have hαpos : 0 < α := by
      have h1 : 0 < 3 / (2 * ρ) := by positivity
      by_cases hu : u = 0
      · dsimp [α]; rw [hu]; norm_num
      · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu); dsimp [α]; nlinarith
    have hαρ : α * ρ = (1 - u) * ρ + u * (3 / 2) := by dsimp [α]; field_simp [hρ.ne']
    have hαρ_lt : α * ρ < 2 := by
      rw [hαρ]; exact convex_lt (by linarith) hu0 (by ring) hρlt (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos hαpos]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) hαpos.le) hαρ_lt
    · rw [abs_mul, abs_of_pos hαpos]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) hαpos.le) hαρ_lt
    · rw [show s * (α * p.2) = α * (s * p.2) by ring]; exact mul_pos hαpos hp.2.2.1
    · by_cases hle : ρ ≤ 3 / 2
      · have hα1 : 1 ≤ α := by
          have : 1 ≤ 3 / (2 * ρ) := (one_le_div (by positivity)).mpr (by linarith)
          dsimp [α]; nlinarith
        have : (α * p.1) ^ 2 + (α * p.2) ^ 2 = α ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by ring
        have hα2 : 1 ≤ α ^ 2 := by nlinarith
        rw [this]; nlinarith [hp.2.2.2, mul_le_mul_of_nonneg_right hα2 (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)]
      · push_neg at hle
        have hαρ_ge : 3 / 2 ≤ α * ρ := by rw [hαρ]; nlinarith
        have hmax_sq : (α * ρ) ^ 2 ≤ (α * p.1) ^ 2 + (α * p.2) ^ 2 := by
          rcases le_total |p.1| |p.2| with h | h
          · rw [show ρ = |p.2| from max_eq_right h]; rw [mul_pow, sq_abs]; nlinarith
          · rw [show ρ = |p.1| from max_eq_left h]; rw [mul_pow, sq_abs]; nlinarith
        nlinarith
  have hstep1_one : ∀ (p : ℝ × ℝ) (hp : p ∈ halfAnnulus s R),
      max |(step1 1 p).1| |(step1 1 p).2| = 3 / 2 := by
    intro p hp; have hρ := hrho_pos p hp
    have hα : (1 - (1 : ℝ)) + 1 * (3 / (2 * max |p.1| |p.2|)) = 3 / (2 * max |p.1| |p.2|) := by ring
    dsimp [step1]; rw [hα, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 3 / (2 * max |p.1| |p.2|)),
      ← mul_max_of_nonneg _ _ (by positivity)]
    field_simp [hρ.ne']
  have hmem : ∀ sp, Hfun sp ∈ halfAnnulus s R := fun sp => by
    dsimp [Hfun]; split_ifs with h1 h2
    · exact hstep1_mem _ (by linarith [sp.1.property.1]) (by linarith) _ sp.2.property
    · have hq := hstep1_mem 1 zero_le_one le_rfl _ sp.2.property
      have hm := hstep1_one _ sp.2.property
      set q := step1 1 sp.2.val
      set u := 4 * sp.1.val - 2
      have hu0 : 0 ≤ u := by linarith
      have hu1 : u ≤ 1 := by linarith
      have hq1 : |q.1| ≤ 3 / 2 := hm ▸ le_max_left _ _
      have hq2 : |q.2| ≤ 3 / 2 := hm ▸ le_max_right _ _
      have hsy_pos : 0 < s * q.2 := hq.2.2.1
      have hsy_le : s * q.2 ≤ 3 / 2 := by
        rcases hs with rfl | rfl
        · linarith [(abs_le.mp hq2).2]
        · linarith [(abs_le.mp hq2).1]
      have hsy_new : s * ((1 - u) * q.2 + u * (s * (3 / 2))) = (1 - u) * (s * q.2) + u * (3 / 2) := by
        have : s * (s * (3 / 2)) = s ^ 2 * (3 / 2) := by ring
        nlinarith [hs2]
      refine ⟨by linarith, ?_, ?_, ?_⟩
      · have : |(1 - u) * q.2 + u * (s * (3 / 2))| = s * ((1 - u) * q.2 + u * (s * (3 / 2))) := by
          have hpos : 0 < s * ((1 - u) * q.2 + u * (s * (3 / 2))) := by
            rw [hsy_new]; exact convex_gt (by linarith) hu0 (by ring) hsy_pos (by norm_num)
          rcases hs with rfl | rfl
          · rw [one_mul] at hpos; rw [one_mul]; exact abs_of_pos (by linarith)
          · rw [neg_one_mul] at hpos; rw [neg_one_mul]; exact abs_of_neg (by linarith)
        rw [this, hsy_new]; exact convex_lt (by linarith) hu0 (by ring) (by linarith) (by norm_num)
      · rw [hsy_new]; exact convex_gt (by linarith) hu0 (by ring) hsy_pos (by norm_num)
      · have hsq_eq : ((1 - u) * q.2 + u * (s * (3 / 2))) ^ 2 = ((1 - u) * (s * q.2) + u * (3 / 2)) ^ 2 := by
          have := congrArg (· ^ 2) hsy_new; rw [mul_pow, hs2, one_mul] at this; exact this
        rw [hsq_eq]
        have hle2 : s * q.2 ≤ (1 - u) * (s * q.2) + u * (3 / 2) := by nlinarith
        have hq2sq : q.2 ^ 2 = (s * q.2) ^ 2 := by symm; rw [mul_pow, hs2, one_mul]
        nlinarith [hq.2.2.2]
    · have hq := hstep1_mem 1 zero_le_one le_rfl _ sp.2.property
      have hm := hstep1_one _ sp.2.property
      set u := 4 * sp.1.val - 3
      have hu0 : 0 ≤ u := by linarith
      have hu1 : u ≤ 1 := by linarith [sp.1.property.2]
      have hq1 : |(step1 1 sp.2.val).1| ≤ 3 / 2 := hm ▸ le_max_left _ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · change |(1 - u) * (step1 1 sp.2.val).1| < 2
        rw [abs_mul, abs_of_nonneg (by linarith)]; nlinarith
      · rcases hs with rfl | rfl <;> norm_num
      · change 0 < s * (s * (3 / 2)); rw [← mul_assoc, show s * s = s ^ 2 by ring, hs2]; norm_num
      · change R ^ 2 < ((1 - u) * (step1 1 sp.2.val).1) ^ 2 + (s * (3 / 2)) ^ 2
        rw [show (s * (3 / 2)) ^ 2 = s ^ 2 * (3 / 2) ^ 2 by ring, hs2]; nlinarith
  have hcont : Continuous Hfun := by
    have hp : Continuous (fun sp : unitInterval × halfAnnulus s R => sp.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hρ : Continuous (fun sp : unitInterval × halfAnnulus s R => max |sp.2.val.1| |sp.2.val.2|) :=
      (continuous_abs.comp (continuous_fst.comp hp)).max (continuous_abs.comp (continuous_snd.comp hp))
    have hc1 : Continuous (fun sp : unitInterval × halfAnnulus s R => step1 (2 * sp.1.val) sp.2.val) := by
      have hα : Continuous (fun sp : unitInterval × halfAnnulus s R =>
          (1 - 2 * sp.1.val) + 2 * sp.1.val * (3 / (2 * max |sp.2.val.1| |sp.2.val.2|))) :=
        (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).add
          ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_const.div (continuous_const.mul hρ) (fun sp => (mul_pos two_pos (hrho_pos _ sp.2.property)).ne')))
      exact (hα.mul (continuous_fst.comp hp)).prodMk (hα.mul (continuous_snd.comp hp))
    have hs1 : Continuous (fun sp : unitInterval × halfAnnulus s R => step1 1 sp.2.val) := by
      have hα : Continuous (fun sp : unitInterval × halfAnnulus s R =>
          (1 - (1 : ℝ)) + 1 * (3 / (2 * max |sp.2.val.1| |sp.2.val.2|))) :=
        continuous_const.add (continuous_const.mul
          (continuous_const.div (continuous_const.mul hρ) (fun sp => (mul_pos two_pos (hrho_pos _ sp.2.property)).ne')))
      exact (hα.mul (continuous_fst.comp hp)).prodMk (hα.mul (continuous_snd.comp hp))
    have hc2 : Continuous (fun sp : unitInterval × halfAnnulus s R => step2 (4 * sp.1.val - 2) (step1 1 sp.2.val)) :=
      (continuous_fst.comp hs1).prodMk
        (((continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
          (continuous_snd.comp hs1)).add
         (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).mul continuous_const))
    have hc3 : Continuous (fun sp : unitInterval × halfAnnulus s R => step3 (4 * sp.1.val - 3) (step2 1 (step1 1 sp.2.val))) :=
      ((continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
        (continuous_fst.comp hs1)).prodMk continuous_const
    refine Continuous.if_le hc1 (Continuous.if_le hc2 hc3 (continuous_subtype_val.comp continuous_fst) continuous_const
      (fun sp hsp => by have hsp' : sp.1.val = 3 / 4 := hsp; apply Prod.ext <;> simp [step2, step3, hsp'] <;> ring))
      (continuous_subtype_val.comp continuous_fst) continuous_const
      (fun sp hsp => by have hsp' : sp.1.val = 1 / 2 := hsp
                        rw [if_pos (by linarith)]; apply Prod.ext <;> simp [step1, step2, hsp'] <;> ring)
  exact ⟨⟨(0, s * (3 / 2)), hbase⟩, ⟨fun sp => ⟨Hfun sp, hmem sp⟩, hcont.subtype_mk hmem⟩,
    fun x => Subtype.ext (by dsimp [Hfun]; rw [if_pos (by norm_num)]; apply Prod.ext <;> simp [step1]),
    fun x => Subtype.ext (by dsimp [Hfun]; rw [if_neg (by norm_num), if_neg (by norm_num)]; apply Prod.ext <;> (dsimp [step3]; norm_num))⟩
/-! ## 2. Contractibility of complex half-annulus `{z | r0 < ‖z‖ < 2*r0 ∧ 0 < s * z.im}` -/
def complexHalfAnnulus (s : ℝ) : Set ℂ :=
  {z | r0 < ‖z‖ ∧ ‖z‖ < 2 * r0 ∧ 0 < s * z.im}
theorem isOpen_complexHalfAnnulus (s : ℝ) : IsOpen (complexHalfAnnulus s) :=
  (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
     (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)))
def contractible_complexHalfAnnulus {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ContractibleSet (complexHalfAnnulus s) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let Rmid := (3 / 2 : ℝ) * r0
  have hRmid : 0 < Rmid := by positivity [r0_pos]
  have hbase : (⟨0, s * Rmid⟩ : ℂ) ∈ complexHalfAnnulus s := by
    have hn : ‖(⟨0, s * Rmid⟩ : ℂ)‖ = Rmid := by
      rw [Complex.norm_def, Complex.normSq_apply]; dsimp
      rw [show 0 * 0 + s * Rmid * (s * Rmid) = s ^ 2 * Rmid ^ 2 by ring, hs2, one_mul, Real.sqrt_sq hRmid.le]
    refine ⟨by rw [hn]; dsimp [Rmid]; linarith [r0_pos], by rw [hn]; dsimp [Rmid]; linarith [r0_pos], ?_⟩
    change 0 < s * (s * Rmid); rw [← mul_assoc, show s * s = s ^ 2 by ring, hs2]; linarith
  let st1 (u : ℝ) (z : ℂ) : ℂ := ((((1 - u) + u * (Rmid / ‖z‖) : ℝ) : ℂ) * z)
  let st2 (u : ℝ) (z : ℂ) : ℂ := ⟨(1 - u) * z.re, s * Real.sqrt (max 0 (Rmid ^ 2 - ((1 - u) * z.re) ^ 2))⟩
  let Hfun : unitInterval × complexHalfAnnulus s → ℂ := fun sp =>
    if sp.1.val ≤ 1 / 2 then st1 (2 * sp.1.val) sp.2.val
    else st2 (2 * sp.1.val - 1) (st1 1 sp.2.val)
  have hst1_norm : ∀ (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (z : ℂ) (hz : z ∈ complexHalfAnnulus s),
      ‖st1 u z‖ = (1 - u) * ‖z‖ + u * Rmid ∧ 0 < s * (st1 u z).im := by
    intro u hu0 hu1 z hz
    have hzn : 0 < ‖z‖ := lt_trans r0_pos hz.1
    have hα : 0 < (1 - u) + u * (Rmid / ‖z‖) := by
      have : 0 < Rmid / ‖z‖ := div_pos hRmid hzn
      by_cases hu : u = 0
      · rw [hu]; norm_num
      · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu); nlinarith
    constructor
    · dsimp [st1]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]; field_simp [hzn.ne']
    · have him : (st1 u z).im = ((1 - u) + u * (Rmid / ‖z‖)) * z.im := by simp [st1]
      rw [him, show s * (((1 - u) + u * (Rmid / ‖z‖)) * z.im) = ((1 - u) + u * (Rmid / ‖z‖)) * (s * z.im) by ring]
      exact mul_pos hα hz.2.2
  have hmem : ∀ sp, Hfun sp ∈ complexHalfAnnulus s := fun sp => by
    dsimp [Hfun]; split_ifs with h1
    · obtain ⟨hn, hi⟩ := hst1_norm (2 * sp.1.val) (by linarith [sp.1.property.1]) (by linarith) _ sp.2.property
      exact ⟨by rw [hn]; exact convex_gt (by linarith) (by linarith [sp.1.property.1]) (by ring) sp.2.property.1 (by dsimp [Rmid]; linarith [r0_pos]),
        by rw [hn]; exact convex_lt (by linarith) (by linarith [sp.1.property.1]) (by ring) sp.2.property.2.1 (by dsimp [Rmid]; linarith [r0_pos]), hi⟩
    · obtain ⟨hn1, hi1⟩ := hst1_norm 1 zero_le_one le_rfl _ sp.2.property
      simp only [sub_self, zero_mul, one_mul, zero_add] at hn1
      set w := st1 1 sp.2.val
      set u := 2 * sp.1.val - 1
      have hu0 : 0 ≤ u := by linarith
      have hu1 : u ≤ 1 := by linarith [sp.1.property.2]
      have hre_sq : w.re ^ 2 + w.im ^ 2 = Rmid ^ 2 := by
        rw [← hn1, Complex.sq_norm, Complex.normSq_apply]; ring
      have him_pos : 0 < w.im ^ 2 := by
        have : (s * w.im) ^ 2 > 0 := sq_pos_of_pos hi1
        rw [mul_pow, hs2, one_mul] at this; exact this
      have hrad_pos : 0 < Rmid ^ 2 - ((1 - u) * w.re) ^ 2 := by
        have h1u : (1 - u) ^ 2 ≤ 1 := by nlinarith
        have hre_le : ((1 - u) * w.re) ^ 2 ≤ w.re ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg w.re]
        linarith
      have hmx : max 0 (Rmid ^ 2 - ((1 - u) * w.re) ^ 2) = Rmid ^ 2 - ((1 - u) * w.re) ^ 2 :=
        max_eq_right hrad_pos.le
      have hn2 : ‖st2 u w‖ = Rmid := by
        dsimp [st2]; rw [hmx, Complex.norm_def, Complex.normSq_apply]; dsimp
        rw [show (s * Real.sqrt (Rmid ^ 2 - ((1 - u) * w.re) ^ 2)) * (s * Real.sqrt (Rmid ^ 2 - ((1 - u) * w.re) ^ 2)) =
            s ^ 2 * (Real.sqrt (Rmid ^ 2 - ((1 - u) * w.re) ^ 2)) ^ 2 by ring,
          hs2, one_mul, Real.sq_sqrt hrad_pos.le]
        have : (1 - u) * w.re * ((1 - u) * w.re) + (Rmid ^ 2 - ((1 - u) * w.re) ^ 2) = Rmid ^ 2 := by ring
        rw [this, Real.sqrt_sq hRmid.le]
      refine ⟨by rw [hn2]; dsimp [Rmid]; linarith [r0_pos], by rw [hn2]; dsimp [Rmid]; linarith [r0_pos], ?_⟩
      change 0 < s * (s * Real.sqrt (max 0 (Rmid ^ 2 - ((1 - u) * w.re) ^ 2)))
      rw [hmx, ← mul_assoc, show s * s = s ^ 2 by ring, hs2, one_mul]
      exact Real.sqrt_pos.mpr hrad_pos
  have hcont : Continuous Hfun := by
    have hz : Continuous (fun sp : unitInterval × complexHalfAnnulus s => sp.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hc1 : Continuous (fun sp : unitInterval × complexHalfAnnulus s => st1 (2 * sp.1.val) sp.2.val) :=
      (Complex.continuous_ofReal.comp ((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).add
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_const.div (continuous_norm.comp hz) (fun sp => (lt_trans r0_pos sp.2.property.1).ne'))))).mul hz
    have hw : Continuous (fun sp : unitInterval × complexHalfAnnulus s => st1 1 sp.2.val) :=
      (Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
        (continuous_const.div (continuous_norm.comp hz) (fun sp => (lt_trans r0_pos sp.2.property.1).ne'))))).mul hz
    have hc2 : Continuous (fun sp : unitInterval × complexHalfAnnulus s => st2 (2 * sp.1.val - 1) (st1 1 sp.2.val)) :=
      continuous_complex_mk
        ((continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
          (Complex.continuous_re.comp hw))
        (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub
          (((continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
            (Complex.continuous_re.comp hw)).pow 2)))))
    refine Continuous.if_le hc1 hc2 (continuous_subtype_val.comp continuous_fst) continuous_const fun sp hsp => ?_
    have hsp' : sp.1.val = 1 / 2 := hsp
    obtain ⟨hn1, hi1⟩ := hst1_norm 1 zero_le_one le_rfl _ sp.2.property
    simp only [sub_self, zero_mul, one_mul, zero_add] at hn1
    set w := st1 1 sp.2.val
    have hre_sq : w.re ^ 2 + w.im ^ 2 = Rmid ^ 2 := by rw [← hn1, Complex.sq_norm, Complex.normSq_apply]; ring
    apply Complex.ext
    · simp [st1, st2, hsp', w]
    · simp only [st2, hsp']
      have h1 : Rmid ^ 2 - w.re ^ 2 = (s * w.im) ^ 2 := by
        rw [show (s * w.im) ^ 2 = s ^ 2 * w.im ^ 2 by ring, hs2, one_mul]; linarith
      change (st1 (2 * (1 / 2 : ℝ)) sp.2.val).im =
        s * Real.sqrt (max 0 (Rmid ^ 2 - ((1 - (2 * (1 / 2 : ℝ) - 1)) * w.re) ^ 2))
      rw [show (2 * (1 / 2 : ℝ)) = 1 by norm_num, sub_self, sub_zero, one_mul, h1, max_eq_right (sq_nonneg _),
        Real.sqrt_sq hi1.le, ← mul_assoc, show s * s = s ^ 2 by ring, hs2, one_mul]
  exact ⟨⟨⟨0, s * Rmid⟩, hbase⟩, ⟨fun sp => ⟨Hfun sp, hmem sp⟩, hcont.subtype_mk hmem⟩,
    fun x => Subtype.ext (by dsimp [Hfun]; rw [if_pos (by norm_num)]; simp [st1]),
    fun x => Subtype.ext (by dsimp [Hfun]; rw [if_neg (by norm_num)]
                             apply Complex.ext
                             · dsimp [st2]; norm_num
                             · dsimp [st2]; norm_num [max_eq_right (sq_nonneg Rmid), Real.sqrt_sq hRmid.le])⟩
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
  ⟨⟨⟨fun u => ⟨(mk4 p ((1 - u.val) • q0 + u.val • q1), t), hm u⟩,
     ((continuous_pi (fun i => by
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add (continuous_subtype_val.mul continuous_const)
        · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add (continuous_subtype_val.mul continuous_const))).prodMk continuous_const).subtype_mk hm⟩,
    Subtype.ext (Prod.ext (by ext i; fin_cases i <;> simp [mk4]) rfl),
    Subtype.ext (Prod.ext (by ext i; fin_cases i <;> simp [mk4]) rfl)⟩, hS⟩
end Poincare4D.H3Y.Model
end Mod_H3YModelNegDomains

-- === BEGIN H3YModelNegligible ===
section Mod_H3YModelNegligible
-- stripped: import H3YModelNegDomains

/-! # H3YModelNegligible — `Pi1Negligible` for `ModelFour` and `M2` half-space (MODEL)
Proves `modelFour_simplyConnected`, `modelFour_compl_simplyConnected`, and
`modelB_negligible : Pi1Negligible (X := ModelFour) Kmodel` via the 23-set simply-connected
union chain (`H3YModelSvK`), plus `modelM2_negligible` for the model `M2` levels.
Used ONLY for the T2 B-active MODEL inhabitant (`bActiveModelPackageR5F`). -/
-- stripped: noncomputable section
-- stripped: set_option autoImplicit false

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
     ⟨by norm_num [toModelFour0], hp, by constructor <;> norm_num⟩⟩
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
      have : s * (s * (5 / 16)) = s ^ 2 * (5 / 16) := by ring
      nlinarith [hs2]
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
      have : s * (s * (5 / 16)) = s ^ 2 * (5 / 16) := by ring
      nlinarith [hs2]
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
end Mod_H3YModelNegligible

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
      have : s * (s * (5 / 16)) = s ^ 2 * (5 / 16) := by ring
      nlinarith [hs2]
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
      have : s * (s * (5 / 16)) = s ^ 2 * (5 / 16) := by ring
      nlinarith [hs2]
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
  · exact join_Mtop_B (fun y hy => ⟨hTop ⟨hSub hy.2, hy.1⟩, hy.2⟩) hxw.2 hx.2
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
  · exact join_Wtop_x2 hs hQc hQs hcQ hmidQ (fun y hy => ⟨hTop hy.1, hy.2⟩) hSub hxw hx.2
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
  · exact join_Wtop_x3 hs hQc hQs hcQ hmidQ (fun y hy => ⟨hTop hy.1, hy.2⟩) hSub hxw hx.2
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
  · have := congrFun hv 0; change 10 + s1.val 0 = 10 + s2.val 0 at this; linarith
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
  exact hj1.trans (join_Mtop_B (fun y hy => ⟨⟨disjoint_right.mp hdisj hy.2, hy.1⟩, hy.2⟩) hx.1.2 hx.2).symm

theorem modelM2_negligible : Pi1Negligible (X := ModelFour) (range modelM2Sphere) :=
  pi1Negligible_of_simplyConnected modelFour_simplyConnected modelM2_compl_simplyConnected

#print axioms step_B
#print axioms step_x2
#print axioms step_x3
#print axioms modelM2_negligible
end Poincare4D.H3Y.Model
end Mod_H3YModelNegChain

