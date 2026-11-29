import H3YModelTower
/-! # H3YModelNegHelper — Contractibility, `Wtop`, `liftOpen`, and union step helpers (MODEL) -/
noncomputable section
set_option autoImplicit false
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
    · rw [hsp']; norm_num
    · rw [hsp']; ring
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
