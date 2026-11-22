import H3YSceneR5F

/-! # H3YModelContract — Contractibility & `Pi1Negligible` helpers (MODEL)
Self-contained topological helpers used ONLY for the T2 B-active MODEL inhabitant. -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.Section10Skeleton (Pi1Negligible inc)

def SimplyConnectedSet {X : Type*} [TopologicalSpace X] (W : Set X) : Prop :=
  IsPathConnected W ∧ ∀ (x : W) (γ : Path x x), γ.Homotopic (Path.refl x)

def clamp01 (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 r), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem continuous_clamp01 : Continuous clamp01 :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem clamp01_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (clamp01 r : ℝ) = r := by
  simp [clamp01, min_eq_right h1, max_eq_right h0]

theorem clamp01_of_nonpos {r : ℝ} (hr : r ≤ 0) : clamp01 r = 0 :=
  Subtype.ext (by simp [clamp01, min_eq_right (le_trans hr (by norm_num : (0 : ℝ) ≤ 1)), max_eq_left hr])

theorem clamp01_of_ge_one {r : ℝ} (hr : 1 ≤ r) : clamp01 r = 1 :=
  Subtype.ext (by simp [clamp01, min_eq_left hr])

theorem mkPathHomotopy {X : Type*} [TopologicalSpace X] {a b : X} {p q : Path a b}
    (F : C(unitInterval × unitInterval, X))
    (h0 : ∀ t, F (0, t) = p t) (h1 : ∀ t, F (1, t) = q t)
    (hs0 : ∀ s, F (s, 0) = a) (hs1 : ∀ s, F (s, 1) = b) : p.Homotopic q :=
  ⟨⟨⟨F, h0, h1⟩, fun s t ht => by
    rcases ht with rfl | rfl
    · exact (hs0 s).trans p.source.symm
    · exact (hs1 s).trans p.target.symm⟩⟩

def subInc {X : Type*} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B) : C(A, B) :=
  ⟨fun z => ⟨z.val, h z.property⟩, continuous_subtype_val.subtype_mk (fun z => h z.property)⟩

def mapPath {X : Type*} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B)
    {x y : A} (p : Path x y) : Path (subInc h x) (subInc h y) :=
  p.map (subInc h).continuous

theorem mapPath_homotopic {X : Type*} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B)
    {x y : A} {p q : Path x y} (hpq : p.Homotopic q) :
    (mapPath h p).Homotopic (mapPath h q) :=
  hpq.map (subInc h)

theorem homotopic_of_loop_null {X : Type*} [TopologicalSpace X] {a b : X}
    {p q : Path a b} (hloop : (p.trans q.symm).Homotopic (Path.refl a)) : p.Homotopic q :=
  ((Path.Homotopic.trans_refl p).symm.trans
    (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.symm_trans q).symm)).trans
    ((Path.Homotopic.trans_assoc p q.symm q).symm.trans
      ((Path.Homotopic.hcomp hloop (Path.Homotopic.refl _)).trans (Path.Homotopic.refl_trans q)))

theorem homotopic_in_sub {X : Type*} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    (hS : SimplyConnectedSet A) {x y : B} {p q : Path x y}
    (hp : ∀ t, (p t).val ∈ A) (hq : ∀ t, (q t).val ∈ A) : p.Homotopic q := by
  let xA : A := ⟨x.val, by simpa [p.source] using hp 0⟩
  let yA : A := ⟨y.val, by simpa [p.target] using hp 1⟩
  let pA : Path xA yA :=
    ⟨⟨fun t => ⟨(p t).val, hp t⟩, (continuous_subtype_val.comp p.continuous).subtype_mk hp⟩,
      Subtype.ext (congrArg (Subtype.val : B → X) p.source),
      Subtype.ext (congrArg (Subtype.val : B → X) p.target)⟩
  let qA : Path xA yA :=
    ⟨⟨fun t => ⟨(q t).val, hq t⟩, (continuous_subtype_val.comp q.continuous).subtype_mk hq⟩,
      Subtype.ext (congrArg (Subtype.val : B → X) q.source),
      Subtype.ext (congrArg (Subtype.val : B → X) q.target)⟩
  have hm := mapPath_homotopic hAB (homotopic_of_loop_null (hS.2 xA (pA.trans qA.symm)))
  have hx : subInc hAB xA = x := Subtype.ext rfl
  have hy : subInc hAB yA = y := Subtype.ext rfl
  have hp_eq : mapPath hAB pA = p.cast hx.symm hy.symm := by ext t; rfl
  have hq_eq : mapPath hAB qA = q.cast hx.symm hy.symm := by ext t; rfl
  rw [hp_eq, hq_eq] at hm
  rcases hm with ⟨F⟩
  exact mkPathHomotopy ⟨fun st => F st, F.continuous⟩
    (fun t => F.map_zero_left t) (fun t => F.map_one_left t)
    (fun s => (F.prop' s 0 (Or.inl rfl)).trans (by simp [Path.cast, p.source]))
    (fun s => (F.prop' s 1 (Or.inr rfl)).trans (by simp [Path.cast, p.target]))

theorem simplyConnected_of_contractible {X : Type*} [TopologicalSpace X] {W : Set X}
    (p : W) (H : C(unitInterval × W, W))
    (h0 : ∀ x : W, H (0, x) = x) (h1 : ∀ x : W, H (1, x) = p) :
    SimplyConnectedSet W := by
  refine ⟨⟨p.val, p.property, fun y hy => ?_⟩, fun x γ => ?_⟩
  · exact JoinedIn.symm ⟨⟨⟨fun t => (H (t, ⟨y, hy⟩)).val,
      continuous_subtype_val.comp (H.continuous.comp (continuous_id.prodMk continuous_const))⟩,
      congrArg Subtype.val (h0 _), congrArg Subtype.val (h1 _)⟩, fun t => (H (t, ⟨y, hy⟩)).property⟩
  · let mid : Path x x :=
      ⟨⟨fun t => H (clamp01 (min (3 * t.val) (min 1 (3 * (1 - t.val)))), x),
        H.continuous.comp ((continuous_clamp01.comp
          ((continuous_const.mul continuous_subtype_val).min
            (continuous_const.min (continuous_const.mul (continuous_const.sub continuous_subtype_val))))).prodMk
          continuous_const)⟩,
       by change H (clamp01 (min (3 * (0 : ℝ)) (min 1 (3 * (1 - 0)))), x) = x
          rw [clamp01_of_nonpos (min_le_of_left_le (by norm_num))]; exact h0 x,
       by change H (clamp01 (min (3 * (1 : ℝ)) (min 1 (3 * (1 - 1)))), x) = x
          rw [clamp01_of_nonpos (min_le_of_right_le (min_le_of_right_le (by norm_num)))]; exact h0 x⟩
    have hF1 : γ.Homotopic mid := by
      let f : unitInterval × unitInterval → W := fun st =>
        if st.2.val ≤ st.1.val / 3 then H (clamp01 (3 * st.2.val), x)
        else if st.2.val ≤ 1 - st.1.val / 3 then
          H (st.1, γ (clamp01 ((st.2.val - st.1.val / 3) / (1 - 2 * st.1.val / 3))))
        else H (clamp01 (3 * (1 - st.2.val)), x)
      have hden : ∀ st : unitInterval × unitInterval, 1 - 2 * st.1.val / 3 ≠ 0 := fun st => by
        linarith [st.1.property.2]
      have hcont_m : Continuous (fun st : unitInterval × unitInterval =>
          H (st.1, γ (clamp01 ((st.2.val - st.1.val / 3) / (1 - 2 * st.1.val / 3))))) :=
        H.continuous.comp (continuous_fst.prodMk (γ.continuous.comp (continuous_clamp01.comp
          (((continuous_subtype_val.comp continuous_snd).sub
            ((continuous_subtype_val.comp continuous_fst).div_const 3)).div
            (continuous_const.sub ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).div_const 3))
            hden))))
      have hcont_r : Continuous (fun st : unitInterval × unitInterval =>
          H (clamp01 (3 * (1 - st.2.val)), x)) :=
        H.continuous.comp ((continuous_clamp01.comp
          (continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))).prodMk
          continuous_const)
      have hcont_l : Continuous (fun st : unitInterval × unitInterval =>
          H (clamp01 (3 * st.2.val), x)) :=
        H.continuous.comp ((continuous_clamp01.comp
          (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).prodMk continuous_const)
      have hcont_mr : Continuous (fun st : unitInterval × unitInterval =>
          if st.2.val ≤ 1 - st.1.val / 3 then
            H (st.1, γ (clamp01 ((st.2.val - st.1.val / 3) / (1 - 2 * st.1.val / 3))))
          else H (clamp01 (3 * (1 - st.2.val)), x)) := by
        apply Continuous.if_le hcont_m hcont_r (continuous_subtype_val.comp continuous_snd)
          (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 3))
        intro st hst
        have hst' : st.2.val = 1 - st.1.val / 3 := hst
        have hq : (st.2.val - st.1.val / 3) / (1 - 2 * st.1.val / 3) = 1 :=
          (div_eq_one_iff_eq (hden st)).mpr (by linarith)
        have hc2 : clamp01 (3 * (1 - st.2.val)) = st.1 := by
          have hr : 3 * (1 - st.2.val) = st.1.val := by linarith
          rw [hr]; exact Subtype.ext (clamp01_of_mem st.1.property.1 st.1.property.2)
        rw [hq, clamp01_of_ge_one le_rfl, γ.target, hc2]
      have hcont_f : Continuous f := by
        apply Continuous.if_le hcont_l hcont_mr (continuous_subtype_val.comp continuous_snd)
          ((continuous_subtype_val.comp continuous_fst).div_const 3)
        intro st hst
        have hst' : st.2.val = st.1.val / 3 := hst
        rw [if_pos (by linarith [st.1.property.2] : st.2.val ≤ 1 - st.1.val / 3)]
        have hq : (st.2.val - st.1.val / 3) / (1 - 2 * st.1.val / 3) = 0 := by rw [hst']; simp
        have hc1 : clamp01 (3 * st.2.val) = st.1 := by
          have hr : 3 * st.2.val = st.1.val := by linarith
          rw [hr]; exact Subtype.ext (clamp01_of_mem st.1.property.1 st.1.property.2)
        rw [hq, clamp01_of_nonpos le_rfl, γ.source, hc1]
      refine mkPathHomotopy ⟨f, hcont_f⟩ ?_ ?_ ?_ ?_
      · intro t; dsimp [f]
        by_cases ht0 : t.val ≤ (0 : ℝ) / 3
        · have ht0' : t.val ≤ 0 := by linarith
          have ht : t = 0 := Subtype.ext (le_antisymm ht0' t.property.1)
          subst ht; rw [if_pos (by norm_num)]
          change H (clamp01 (3 * (0 : ℝ)), x) = γ 0
          rw [clamp01_of_nonpos (by norm_num), h0, γ.source]
        · rw [if_neg ht0, if_pos (by simp only [zero_div, sub_zero]; exact t.property.2)]
          have hc : clamp01 ((t.val - (0 : ℝ) / 3) / (1 - 2 * 0 / 3)) = t := by
            apply Subtype.ext; simp [clamp01_of_mem t.property.1 t.property.2]
          change H (0, γ (clamp01 ((t.val - (0 : ℝ) / 3) / (1 - 2 * 0 / 3)))) = γ t
          rw [hc, h0]
      · intro t; dsimp [f, mid]
        by_cases h13 : t.val ≤ 1 / 3
        · rw [if_pos (by simpa using h13)]; congr 2
          rw [min_eq_left (by linarith : 1 ≤ 3 * (1 - t.val)), min_eq_left (by linarith : 3 * t.val ≤ 1)]
        · rw [if_neg (by simpa using h13)]
          by_cases h23 : t.val ≤ 2 / 3
          · rw [if_pos (by norm_num; linarith), h1]
            rw [clamp01_of_ge_one (le_min (by linarith) (le_min le_rfl (by linarith))), h1]
          · rw [if_neg (by norm_num; linarith)]; congr 2
            rw [min_eq_right (by linarith : 3 * (1 - t.val) ≤ 1),
              min_eq_right (by linarith : 3 * (1 - t.val) ≤ 3 * t.val)]
      · intro s; dsimp [f]; rw [if_pos (by linarith [s.property.1])]
        change H (clamp01 (3 * (0 : ℝ)), x) = x
        rw [clamp01_of_nonpos (by norm_num), h0]
      · intro s; dsimp [f]; rw [if_neg (by linarith [s.property.2] : ¬((1 : ℝ) ≤ s.val / 3))]
        by_cases hs0 : s.val = 0
        · rw [if_pos (by linarith)]
          have hc : clamp01 ((1 - s.val / 3) / (1 - 2 * s.val / 3)) = 1 := by
            rw [hs0]; simp [clamp01_of_ge_one le_rfl]
          have hs : s = 0 := Subtype.ext hs0
          change H (s, γ (clamp01 ((1 - s.val / 3) / (1 - 2 * s.val / 3)))) = x
          rw [hc, hs, γ.target, h0]
        · rw [if_neg (by linarith [lt_of_le_of_ne s.property.1 (Ne.symm hs0)])]
          change H (clamp01 (3 * (1 - (1 : ℝ))), x) = x
          rw [clamp01_of_nonpos (by norm_num), h0]
    have hF2 : mid.Homotopic (Path.refl x) := by
      let g : unitInterval × unitInterval → W := fun st =>
        H (clamp01 (min (3 * st.2.val) (min (1 - st.1.val) (3 * (1 - st.2.val)))), x)
      have hcg : Continuous g :=
        H.continuous.comp ((continuous_clamp01.comp
          ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).min
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).min
              (continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))))).prodMk
          continuous_const)
      refine mkPathHomotopy ⟨g, hcg⟩ (fun t => by simp [g, mid]) (fun t => ?_) (fun s => ?_) (fun s => ?_)
      · change H (clamp01 (min (3 * t.val) (min (1 - (1 : ℝ)) (3 * (1 - t.val)))), x) = x
        rw [clamp01_of_nonpos (min_le_of_right_le (min_le_of_left_le (by norm_num))), h0]
      · change H (clamp01 (min (3 * (0 : ℝ)) (min (1 - s.val) (3 * (1 - 0)))), x) = x
        rw [clamp01_of_nonpos (min_le_of_left_le (by norm_num)), h0]
      · change H (clamp01 (min (3 * (1 : ℝ)) (min (1 - s.val) (3 * (1 - 1)))), x) = x
        rw [clamp01_of_nonpos (min_le_of_right_le (min_le_of_right_le (by norm_num))), h0]
    exact hF1.trans hF2

theorem pi1Negligible_of_simplyConnected {X : Type} [TopologicalSpace X] {K : Set X}
    (hX : SimplyConnectedSet (univ : Set X)) (hC : SimplyConnectedSet Kᶜ) :
    Pi1Negligible K := by
  refine ⟨fun y => ?_, fun x y _ => ?_, fun x => ?_⟩
  · obtain ⟨x0, hx0, _⟩ := hC.1
    obtain ⟨p, _⟩ := hX.1.joinedIn x0 trivial y.val trivial
    exact ⟨⟨x0, hx0⟩, ⟨⟨⟨fun t => ⟨p t, trivial⟩, p.continuous.subtype_mk (fun _ => trivial)⟩,
      Subtype.ext p.source, Subtype.ext p.target⟩⟩⟩
  · obtain ⟨p, hp⟩ := hC.1.joinedIn x.val x.property y.val y.property
    exact ⟨⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk hp⟩, Subtype.ext p.source, Subtype.ext p.target⟩⟩
  · have mkSub : ∀ {Y : Type} [TopologicalSpace Y] (y : Y),
        (∀ γ : Path y y, γ.Homotopic (Path.refl y)) → Subsingleton (FundamentalGroup Y y) := by
      intro Y _ y hY
      refine ⟨fun a b => ?_⟩
      obtain ⟨γ1, h1⟩ := Quotient.exists_rep (FundamentalGroup.toPath a)
      obtain ⟨γ2, h2⟩ := Quotient.exists_rep (FundamentalGroup.toPath b)
      have hq : FundamentalGroup.toPath a = FundamentalGroup.toPath b := by
        rw [← h1, ← h2]
        exact Quotient.sound (show γ1.Homotopic γ2 from (hY γ1).trans (hY γ2).symm)
      have := congrArg FundamentalGroup.fromPath hq
      exact this
    have hsubC : Subsingleton (FundamentalGroup (Kᶜ : Set X) x) := mkSub x (hC.2 x)
    have hsubX : Subsingleton (FundamentalGroup (univ : Set X) (inc Kᶜ univ (subset_univ _) x)) :=
      mkSub _ (hX.2 _)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨1, Subsingleton.elim _ b⟩⟩

#print axioms simplyConnected_of_contractible
#print axioms pi1Negligible_of_simplyConnected
end Poincare4D.H3Y.Model
