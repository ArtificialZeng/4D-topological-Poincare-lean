import IdealStep

/-!
# Ideal design: the all-depth clean meridian trace

`idealCleanTrace_holds : idealCleanTraceTarget`.

* The two branch maps preserve `goodAngles = [π/8, 15π/8]`, so every angle reached is generic.
* The trace is an induction on the relative depth. The parent's trace is known by induction; on each parent
  meridian disk the one-step slice `idealStep_slice` gives the two child meridian disks.
* The similarity is the composite of the parent's similarity with the one-step similarity `idealStep_meridian`.
* Two different good angles are different angles (their difference is below `2π`), and the tube map is injective on
  the frame, so different pieces are disjoint.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (stageT wtr wtr_pos pi_gt' pi_lt')
open Poincare4D.ActualDesignOpenCharts (childC)
open Poincare4D.ActualTypeIIHatchMeridian (childC_eq)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.ActualDepthDesign (ancestor)

/-! ### The angles -/

theorem branch_mem (b : Bool) {α : ℝ} (hα : α ∈ goodAngles) : branch b α ∈ goodAngles := by
  have hπ := pi_gt'
  obtain ⟨h1, h2⟩ := hα
  cases b
  · simp only [branch, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by linarith, by linarith⟩
  · simp only [branch, ↓reduceIte]
    exact ⟨by linarith, by linarith⟩

theorem anglesAt_subset {α : ℝ} (hα : α ∈ goodAngles) : ∀ e : ℕ, anglesAt e α ⊆ goodAngles
  | 0 => by
    intro β hβ
    rw [show anglesAt 0 α = {α} from rfl, mem_singleton_iff] at hβ
    rw [hβ]; exact hα
  | e + 1 => by
    intro β hβ
    rw [show anglesAt (e + 1) α = ⋃ b : Bool, branch b '' anglesAt e α from rfl, mem_iUnion] at hβ
    obtain ⟨b, γ, hγ, rfl⟩ := hβ
    exact branch_mem b (anglesAt_subset hα e hγ)

theorem anglesAt_finite (α : ℝ) : ∀ e : ℕ, (anglesAt e α).Finite
  | 0 => finite_singleton α
  | e + 1 => finite_iUnion fun _ => (anglesAt_finite α e).image _

/-- Two different good angles are different angles. -/
theorem coe_ne_of_good {β β' : ℝ} (hβ : β ∈ goodAngles) (hβ' : β' ∈ goodAngles) (h : β ≠ β') :
    ((β + idealShift : ℝ) : Real.Angle) ≠ ((β' + idealShift : ℝ) : Real.Angle) := by
  intro he
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at he
  obtain ⟨m, hm⟩ := he
  have hπ0 : 0 < π := Real.pi_pos
  obtain ⟨a1, a2⟩ := hβ
  obtain ⟨b1, b2⟩ := hβ'
  have hd : β - β' = 2 * π * (m : ℝ) := by linarith
  rcases lt_trichotomy m 0 with h0 | h0 | h0
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    have := mul_le_mul_of_nonneg_left hm' (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  · rw [h0] at hd
    exact h (by simpa using sub_eq_zero.1 (by simpa using hd))
  · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h0
    have := mul_le_mul_of_nonneg_left hm' (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith

theorem meridian_subset_stageT (β : ℝ) : meridian β ⊆ stageT := fun _ hx => ⟨mem_univ _, hx.2⟩

/-! ### The tube map -/

variable (T : LevelTree) (d : ℕ)

theorem relIdeal_succ (e : ℕ) (u : Vertex T (d + (e + 1))) :
    relIdeal T d (e + 1) u = relIdeal T d e (T.children (d + e) u).1 ∘
      idealStep (T.sign (d + e) (T.children (d + e) u).1) (T.children (d + e) u).2 := rfl

theorem relScale_succ (e : ℕ) (u : Vertex T (d + (e + 1))) :
    relScale T d (e + 1) u = relScale T d e (T.children (d + e) u).1 *
      (childC (n := T.kinkCount (d + e) (T.children (d + e) u).1) * wtr) := rfl

theorem relIdeal_mapsTo : ∀ (e : ℕ) (u : Vertex T (d + e)), MapsTo (relIdeal T d e u) stageT stageT
  | 0, _ => fun _ hx => hx
  | e + 1, u => by
    rw [relIdeal_succ]
    exact (relIdeal_mapsTo e _).comp (idealStep_mapsTo _ _)

theorem relIdeal_injOn : ∀ (e : ℕ) (u : Vertex T (d + e)), InjOn (relIdeal T d e u) stageT
  | 0, _ => injOn_id _
  | e + 1, u => by
    rw [relIdeal_succ]
    exact (relIdeal_injOn e _).comp (idealStep_injOn _ _) (idealStep_mapsTo _ _)

theorem relIdeal_norm_lt : ∀ (e : ℕ) (u : Vertex T (d + (e + 1))) (x : Real.Angle × ℂ), x ∈ stageT →
    ‖(relIdeal T d (e + 1) u x).2‖ < 2
  | 0, u, x, hx => by
    rw [relIdeal_succ]
    exact idealStep_norm_lt _ _ (mem_closedBall_zero_iff.1 hx.2)
  | e + 1, u, x, hx => by
    rw [relIdeal_succ]
    exact relIdeal_norm_lt e _ _ (idealStep_mapsTo _ _ hx)

theorem stepScale_bounds {n : ℕ} (k : Fin n) :
    0 < childC (n := n) * wtr ∧ childC (n := n) * wtr ≤ 7 / 8192 := by
  have hk : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) k.isLt)
    exact_mod_cast this
  rw [childC_eq]
  unfold wtr
  constructor
  · positivity
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

theorem relScale_bounds : ∀ (e : ℕ) (u : Vertex T (d + e)),
    0 < relScale T d e u ∧ relScale T d e u ≤ (7 / 8192) ^ e
  | 0, _ => ⟨one_pos, le_of_eq rfl⟩
  | e + 1, u => by
    obtain ⟨h1, h2⟩ := relScale_bounds e (T.children (d + e) u).1
    obtain ⟨s1, s2⟩ := stepScale_bounds (T.children (d + e) u).2
    rw [relScale_succ, pow_succ]
    exact ⟨mul_pos h1 s1, mul_le_mul h2 s2 s1.le (by positivity)⟩

/-! ### The trace -/

theorem relIdeal_slice {α : ℝ} (hα : α ∈ goodAngles) : ∀ (e : ℕ) (u : Vertex T (d + e)),
    relIdeal T d e u '' stageT ∩ {x | x.1 = ((α + idealShift : ℝ) : Real.Angle)} =
      ⋃ β ∈ anglesAt e α, relIdeal T d e u '' meridian β
  | 0, u => by
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨α, rfl, y, ⟨hx, hy.2⟩, rfl⟩
    · rintro ⟨β, hβ, y, hy, rfl⟩
      rw [show anglesAt 0 α = {α} from rfl, mem_singleton_iff] at hβ
      subst hβ
      exact ⟨⟨y, meridian_subset_stageT _ hy, rfl⟩, hy.1⟩
  | e + 1, u => by
    have ih := relIdeal_slice hα e (T.children (d + e) u).1
    have hinj := relIdeal_injOn T d e (T.children (d + e) u).1
    have hgood := anglesAt_subset hα e
    rw [relIdeal_succ]
    set R := relIdeal T d e (T.children (d + e) u).1 with hR
    set st := idealStep (T.sign (d + e) (T.children (d + e) u).1) (T.children (d + e) u).2 with hst
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      have hsq : st q ∈ stageT := idealStep_mapsTo _ _ hq
      have hmem : R (st q) ∈ R '' stageT ∩ {x | x.1 = ((α + idealShift : ℝ) : Real.Angle)} :=
        ⟨mem_image_of_mem _ hsq, hx⟩
      rw [ih] at hmem
      simp only [mem_iUnion] at hmem
      obtain ⟨β, hβ, y, hy, hy'⟩ := hmem
      have e1 : y = st q := hinj (meridian_subset_stageT _ hy) hsq hy'
      have hang : st q ∈ st '' stageT ∩ {x | x.1 = ((β + idealShift : ℝ) : Real.Angle)} := by
        refine ⟨mem_image_of_mem _ hq, ?_⟩
        rw [← e1]; exact hy.1
      rw [hst, idealStep_slice _ _ (hgood hβ)] at hang
      simp only [mem_iUnion] at hang
      obtain ⟨b, q', hq', hq''⟩ := hang
      refine ⟨branch b β, ?_, q', hq', ?_⟩
      · rw [show anglesAt (e + 1) α = ⋃ b : Bool, branch b '' anglesAt e α from rfl, mem_iUnion]
        exact ⟨b, β, hβ, rfl⟩
      · show R (st q') = R (st q)
        rw [hst, hq'']
    · rintro ⟨β', hβ', q', hq', rfl⟩
      rw [show anglesAt (e + 1) α = ⋃ b : Bool, branch b '' anglesAt e α from rfl, mem_iUnion] at hβ'
      obtain ⟨b, β, hβ, rfl⟩ := hβ'
      have hq's : q' ∈ stageT := meridian_subset_stageT _ hq'
      have hsq : st q' ∈ meridian β := by
        have hmem : st q' ∈ ⋃ b : Bool, st '' meridian (branch b β) :=
          mem_iUnion.2 ⟨b, mem_image_of_mem _ hq'⟩
        rw [hst, ← idealStep_slice _ _ (hgood hβ)] at hmem
        exact ⟨hmem.2, (idealStep_mapsTo _ _ hq's).2⟩
      have hx : R (st q') ∈ ⋃ β ∈ anglesAt e α, R '' meridian β := by
        simp only [mem_iUnion]
        exact ⟨β, hβ, st q', hsq, rfl⟩
      rw [← ih] at hx
      exact ⟨⟨q', hq's, rfl⟩, hx.2⟩

theorem relIdeal_meridian {α : ℝ} (hα : α ∈ goodAngles) : ∀ (e : ℕ) (u : Vertex T (d + e)),
    ∀ β ∈ anglesAt e α, ∃ (c : ℂ) (U : ℂ ≃ₗᵢ[ℝ] ℂ), ∀ ζ : ℂ,
      relIdeal T d e u (((β + idealShift : ℝ) : Real.Angle), ζ) =
        (((α + idealShift : ℝ) : Real.Angle), c + relScale T d e u • U ζ)
  | 0, u => by
    intro β hβ
    rw [show anglesAt 0 α = {α} from rfl, mem_singleton_iff] at hβ
    subst hβ
    refine ⟨0, LinearIsometryEquiv.refl ℝ ℂ, fun ζ => ?_⟩
    show (((β + idealShift : ℝ) : Real.Angle), ζ) = (_, (0 : ℂ) + (1 : ℝ) • ζ)
    rw [zero_add, one_smul]
  | e + 1, u => by
    intro β' hβ'
    rw [show anglesAt (e + 1) α = ⋃ b : Bool, branch b '' anglesAt e α from rfl, mem_iUnion] at hβ'
    obtain ⟨b, β, hβ, rfl⟩ := hβ'
    obtain ⟨c₀, U₀, h₀⟩ := relIdeal_meridian hα e (T.children (d + e) u).1 β hβ
    have hgood := anglesAt_subset hα e hβ
    refine ⟨c₀ + relScale T d e (T.children (d + e) u).1 •
        U₀ (stepCentre (T.sign (d + e) (T.children (d + e) u).1) (T.children (d + e) u).2 b β),
      (stepIso (T.sign (d + e) (T.children (d + e) u).1) (T.children (d + e) u).2 b β).trans U₀, fun ζ => ?_⟩
    have key : ∀ (ρ₀ ρ₁ : ℝ) (c₁ : ℂ) (U₁ : ℂ ≃ₗᵢ[ℝ] ℂ),
        c₀ + ρ₀ • U₀ (c₁ + ρ₁ • U₁ ζ) = (c₀ + ρ₀ • U₀ c₁) + (ρ₀ * ρ₁) • (U₁.trans U₀) ζ := by
      intro ρ₀ ρ₁ c₁ U₁
      rw [map_add, map_smul, smul_add, smul_smul, LinearIsometryEquiv.trans_apply, add_assoc]
    rw [relIdeal_succ, Function.comp_apply, idealStep_meridian _ _ b hgood, h₀, relScale_succ]
    exact Prod.ext rfl (key _ _ _ _)

theorem relIdeal_disjoint {α : ℝ} (hα : α ∈ goodAngles) (e : ℕ) (u : Vertex T (d + e))
    {β β' : ℝ} (hβ : β ∈ anglesAt e α) (hβ' : β' ∈ anglesAt e α) (h : β ≠ β') :
    Disjoint (relIdeal T d e u '' meridian β) (relIdeal T d e u '' meridian β') := by
  rw [Set.disjoint_left]
  rintro x ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
  have e1 := relIdeal_injOn T d e u (meridian_subset_stageT _ hy') (meridian_subset_stageT _ hy) he
  have h1 : y.1 = ((β + idealShift : ℝ) : Real.Angle) := hy.1
  have h2 : y'.1 = ((β' + idealShift : ℝ) : Real.Angle) := hy'.1
  rw [e1] at h2
  exact coe_ne_of_good (anglesAt_subset hα e hβ) (anglesAt_subset hα e hβ') h (h1.symm.trans h2)

/-! ### Different vertices, nesting -/

theorem relIdeal_image_subset_parent (e : ℕ) (u : Vertex T (d + (e + 1))) :
    relIdeal T d (e + 1) u '' stageT ⊆ relIdeal T d e (T.children (d + e) u).1 '' stageT := by
  rw [relIdeal_succ, image_comp]
  exact image_mono (idealStep_mapsTo _ _).image_subset

theorem ancestor_succ (e : ℕ) (u : Vertex T (d + (e + 1))) :
    ancestor T d (e + 1) u = ancestor T d e (T.children (d + e) u).1 := rfl

theorem relIdeal_cousins : ∀ (e : ℕ) (u u' : Vertex T (d + e)), u ≠ u' →
    ancestor T d e u = ancestor T d e u' →
    Disjoint (relIdeal T d e u '' stageT) (relIdeal T d e u' '' stageT)
  | 0, u, u', h, ha => absurd ha h
  | e + 1, u, u', h, ha => by
    rw [ancestor_succ, ancestor_succ] at ha
    have hc : T.children (d + e) u ≠ T.children (d + e) u' := fun he => h ((T.children (d + e)).injective he)
    by_cases hv : (T.children (d + e) u).1 = (T.children (d + e) u').1
    · rw [relIdeal_succ, relIdeal_succ]
      clear ha
      revert hc
      generalize T.children (d + e) u = c at hv ⊢
      generalize T.children (d + e) u' = c' at hv ⊢
      obtain ⟨v, k⟩ := c
      obtain ⟨v', k'⟩ := c'
      intro hc
      have hv' : v = v' := hv
      subst hv'
      have hk : k ≠ k' := fun he => hc (by rw [he])
      rw [Set.disjoint_left]
      rintro x ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
      have e1 := relIdeal_injOn T d e v (idealStep_mapsTo _ _ hq') (idealStep_mapsTo _ _ hq) he
      exact Set.disjoint_left.1 (disjoint_idealStep (T.sign (d + e) v) hk) (mem_image_of_mem _ hq)
        ⟨q', hq', e1⟩
    · exact (relIdeal_cousins e _ _ hv ha).mono (relIdeal_image_subset_parent T d e u)
        (relIdeal_image_subset_parent T d e u')

theorem relIdeal_nest {α : ℝ} (hα : α ∈ goodAngles) (e : ℕ) (u : Vertex T (d + (e + 1)))
    {β : ℝ} (hβ : β ∈ anglesAt e α) (b : Bool) :
    relIdeal T d (e + 1) u '' meridian (branch b β) ⊆
      relIdeal T d e (T.children (d + e) u).1 '' openMeridian β := by
  rw [relIdeal_succ, image_comp]
  refine image_mono ?_
  rintro y ⟨⟨θ, ζ⟩, ⟨hθ, hζ⟩, rfl⟩
  rw [mem_singleton_iff] at hθ
  subst hθ
  have hn := idealStep_norm_lt (T.sign (d + e) (T.children (d + e) u).1) (T.children (d + e) u).2
    (p := (((branch b β + idealShift : ℝ) : Real.Angle), ζ)) (mem_closedBall_zero_iff.1 hζ)
  rw [idealStep_meridian _ _ b (anglesAt_subset hα e hβ)] at hn ⊢
  exact ⟨rfl, mem_ball_zero_iff.2 hn⟩

/-- **The ideal design has a clean meridian trace at every depth** (frozen `idealCleanTraceTarget`). -/
theorem idealCleanTrace_holds : idealCleanTraceTarget := by
  refine ⟨fun T d e u α hα => ?_, fun T d e u u' h ha => relIdeal_cousins T d e u u' h ha,
    fun T d e u α hα β hβ b => relIdeal_nest T d hα e u hβ b⟩
  obtain ⟨s1, s2⟩ := relScale_bounds T d e u
  refine ⟨anglesAt_finite α e, anglesAt_subset hα e, relIdeal_slice T d hα e u, relIdeal_meridian T d hα e u,
    fun β hβ β' hβ' h => relIdeal_disjoint T d hα e u hβ hβ' h, s1, s2, relIdeal_injOn T d e u,
    relIdeal_mapsTo T d e u, ?_⟩
  intro he x hx
  obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  exact relIdeal_norm_lt T d e' u x hx

end Poincare4D.IdealDesign
