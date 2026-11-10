import IdealPathTraceTarget
import IdealCleanTrace

/-!
# Ideal design P1: the clean meridian trace for paths (proof)

`idealPathTrace_holds : idealPathTraceTarget`. The one-step facts are those of `IdealStep`, at the constant sign
function of the step. The trace is an induction on the list: the outermost step is sliced first
(`idealStep_slice`), then the tail at the branch angle.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open Poincare4D.BingShrinking.Whitehead (stageT wtr)
open Poincare4D.ActualDesignOpenCharts (childA childC)
open Poincare4D.ActualTypeIIHatchMeridian (childA_eq childC_eq)

/-! ### Definitions unfolded -/

theorem pathMap_nil : pathMap [] = id := rfl

theorem pathMap_cons (st : Step) (l : List Step) : pathMap (st :: l) = stepMap st ∘ pathMap l := rfl

theorem pathMap_append : ∀ q r : List Step, pathMap (q ++ r) = pathMap q ∘ pathMap r
  | [], _ => rfl
  | st :: q, r => by
    rw [List.cons_append, pathMap_cons, pathMap_cons, pathMap_append q r, Function.comp_assoc]

theorem pathScale_nil : pathScale [] = 1 := rfl

theorem pathScale_cons (st : Step) (l : List Step) : pathScale (st :: l) = stepScale st * pathScale l := rfl

theorem anglesFrom_zero (α : ℝ) : anglesFrom 0 α = {α} := rfl

theorem anglesFrom_succ (e : ℕ) (α : ℝ) : anglesFrom (e + 1) α = ⋃ b : Bool, anglesFrom e (branch b α) := rfl

/-! ### The angles -/

theorem anglesFrom_subset : ∀ (e : ℕ) {α : ℝ}, α ∈ goodAngles → anglesFrom e α ⊆ goodAngles
  | 0, α, hα => by
    intro β hβ
    rw [anglesFrom_zero, mem_singleton_iff] at hβ
    rw [hβ]; exact hα
  | e + 1, α, hα => by
    intro β hβ
    rw [anglesFrom_succ, mem_iUnion] at hβ
    obtain ⟨b, hb⟩ := hβ
    exact anglesFrom_subset e (branch_mem b hα) hb

theorem anglesFrom_finite : ∀ (e : ℕ) (α : ℝ), (anglesFrom e α).Finite
  | 0, α => finite_singleton α
  | e + 1, α => finite_iUnion fun b => anglesFrom_finite e (branch b α)

theorem anglesFrom_add : ∀ (e e' : ℕ) (α : ℝ),
    anglesFrom (e + e') α = ⋃ β ∈ anglesFrom e α, anglesFrom e' β
  | 0, e', α => by
    rw [Nat.zero_add]
    ext γ
    simp only [mem_iUnion, anglesFrom_zero, mem_singleton_iff]
    constructor
    · intro h; exact ⟨α, rfl, h⟩
    · rintro ⟨β, rfl, h⟩; exact h
  | e + 1, e', α => by
    rw [show e + 1 + e' = e + e' + 1 by ring, anglesFrom_succ]
    ext γ
    simp only [mem_iUnion]
    constructor
    · rintro ⟨b, hb⟩
      rw [anglesFrom_add e e' (branch b α)] at hb
      simp only [mem_iUnion] at hb
      obtain ⟨β, hβ, hγ⟩ := hb
      exact ⟨β, by rw [anglesFrom_succ, mem_iUnion]; exact ⟨b, hβ⟩, hγ⟩
    · rintro ⟨β, hβ, hγ⟩
      rw [anglesFrom_succ, mem_iUnion] at hβ
      obtain ⟨b, hb⟩ := hβ
      refine ⟨b, ?_⟩
      rw [anglesFrom_add e e' (branch b α)]
      simp only [mem_iUnion]
      exact ⟨β, hb, hγ⟩

/-! ### One step -/

theorem stepMap_mapsTo (st : Step) : MapsTo (stepMap st) stageT stageT := idealStep_mapsTo _ _

theorem stepMap_injOn (st : Step) : InjOn (stepMap st) stageT := idealStep_injOn _ _

theorem step_scale_bounds (st : Step) : 0 < stepScale st ∧ stepScale st ≤ 7 / 8192 := stepScale_bounds st.k

/-- Two steps with the same valence and different ports have disjoint tubes. -/
theorem disjoint_stepMap {st st' : Step} (hn : st.n = st'.n) (hk : (st.k : ℕ) ≠ (st'.k : ℕ)) :
    Disjoint (stepMap st '' stageT) (stepMap st' '' stageT) := by
  rw [Set.disjoint_left]
  rintro x ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
  have h1 := idealStep_sub_le (fun _ => st.s) st.k (mem_closedBall_zero_iff.1 hp.2)
  have h2 := idealStep_sub_le (fun _ => st'.s) st'.k (mem_closedBall_zero_iff.1 hp'.2)
  have he' : (idealStep (fun _ => st'.s) st'.k p').2 = (idealStep (fun _ => st.s) st.k p).2 := congrArg Prod.snd he
  rw [he'] at h2
  have hnR : ((st.n : ℕ) : ℝ) = ((st'.n : ℕ) : ℝ) := by rw [hn]
  have hn0 : (0 : ℝ) < (st.n : ℝ) + 1 := by positivity
  have hd : ‖childA st.k - childA st'.k‖ ≤
      childC (n := st.n) * (17 / 64) + childC (n := st'.n) * (17 / 64) := by
    calc ‖childA st.k - childA st'.k‖
        = ‖((idealStep (fun _ => st.s) st.k p).2 - childA st'.k) -
            ((idealStep (fun _ => st.s) st.k p).2 - childA st.k)‖ := by congr 1; ring
      _ ≤ ‖(idealStep (fun _ => st.s) st.k p).2 - childA st'.k‖ +
            ‖(idealStep (fun _ => st.s) st.k p).2 - childA st.k‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hkk : (1 : ℝ) ≤ |((st.k : ℕ) : ℝ) - ((st'.k : ℕ) : ℝ)| := by
    have hne : ((st.k : ℕ) : ℤ) ≠ ((st'.k : ℕ) : ℤ) := fun e => hk (by exact_mod_cast e)
    have : (1 : ℤ) ≤ |((st.k : ℕ) : ℤ) - ((st'.k : ℕ) : ℤ)| := Int.one_le_abs (sub_ne_zero.2 hne)
    exact_mod_cast this
  have hA : ‖childA st.k - childA st'.k‖ =
      2 * |((st.k : ℕ) : ℝ) - ((st'.k : ℕ) : ℝ)| / ((st.n : ℝ) + 1) := by
    rw [childA_eq, childA_eq, ← hnR, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show 2 * ((st.k : ℕ) : ℝ) / ((st.n : ℝ) + 1) - 2 * ((st'.k : ℕ) : ℝ) / ((st.n : ℝ) + 1) =
        2 * (((st.k : ℕ) : ℝ) - ((st'.k : ℕ) : ℝ)) / ((st.n : ℝ) + 1) by ring, abs_div, abs_mul, abs_of_pos hn0]
    norm_num
  rw [hA, childC_eq, childC_eq, ← hnR, div_le_iff₀ hn0] at hd
  have e2 : (7 / (16 * ((st.n : ℝ) + 1)) * (17 / 64) + 7 / (16 * ((st.n : ℝ) + 1)) * (17 / 64)) *
      ((st.n : ℝ) + 1) = 119 / 512 := by field_simp; ring
  nlinarith

/-! ### Paths -/

theorem pathMap_mapsTo : ∀ l : List Step, MapsTo (pathMap l) stageT stageT
  | [] => fun _ hx => hx
  | st :: l => by
    rw [pathMap_cons]
    exact (stepMap_mapsTo st).comp (pathMap_mapsTo l)

theorem pathMap_injOn : ∀ l : List Step, InjOn (pathMap l) stageT
  | [] => injOn_id _
  | st :: l => by
    rw [pathMap_cons]
    exact (stepMap_injOn st).comp (pathMap_injOn l) (pathMap_mapsTo l)

theorem pathMap_norm_lt {l : List Step} (hl : l ≠ []) {x : Real.Angle × ℂ} (hx : x ∈ stageT) :
    ‖(pathMap l x).2‖ < 2 := by
  obtain ⟨st, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [pathMap_cons]
  exact idealStep_norm_lt _ _ (mem_closedBall_zero_iff.1 (pathMap_mapsTo l' hx).2)

theorem pathScale_bounds : ∀ l : List Step, 0 < pathScale l ∧ pathScale l ≤ (7 / 8192) ^ l.length
  | [] => ⟨one_pos, le_of_eq rfl⟩
  | st :: l => by
    obtain ⟨h1, h2⟩ := pathScale_bounds l
    obtain ⟨s1, s2⟩ := step_scale_bounds st
    rw [pathScale_cons, List.length_cons, pow_succ, mul_comm ((7 / 8192 : ℝ) ^ l.length)]
    exact ⟨mul_pos s1 h1, mul_le_mul s2 h2 h1.le (by norm_num)⟩

theorem pathMap_slice : ∀ (l : List Step) {α : ℝ}, α ∈ goodAngles →
    pathMap l '' stageT ∩ {x | x.1 = ((α + idealShift : ℝ) : Real.Angle)} =
      ⋃ β ∈ anglesFrom l.length α, pathMap l '' meridian β
  | [], α, _ => by
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨α, rfl, y, ⟨hx, hy.2⟩, rfl⟩
    · rintro ⟨β, hβ, y, hy, rfl⟩
      rw [List.length_nil, anglesFrom_zero, mem_singleton_iff] at hβ
      subst hβ
      exact ⟨⟨y, meridian_subset_stageT _ hy, rfl⟩, hy.1⟩
  | st :: l, α, hα => by
    rw [pathMap_cons, List.length_cons]
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      have hy : pathMap l z ∈ stageT := pathMap_mapsTo l hz
      have hmem : stepMap st (pathMap l z) ∈
          stepMap st '' stageT ∩ {x | x.1 = ((α + idealShift : ℝ) : Real.Angle)} :=
        ⟨mem_image_of_mem _ hy, hx⟩
      rw [show stepMap st = idealStep (fun _ => st.s) st.k from rfl, idealStep_slice _ _ hα] at hmem
      simp only [mem_iUnion] at hmem
      obtain ⟨b, y', hy', he⟩ := hmem
      have e1 : y' = pathMap l z := idealStep_injOn _ _ (meridian_subset_stageT _ hy') hy he
      have hang : pathMap l z ∈ pathMap l '' stageT ∩
          {x | x.1 = ((branch b α + idealShift : ℝ) : Real.Angle)} := by
        refine ⟨mem_image_of_mem _ hz, ?_⟩
        rw [← e1]; exact hy'.1
      rw [pathMap_slice l (branch_mem b hα)] at hang
      simp only [mem_iUnion] at hang
      obtain ⟨β, hβ, z', hz', he'⟩ := hang
      refine ⟨β, ?_, z', hz', ?_⟩
      · rw [anglesFrom_succ, mem_iUnion]; exact ⟨b, hβ⟩
      · show stepMap st (pathMap l z') = stepMap st (pathMap l z)
        rw [he']
    · rintro ⟨β, hβ, z', hz', rfl⟩
      rw [anglesFrom_succ, mem_iUnion] at hβ
      obtain ⟨b, hb⟩ := hβ
      have hz's : z' ∈ stageT := meridian_subset_stageT _ hz'
      have hmem : pathMap l z' ∈ ⋃ β ∈ anglesFrom l.length (branch b α), pathMap l '' meridian β := by
        simp only [mem_iUnion]
        exact ⟨β, hb, z', hz', rfl⟩
      rw [← pathMap_slice l (branch_mem b hα)] at hmem
      have hy : pathMap l z' ∈ meridian (branch b α) := ⟨hmem.2, (pathMap_mapsTo l hz's).2⟩
      have hx : stepMap st (pathMap l z') ∈ ⋃ b : Bool, stepMap st '' meridian (branch b α) :=
        mem_iUnion.2 ⟨b, mem_image_of_mem _ hy⟩
      rw [show stepMap st = idealStep (fun _ => st.s) st.k from rfl, ← idealStep_slice _ _ hα] at hx
      exact ⟨⟨z', hz's, rfl⟩, hx.2⟩

theorem pathMap_meridian : ∀ (l : List Step) {α : ℝ}, α ∈ goodAngles →
    ∀ β ∈ anglesFrom l.length α, ∃ (c : ℂ) (U : ℂ ≃ₗᵢ[ℝ] ℂ), ∀ ζ : ℂ,
      pathMap l (((β + idealShift : ℝ) : Real.Angle), ζ) =
        (((α + idealShift : ℝ) : Real.Angle), c + pathScale l • U ζ)
  | [], α, _ => by
    intro β hβ
    rw [List.length_nil, anglesFrom_zero, mem_singleton_iff] at hβ
    subst hβ
    refine ⟨0, LinearIsometryEquiv.refl ℝ ℂ, fun ζ => ?_⟩
    show (((β + idealShift : ℝ) : Real.Angle), ζ) = (_, (0 : ℂ) + (1 : ℝ) • ζ)
    rw [zero_add, one_smul]
  | st :: l, α, hα => by
    intro β hβ
    rw [List.length_cons, anglesFrom_succ, mem_iUnion] at hβ
    obtain ⟨b, hb⟩ := hβ
    obtain ⟨c₀, U₀, h₀⟩ := pathMap_meridian l (branch_mem b hα) β hb
    refine ⟨stepCentre (fun _ => st.s) st.k b α + stepScale st • stepIso (fun _ => st.s) st.k b α c₀,
      U₀.trans (stepIso (fun _ => st.s) st.k b α), fun ζ => ?_⟩
    have key : ∀ (ρ₁ ρ₀ : ℝ) (c₁ : ℂ) (U₁ : ℂ ≃ₗᵢ[ℝ] ℂ),
        c₁ + ρ₁ • U₁ (c₀ + ρ₀ • U₀ ζ) = (c₁ + ρ₁ • U₁ c₀) + (ρ₁ * ρ₀) • (U₀.trans U₁) ζ := by
      intro ρ₁ ρ₀ c₁ U₁
      rw [map_add, map_smul, smul_add, smul_smul, LinearIsometryEquiv.trans_apply, add_assoc]
    rw [pathMap_cons, Function.comp_apply, h₀, pathScale_cons]
    show idealStep (fun _ => st.s) st.k (((branch b α + idealShift : ℝ) : Real.Angle), _) = _
    rw [idealStep_meridian _ _ b hα]
    exact Prod.ext rfl (key _ _ _ _)

theorem pathMap_disjoint (l : List Step) {α : ℝ} (hα : α ∈ goodAngles) {β β' : ℝ}
    (hβ : β ∈ anglesFrom l.length α) (hβ' : β' ∈ anglesFrom l.length α) (h : β ≠ β') :
    Disjoint (pathMap l '' meridian β) (pathMap l '' meridian β') := by
  rw [Set.disjoint_left]
  rintro x ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
  have e1 := pathMap_injOn l (meridian_subset_stageT _ hy') (meridian_subset_stageT _ hy) he
  have h1 : y.1 = ((β + idealShift : ℝ) : Real.Angle) := hy.1
  have h2 : y'.1 = ((β' + idealShift : ℝ) : Real.Angle) := hy'.1
  rw [e1] at h2
  exact coe_ne_of_good (anglesFrom_subset _ hα hβ) (anglesFrom_subset _ hα hβ') h (h1.symm.trans h2)

theorem pathMap_image_append (q r : List Step) : pathMap (q ++ r) '' stageT ⊆ pathMap q '' stageT := by
  rw [pathMap_append, image_comp]
  exact image_mono (pathMap_mapsTo r).image_subset

theorem pathMap_siblings (q : List Step) {st st' : Step} (r r' : List Step) (hn : st.n = st'.n)
    (hk : (st.k : ℕ) ≠ (st'.k : ℕ)) :
    Disjoint (pathMap (q ++ st :: r) '' stageT) (pathMap (q ++ st' :: r') '' stageT) := by
  rw [pathMap_append, pathMap_append, pathMap_cons, pathMap_cons, Set.disjoint_left]
  rintro x ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
  have h1 : stepMap st (pathMap r z) ∈ stageT := stepMap_mapsTo st (pathMap_mapsTo r hz)
  have h2 : stepMap st' (pathMap r' z') ∈ stageT := stepMap_mapsTo st' (pathMap_mapsTo r' hz')
  have e1 := pathMap_injOn q h2 h1 he
  exact Set.disjoint_left.1 (disjoint_stepMap hn hk) (mem_image_of_mem _ (pathMap_mapsTo r hz))
    ⟨pathMap r' z', pathMap_mapsTo r' hz', e1⟩

theorem pathMap_nest (q : List Step) {r : List Step} (hr : r ≠ []) {β : ℝ} (hβ : β ∈ goodAngles) {γ : ℝ}
    (hγ : γ ∈ anglesFrom r.length β) :
    pathMap (q ++ r) '' meridian γ ⊆ pathMap q '' openMeridian β := by
  rw [pathMap_append, image_comp]
  refine image_mono ?_
  rintro y ⟨z, hz, rfl⟩
  have hmem : pathMap r z ∈ ⋃ γ ∈ anglesFrom r.length β, pathMap r '' meridian γ := by
    simp only [mem_iUnion]
    exact ⟨γ, hγ, z, hz, rfl⟩
  rw [← pathMap_slice r hβ] at hmem
  exact ⟨hmem.2, mem_ball_zero_iff.2 (pathMap_norm_lt hr (meridian_subset_stageT _ hz))⟩

/-- **The clean meridian trace for paths** (frozen `idealPathTraceTarget`). -/
theorem idealPathTrace_holds : idealPathTraceTarget := by
  refine ⟨fun l α hα => ?_, fun q st st' r r' hn hk => pathMap_siblings q r r' hn hk,
    pathMap_image_append, fun q r α hα hr β hβ γ hγ => pathMap_nest q hr (anglesFrom_subset _ hα hβ) hγ,
    anglesFrom_add⟩
  obtain ⟨s1, s2⟩ := pathScale_bounds l
  exact ⟨anglesFrom_finite _ α, anglesFrom_subset _ hα, pathMap_slice l hα, pathMap_meridian l hα,
    fun β hβ β' hβ' h => pathMap_disjoint l hα hβ hβ' h, s1, s2, pathMap_injOn l, pathMap_mapsTo l,
    fun hl x hx => pathMap_norm_lt hl hx⟩

end Poincare4D.IdealDesign
