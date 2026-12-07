-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05F_PreparedTwists.lean (sha256 a363d113299fad8242e99fa39a7889b0802ac41cf97c1041a6c6f1fc592aa4c8), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05F_DualTwists

/-! Instantiation of the two scheduled collar twists on the actual
simultaneously born pair from the two directed belt-circle families. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

def W2SwarmBeltBirthTwistOutput5D
    (T : WallTrappedSelfIndexedStructure hU D eU δ)
    (strip : W2SwarmStripProduct5D (T.F_self ∘ Subtype.val) T.F_self_smooth_int T.X_self
      (9/4) (((2 : Fin 5).1 : ℝ)+1/2) (11/4) (T.toBoundedSpread.regular_five_levels 2))
    (I₁ I₄ : Type)
    (p₁ : I₁ → CappedInterior U) (p₄ : I₄ → CappedInterior U)
    (dataLo : ∀ i, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.forward T) (p₁ i))
    (dataHi : ∀ i, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.reverse T) (p₄ i)) : Prop :=
    let _ := T.toBoundedSpread.intermediateLevelChartedSpace 2
    let _ := T.toBoundedSpread.intermediateLevel_isManifold 2
    let F : CappedInterior U → ℝ := T.F_self ∘ Subtype.val
    let r : CappedInterior U → ℝ := T.r_sm ∘ Subtype.val
    let p := Sum.elim p₁ p₄
    let γ : (I₁ ⊕ I₄) → ℝ → {x : CappedInterior U // F x = (((2:Fin 5).1:ℝ)+1/2)} := Sum.elim (fun i => (dataLo i).γ) (fun i => (dataHi i).γ)
    let a := fun i => T.r_sm (p i).1
    let h : I₁ ⊕ I₄ → ℝ := Sum.elim (fun _ => 2.42) (fun _ => 2.58)
    let ε : I₁ ⊕ I₄ → ℝ := fun _ => 0.01
    let p₀ := fun i => strip.Ψ (γ i 0,h i)
    ∃ (W : (I₁ ⊕ I₄) → Set (CappedInterior U))
      (B : W2SwarmTransitBirthData5D F T.X_self p₀ W ε),
      let γL₀ : I₁ → ℝ → {x : CappedInterior U // F x = (((2:Fin 5).1:ℝ)+1/2)} := fun i => (dataLo i).γ
      let γL₁ : I₁ → ℝ → {x : CappedInterior U // F x = (((2:Fin 5).1:ℝ)+1/2)} := fun i θ => strip.π_M4 (w2SwarmBirthOuterCircle B (.inl i) false θ)
      let γR₀ : I₄ → ℝ → {x : CappedInterior U // F x = (((2:Fin 5).1:ℝ)+1/2)} := fun i θ => strip.π_M4 (w2SwarmBirthOuterCircle B (.inr i) true θ)
      let γR₁ : I₄ → ℝ → {x : CappedInterior U // F x = (((2:Fin 5).1:ℝ)+1/2)} := fun i => (dataHi i).γ
      ∃ (L : @W2SwarmScheduledTwistsData5D (T.toBoundedSpread.intermediateLevel 2) (CappedInterior U) I₁ (I₄ ⊕ I₄)
          inferInstance (T.toBoundedSpread.intermediateLevelChartedSpace 2)
          (T.toBoundedSpread.intermediateLevel_isManifold 2) inferInstance inferInstance inferInstance
          B.F_born r B.X_born 2.28 2.39 0.01 strip.Ψ strip.π_M4 γL₀ γL₁ (Sum.elim γR₀ γR₁))
        (R : @W2SwarmScheduledTwistsData5D (T.toBoundedSpread.intermediateLevel 2) (CappedInterior U) I₄ (I₁ ⊕ I₁)
          inferInstance (T.toBoundedSpread.intermediateLevelChartedSpace 2)
          (T.toBoundedSpread.intermediateLevel_isManifold 2) inferInstance inferInstance inferInstance
          B.F_born r L.X_tw 2.61 2.72 0.01 strip.Ψ strip.π_M4 γR₀ γR₁ (Sum.elim γL₀ γL₁)),
        (∀ i, IsOpen (W i)) ∧ (∀ i, p₀ i ∈ W i) ∧ Pairwise (Disjoint on W) ∧ LocallyFinite W ∧
        (∀ i x, x ∈ W i → |F x-h i| < ε i ∧ |r x-a i| < 17) ∧
        (∀ i x, x ∈ B.K_box i → |B.F_born x-h i| < ε i) ∧
        (∀ x, IsCriticalPt 5 B.F_born x ↔ IsCriticalPt 5 F x ∨
          (∃ i, x = (B.e_box i).symm (localBirth23_p2 (B.δ i))) ∨
          (∃ i, x = (B.e_box i).symm (localBirth23_p3 (B.δ i)))) ∧
        (∀ x, IsCriticalPt 5 F x → B.F_born =ᶠ[𝓝 x] F ∧
          ∀ᶠ z in 𝓝 x, B.X_born.toFun z = T.X_self.toFun z) ∧
        (∀ i, (B.e_box i).symm (localBirth23_p2 (B.δ i)) ∈ B.K_box i ∧
          (B.e_box i).symm (localBirth23_p3 (B.δ i)) ∈ B.K_box i) ∧
        (∀ x, R.X_tw.lieDeriv B.F_born x = B.X_born.lieDeriv B.F_born x) ∧
        (∀ x, B.F_born x ∉ Set.Ioo (2.28:ℝ) 2.39 → B.F_born x ∉ Set.Ioo (2.61:ℝ) 2.72 →
          R.X_tw.toFun x = B.X_born.toFun x) ∧
        (∀ x, B.F_born x ≤ 2.50 → R.X_tw.toFun x = L.X_tw.toFun x) ∧
        (∀ s t, s ≤ t → ∀ α : ℝ → CappedInterior U, IsPosCollinearCurve R.X_tw α s t →
          |r (α t)-r (α s)| ≤ R.R_new) ∧
        (∃ O : (I₁ ⊕ I₄) → Set (T.toBoundedSpread.intermediateLevel 2),
          (∀ i, IsOpen (O i)) ∧ Pairwise (Disjoint on O) ∧
          (∀ i θ, γ i θ ∈ O i) ∧
          (∀ i x, x ∈ W i → strip.π_M4 x ∈ O i) ∧
          (∀ i θ, strip.π_M4 (w2SwarmBirthOuterCircle B i (Sum.elim (fun _ => false) (fun _ => true) i) θ) ∈ O i))

theorem w2_swarm_belt_birth_twist_5d
    (T : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (hSame : W2SameLevel T.toBoundedSpread)
    (strip : W2SwarmStripProduct5D (T.F_self ∘ Subtype.val) T.F_self_smooth_int T.X_self
      (9/4) (((2 : Fin 5).1 : ℝ)+1/2) (11/4) (T.toBoundedSpread.regular_five_levels 2))
    (I₁ I₄ : Type)
    (p₁ : I₁ → CappedInterior U) (p₄ : I₄ → CappedInterior U)
    (hp₁ : Function.Injective p₁) (hp₄ : Function.Injective p₄)
    (hc₁ : ∀ i, IsCriticalPt 5 (T.F_self ∘ Subtype.val) (p₁ i))
    (hc₄ : ∀ i, IsCriticalPt 5 (T.F_self ∘ Subtype.val) (p₄ i))
    (hind₁ : ∀ i, (T.critIdx (p₁ i)).1 = 1)
    (hind₄ : ∀ i, (T.critIdx (p₄ i)).1 = 4)
    (dataLo : ∀ i, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.forward T) (p₁ i))
    (dataHi : ∀ i, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.reverse T) (p₄ i))
    (hlo : ∀ i j, i ≠ j → ∀ s t, (dataLo i).γ s ≠ (dataLo j).γ t)
    (hhi : ∀ i j, i ≠ j → ∀ s t, (dataHi i).γ s ≠ (dataHi j).γ t)
    (hcross : ∀ i j s t, (dataLo i).γ s ≠ (dataHi j).γ t) :
    W2SwarmBeltBirthTwistOutput5D T strip I₁ I₄ p₁ p₄ dataLo dataHi := by
  unfold W2SwarmBeltBirthTwistOutput5D
  intro instL instML F r p γ a h ε p₀
  let _ : ChartedSpace Euc4 {x : CappedInterior U // F x = (((2:Fin 5).1:ℝ)+1/2)} :=
    regularLevelChartedSpace T.F_self_smooth_int (T.toBoundedSpread.regular_five_levels 2)
  let _ : IsManifold (𝓘(ℝ,Euc4)) ∞ {x : CappedInterior U // F x = (((2:Fin 5).1:ℝ)+1/2)} :=
    (regular_level_is_smooth_4manifold T.F_self_smooth_int (T.toBoundedSpread.regular_five_levels 2)).1
  obtain ⟨O,ch,r_ch,W,B,hOo,hγO,hOpw,hch,hWo,hWp,hWpw,hWlf,hW,hBheight,hcrit,hgerm,hborn,hspread⟩ :=
    w2_swarm_belt_family_transit_births_5d T hSame strip I₁ I₄ p₁ p₄ hp₁ hp₄ hc₁ hc₄ hind₁ hind₄
      dataLo dataHi hlo hhi hcross
  obtain ⟨halb,hfin,_,_,_,_,_,_⟩ := w2_swarm_joint_belt_neighborhoods_5d T I₁ I₄ p₁ p₄ hp₁ hp₄ hc₁ hc₄
    hind₁ hind₄ dataLo dataHi hlo hhi hcross
  have hband : ∀ x : CappedInterior U, (9/4 : ℝ) < T.F_self x.1 → T.F_self x.1 < 11/4 →
      0 < T.X_self.lieDeriv (T.F_self ∘ Subtype.val) x := by
    intro x hx hy
    apply (T.X_self_pos x).mpr
    intro hc
    have he := hSame x hc
    change T.F_self x.1 = ((T.critIdx x).1 : ℝ) at he
    have hn : (T.critIdx x).1 ≤ 2 ∨ 3 ≤ (T.critIdx x).1 := by omega
    rcases hn with hn | hn
    · have hn' : ((T.critIdx x).1 : ℝ) ≤ 2 := by exact_mod_cast hn
      linarith
    · have hn' : (3 : ℝ) ≤ ((T.critIdx x).1 : ℝ) := by exact_mod_cast hn
      linarith
  have hWstrip : ∀ i x, x ∈ W i → F x ∈ Set.Ioo (9/4:ℝ) (11/4) := by
    intro i x hx
    have hh : -ε i < F x-h i ∧ F x-h i < ε i := abs_lt.mp (hW i x hx).1
    cases i with
    | inl i => norm_num [h,ε] at hh; exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    | inr i => norm_num [h,ε] at hh; exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  let top : I₁ ⊕ I₄ → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have hγsm : ∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ (γ i) := fun i => by
    cases i with
    | inl i => exact (dataLo i).hγ_sm
    | inr i => exact (dataHi i).hγ_sm
  have hγper : ∀ i θ, γ i (θ+2*Real.pi) = γ i θ := fun i => by
    cases i with
    | inl i => exact (dataLo i).hγ_per
    | inr i => exact (dataHi i).hγ_per
  have hγrad : ∀ i θ, |T.r_sm (γ i θ).1.1-a i| ≤ 12 := fun i θ => by
    cases i with
    | inl i => exact ((dataLo i).hγ_rad θ).le
    | inr i => exact ((dataHi i).hγ_rad θ).le
  have hγinj : ∀ i, Set.InjOn (γ i) (Set.Ico 0 (2*Real.pi)) := fun i => by
    cases i with
    | inl i => exact (dataLo i).hγ_inj
    | inr i => exact (dataHi i).hγ_inj
  have hγimm : ∀ i θ e, e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ {x : CappedInterior U // F x = (((2:Fin 5).1:ℝ)+1/2)} →
      γ i θ ∈ e.source → deriv (e ∘ γ i) θ ≠ 0 := fun i => by
    cases i with
    | inl i => exact (dataLo i).hγ_imm
    | inr i => exact (dataHi i).hγ_imm
  let small : (I₁ ⊕ I₄) → ℝ → {x : CappedInterior U // F x = (((2:Fin 5).1:ℝ)+1/2)} := fun i θ =>
    strip.π_M4 (w2SwarmBirthOuterCircle B i (top i) θ)
  let γ₀ : (I₁ ⊕ I₄) → ℝ → {x : CappedInterior U // F x = (((2:Fin 5).1:ℝ)+1/2)} := fun i => if top i then small i else γ i
  let γ₁ : (I₁ ⊕ I₄) → ℝ → {x : CappedInterior U // F x = (((2:Fin 5).1:ℝ)+1/2)} := fun i => if top i then γ i else small i
  obtain ⟨hsm,hper,hinj,himm,hsmallO,hout,H,hHsm,hHper,hHb,hHt,hHr⟩ :=
    w2_swarm_birth_homotopy_family_5d T hδ strip hband B hWpw hWstrip top a γ hγsm hγper hγrad ch r_ch hch O
      (fun i x hx => (hW i x hx).2.2)
  have hsmallsm : ∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ (small i) := hsm
  have hsmallrad : ∀ i θ, |T.r_sm (small i θ).1.1-a i| ≤ 18 := by
    intro i θ
    cases i with
    | inl i =>
      have hh := hHr (.inl i) 1 (by norm_num) θ
      have he := hHt (.inl i) 1 (by norm_num) θ
      change H (.inl i) 1 θ = small (.inl i) θ at he
      rw [he] at hh
      exact hh.le
    | inr i =>
      have hh := hHr (.inr i) 0 (by norm_num) θ
      have he := hHb (.inr i) 0 (by norm_num) θ
      change H (.inr i) 0 θ = small (.inr i) θ at he
      rw [he] at hh
      exact hh.le
  have hgb : ∀ x, -(1/2:ℝ) ≤ B.F_born x ∧ B.F_born x ≤ 11/2 := by
    intro x
    by_cases hx : ∃ i, x ∈ B.K_box i
    · obtain ⟨i,hi⟩ := hx
      have hh := abs_lt.mp (hBheight i x hi)
      cases i with
      | inl i => norm_num [h,ε] at hh; exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
      | inr i => norm_num [h,ε] at hh; exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    · push Not at hx
      rw [B.hF_out x hx]
      exact ⟨(T.F_self_int_bounds x).1.le,(T.F_self_int_bounds x).2.le⟩
  have hKwindow : ∀ i x, x ∈ B.K_box i →
      (F x ∈ Set.Ioo (2.41:ℝ) 2.43 ∧ B.F_born x ∈ Set.Ioo (2.41:ℝ) 2.43) ∨
      (F x ∈ Set.Ioo (2.57:ℝ) 2.59 ∧ B.F_born x ∈ Set.Ioo (2.57:ℝ) 2.59) := by
    intro i x hx
    have h₁ : -ε i < F x-h i ∧ F x-h i < ε i := abs_lt.mp (hW i x ((B.hK_cpt i).2 hx)).1
    have h₂ := abs_lt.mp (hBheight i x hx)
    cases i with
    | inl i =>
      norm_num [h,ε] at h₁ h₂
      left
      change (_ < F x ∧ F x < _) ∧ (_ < B.F_born x ∧ B.F_born x < _)
      exact ⟨⟨by linarith [h₁.1],by linarith [h₁.2]⟩,⟨by linarith [h₂.1],by linarith [h₂.2]⟩⟩
    | inr i =>
      norm_num [h,ε] at h₁ h₂
      right
      change (_ < F x ∧ F x < _) ∧ (_ < B.F_born x ∧ B.F_born x < _)
      exact ⟨⟨by linarith [h₁.1],by linarith [h₁.2]⟩,⟨by linarith [h₂.1],by linarith [h₂.2]⟩⟩
  have hLo := w2_swarm_birth_agreement_off_height_windows_5d B (Set.Ioo (2.27:ℝ) 2.40) (fun i x hx => by
    rcases hKwindow i x hx with h | h <;> exact ⟨fun hn => by linarith [h.1.1,hn.2],fun hn => by linarith [h.2.1,hn.2]⟩)
  have hHi := w2_swarm_birth_agreement_off_height_windows_5d B (Set.Ioo (2.60:ℝ) 2.73) (fun i x hx => by
    rcases hKwindow i x hx with h | h <;> exact ⟨fun hn => by linarith [h.1.2,hn.1],fun hn => by linarith [h.2.2,hn.1]⟩)
  have hsms : (∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ (γ₀ i)) ∧
      (∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ (γ₁ i)) := by
    constructor <;> intro i <;> cases i with
    | inl i => first | exact hγsm (.inl i) | exact hsmallsm (.inl i)
    | inr i => first | exact hγsm (.inr i) | exact hsmallsm (.inr i)
  have hpers : (∀ i θ, γ₀ i (θ+2*Real.pi) = γ₀ i θ) ∧ (∀ i θ, γ₁ i (θ+2*Real.pi) = γ₁ i θ) := by
    constructor <;> intro i θ <;> cases i with
    | inl i => first | exact hγper (.inl i) θ | exact hper (.inl i) θ
    | inr i => first | exact hγper (.inr i) θ | exact hper (.inr i) θ
  have hinjs : (∀ i, Set.InjOn (γ₀ i) (Set.Ico 0 (2*Real.pi))) ∧
      (∀ i, Set.InjOn (γ₁ i) (Set.Ico 0 (2*Real.pi))) := by
    constructor <;> intro i <;> cases i with
    | inl i => first | exact hγinj (.inl i) | exact hinj (.inl i)
    | inr i => first | exact hγinj (.inr i) | exact hinj (.inr i)
  have himms : (∀ i θ e, e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ {x : CappedInterior U // F x = (((2:Fin 5).1:ℝ)+1/2)} →
        γ₀ i θ ∈ e.source → deriv (e ∘ γ₀ i) θ ≠ 0) ∧
      (∀ i θ e, e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ {x : CappedInterior U // F x = (((2:Fin 5).1:ℝ)+1/2)} →
        γ₁ i θ ∈ e.source → deriv (e ∘ γ₁ i) θ ≠ 0) := by
    constructor <;> intro i <;> cases i with
    | inl i => first | exact hγimm (.inl i) | exact himm (.inl i)
    | inr i => first | exact hγimm (.inr i) | exact himm (.inr i)
  have hOs : ∀ i θ, γ₀ i θ ∈ O i ∧ γ₁ i θ ∈ O i := by
    intro i θ
    cases i with
    | inl i => exact ⟨hγO (.inl i) ⟨θ,rfl⟩,hsmallO (.inl i) θ⟩
    | inr i => exact ⟨hsmallO (.inr i) θ,hγO (.inr i) ⟨θ,rfl⟩⟩
  have hRads : ∀ i θ, |r (γ₀ i θ).1-a i| ≤ 18 ∧ |r (γ₁ i θ).1-a i| ≤ 18 := by
    intro i θ
    cases i with
    | inl i => exact ⟨(hγrad (.inl i) θ).trans (by norm_num),hsmallrad (.inl i) θ⟩
    | inr i => exact ⟨hsmallrad (.inr i) θ,(hγrad (.inr i) θ).trans (by norm_num)⟩
  obtain ⟨L,R,hLie,hOut,hRout,hRad⟩ := w2_swarm_dual_scheduled_twists_5d B.hF_sm
    (T.r_sm_continuous.comp continuous_subtype_val) (by norm_num) (by norm_num) strip hband hgb B.hX_nn hLo hHi
    (fun _ _ hst _ hα => wallTrapped_posCollinear_spread_le_four T hst hα) hspread
    a halb hfin γ₀ γ₁ hsms hpers hinjs himms O hOpw hOs hRads H hHsm hHper hHb hHt hHr
  refine ⟨W,B,?_⟩
  exact ⟨L,R,hWo,hWp,hWpw,hWlf,fun i x hx => ⟨(hW i x hx).1,(hW i x hx).2.1⟩,
    hBheight,hcrit,hgerm,hborn,hLie,hOut,hRout,hRad, O,hOo,hOpw,
    fun i θ => hγO i ⟨θ,rfl⟩,fun i x hx => (hW i x hx).2.2.1,hsmallO⟩

#print axioms w2_swarm_belt_birth_twist_5d
end Poincare4DModern.Outer.Close6
