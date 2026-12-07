-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05F_BirthHomotopies.lean (sha256 32a920e27249b4d56554341a4a0b61513d3b6d8a84bb81b94ff4cf9decd6ad18), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05F_ScheduledBirthTwists

/-! Genuine parameterized homotopies to the born attaching circles.
They use the small protected chart balls chosen before the birth edits. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

def w2SwarmBirthOuterCircle
    {M ι : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {F : M → ℝ} {X : SmoothVectorField 5 M}
    {p₀ : ι → M} {W : ι → Set M} {η : ι → ℝ}
    (B : W2SwarmTransitBirthData5D F X p₀ W η) (i : ι) (top : Bool)
    (θ : ℝ) : M :=
  let r := if top then B.r_top i else B.r_bot i
  let h := Real.sqrt (B.R i^2-r^2)
  (B.e_box i).symm (if top then mkEuc5 0 0 h (-r*Real.sin θ) (r*Real.cos θ)
    else mkEuc5 (-r*Real.sin θ) (r*Real.cos θ) (-h) 0 0)

theorem w2_swarm_birth_homotopy_family_5d
    {ι : Type}
    (T : WallTrappedSelfIndexedStructure hU D eU δ)
    (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (strip : W2SwarmStripProduct5D (T.F_self ∘ Subtype.val) T.F_self_smooth_int T.X_self
      (9/4) (((2 : Fin 5).1 : ℝ)+1/2) (11/4) (T.toBoundedSpread.regular_five_levels 2))
    (hband : ∀ x : CappedInterior U, (9/4 : ℝ) < T.F_self x.1 → T.F_self x.1 < 11/4 →
      0 < T.X_self.lieDeriv (T.F_self ∘ Subtype.val) x)
    {p₀ : ι → CappedInterior U} {W : ι → Set (CappedInterior U)} {η : ι → ℝ}
    (B : W2SwarmTransitBirthData5D (T.F_self ∘ Subtype.val) T.X_self p₀ W η)
    (hWpw : Pairwise (Disjoint on W))
    (hWstrip : ∀ i x, x ∈ W i → T.F_self x.1 ∈ Set.Ioo (9/4 : ℝ) (11/4))
    (top : ι → Bool) (a : ι → ℝ)
    (γ : ι → ℝ → T.toBoundedSpread.intermediateLevel 2)
    (hγsm : let _ : ChartedSpace Euc4 (T.toBoundedSpread.intermediateLevel 2) := T.toBoundedSpread.intermediateLevelChartedSpace 2
      ∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ (γ i))
    (hγper : ∀ i θ, γ i (θ+2*Real.pi) = γ i θ)
    (hγrad : ∀ i θ, |T.r_sm (γ i θ).1.1 - a i| ≤ 12)
    (ch : ι → OpenPartialHomeomorph (T.toBoundedSpread.intermediateLevel 2) Euc4)
    (r_ch : ι → ℝ)
    (hch : ∀ i, 0 < r_ch i ∧ γ i 0 ∈ (ch i).source ∧
      Metric.ball (ch i (γ i 0)) (r_ch i) ⊆ (ch i).target ∧
      ∀ z ∈ Metric.ball (ch i (γ i 0)) (r_ch i), |T.r_sm ((ch i).symm z).1.1-a i| < 13)
    (O : ι → Set (T.toBoundedSpread.intermediateLevel 2))
    (hO : ∀ i x, x ∈ W i → strip.π_M4 x ∈ O i ∧
      strip.π_M4 x ∈ (ch i).source ∧ ch i (strip.π_M4 x) ∈ Metric.ball (ch i (γ i 0)) (r_ch i)) :
    let _ : ChartedSpace Euc4 (T.toBoundedSpread.intermediateLevel 2) := T.toBoundedSpread.intermediateLevelChartedSpace 2
    let small : ι → ℝ → T.toBoundedSpread.intermediateLevel 2 := fun i θ => strip.π_M4 (w2SwarmBirthOuterCircle B i (top i) θ)
    let γ_bot := fun i => if top i then small i else γ i
    let γ_top := fun i => if top i then γ i else small i
    (∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ (small i)) ∧
    (∀ i, Function.Periodic (small i) (2*Real.pi)) ∧
    (∀ i, Set.InjOn (small i) (Set.Ico 0 (2*Real.pi))) ∧
    (∀ i θ e, e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ (T.toBoundedSpread.intermediateLevel 2) →
      small i θ ∈ e.source → deriv (e ∘ small i) θ ≠ 0) ∧
    (∀ i θ, small i θ ∈ O i) ∧
    (∀ i θ j, w2SwarmBirthOuterCircle B i (top i) θ ∉ B.K_box j) ∧
    ∃ H : ι → ℝ → ℝ → T.toBoundedSpread.intermediateLevel 2,
      (∀ i, ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) (𝓘(ℝ,Euc4)) ∞ (Function.uncurry (H i))) ∧
      (∀ i t θ, H i t (θ+2*Real.pi) = H i t θ) ∧
      (∀ i t, t ≤ 1/8 → ∀ θ, H i t θ = γ_bot i θ) ∧
      (∀ i t, 7/8 ≤ t → ∀ θ, H i t θ = γ_top i θ) ∧
      (∀ i t, t ∈ Set.Icc (0:ℝ) 1 → ∀ θ, |T.r_sm (H i t θ).1.1-a i| < 18) := by
  intro inst small γ_bot γ_top
  let _ := T.toBoundedSpread.intermediateLevel_isManifold 2
  let outer := fun i θ =>
    let r := if top i then B.r_top i else B.r_bot i
    let h := Real.sqrt (B.R i^2-r^2)
    let z := fun θ t => if top i then mkEuc5 0 0 t (r*Real.cos θ) (r*Real.sin θ)
      else mkEuc5 (r*Real.cos θ) (r*Real.sin θ) t 0 0
    (B.e_box i).symm (z θ (if top i then h else -h))
  let big : ι → ℝ → T.toBoundedSpread.intermediateLevel 2 := fun i θ => strip.π_M4 (outer i θ)
  have houter : ∀ i θ, w2SwarmBirthOuterCircle B i (top i) θ = outer i (θ+Real.pi/2) := by
    intro i θ
    cases ht : top i <;> simp [w2SwarmBirthOuterCircle,outer,ht,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two, mul_neg,neg_mul]
  have hsmall : ∀ i, small i = fun θ => big i (θ+Real.pi/2) := by
    intro i
    funext θ
    change strip.π_M4 (w2SwarmBirthOuterCircle B i (top i) θ) = strip.π_M4 (outer i (θ+Real.pi/2))
    rw [houter]
  have hdata : ∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ (big i) ∧
      Function.Periodic (big i) (2*Real.pi) ∧
      Set.InjOn (big i) (Set.Ico 0 (2*Real.pi)) ∧
      (∀ θ e, e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ (T.toBoundedSpread.intermediateLevel 2) →
        big i θ ∈ e.source → deriv (e ∘ big i) θ ≠ 0) ∧
      (∀ θ j, outer i θ ∉ B.K_box j) := by
    intro i
    obtain ⟨hsm,hper,hinj,himm,_,_,hout⟩ := w2_swarm_birth_projected_outer_circle_5d
      T.X_self_nn strip hband B hWpw hWstrip i (top i)
    exact ⟨hsm,hper,hinj,himm,hout⟩
  have hsm : ∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ (small i) ∧
      Function.Periodic (small i) (2*Real.pi) ∧
      Set.InjOn (small i) (Set.Ico 0 (2*Real.pi)) ∧
      (∀ θ e, e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ (T.toBoundedSpread.intermediateLevel 2) →
        small i θ ∈ e.source → deriv (e ∘ small i) θ ≠ 0) := by
    intro i
    rw [hsmall i]
    exact w2_swarm_rephase_circle_4d (big i) (hdata i).1 (hdata i).2.1 (hdata i).2.2.1 (hdata i).2.2.2.1 (Real.pi/2)
  have hWouter : ∀ i θ, outer i θ ∈ W i := by
    intro i θ
    obtain ⟨_,_,hkh,hball,_,hmem,_⟩ := w2_swarm_birth_circular_outer_transits_5d B hWpw i (top i)
    let r := if top i then B.r_top i else B.r_bot i
    let h := Real.sqrt (B.R i ^ 2 - r ^ 2)
    let c := B.ρ i ^ 2 + 7*B.δ i
    let a := if top i then c else -h
    let b := if top i then h else -c
    have hab : a ≤ b := by
      unfold a b
      split_ifs <;> linarith
    have ht : (if top i then h else -h) ∈ Set.Icc a b := by
      cases htop : top i
      · have ha : a = -h := by simp [a,htop]
        rw [← ha]
        exact ⟨le_rfl,hab⟩
      · have hb : b = h := by simp [b,htop]
        rw [← hb]
        exact ⟨hab,le_rfl⟩
    have hm := (hmem θ _ ht).1
    change outer i θ ∈ W i
    cases htop : top i <;> simpa [outer,htop,h,r] using hm
  have hO' : ∀ i θ, small i θ ∈ O i ∧ small i θ ∈ (ch i).source ∧
      ch i (small i θ) ∈ Metric.ball (ch i (γ i 0)) (r_ch i) := fun i θ => by
    have hw : w2SwarmBirthOuterCircle B i (top i) θ ∈ W i := by rw [houter]; exact hWouter i _
    exact hO i _ hw
  have hh : ∀ i, ∃ H : ℝ → ℝ → T.toBoundedSpread.intermediateLevel 2,
      ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) (𝓘(ℝ,Euc4)) ∞ (Function.uncurry H) ∧
      (∀ t θ, H t (θ+2*Real.pi) = H t θ) ∧
      (∀ t, t ≤ 1/8 → ∀ θ, H t θ = γ_bot i θ) ∧
      (∀ t, 7/8 ≤ t → ∀ θ, H t θ = γ_top i θ) ∧
      (∀ t, t ∈ Set.Icc (0:ℝ) 1 → ∀ θ, |T.r_sm (H t θ).1.1-a i| < 18) := by
    intro i
    obtain ⟨H,hsmH,hperH,hbot,htop,hrad⟩ := w2_swarm_controlled_circle_homotopy_4d T hδ
      (hsm i).1 (hγsm i) (hsm i).2.1 (hγper i) (a := a i) (d_big := 12) (hγrad i)
      (hch i).1 (hch i).2.1 (hch i).2.2.1 (fun θ => (hO' i θ).2)
      (fun z hz => (hch i).2.2.2 z hz |>.trans (by norm_num)) (!(top i))
    refine ⟨H,hsmH,hperH,?_,?_,?_⟩
    · intro t ht θ
      have h := hbot t ht θ
      cases htop' : top i
      · change H t θ = (if !(top i) then γ i else small i) θ at h
        simp only [htop',Bool.not_false,↓reduceIte] at h
        change H t θ = (if top i then small i else γ i) θ
        rw [htop']; exact h
      · change H t θ = (if !(top i) then γ i else small i) θ at h
        simp only [htop',Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
        change H t θ = (if top i then small i else γ i) θ
        rw [htop']; exact h
    · intro t ht θ
      have h := htop t ht θ
      cases htop' : top i
      · change H t θ = (if !(top i) then small i else γ i) θ at h
        simp only [htop',Bool.not_false,↓reduceIte] at h
        change H t θ = (if top i then γ i else small i) θ
        rw [htop']; exact h
      · change H t θ = (if !(top i) then small i else γ i) θ at h
        simp only [htop',Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
        change H t θ = (if top i then γ i else small i) θ
        rw [htop']; exact h
    · intro t ht θ
      linarith [hrad t ht θ]
  choose H hHsm hHper hHbot hHtop hHrad using hh
  exact ⟨fun i => (hsm i).1,fun i => (hsm i).2.1,fun i => (hsm i).2.2.1,
    fun i => (hsm i).2.2.2,fun i θ => (hO' i θ).1,
    fun i θ j => by rw [houter]; exact (hdata i).2.2.2.2 _ j,
    H,hHsm,hHper,hHbot,hHtop,hHrad⟩

#print axioms w2_swarm_birth_homotopy_family_5d
end Poincare4DModern.Outer.Close6
