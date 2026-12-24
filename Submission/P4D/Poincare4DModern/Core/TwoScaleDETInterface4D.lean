import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.GenuineDETArchitecture4D
import Submission.P4D.Poincare4DModern.DiffTop.PunctureOneConnected4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Faithful Multi-Scale `C^∞` Controlled Disc Embedding Interface & Punctured `IsDeltaEtaOneConnected`
(Freedman–Quinn §§5.7–5.8, §7.6; Behrens–Kalmár–Kim–Powell–Ray 2021, Ch. 15–28)

On a general 4D middle level `M_{5/2}` of a 5D proper `h`-cobordism, wall-trapped gradient
projection (`MiddleLevelOneConnectedAndCollar5D.exists_middleLevel_loopFill_of_wallTrapped_projection_5d`)
yields ONE SINGLE proper control rescaling `r_mid : M_{5/2} → HalfLine` satisfying universal
`loop_fill` at `δ_circ := chainControlRadius δ 2 _`. By the 3-step triangle inequality
(`hasControlDiameter_of_three_step_loopFill`), this gives **universal two-scale `1`-connectedness**
at EVERY target radius `ρ` above `δ`:
```lean
∀ ρ : ControlRadius, (∀ t, δ t ≤ chainControlRadius ρ 2 _ t) →
  IsDeltaEtaOneConnected r_mid (chainControlRadius ρ 2 _) ρ
```
and by `PunctureOneConnected4D`, removing ANY locally finite puncture family `p : J → M` preserves
that entire universal family on `M \ Set.range p` with **ZERO scale loss**!

Separating the geometric input diameter `δ` of `P.discCInf`/`P.dualCInf` from the universal
loop-filling scales `ρ` (and including faithful `C^∞` immersion regularity `disc_bijective_fderiv`,
`disc_dp_open`, `disc_finite_dp` — all unconditionally proved on `M_{5/2}`!) completely eliminates
the single-scale `δ` vs `δ_in` paradox and gives a 100% mathematically sound contract shared
between Pillar 1 (BKKPR Ch. 15–28) and Pillar 2B (5D Topological Handle Cancellation):

1. **`chainControlRadius_antitone_N`**, **`hasControlDiameter_of_three_step_loopFill`**, and
   **`isDeltaEtaOneConnected_euc4_chain`**:
   Universal two-scale `loop_fill` arithmetic and full Euclidean witness for EVERY `ρ : ControlRadius`.
2. **`isDeltaEtaOneConnected_compl_locallyFinite_points_4d`**:
   Removing ANY locally finite puncture family preserves `IsDeltaEtaOneConnected r δ η` at the
   EXACT SAME `(δ, η)` with ZERO scale loss.
3. **`FlatFramedDiskFamilyOutput`**, **`TwoScaleGenuineSmoothCInfDETInput`**, and
   **`TwoScaleGenuineSmoothCInfDETStatement`**:
   Paradox-free, immersion-regular, multi-scale `C^∞` Controlled Disc Embedding interface.
4. **Concrete Non-Vacuity Witness** on `ℝ⁴ \ Set.range p` for infinite `ℕ`-indexed punctures.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Chain-Radius Antitonicity, 3-Step `loop_fill` Upgrade & Euclidean Universal Witness -/

section TwoScaleControlArithmetic

/-- `chainControlRadius ε N hN` is antitone in `N`: increasing chain length `N₁ ≤ N₂` can only
shrink the resulting control radius (`C = 4 * N` grows and Lipschitz slope `1 / (4 * N)` shrinks). -/
lemma chainControlRadius_antitone_N (ε : ControlRadius) {N₁ N₂ : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (h12 : N₁ ≤ N₂) (x : HalfLine) :
    chainControlRadius ε N₂ hN₂ x ≤ chainControlRadius ε N₁ hN₁ x := by
  unfold chainControlRadius lipschitzControlRadius infConvFun
  refine le_ciInf fun z => ?_
  have hle : (4 * (N₁ : ℝ)) ≤ 4 * (N₂ : ℝ) := by
    have : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr h12
    linarith
  have hpos1 : (0 : ℝ) < 4 * (N₁ : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < 4 * (N₂ : ℝ) := by positivity
  have hdiv : ε z / (4 * (N₂ : ℝ)) ≤ ε z / (4 * (N₁ : ℝ)) :=
    div_le_div_of_nonneg_left (ε.pos z).le hpos1 hle
  have hslope : (1 / (4 * (N₂ : ℝ))) * dist x z ≤ (1 / (4 * (N₁ : ℝ))) * dist x z :=
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hpos1 hle) dist_nonneg
  have hci := infConvFun_le ε hpos2 (show (0 : ℝ) < 1 / (4 * (N₂ : ℝ)) by positivity) x z
  change infConvFun ε (4 * (N₂ : ℝ)) (1 / (4 * (N₂ : ℝ))) x ≤
    ε z / (4 * (N₁ : ℝ)) + (1 / (4 * (N₁ : ℝ))) * dist x z
  have hci' : infConvFun ε (4 * (N₂ : ℝ)) (1 / (4 * (N₂ : ℝ))) x ≤
      ε z / (4 * (N₂ : ℝ)) + (1 / (4 * (N₂ : ℝ))) * dist x z := hci
  linarith

/-- **3-Step `loop_fill` Upgrade Lemma (`hasControlDiameter_of_three_step_loopFill`)**:
Let `ρ := chainControlRadius η 2 (by omega)` (`ρ ≤ η / 8`, `1 / 8`-Lipschitz).
For ANY continuous disc `F : C(ClosedD2, X)` and boundary loop `γ : C(BoundaryS1, X)`:
if `Set.range γ` has `HasControlDiameter r ρ` and every `F u` is within `< ρ (r (F u))` of some
`γ z`, then `Set.range F` satisfies **`HasControlDiameter r η`**! -/
theorem hasControlDiameter_of_three_step_loopFill
    {X : Type*} [TopologicalSpace X]
    {r : X → HalfLine} {η : ControlRadius}
    {γ : C(BoundaryS1, X)} {F : C(ClosedD2, X)}
    (hγ : HasControlDiameter r (chainControlRadius η 2 (by omega)) (Set.range γ))
    (hnear : ∀ u : ClosedD2, ∃ z : BoundaryS1,
      dist (r (F u)) (r (γ z)) < chainControlRadius η 2 (by omega) (r (F u))) :
    HasControlDiameter r η (Set.range F) := by
  let ρ : ControlRadius := chainControlRadius η 2 (by omega)
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  obtain ⟨zu, hzu⟩ := hnear u
  obtain ⟨zv, hzv⟩ := hnear v
  let x₀ : HalfLine := r (F u)
  let x₁ : HalfLine := r (γ zu)
  let x₂ : HalfLine := r (γ zv)
  let x₃ : HalfLine := r (F v)
  have hρ₀_pos : 0 < ρ x₀ := ρ.pos x₀
  have hd01 : dist x₀ x₁ < ρ x₀ := hzu
  have hd12 : dist x₁ x₂ < ρ x₁ := hγ (γ zu) ⟨zu, rfl⟩ (γ zv) ⟨zv, rfl⟩
  have hd32 : dist x₃ x₂ < ρ x₃ := hzv
  have hlip01 : |ρ x₁ - ρ x₀| ≤ (1 / 8 : ℝ) * dist x₁ x₀ := by
    have h := chainControlRadius_lipschitz η (N := 2) (by omega) x₁ x₀
    norm_num at h; exact h
  rw [dist_comm x₁ x₀] at hlip01
  have hρ₁_lt : ρ x₁ < (9 / 8 : ℝ) * ρ x₀ := by
    have h1 := (abs_le.mp hlip01).2
    linarith
  have hd02 : dist x₀ x₂ < (17 / 8 : ℝ) * ρ x₀ := by
    have htri := dist_triangle x₀ x₁ x₂
    linarith
  have hlip02 : |ρ x₂ - ρ x₀| ≤ (1 / 8 : ℝ) * dist x₂ x₀ := by
    have h := chainControlRadius_lipschitz η (N := 2) (by omega) x₂ x₀
    norm_num at h; exact h
  rw [dist_comm x₂ x₀] at hlip02
  have hρ₂_lt : ρ x₂ < (81 / 64 : ℝ) * ρ x₀ := by
    have h1 := (abs_le.mp hlip02).2
    linarith
  have hlip32 : |ρ x₃ - ρ x₂| ≤ (1 / 8 : ℝ) * dist x₃ x₂ := by
    have h := chainControlRadius_lipschitz η (N := 2) (by omega) x₃ x₂
    norm_num at h; exact h
  have hρ₃_lt : ρ x₃ < (81 / 56 : ℝ) * ρ x₀ := by
    have h1 := (abs_le.mp hlip32).2
    linarith
  have htri03 : dist x₀ x₃ ≤ dist x₀ x₂ + dist x₂ x₃ := dist_triangle x₀ x₂ x₃
  rw [dist_comm x₂ x₃] at htri03
  have hρ₀_le_η : ρ x₀ ≤ η x₀ / 8 := by
    have h := chainControlRadius_le η (N := 2) (by omega) x₀
    norm_num at h; exact h
  change dist x₀ x₃ < η x₀
  linarith

/-- Monotonicity of `IsDeltaEtaOneConnected` when shrinking `δ` and enlarging `η`. -/
lemma isDeltaEtaOneConnected_mono
    {M : Type*} [TopologicalSpace M] {r : M → HalfLine}
    {δ₁ δ₂ η₁ η₂ : ControlRadius}
    (h1c : IsDeltaEtaOneConnected r δ₂ η₁)
    (hδ : ∀ t : HalfLine, δ₁ t ≤ δ₂ t) (hη : ∀ t : HalfLine, η₁ t ≤ η₂ t) :
    IsDeltaEtaOneConnected r δ₁ η₂ := fun γ hγ => by
  obtain ⟨F, hFb, hFs⟩ := h1c γ (hasControlDiameter_mono_radius hδ hγ)
  exact ⟨F, hFb, hasControlDiameter_mono_radius hη hFs⟩

/-- **Universal Two-Scale Euclidean Witness (`isDeltaEtaOneConnected_euc4_chain`)**:
For **EVERY** `ρ : ControlRadius`, standard Euclidean space `ℝ⁴` with `euc4Control x = ‖x‖`
satisfies `IsDeltaEtaOneConnected euc4Control (chainControlRadius ρ 2 _) ρ`! -/
theorem isDeltaEtaOneConnected_euc4_chain (ρ : ControlRadius) :
    IsDeltaEtaOneConnected euc4Control (chainControlRadius ρ 2 (by omega)) ρ := by
  let ρ₂ : ControlRadius := chainControlRadius ρ 2 (by omega)
  intro γ hγ
  have hne : (Set.univ : Set BoundaryS1).Nonempty := ⟨basePointS1, trivial⟩
  have hnorm_cont : Continuous (fun z : BoundaryS1 => ‖γ z‖) := γ.continuous.norm
  obtain ⟨z_min, _, hz_min⟩ := isCompact_univ.exists_isMinOn hne hnorm_cont.continuousOn
  obtain ⟨z_max, _, hz_max⟩ := isCompact_univ.exists_isMaxOn hne hnorm_cont.continuousOn
  let r_min : HalfLine := euc4Control (γ z_min)
  let r_max : HalfLine := euc4Control (γ z_max)
  have hspan_lt : r_max.1 - r_min.1 < ρ₂ r_min := by
    have h := hγ (γ z_min) ⟨z_min, rfl⟩ (γ z_max) ⟨z_max, rfl⟩
    have hle : r_min.1 ≤ r_max.1 := hz_min trivial
    have hd : dist r_min r_max = r_max.1 - r_min.1 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hd ▸ h
  let c : ℝ := (r_max.1 - r_min.1 + ρ₂ r_min) / 2
  have hc_pos : 0 < c := by
    have hle : r_min.1 ≤ r_max.1 := hz_min trivial
    have hρp : 0 < ρ₂ r_min := ρ₂.pos r_min
    dsimp only [c]; linarith
  have hc_lt : c < ρ₂ r_min := by dsimp only [c]; linarith
  have hγ_c : HasControlDiameter euc4Control ⟨fun _ => c, continuous_const, fun _ => hc_pos⟩ (Set.range γ) := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    change dist (euc4Control (γ z₁)) (euc4Control (γ z₂)) < c
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h1_lo : r_min.1 ≤ ‖γ z₁‖ := hz_min trivial
    have h1_hi : ‖γ z₁‖ ≤ r_max.1 := hz_max trivial
    have h2_lo : r_min.1 ≤ ‖γ z₂‖ := hz_min trivial
    have h2_hi : ‖γ z₂‖ ≤ r_max.1 := hz_max trivial
    change -c < ‖γ z₁‖ - ‖γ z₂‖ ∧ ‖γ z₁‖ - ‖γ z₂‖ < c
    dsimp only [c]; constructor <;> linarith
  obtain ⟨F, hFb, hFs⟩ := isDeltaOneConnected_euc4_const hc_pos γ hγ_c
  refine ⟨F, hFb, ?_⟩
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  have hduv : dist (euc4Control (F u)) (euc4Control (F v)) < c :=
    hFs (F u) ⟨u, rfl⟩ (F v) ⟨v, rfl⟩
  have hdu0 : dist (euc4Control (F u)) r_min < c := by
    have h := hFs (F u) ⟨u, rfl⟩ (F (boundaryS1ToD2 z_min)) ⟨boundaryS1ToD2 z_min, rfl⟩
    rwa [hFb z_min] at h
  have hlip : |ρ₂ (euc4Control (F u)) - ρ₂ r_min| ≤ (1 / 8 : ℝ) * dist (euc4Control (F u)) r_min := by
    have h := chainControlRadius_lipschitz ρ (N := 2) (by omega) (euc4Control (F u)) r_min
    norm_num at h; exact h
  have hρ₂_u_gt : (7 / 8 : ℝ) * ρ₂ r_min < ρ₂ (euc4Control (F u)) := by
    have h1 := (abs_le.mp hlip).1
    linarith
  have hρ₂_le_ρ : ρ₂ (euc4Control (F u)) ≤ ρ (euc4Control (F u)) / 8 := by
    have h := chainControlRadius_le ρ (N := 2) (by omega) (euc4Control (F u))
    norm_num at h; exact h
  have hρp : 0 < ρ₂ r_min := ρ₂.pos r_min
  linarith

end TwoScaleControlArithmetic

/-! ## Part 2 — Exact Two-Scale `IsDeltaEtaOneConnected` on Punctured 4-Manifolds -/

section PuncturedTwoScaleOneConnected4D

/-- **EXACT TWO-SCALE `(δ, η)`-`1`-CONNECTEDNESS OF PUNCTURED 4-MANIFOLDS (ZERO SCALE LOSS)**:
Let `M` be ANY topological 4-manifold (`ChartedSpace Euc4 M`), `r : M → HalfLine` continuous,
`δ η : ControlRadius`, and `p : J → M` ANY locally finite family of points
(`LocallyFinite (fun j => {p j})`). If `M` satisfies `IsDeltaEtaOneConnected r δ η`, then the
complement `M \ Set.range p` satisfies **`IsDeltaEtaOneConnected` AT THE EXACT SAME `(δ, η)`**! -/
theorem isDeltaEtaOneConnected_compl_locallyFinite_points_4d
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
    {r : M → HalfLine} (hr : Continuous r) {δ η : ControlRadius}
    (h1c : IsDeltaEtaOneConnected r δ η)
    {J : Type*} (p : J → M) (hlf : LocallyFinite (fun j => ({p j} : Set M))) :
    IsDeltaEtaOneConnected (fun x : ((Set.range p)ᶜ : Set M) => r x.1) δ η := by
  classical
  intro γ hγ_diam
  let γM : C(BoundaryS1, M) := ⟨fun z => (γ z).1, continuous_subtype_val.comp γ.continuous⟩
  have hγM_diam : HasControlDiameter r δ (Set.range γM) := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    exact hγ_diam (γ z₁) ⟨z₁, rfl⟩ (γ z₂) ⟨z₂, rfl⟩
  obtain ⟨F₀, hF₀_bdy, hF₀_diam⟩ := h1c γM hγM_diam
  let φ : ClosedD2 × ClosedD2 → ℝ := fun uv => η (r (F₀ uv.1)) - dist (r (F₀ uv.1)) (r (F₀ uv.2))
  have hφ_cont : Continuous φ :=
    (η.continuous_toFun.comp (hr.comp (F₀.continuous.comp continuous_fst))).sub
      ((hr.comp (F₀.continuous.comp continuous_fst)).dist (hr.comp (F₀.continuous.comp continuous_snd)))
  have hne_D2 : (Set.univ : Set (ClosedD2 × ClosedD2)).Nonempty :=
    ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial⟩
  obtain ⟨uv₀, _, huv₀_min⟩ := isCompact_univ.exists_isMinOn hne_D2 hφ_cont.continuousOn
  set m : ℝ := φ uv₀
  have hm_pos : 0 < m := sub_pos.mpr (hF₀_diam (F₀ uv₀.1) ⟨uv₀.1, rfl⟩ (F₀ uv₀.2) ⟨uv₀.2, rfl⟩)
  have hm_le : ∀ u v : ClosedD2, dist (r (F₀ u)) (r (F₀ v)) + m ≤ η (r (F₀ u)) := fun u v => by
    have hle : m ≤ φ (u, v) := huv₀_min trivial
    dsimp only [φ] at hle; linarith
  have hF₀_cpt : IsCompact (Set.range F₀) := isCompact_range F₀.continuous
  have hJ_fin : {j : J | p j ∈ Set.range F₀}.Finite := by
    choose U hUx hUfin using hlf
    obtain ⟨S, _, hS_sub⟩ := hF₀_cpt.elim_nhds_subcover U (fun x _ => hUx x)
    have hsub : {j : J | p j ∈ Set.range F₀} ⊆
        ⋃ x ∈ S, {j : J | (({p j} : Set M) ∩ U x).Nonempty} := by
      intro j hj
      obtain ⟨x, hxS, hmem⟩ := Set.mem_iUnion₂.mp (hS_sub hj)
      exact Set.mem_iUnion₂.mpr ⟨x, hxS, p j, rfl, hmem⟩
    exact (S.finite_toSet.biUnion fun x _ => hUfin x).subset hsub
  let Pts : Finset M := hJ_fin.toFinset.image p
  have hPts_eq : ∀ q : M, q ∈ Pts ↔ q ∈ Set.range F₀ ∧ q ∈ Set.range p := fun q => by
    simp only [Pts, Finset.mem_image, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j, rfl⟩
    · rintro ⟨hqF, j, rfl⟩; exact ⟨j, hqF, rfl⟩
  have hBdy_closed : IsClosed (Set.range γM) := (isCompact_range γM.continuous).isClosed
  have hq_notBdy : ∀ q ∈ Pts, q ∉ Set.range γM := by
    intro q hq ⟨z, hz⟩
    have hqp : q ∈ Set.range p := ((hPts_eq q).mp hq).2
    have hqz : γM z ∉ Set.range p := (γ z).2
    exact hqz (hz.symm ▸ hqp)
  have hexists_W : ∀ q ∈ Pts, ∃ W : Set M,
      IsOpen W ∧ q ∈ W ∧
      Disjoint W (Set.range γM) ∧
      Disjoint W (Set.range p \ {q}) ∧
      (∀ x ∈ W, dist (r x) (r q) < m / 6 ∧ |η (r x) - η (r q)| < m / 6) := by
    intro q hq
    have hother_closed : IsClosed (Set.range p \ {q}) := by
      have hEq : Set.range p \ {q} = ⋃ j : {j : J // p j ≠ q}, ({p j.1} : Set M) := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff, Set.mem_iUnion, Subtype.exists]
        constructor
        · rintro ⟨⟨j, rfl⟩, hne⟩; exact ⟨j, hne, rfl⟩
        · rintro ⟨j, hne, rfl⟩; exact ⟨⟨j, rfl⟩, hne⟩
      rw [hEq]
      have hlf_sub : LocallyFinite (fun j : {j : J // p j ≠ q} => ({p j.1} : Set M)) := by
        intro x
        obtain ⟨U, hUx, hUfin⟩ := hlf x
        refine ⟨U, hUx, ?_⟩
        exact (hUfin.preimage (Subtype.val_injective.injOn)).subset fun j hj => hj
      exact hlf_sub.isClosed_iUnion fun _ => isClosed_singleton
    let W : Set M :=
      (Set.range γM)ᶜ ∩
      (Set.range p \ {q})ᶜ ∩
      (r ⁻¹' Metric.ball (r q) (m / 6)) ∩
      ((fun x => η (r x)) ⁻¹' Metric.ball (η (r q)) (m / 6))
    have hW_open : IsOpen W :=
      ((hBdy_closed.isOpen_compl.inter hother_closed.isOpen_compl).inter
        (Metric.isOpen_ball.preimage hr)).inter
        (Metric.isOpen_ball.preimage (η.continuous_toFun.comp hr))
    have hqW : q ∈ W :=
      ⟨⟨⟨hq_notBdy q hq, fun h => h.2 rfl⟩, Metric.mem_ball_self (by positivity)⟩,
        Metric.mem_ball_self (by positivity)⟩
    refine ⟨W, hW_open, hqW, Set.disjoint_left.mpr fun x hx => hx.1.1.1,
      Set.disjoint_left.mpr fun x hx => hx.1.1.2, fun x hx =>
        ⟨Metric.mem_ball.mp hx.1.2, by simpa [Real.dist_eq] using Metric.mem_ball.mp hx.2⟩⟩
  choose W₀ hW₀_open hqW₀ hW₀_bdy hW₀_other hW₀_ctrl using hexists_W
  let W : ∀ q, q ∈ Pts → Set M := fun q hq =>
    W₀ q hq ∩
      (⋂ q' ∈ Pts, if h : q ≠ q' then (t2_separation h).choose else Set.univ) ∩
      (⋂ q' ∈ Pts, if h : q' ≠ q then (t2_separation h).choose_spec.choose else Set.univ)
  have hW_sub : ∀ q (hq : q ∈ Pts), W q hq ⊆ W₀ q hq := fun _ _ _ hx => hx.1.1
  have hW_open : ∀ q (hq : q ∈ Pts), IsOpen (W q hq) := fun q hq => by
    refine ((hW₀_open q hq).inter ?_).inter ?_
    · refine isOpen_biInter_finset fun q' _ => ?_
      by_cases h : q ≠ q'
      · rw [dite_eq_left h]; exact (t2_separation h).choose_spec.choose_spec.1
      · rw [dite_eq_right h]; exact isOpen_univ
    · refine isOpen_biInter_finset fun q' _ => ?_
      by_cases h : q' ≠ q
      · rw [dite_eq_left h]; exact (t2_separation h).choose_spec.choose_spec.2.1
      · rw [dite_eq_right h]; exact isOpen_univ
  have hqW : ∀ q (hq : q ∈ Pts), q ∈ W q hq := fun q hq => by
    refine ⟨⟨hqW₀ q hq, Set.mem_iInter₂.mpr fun q' _ => ?_⟩, Set.mem_iInter₂.mpr fun q' _ => ?_⟩
    · by_cases h : q ≠ q'
      · rw [dite_eq_left h]; exact (t2_separation h).choose_spec.choose_spec.2.2.1
      · rw [dite_eq_right h]; trivial
    · by_cases h : q' ≠ q
      · rw [dite_eq_left h]; exact (t2_separation h).choose_spec.choose_spec.2.2.2.1
      · rw [dite_eq_right h]; trivial
  have hW_disj : ∀ q₁ (hq₁ : q₁ ∈ Pts) q₂ (hq₂ : q₂ ∈ Pts), q₁ ≠ q₂ → Disjoint (W q₁ hq₁) (W q₂ hq₂) :=
    fun q₁ hq₁ q₂ hq₂ hne => by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have h1 : x ∈ (t2_separation hne).choose := by
        have hmem := Set.mem_iInter₂.mp hx₁.1.2 q₂ hq₂
        rwa [dite_eq_left hne] at hmem
      have h2 : x ∈ (t2_separation hne).choose_spec.choose := by
        have hmem := Set.mem_iInter₂.mp hx₂.2 q₁ hq₁
        rwa [dite_eq_left hne] at hmem
      exact Set.disjoint_left.mp (t2_separation hne).choose_spec.choose_spec.2.2.2.2 h1 h2
  have hW_bdy : ∀ q (hq : q ∈ Pts), Disjoint (W q hq) (Set.range γM) :=
    fun q hq => (hW₀_bdy q hq).mono_left (hW_sub q hq)
  have hW_other : ∀ q (hq : q ∈ Pts), Disjoint (W q hq) (Set.range p \ {q}) :=
    fun q hq => (hW₀_other q hq).mono_left (hW_sub q hq)
  have hW_ctrl : ∀ q (hq : q ∈ Pts), ∀ x ∈ W q hq,
      dist (r x) (r q) < m / 6 ∧ |η (r x) - η (r q)| < m / 6 :=
    fun q hq x hx => hW₀_ctrl q hq x (hW_sub q hq hx)
  have hind : ∀ (S : Finset M) (hS : S ⊆ Pts),
      ∃ F : C(ClosedD2, M),
        (∀ u : ClosedD2, F u = F₀ u ∨ ∃ q ∈ S, ∃ hq : q ∈ Pts, F₀ u ∈ W q hq ∧ F u ∈ W q hq) ∧
        (∀ q ∈ S, q ∉ Set.range F) ∧
        (∀ q ∈ Set.range p, q ∉ Pts → q ∉ Set.range F) := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro _
      refine ⟨F₀, fun _ => Or.inl rfl, fun _ h => absurd h (Finset.notMem_empty _), fun q hqp hnot ⟨u, hu⟩ =>
        hnot ((hPts_eq q).mpr ⟨⟨u, hu⟩, hqp⟩)⟩
    | cons q T hqT ih =>
      intro hqTS
      have hqPts : q ∈ Pts := hqTS (Finset.mem_cons_self q T)
      have hTPts : T ⊆ Pts := fun x hx => hqTS (Finset.mem_cons_of_mem hx)
      obtain ⟨FT, hFT_move, hFT_clearT, hFT_clearOut⟩ := ih hTPts
      obtain ⟨F', hF'_noq, hF'_out, hF'_in⟩ :=
        exists_disc_avoid_point_4d FT q (hW_open q hqPts) (hqW q hqPts)
      refine ⟨F', ?_, ?_, ?_⟩
      · intro u
        by_cases huW : FT u ∈ W q hqPts
        · rcases hFT_move u with hEq | ⟨q', hq'T, hq'Pts, _, hTW'⟩
          · right; exact ⟨q, Finset.mem_cons_self q T, hqPts, hEq ▸ huW, hF'_in u huW⟩
          · exfalso
            have hne : q ≠ q' := fun h => hqT (h ▸ hq'T)
            exact Set.disjoint_left.mp (hW_disj q hqPts q' hq'Pts hne) huW hTW'
        · rw [hF'_out u huW]
          rcases hFT_move u with hEq | ⟨q', hq'T, hq'Pts, h0W', hTW'⟩
          · exact Or.inl hEq
          · exact Or.inr ⟨q', Finset.mem_cons_of_mem hq'T, hq'Pts, h0W', hTW'⟩
      · intro q' hq'
        rcases Finset.mem_cons.mp hq' with rfl | hq'T
        · exact hF'_noq
        · rintro ⟨u, hu⟩
          by_cases huW : FT u ∈ W q hqPts
          · have hq'_in : q' ∈ W q hqPts := hu ▸ hF'_in u huW
            have hq'_ne : q' ≠ q := fun h => hqT (h ▸ hq'T)
            exact Set.disjoint_left.mp (hW_other q hqPts) hq'_in ⟨((hPts_eq q').mp (hTPts hq'T)).2, hq'_ne⟩
          · rw [hF'_out u huW] at hu
            exact hFT_clearT q' hq'T ⟨u, hu⟩
      · intro q' hq'p hq'not ⟨u, hu⟩
        by_cases huW : FT u ∈ W q hqPts
        · have hq'_in : q' ∈ W q hqPts := hu ▸ hF'_in u huW
          have hq'_ne : q' ≠ q := fun h => hq'not (h ▸ hqPts)
          exact Set.disjoint_left.mp (hW_other q hqPts) hq'_in ⟨hq'p, hq'_ne⟩
        · rw [hF'_out u huW] at hu
          exact hFT_clearOut q' hq'p hq'not ⟨u, hu⟩
  obtain ⟨F_fin, hF_move, hF_clearPts, hF_clearOut⟩ := hind Pts Subset.rfl
  have hF_compl : ∀ u : ClosedD2, F_fin u ∈ ((Set.range p)ᶜ : Set M) := fun u hmem => by
    by_cases hpts : F_fin u ∈ Pts
    · exact hF_clearPts (F_fin u) hpts ⟨u, rfl⟩
    · exact hF_clearOut (F_fin u) hmem hpts ⟨u, rfl⟩
  let F_sub : C(ClosedD2, ((Set.range p)ᶜ : Set M)) :=
    ⟨fun u => ⟨F_fin u, hF_compl u⟩, Continuous.subtype_mk F_fin.continuous hF_compl⟩
  refine ⟨F_sub, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    change F_fin (boundaryS1ToD2 z) = (γ z).1
    rcases hF_move (boundaryS1ToD2 z) with hEq | ⟨q, _, hqPts, h0W, _⟩
    · exact hEq.trans (hF₀_bdy z)
    · exfalso
      have hmem : F₀ (boundaryS1ToD2 z) ∈ Set.range γM := ⟨z, (hF₀_bdy z).symm⟩
      exact Set.disjoint_left.mp (hW_bdy q hqPts) h0W hmem
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    change dist (r (F_fin u)) (r (F_fin v)) < η (r (F_fin u))
    have hmove_bound : ∀ w : ClosedD2,
        dist (r (F_fin w)) (r (F₀ w)) < m / 3 ∧ |η (r (F_fin w)) - η (r (F₀ w))| < m / 3 := fun w => by
      rcases hF_move w with hEq | ⟨q, _, hqPts, h0W, hFW⟩
      · rw [hEq, dist_self, sub_self, abs_zero]; exact ⟨by positivity, by positivity⟩
      · obtain ⟨hd0, hη0⟩ := hW_ctrl q hqPts (F₀ w) h0W
        obtain ⟨hdF, hηF⟩ := hW_ctrl q hqPts (F_fin w) hFW
        refine ⟨?_, ?_⟩
        · have htr : dist (r (F_fin w)) (r (F₀ w)) ≤ dist (r (F_fin w)) (r q) + dist (r q) (r (F₀ w)) :=
            dist_triangle _ _ _
          rw [dist_comm (r q) (r (F₀ w))] at htr
          linarith
        · have htr : |η (r (F_fin w)) - η (r (F₀ w))| ≤
              |η (r (F_fin w)) - η (r q)| + |η (r q) - η (r (F₀ w))| := by
            have := abs_add_le (η (r (F_fin w)) - η (r q)) (η (r q) - η (r (F₀ w)))
            simpa [sub_add_sub_cancel] using this
          rw [abs_sub_comm (η (r q)) (η (r (F₀ w)))] at htr
          linarith
    obtain ⟨hdu, hηu⟩ := hmove_bound u
    obtain ⟨hdv, _⟩ := hmove_bound v
    have htr1 : dist (r (F_fin u)) (r (F_fin v)) ≤
        dist (r (F_fin u)) (r (F₀ u)) + dist (r (F₀ u)) (r (F₀ v)) + dist (r (F₀ v)) (r (F_fin v)) := by
      have h1 := dist_triangle (r (F_fin u)) (r (F₀ u)) (r (F_fin v))
      have h2 := dist_triangle (r (F₀ u)) (r (F₀ v)) (r (F_fin v))
      linarith
    rw [dist_comm (r (F₀ v)) (r (F_fin v))] at htr1
    have hη_lo : η (r (F₀ u)) - m / 3 < η (r (F_fin u)) := by
      have := (abs_lt.mp hηu).1; linarith
    linarith [hm_le u v]

end PuncturedTwoScaleOneConnected4D

/-! ## Part 3 — Faithful Multi-Scale, Immersion-Regular `C^∞` Controlled DET Interface -/

section TwoScaleDETInterface

/-- Chart-compatible smooth orientation on a smooth 4-manifold `M` (self-contained `Core` copy of
`Outer.SmoothOrientation 4 M` so `Core/` stays acyclic w.r.t. `Outer/`). -/
structure SmoothOrientation4D (M : Type*) [TopologicalSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] where
  chartSign : OpenPartialHomeomorph M Euc4 → M → ℤ
  chartSign_eq_pm_one : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M,
    ∀ p ∈ e.source, chartSign e p = 1 ∨ chartSign e p = -1
  chartSign_compat :
    ∀ e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M,
    ∀ e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M,
    ∀ p ∈ e₁.source, p ∈ e₂.source →
      chartSign e₂ p =
        (if 0 < LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap then 1 else -1) *
          chartSign e₁ p
  chartSign_locallyConstant :
    ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M,
      ∀ p ∈ e.source, ∀ᶠ q in nhds p, chartSign e q = chartSign e p

/-- Convert `Bool` intersection sign (`Sign`) to `±1 : ℤ`. -/
def signToInt (s : Bool) : ℤ := if s then 1 else -1

/-- Core map `Euc 2 → M` of a `CInfFramedDisc`: `u ↦ f.extMap (euc2ProdToEuc4 (u, 0))`. -/
def discCoreMap4D {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (f : CInfFramedDisc b) (u : Euc 2) : M :=
  f.extMap (euc2ProdToEuc4 (u, (0 : Euc 2)))

/-- Orientation-preserving southern hemisphere stereographic chart on `S²`: negates `u 1` so
`∂₀ × ∂₁ = +outward` agrees with `sphereS2HemispherePlus` across the equator `y 2 = 0`! -/
def sphereS2HemisphereMinusOriented (u : Euc 2) : Euc 3 :=
  sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1])

/-- Globally orientation-consistent stereographic local coordinate `u ∈ Euc 2` for `y ∈ SphereS2`. -/
def sphereLocalCoord4D (y : SphereS2) : Euc 2 :=
  if 0 ≤ y.1 2 then
    WithLp.toLp 2 ![y.1 0 / (1 + y.1 2), y.1 1 / (1 + y.1 2)]
  else
    WithLp.toLp 2 ![y.1 0 / (1 - y.1 2), -(y.1 1 / (1 - y.1 2))]

/-- Globally orientation-consistent local hemisphere parametrization `Euc 2 → Euc 3` adapted to `y : SphereS2`. -/
def sphereLocalParam4D (y : SphereS2) (u : Euc 2) : Euc 3 :=
  if 0 ≤ y.1 2 then sphereS2HemispherePlus u else sphereS2HemisphereMinusOriented u

/-- Local hemisphere core parametrization `Euc 2 → M` of a `CInfFramedSphere` adapted to `y : SphereS2`
(orientation-preserving across the equator!). -/
def sphereLocalCoreMap4D {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) (y : SphereS2) (u : Euc 2) : M :=
  g.extMap (sphereLocalParam4D y u, (0 : Euc 2))

/-- Local 4D framed chart `Euc 4 → M` of a `CInfFramedSphere` adapted to `y : SphereS2`. -/
def sphereLocalFramedMap4D {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) (y : SphereS2) (z : Euc4) : M :=
  g.extMap (sphereLocalParam4D y (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)

/-- Chart-invariant oriented transverse intersection sign in `M` (`+1`, `-1`, or `0`). -/
def manifoldTransverseSign4D {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (α β : Euc 2 → M) (x y : Euc 2) : ℤ :=
  let e := chartAt Euc4 (α x)
  orient.chartSign e (α x) * transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y

/-- Standalone locally flat framed disc embedding output family of control diameter `< ε`. -/
structure FlatFramedDiskFamilyOutput
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → HalfLine) (K : Set M) (ι : Type*)
    (boundary : ι → FramedDiskBoundary M K) (ε : ControlRadius) where
  embedding : ∀ i, FlatFramedDiskEmbedding (boundary i)
  pairwise_disjoint : Pairwise (fun i j =>
    Disjoint (Set.range (embedding i).map) (Set.range (embedding j).map))
  locally_finite : LocallyFinite (fun i => Set.range (embedding i).map)
  small : ∀ i, HasControlDiameter r ε (Set.range (embedding i).map)

/-- Convert any `ControlledDETOutput P ε` into `FlatFramedDiskFamilyOutput`. -/
def FlatFramedDiskFamilyOutput.ofControlledDETOutput
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι : Type*}
    {P : ControlledDETInput r δ K ι} (O : ControlledDETOutput P ε) :
    FlatFramedDiskFamilyOutput r K ι P.boundary ε where
  embedding := O.embedding
  pairwise_disjoint := O.pairwise_disjoint
  locally_finite := O.locally_finite
  small := O.small

/-- Convert `FlatFramedDiskFamilyOutput` back to `ControlledDETOutput P ε` when `P` is present. -/
def FlatFramedDiskFamilyOutput.toControlledDETOutput
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι : Type*}
    {P : ControlledDETInput r δ K ι}
    (O : FlatFramedDiskFamilyOutput r K ι P.boundary ε) :
    ControlledDETOutput P ε where
  embedding := O.embedding
  pairwise_disjoint := O.pairwise_disjoint
  locally_finite := O.locally_finite
  small := O.small

/-- **Faithful Multi-Scale, Immersion-Regular `C^∞` Controlled Disc Embedding Input
(`TwoScaleGenuineSmoothCInfDETInput r δ K ι`)**:
- Geometric scale `δ` bounds `P.discCInf`, `P.dualCInf`, and all transverse charts/pairings;
- Universal two-scale `1`-connectedness `one_connected_all` and `one_connected_compl_all` hold
  for EVERY target radius `ρ` with `δ ≤ chainControlRadius ρ 2 _` (unconditionally proved on
  `M_{5/2}` and `M_{5/2} \ K` from ONE SINGLE proper rescaling `φ`, eliminating the `δ` vs `δ_in`
  scale paradox completely!);
- Includes faithful `C^∞` immersion regularity (`disc_bijective_fderiv`, `disc_dp_open`,
  `disc_finite_dp`) matching Freedman–Quinn §5.8 & BKKPR Ch. 11/15 (already unconditionally proved
  on `M_{5/2}` in `UnconditionalCappedCylinderProduct5D.lean`)! -/
structure TwoScaleGenuineSmoothCInfDETInput
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → HalfLine) (δ : ControlRadius) (K : Set M) (ι : Type) where
  K_closed : Set M
  isClosed_K_closed : IsClosed K_closed
  K_closed_subset : K_closed ⊆ K
  orient : SmoothOrientation4D M
  proper_r : Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact HalfLine)
  continuous_r : Continuous r
  boundary : ι → FramedDiskBoundary M K
  isClosed_K_union_bdy : IsClosed (K ∪ ⋃ i : ι, Set.range (boundary i).map)
  pairwise_disjoint_boundary : Pairwise (fun i j =>
    Disjoint (Set.range (boundary i).map) (Set.range (boundary j).map))
  one_connected_all : ∀ ρ : ControlRadius,
    (∀ t : HalfLine, δ t ≤ chainControlRadius ρ 2 (by omega) t) →
    IsDeltaEtaOneConnected r (chainControlRadius ρ 2 (by omega)) ρ
  /-- Universal two-scale `1`-connectedness on the OPEN interior `int(W⁴) = M \ (K ∪ ⋃ i, boundary i)`. -/
  one_connected_compl_all : ∀ ρ : ControlRadius,
    (∀ t : HalfLine, δ t ≤ chainControlRadius ρ 2 (by omega) t) →
    IsDeltaEtaOneConnected
      (fun x : {y : M // y ∉ K ∪ ⋃ i : ι, Set.range (boundary i).map} => r x.1)
      (chainControlRadius ρ 2 (by omega)) ρ
  discCInf : ∀ i, CInfFramedDisc (boundary i)
  disc_small : ∀ i, HasControlDiameter r δ (Set.range (discCInf i).framing)
  disc_bijective_fderiv : ∀ (i : ι) (p : StandardHandle),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((discCInf i).extMap (handleToEuc4 p)) ∘ (discCInf i).extMap)
        (handleToEuc4 p))
  disc_dp_open : ∀ (i : ι) (x y : ClosedD2), x ≠ y →
    (discCInf i).core x = (discCInf i).core y → (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2
  disc_finite_dp : ∀ i : ι,
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (discCInf i).core p.1 = (discCInf i).core p.2}.Finite
  /-- Proper immersion: distinct discs avoid each other's boundary, and each disc's interior avoids its own boundary. -/
  disc_disjoint_bdy_ne : ∀ i j, i ≠ j →
    Disjoint (Set.range (discCInf i).framing) (Set.range (boundary j).map)
  disc_int_disjoint_bdy : ∀ i,
    Disjoint ((discCInf i).framing '' handleInterior) (Set.range (boundary i).map)
  dualCInf : ι → CInfFramedSphere M K
  dual_small : ∀ i, HasControlDiameter r δ (Set.range (dualCInf i).framing)
  /-- Dual spheres lie strictly in `int(W⁴)` (disjoint from ALL `boundary j`) and are smooth immersions. -/
  dual_disjoint_bdy : ∀ i j, Disjoint (Set.range (dualCInf i).framing) (Set.range (boundary j).map)
  dual_bijective_fderiv : ∀ (i : ι) (x : SphereS2) (v : ClosedD2),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((dualCInf i).framing (x, v)) ∘ sphereLocalFramedMap4D (dualCInf i) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))
  locally_finite : LocallyFinite (fun i =>
    Set.range (discCInf i).framing ∪ Set.range (dualCInf i).framing)
  diag_dual : ∀ i,
    SignedDeltaAlgebraicallyDual r δ (K ∪ ⋃ l : ι, Set.range (boundary l).map)
      (discCInf i).core (dualCInf i).core
  off_diag_trivial : ∀ i j, i ≠ j →
    SignedDeltaAlgebraicallyTrivial r δ (K ∪ ⋃ l : ι, Set.range (boundary l).map)
      (discCInf i).core (dualCInf j).core
  dual_off_diag_trivial : ∀ i j, i ≠ j →
    SignedDeltaAlgebraicallyTrivial r δ (K ∪ ⋃ l : ι, Set.range (boundary l).map)
      (dualCInf i).core (dualCInf j).core
  dual_self_trivial : ∀ i,
    SignedSelfIntersectionTrivial r δ (K ∪ ⋃ l : ι, Set.range (boundary l).map)
      (dualCInf i).core
  diag_sign_eq : ∀ (i : ι) (p : (diag_dual i).points),
    signToInt ((diag_dual i).sign p) =
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf i))
        (sphereLocalCoreMap4D (dualCInf i) p.1.2) p.1.1.1 (sphereLocalCoord4D p.1.2)
  off_diag_sign_eq : ∀ (i j : ι) (hij : i ≠ j) (p : (off_diag_trivial i j hij).points),
    signToInt ((off_diag_trivial i j hij).sign p) =
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf i))
        (sphereLocalCoreMap4D (dualCInf j) p.1.2) p.1.1.1 (sphereLocalCoord4D p.1.2)
  dual_off_diag_sign_eq : ∀ (i j : ι) (hij : i ≠ j) (p : (dual_off_diag_trivial i j hij).points),
    signToInt ((dual_off_diag_trivial i j hij).sign p) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf i) p.1.1)
        (sphereLocalCoreMap4D (dualCInf j) p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)
  dual_self_sign_eq : ∀ (i : ι) (p : {q : SphereS2 × SphereS2 |
      q.1 ≠ q.2 ∧ (dualCInf i).core q.1 = (dualCInf i).core q.2}),
    signToInt ((dual_self_trivial i).sign p) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf i) p.1.1)
        (sphereLocalCoreMap4D (dualCInf i) p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)
  diag_charts : ∀ (i : ι) (p : (diag_dual i).points),
    SmoothTransverseChart r δ (K ∪ ⋃ l : ι, Set.range (boundary l).map)
      (Set.range (discCInf i).core) (Set.range (dualCInf i).core) ((discCInf i).core p.1.1)
  off_diag_charts : ∀ (i j : ι) (hij : i ≠ j) (p : (off_diag_trivial i j hij).points),
    SmoothTransverseChart r δ (K ∪ ⋃ l : ι, Set.range (boundary l).map)
      (Set.range (discCInf i).core) (Set.range (dualCInf j).core) ((discCInf i).core p.1.1)
  dual_off_diag_charts : ∀ (i j : ι) (hij : i ≠ j) (p : (dual_off_diag_trivial i j hij).points),
    SmoothTransverseChart r δ (K ∪ ⋃ l : ι, Set.range (boundary l).map)
      (Set.range (dualCInf i).core) (Set.range (dualCInf j).core) ((dualCInf i).core p.1.1)
  dual_self_charts : ∀ (i : ι) (p : {q : SphereS2 × SphereS2 |
      q.1 ≠ q.2 ∧ (dualCInf i).core q.1 = (dualCInf i).core q.2}),
    SmoothTransverseChart r δ (K ∪ ⋃ l : ι, Set.range (boundary l).map)
      (Set.range (dualCInf i).core) (Set.range (dualCInf i).core) ((dualCInf i).core p.1.1)

/-- Instantiate `P.one_connected_compl_all` at any target `ρ` with `δ ≤ chainControlRadius ρ 2 _`
and any loop-scale `δ_loop ≤ chainControlRadius ρ 2 _`. -/
lemma TwoScaleGenuineSmoothCInfDETInput.one_connected_compl_at
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ K ι)
    {δ_loop ρ : ControlRadius}
    (hδρ : ∀ t : HalfLine, δ t ≤ chainControlRadius ρ 2 (by omega) t)
    (hloop : ∀ t : HalfLine, δ_loop t ≤ chainControlRadius ρ 2 (by omega) t) :
    IsDeltaEtaOneConnected
      (fun x : {y : M // y ∉ K ∪ ⋃ i : ι, Set.range (P.boundary i).map} => r x.1) δ_loop ρ :=
  isDeltaEtaOneConnected_mono (P.one_connected_compl_all ρ hδρ) hloop (fun _ => le_rfl)

/-- **THE FAITHFUL MULTI-SCALE `C^∞` CONTROLLED DISC EMBEDDING THEOREM STATEMENT**:
For every target radius `ε : ControlRadius`, there exists a geometric input scale `δ : ControlRadius`
such that EVERY `P : TwoScaleGenuineSmoothCInfDETInput r δ K ι` produces a locally finite, pairwise
disjoint family of `< ε`-controlled locally flat framed disc embeddings `FlatFramedDiskFamilyOutput`. -/
def TwoScaleGenuineSmoothCInfDETStatement : Prop :=
  ∀ (ε : ControlRadius), ∃ (δ : ControlRadius),
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      (r : M → HalfLine) (K : Set M) (ι : Type)
      (P : TwoScaleGenuineSmoothCInfDETInput r δ K ι),
      Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε)

end TwoScaleDETInterface

/-! ## Part 4 — Concrete Infinite-Puncture Universal Multi-Scale Non-Vacuity Witness on `ℝ⁴` -/

section NonVacuityTwoScaleInterface

private def infPunctureSeq4D (n : ℕ) : Euc4 :=
  WithLp.toLp 2 ![2 * (n : ℝ), 0, 0, 0]

private lemma locallyFinite_infPunctureSeq4D :
    LocallyFinite (fun n : ℕ => ({infPunctureSeq4D n} : Set Euc4)) := by
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
  have hsub : {n : ℕ | (({infPunctureSeq4D n} : Set Euc4) ∩ Metric.ball x 1).Nonempty} ⊆
      Set.Iic (Nat.ceil (‖x‖ + 1)) := by
    rintro n ⟨y, hy1, hy2⟩
    have hy : y = infPunctureSeq4D n := Set.mem_singleton_iff.mp hy1
    rw [hy, Metric.mem_ball] at hy2
    have hnorm : ‖infPunctureSeq4D n‖ ≤ ‖x‖ + 1 := by
      have htri := dist_triangle (infPunctureSeq4D n) x 0
      rw [dist_zero_right, dist_zero_right] at htri
      linarith
    have h2n : 2 * (n : ℝ) ≤ ‖infPunctureSeq4D n‖ := by
      have hcoord : |infPunctureSeq4D n 0| ≤ ‖infPunctureSeq4D n‖ :=
        PiLp.norm_apply_le (infPunctureSeq4D n) (0 : Fin 4)
      have h0 : infPunctureSeq4D n 0 = 2 * (n : ℝ) := rfl
      rw [h0, abs_of_nonneg (by positivity)] at hcoord
      exact hcoord
    have hn_le : (n : ℝ) ≤ ‖x‖ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact Nat.le_ceil _ |>.trans' (Nat.cast_le.mp (hn_le.trans (Nat.le_ceil _)))
  exact (Set.finite_Iic _).subset hsub

/-- **Concrete Non-Vacuity Witness**: On `ℝ⁴` punctured at the infinite locally finite lattice
`p n = (2 * n, 0, 0, 0)`, `isDeltaEtaOneConnected_euc4_chain` + `PunctureOneConnected4D`
unconditionally proves universal two-scale `IsDeltaEtaOneConnected (chainControlRadius ρ 2 _) ρ`
for **EVERY** `ρ : ControlRadius` simultaneously! -/
theorem nonvacuity_twoScale_infinite_punctures_euc4 :
    ∀ ρ : ControlRadius,
      IsDeltaEtaOneConnected
        (fun x : ((Set.range infPunctureSeq4D)ᶜ : Set Euc4) => euc4Control x.1)
        (chainControlRadius ρ 2 (by omega)) ρ := fun ρ =>
  isDeltaEtaOneConnected_compl_locallyFinite_points_4d
    continuous_euc4Control (isDeltaEtaOneConnected_euc4_chain ρ)
    infPunctureSeq4D locallyFinite_infPunctureSeq4D

end NonVacuityTwoScaleInterface

end Poincare4DModern.Core
