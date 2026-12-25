import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundedSpreadCobordism5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Bounded-spread Step 1A layers

Smooth height barriers give uniform control for Morse edits at a fixed critical level.
The compatibility map transports the pure 2/3 cobordism and its framings to the radius-floor
indexing. Reindexing changes each grade by at most one.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Function Filter Metric
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff Topology

section HeightBarrier

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc 5) M]
  [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]

omit [T2Space M] in
private lemma lieDeriv_zero_of_eventually_const
    {f : M → ℝ} {x : M} {c : ℝ} (h : f =ᶠ[𝓝 x] fun _ => c) (Y : SmoothVectorField 5 M) :
    Y.lieDeriv f x = 0 := by
  unfold SmoothVectorField.lieDeriv mfderivReal
  rw [h.mfderiv_eq, mfderiv_const]
  simp

/-- A compact shell around an isolated critical point gives a smooth height barrier. The
bound applies to any nondecreasing field that agrees with `X` on the shell. -/
theorem exists_height_barrier_near_critical_5d
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ F)
    (X : SmoothVectorField 5 M) {p : M} {W : Set M} (hW : IsOpen W) (hp : p ∈ W)
    (hpos : ∀ x ∈ W, x ≠ p → 0 < X.lieDeriv F x) :
    ∃ (g : M → ℝ) (ε : ℝ) (V K_shell : Set M), 0 < ε ∧ p ∈ V ∧ IsOpen V ∧ V ⊆ W ∧
      IsCompact K_shell ∧ K_shell ⊆ W ∧ Disjoint V K_shell ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x ∉ W, g x = 0) ∧
      (∀ x ∈ V, g x = ε ∧ |F x - F p| < ε) ∧
      ∀ (Y : SmoothVectorField 5 M), (∀ x, 0 ≤ Y.lieDeriv F x) →
        (∀ x ∈ K_shell, Y.toFun x = X.toFun x) → ∀ x, |Y.lieDeriv g x| ≤ Y.lieDeriv F x := by
  obtain ⟨η, V₀, K, hV₀, hpV₀, hV₀K, hK, hKW, hη, _, hη₁, hη₀⟩ :=
    exists_smooth_bump_on_compact_in_open (n := 5) (K := {p}) isCompact_singleton hW
      (Set.singleton_subset_iff.mpr hp)
  have hp₀ : p ∈ V₀ := hpV₀ (Set.mem_singleton p)
  let shell := K \ V₀
  have hshell : IsCompact shell := hK.diff hV₀
  let ratio : M → ℝ := fun x => |X.lieDeriv η x| / X.lieDeriv F x
  have hpositive (x : M) (hx : x ∈ shell) : 0 < X.lieDeriv F x :=
    hpos x (hKW hx.1) (fun h => hx.2 (h.symm ▸ hp₀))
  have hratio : ContinuousOn ratio shell :=
    ((X.contMDiff_lieDeriv hη).continuous.abs.continuousOn).div
      (X.contMDiff_lieDeriv hF).continuous.continuousOn (fun x hx => (hpositive x hx).ne')
  obtain ⟨B, hB, hbound⟩ : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ shell, ratio x ≤ B := by
    by_cases h : shell.Nonempty
    · obtain ⟨z, hz, hzmax⟩ := hshell.exists_isMaxOn h hratio
      exact ⟨max 1 (ratio z), zero_lt_one.trans_le (le_max_left _ _),
        fun _ hx => (hzmax hx).trans (le_max_right _ _)⟩
    · exact ⟨1, zero_lt_one, fun x hx => (h ⟨x, hx⟩).elim⟩
  let ε := B⁻¹
  have hε : 0 < ε := inv_pos.mpr hB
  let V := V₀ ∩ {x | |F x - F p| < ε}
  have hV : IsOpen V := hV₀.inter (isOpen_lt ((hF.continuous.sub continuous_const).abs) continuous_const)
  let g : M → ℝ := ε • η
  have hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g := by
    change ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ((fun _ : M => ε) * η)
    exact (contMDiff_const (c := ε)).mul hη
  refine ⟨g, ε, V, shell, hε, ⟨hp₀, by simpa using hε⟩, hV,
    fun _ hx => hKW (hV₀K hx.1), hshell, fun _ hx => hKW hx.1,
    Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx.1), hg, ?_, ?_, ?_⟩
  · intro x hx
    change ε * η x = 0
    rw [hη₀ x (fun h => hx (hKW h)), mul_zero]
  · intro x hx
    refine ⟨?_, hx.2⟩
    change ε * η x = ε
    rw [hη₁ x hx.1, mul_one]
  · intro Y hY hEq x
    have hscale : Y.lieDeriv g x = ε * Y.lieDeriv η x := by
      unfold SmoothVectorField.lieDeriv mfderivReal
      rw [show mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g x =
          ε • mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) η x from
        ((((hη x).mdifferentiableAt (by simp)).hasMFDerivAt).const_smul ε).mfderiv]
      rfl
    by_cases hx : x ∈ shell
    · have hb := (div_le_iff₀ (hpositive x hx)).mp (hbound x hx)
      have hj : Y.lieDeriv η x = X.lieDeriv η x := by
        unfold SmoothVectorField.lieDeriv
        rw [hEq x hx]
      have hf : Y.lieDeriv F x = X.lieDeriv F x := by
        unfold SmoothVectorField.lieDeriv
        rw [hEq x hx]
      rw [hscale, hj, hf, abs_mul, abs_of_pos hε]
      change B⁻¹ * |X.lieDeriv η x| ≤ _
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ hB).mpr (by simpa [ratio, mul_comm] using hb)
    · have hz : Y.lieDeriv η x = 0 := by
        by_cases hxV : x ∈ V₀
        · exact lieDeriv_zero_of_eventually_const
            (Filter.Eventually.mono (hV₀.mem_nhds hxV) fun z hz => hη₁ z hz) Y
        · have hxK : x ∉ K := fun h => hx ⟨h, hxV⟩
          exact lieDeriv_zero_of_eventually_const
            (Filter.Eventually.mono (hK.isClosed.isOpen_compl.mem_nhds hxK) fun z hz => hη₀ z hz) Y
      simpa only [hscale, hz, mul_zero, abs_zero] using hY x

omit [T2Space M] in
private theorem exists_field_agreeing_on_disjoint_edits {ι : Type*}
    (X : SmoothVectorField 5 M) (X_local : ι → SmoothVectorField 5 M)
    {W K : ι → Set M} (hW : ∀ i, IsOpen (W i)) (hW_disj : Pairwise (Disjoint on W))
    (hW_lf : LocallyFinite W) (hK_closed : ∀ i, IsClosed (K i)) (hKW : ∀ i, K i ⊆ W i)
    (hlocal_eq : ∀ i x, x ∉ K i → (X_local i).toFun x = X.toFun x) :
    ∃ Y : SmoothVectorField 5 M,
      (∀ i x, x ∈ W i → Y.toFun x = (X_local i).toFun x) ∧
      (∀ x, (∀ i, x ∉ K i) → Y.toFun x = X.toFun x) := by
  classical
  let Yraw (x : M) : TangentSpace (𝓘(ℝ, Euc 5)) x :=
    if h : ∃ i, x ∈ W i then (X_local h.choose).toFun x else X.toFun x
  have hin (i : ι) (x : M) (hx : x ∈ W i) : Yraw x = (X_local i).toFun x := by
    have h : ∃ j, x ∈ W j := ⟨i, hx⟩
    have hi : h.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hW_disj hne) h.choose_spec hx
    simp only [Yraw, dite_eq_left h, hi]
  have hout (x : M) (hx : ∀ i, x ∉ K i) : Yraw x = X.toFun x := by
    by_cases h : ∃ i, x ∈ W i
    · exact (hin _ x h.choose_spec).trans (hlocal_eq _ x (hx _))
    · simp only [Yraw, dite_eq_right h]
  have hK_union := (hW_lf.subset hKW).isClosed_iUnion hK_closed
  refine ⟨⟨Yraw, ?_⟩, hin, hout⟩
  intro e he y hy
  have htransfer (V : Set M) (hV : IsOpen V) (hyV : e.symm y ∈ V)
      (Z : SmoothVectorField 5 M) (hYZ : ∀ x ∈ V, Yraw x = Z.toFun x) :
      ContDiffWithinAt ℝ ∞ (chartVec e Yraw) e.target y := by
    have hpre := e.continuousOn_symm.isOpen_inter_preimage e.open_target hV
    have heq : chartVec e Yraw =ᶠ[𝓝 y] chartVec e Z.toFun := by
      filter_upwards [hpre.mem_nhds ⟨hy, hyV⟩] with z hz
      unfold chartVec
      rw [hYZ _ hz.2]
    exact (((Z.smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq
      heq).contDiffWithinAt
  by_cases h : ∃ i, e.symm y ∈ W i
  · obtain ⟨i, hi⟩ := h
    exact htransfer (W i) (hW i) hi (X_local i) (hin i)
  · have hy' : e.symm y ∈ (⋃ i, K i)ᶜ := by
      intro hk
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hk
      exact h ⟨i, hKW i hi⟩
    exact htransfer _ hK_union.isOpen_compl hy' X (fun x hx =>
      hout x fun i hi => hx (Set.mem_iUnion.mpr ⟨i, hi⟩))

/-- Local gradient edits chosen in sufficiently small neighborhoods patch to a global field
with uniform spread. The local construction can supply any additional Morse model data in `A`. -/
theorem exists_boundedSpread_of_local_edits_5d {ι : Type*} {p : ι → M} {F r : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ F) (X : SmoothVectorField 5 M)
    {v R d : ℝ} (hd : 0 ≤ d) (hlevel : ∀ i, F (p i) = v) (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurveBS X γ a b →
      |r (γ b) - r (γ a)| ≤ R)
    {W : ι → Set M} (hW : ∀ i, IsOpen (W i)) (hp : ∀ i, p i ∈ W i)
    (hW_disj : Pairwise (Disjoint on W)) (hW_lf : LocallyFinite W)
    (hpos : ∀ i x, x ∈ W i → x ≠ p i → 0 < X.lieDeriv F x)
    (hr : ∀ i, ∀ x ∈ W i, ∀ y ∈ W i, |r y - r x| ≤ d)
    {A : ι → SmoothVectorField 5 M → Set M → Prop}
    (hedit : ∀ i V, IsOpen V → p i ∈ V → V ⊆ W i →
      ∃ (Z : SmoothVectorField 5 M) (K : Set M),
        A i Z K ∧ IsClosed K ∧ K ⊆ V ∧ (∀ x, x ∉ K → Z.toFun x = X.toFun x) ∧
          (∀ x, 0 ≤ Z.lieDeriv F x)) :
    ∃ (Y : SmoothVectorField 5 M) (Z : ι → SmoothVectorField 5 M) (K : ι → Set M),
      (∀ i, A i (Z i) (K i)) ∧ (∀ i, IsClosed (K i)) ∧ (∀ i, K i ⊆ W i) ∧
      (∀ i x, x ∈ W i → Y.toFun x = (Z i).toFun x) ∧ (∀ x, 0 ≤ Y.lieDeriv F x) ∧
      (∀ x, (∀ i, x ∉ K i) → Y.toFun x = X.toFun x) ∧
      (∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurveBS Y γ a b →
        |r (γ b) - r (γ a)| ≤ 2 * R + d) := by
  classical
  choose g ε V shell hε hpV hV hVW hshell hsW hVs hg hout hgin hderiv using
    fun i => exists_height_barrier_near_critical_5d hF X (hW i) (hp i) (hpos i)
  choose Z K data hK hKV hZout hZnn using fun i => hedit i (V i) (hV i) (hpV i) (hVW i)
  have hKW : ∀ i, K i ⊆ W i := fun i => (hKV i).trans (hVW i)
  obtain ⟨Y, hYin, hYout⟩ := exists_field_agreeing_on_disjoint_edits X Z hW hW_disj hW_lf hK hKW hZout
  have hYnn (x : M) : 0 ≤ Y.lieDeriv F x := by
    change 0 ≤ mfderivReal 5 F x (Y.toFun x)
    by_cases h : ∃ i, x ∈ K i
    · obtain ⟨i, hi⟩ := h
      rw [hYin i x (hKW i hi)]
      exact hZnn i x
    · rw [hYout x (fun i hi => h ⟨i, hi⟩)]
      exact hnn x
  refine ⟨Y, Z, K, data, hK, hKW, hYin, hYnn, hYout, ?_⟩
  intro a b hab γ hγ
  refine spread_of_height_barriers_5d (v := v) hF hg hε hK ?_ ?_ ?_ (fun i x hx y hy =>
    hr i x (hKW i hx) y (hKW i hy)) hd hYout hspread hab hγ
  · intro i j hij x
    by_cases hi : x ∈ W i
    · exact Or.inr (hout j x fun hj => Set.disjoint_left.mp (hW_disj hij) hi hj)
    · exact Or.inl (hout i x hi)
  · intro i x hx
    simpa only [hlevel i] using hgin i x (hKV i hx)
  · intro i x
    refine hderiv i Y hYnn (fun z hz => hYout z fun j hj => ?_) x
    by_cases h : j = i
    · subst j
      exact Set.disjoint_left.mp (hVs i) (hKV i hj) hz
    · exact Set.disjoint_left.mp (hW_disj h) (hKW j hj) (hsW i hz)

end HeightBarrier

/-- Finiteness of the centers in every radial sublevel gives pairwise disjoint, locally finite
open neighborhoods with arbitrarily small radial diameter. -/
theorem exists_disjoint_radius_neighborhoods
    {X ι : Type*} [MetricSpace X] {p : ι → X} (hp : Injective p) {r : X → ℝ} (hr : Continuous r)
    (hfin : ∀ R : ℝ, {i | r (p i) ≤ R}.Finite)
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hpU : ∀ i, p i ∈ U i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, p i ∈ W i) ∧ (∀ i, W i ⊆ U i) ∧
      Pairwise (Disjoint on W) ∧ LocallyFinite W ∧ (∀ i x, x ∈ W i → |r x - r (p i)| < ε) := by
  have hex (i : ι) : ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (p i) ρ ⊆ U i ∧
      (∀ x ∈ Metric.ball (p i) ρ, |r x - r (p i)| < ε) ∧
      ∀ j, j ≠ i → ρ ≤ dist (p j) (p i) := by
    let bad := p '' ({j | r (p j) ≤ r (p i) + ε} \ {i})
    have hbad : IsClosed bad := (((hfin (r (p i) + ε)).subset Set.sdiff_subset).image p).isClosed
    let E := (U i ∩ {x | |r x - r (p i)| < ε}) \ bad
    have hE : IsOpen E := ((hU i).inter (isOpen_lt (hr.sub continuous_const).abs continuous_const)).sdiff hbad
    have hi : p i ∈ E := ⟨⟨hpU i, by simpa using hε⟩, by
      rintro ⟨j, hj, hEq⟩
      exact hj.2 (Set.mem_singleton_iff.mpr (hp hEq))⟩
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hE _ hi
    refine ⟨ρ, hρ, fun _ hx => (hsub hx).1.1, fun _ hx => (hsub hx).1.2, ?_⟩
    intro j hji
    by_contra! h
    have hj := hsub (Metric.mem_ball.mpr h)
    have hnear : |r (p j) - r (p i)| < ε := hj.1.2
    have hbound : r (p j) ≤ r (p i) + ε := by linarith [(abs_lt.mp hnear).2]
    exact hj.2 ⟨j, ⟨hbound, hji⟩, rfl⟩
  choose ρ hρ hρU hρr hdist using hex
  let W (i : ι) := Metric.ball (p i) (ρ i / 2)
  have hW (i : ι) : IsOpen (W i) := Metric.isOpen_ball
  have hWr (i : ι) (x : X) (hx : x ∈ W i) : |r x - r (p i)| < ε :=
    hρr i x (Metric.ball_subset_ball (half_le_self (hρ i).le) hx)
  refine ⟨W, hW, fun i => Metric.mem_ball_self (half_pos (hρ i)),
    fun i => (Metric.ball_subset_ball (half_le_self (hρ i).le)).trans (hρU i), ?_, ?_, hWr⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    have hi := Metric.mem_ball.mp hxi
    have hj := Metric.mem_ball.mp hxj
    have h₁ := hdist i j hij.symm
    have h₂ := hdist j i hij
    rw [dist_comm (p j) (p i)] at h₁
    have ht := dist_triangle_left (p i) (p j) x
    linarith
  · intro x
    let N := {z | r z < r x + ε}
    have hN : IsOpen N := isOpen_lt hr continuous_const
    refine ⟨N, hN.mem_nhds (by change r x < r x + ε; linarith),
      (hfin (r x + 2 * ε)).subset ?_⟩
    rintro i ⟨z, hz, hzN⟩
    have hb := (abs_lt.mp (hWr i z hz)).1
    change r z < r x + ε at hzN
    change r (p i) ≤ r x + 2 * ε
    linarith


section MorseAdaptation

variable {M : Type} [MetricSpace M] [ChartedSpace (Euc 5) M]
  [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]

-- Reuse the non-wall chart lemmas from the existing Morse adaptation modules.
local macro "morse_model_smooth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `Submission.P4D.Poincare4DModern.Outer.WallTrappedMorseSmaleUnconditional5D
    `Poincare4DModern.Outer.contDiff_morseGradVec_5d))

local macro "morse_chartVec_pushforward" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SmoothMorseLayerAdaptedFlow5D
    `Poincare4DModern.Outer.chartVec_pushforwardChart_gen5d))

/-- Adapt the field to the Morse model on disjoint, locally finite Morse balls. The
neighborhoods are chosen before the edits so that the height barriers remain valid. -/
theorem exists_boundedSpread_adapted_morse_field_5d
    {ι : Type} {p : ι → M} (hp : Injective p) {F r : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ F) (hr : Continuous r)
    (hfin : ∀ L : ℝ, {i | r (p i) ≤ L}.Finite)
    (X : SmoothVectorField 5 M) (k : ℕ) {v R : ℝ}
    (hlevel : ∀ i, F (p i) = v) (hcrit : ∀ i, IsCriticalPt 5 F (p i))
    (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hpos : ∀ x, ¬ IsCriticalPt 5 F x → 0 < X.lieDeriv F x)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurveBS X γ a b →
      |r (γ b) - r (γ a)| ≤ R)
    (φ : ι → OpenPartialHomeomorph M (Euc 5))
    (hsrc : ∀ i, p i ∈ (φ i).source) (hzero : ∀ i, φ i (p i) = 0)
    (hφ : ∀ i, ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (φ i) (φ i).source)
    (hφs : ∀ i, ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (φ i).symm (φ i).target)
    (hquad : ∀ i, ∀ y ∈ (φ i).target, F ((φ i).symm y) = v + morseQuad k 5 y) :
    ∃ (Y : SmoothVectorField 5 M) (ρ : ι → ℝ),
      (∀ i, 0 < ρ i) ∧ (∀ i, Metric.closedBall (0 : Euc 5) (ρ i) ⊆ (φ i).target) ∧
      Pairwise (Disjoint on (fun i => (φ i).symm '' Metric.closedBall (0 : Euc 5) (ρ i))) ∧
      LocallyFinite (fun i => (φ i).symm '' Metric.closedBall (0 : Euc 5) (ρ i)) ∧
      (∀ i, ∀ y ∈ Metric.closedBall (0 : Euc 5) (ρ i / 2),
        chartVec (φ i) Y.toFun y = morseGradVec k 5 y) ∧
      (∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurveBS Y γ a b →
        |r (γ b) - r (γ a)| ≤ 2 * R + 1 / 4) ∧
      (∀ x, 0 ≤ Y.lieDeriv F x) ∧ (∀ x, 0 < Y.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x) ∧
      (∀ x, (∀ i, x ∉ (φ i).symm '' Metric.closedBall (0 : Euc 5) (ρ i)) →
        Y.toFun x = X.toFun x) := by
  classical
  obtain ⟨W, hW, hpW, hWsrc, hdisj, hlf, hWr⟩ := exists_disjoint_radius_neighborhoods hp hr hfin
    (fun i => (φ i).open_source) hsrc (ε := 1 / 8) (by norm_num)
  have hdiam (i : ι) (x : M) (hx : x ∈ W i) (y : M) (hy : y ∈ W i) :
      |r y - r x| ≤ 1 / 4 := by
    have hx' := hWr i x hx
    rw [abs_sub_comm] at hx'
    linarith [abs_sub_le (r y) (r (p i)) (r x), hWr i y hy]
  have hmodel (i : ι) {y : Euc 5} (hy : y ∈ (φ i).target) :
      fderiv ℝ (F ∘ (φ i).symm) y (morseGradVec k 5 y) = 2 * ‖y‖ ^ 2 := by
    have he : F ∘ (φ i).symm =ᶠ[𝓝 y] fun z => v + morseQuad k 5 z := by
      filter_upwards [(φ i).open_target.mem_nhds hy] with z hz
      exact hquad i z hz
    have hq : DifferentiableAt ℝ (morseQuad k 5) y := by
      rw [funext (morseQuad_eq_pos_sub_neg k 5)]
      exact ((hasFDerivAt_posNormSq k 5 y).sub (hasFDerivAt_negNormSq k 5 y)).differentiableAt
    rw [he.fderiv_eq, (hq.hasFDerivAt.const_add v).fderiv, fderiv_morseQuad_morseGradVec]
  have hposW (i : ι) (x : M) (hx : x ∈ W i) (hxp : x ≠ p i) : 0 < X.lieDeriv F x := by
    apply hpos
    intro hc
    have hxsrc := hWsrc i hx
    have ha := mem_maximalAtlas_of_contMDiffOn (φ i) (hφ i) (hφs i)
    have hfd := (isCriticalPt_iff_chart ha hxsrc ((hF x).of_le (by simp))).mp hc
    have hm := hmodel i ((φ i).map_source hxsrc)
    have hφx : φ i x = 0 := by
      rw [hfd] at hm
      simp only [_root_.zero_apply] at hm
      exact norm_eq_zero.mp (by nlinarith)
    exact hxp ((φ i).injOn hxsrc (hsrc i) (hφx.trans (hzero i).symm))
  let A (i : ι) (Z : SmoothVectorField 5 M) (K : Set M) : Prop :=
    (∀ x, ¬ IsCriticalPt 5 F x → 0 < Z.lieDeriv F x) ∧
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall (0 : Euc 5) ρ ⊆ (φ i).target ∧
      K = (φ i).symm '' Metric.closedBall (0 : Euc 5) ρ ∧
      ∀ y ∈ Metric.closedBall (0 : Euc 5) (ρ / 2), chartVec (φ i) Z.toFun y = morseGradVec k 5 y
  have hedit (i : ι) (V : Set M) (hV : IsOpen V) (hpV : p i ∈ V) (hVW : V ⊆ W i) :
      ∃ (Z : SmoothVectorField 5 M) (K : Set M),
        A i Z K ∧ IsClosed K ∧ K ⊆ V ∧ (∀ x, x ∉ K → Z.toFun x = X.toFun x) ∧
        (∀ x, 0 ≤ Z.lieDeriv F x) := by
    let e := φ i
    have he0 : (0 : Euc 5) ∈ e.target := (hzero i) ▸ e.map_source (hsrc i)
    have hep : e.symm 0 = p i := by rw [← hzero i]; exact e.left_inv (hsrc i)
    have hE : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hV
    obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp hE 0 ⟨he0, by simpa [hep] using hpV⟩
    let ρ := d / 2
    have hρ : 0 < ρ := half_pos hd
    have hb : Metric.closedBall (0 : Euc 5) ρ ⊆ e.target ∩ e.symm ⁻¹' V :=
      (Metric.closedBall_subset_ball (half_lt_self hd)).trans hsub
    let bump := chartBump e (hφ i) 0 (half_pos hρ) (half_lt_self hρ) (hb.trans Set.inter_subset_left)
    let K := e.symm '' Metric.closedBall (0 : Euc 5) ρ
    let χ := bump.1
    have hK : IsClosed K := bump.2.2.2.2.2.1.isClosed
    have hKsrc : K ⊆ e.source := bump.2.2.2.2.2.2
    have hKV : K ⊆ V := by rintro _ ⟨y, hy, rfl⟩; exact (hb hy).2
    let X_morse := SmoothVectorField.pushforwardChart e (hφ i) (hφs i) (morseGradVec k 5)
      (morse_model_smooth k)
      χ bump.2.1 K hK hKsrc bump.2.2.2.2.1
    let Z := (X.smul (fun x => 1 - χ x) (contMDiff_const.sub bump.2.1)).add X_morse
    have hout (x : M) (hx : x ∉ K) : Z.toFun x = X.toFun x := by
      have hχ : χ x = 0 := bump.2.2.2.2.1 x hx
      change (1 - χ x) • X.toFun x + X_morse.toFun x = X.toFun x
      have hm : X_morse.toFun x = 0 := by
        dsimp only [X_morse, SmoothVectorField.pushforwardChart]
        split <;> simp [hχ]
      rw [hm, hχ, sub_zero, one_smul, add_zero]
    have hLie (x : M) (hx : x ∈ K) : Z.lieDeriv F x =
        (1 - χ x) * X.lieDeriv F x + χ x * (2 * ‖e x‖ ^ 2) := by
      rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul]
      rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hF (hKsrc hx),
        hmodel i (e.map_source (hKsrc hx))]
    have hZpos (x : M) (hxnc : ¬ IsCriticalPt 5 F x) : 0 < Z.lieDeriv F x := by
      by_cases hx : x ∈ K
      · have hc : e x ≠ 0 := fun h => hxnc ((e.injOn (hKsrc hx) (hsrc i) (h.trans (hzero i).symm)).symm ▸ hcrit i)
        have hm : 0 < 2 * ‖e x‖ ^ 2 := by have := norm_pos_iff.mpr hc; positivity
        have hbχ := bump.2.2.1 x
        rw [hLie x hx]
        rcases (show 0 ≤ χ x from hbχ.1).eq_or_lt with he | hlt
        · simpa [← he] using hpos x hxnc
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hbχ.2) (hnn _)) (mul_pos hlt hm)
      · change 0 < mfderivReal 5 F x (Z.toFun x)
        rw [hout x hx]
        exact hpos x hxnc
    have hZnn (x : M) : 0 ≤ Z.lieDeriv F x := by
      by_cases hc : IsCriticalPt 5 F x
      · change 0 ≤ mfderivReal 5 F x (Z.toFun x)
        rw [(mfderivReal_eq_zero_iff 5 F x).mpr hc, _root_.zero_apply]
      · exact (hZpos x hc).le
    refine ⟨Z, K, ⟨hZpos, ρ, hρ, hb.trans Set.inter_subset_left, rfl, ?_⟩, hK, hKV, hout, hZnn⟩
    intro y hy
    have hyb : y ∈ Metric.closedBall (0 : Euc 5) ρ :=
      Metric.closedBall_subset_closedBall (half_le_self hρ.le) hy
    have hχ : χ (e.symm y) = 1 := bump.2.2.2.1 _ ⟨y, hy, rfl⟩
    have hdv : Z.toFun (e.symm y) = X_morse.toFun (e.symm y) := by
      change (1 - χ (e.symm y)) • X.toFun (e.symm y) + X_morse.toFun (e.symm y) = _
      rw [hχ, sub_self, zero_smul, zero_add]
    change chartVec e Z.toFun y = _
    have hh : chartVec e Z.toFun y = chartVec e X_morse.toFun y := by unfold chartVec; rw [hdv]
    rw [hh]
    change chartVec e (SmoothVectorField.pushforwardChart e (hφ i) (hφs i) _ _ χ _ K _ _ _).toFun y = _
    rw [morse_chartVec_pushforward _ _ _ _ _ _ _ _ _ _ _ (hb hyb).1, hχ, one_smul]
  obtain ⟨Y, Z, K, hA, hclosed, hKW, hYon, hYnn, hYout, hYspread⟩ :=
    exists_boundedSpread_of_local_edits_5d hF X (by norm_num : (0 : ℝ) ≤ 1 / 4) hlevel hnn hspread
      hW hpW hdisj hlf hposW hdiam hedit
  have hZpos : ∀ i x, ¬ IsCriticalPt 5 F x → 0 < (Z i).lieDeriv F x := fun i => (hA i).1
  choose ρ hρ hb hK hYmod using fun i => (hA i).2
  have hballW (i : ι) : (φ i).symm '' Metric.closedBall (0 : Euc 5) (ρ i) ⊆ W i := hK i ▸ hKW i
  refine ⟨Y, ρ, hρ, hb, fun i j hij => (hdisj hij).mono (hballW i) (hballW j), hlf.subset hballW,
    ?_, hYspread, hYnn, ?_, ?_⟩
  · intro i y hy
    have hy' := Metric.closedBall_subset_closedBall (half_le_self (hρ i).le) hy
    have hmem : (φ i).symm y ∈ W i := hballW i ⟨y, hy', rfl⟩
    unfold chartVec
    rw [hYon i _ hmem]
    exact hYmod i y hy
  · intro x
    refine ⟨not_isCriticalPt_of_lieDeriv_pos, fun hx => ?_⟩
    change 0 < mfderivReal 5 F x (Y.toFun x)
    by_cases h : ∃ i, x ∈ K i
    · obtain ⟨i, hi⟩ := h
      rw [hYon i x (hKW i hi)]
      exact hZpos i x hx
    · rw [hYout x (fun i hi => h ⟨i, hi⟩)]
      exact hpos x hx
  · intro x hx
    apply hYout
    intro i hi
    exact hx i (hK i ▸ hi)

end MorseAdaptation

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Critical points of one index, independently of any grading. -/
private abbrev CriticalIndex (S : BoundedSpreadPure23Data5D hU D eU δ) (k : Fin 6) :=
  {w : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ S.critIdx w = k}

/-- The radius-floor enumeration contains every critical point of index `k` exactly once. -/
def BoundedSpreadPure23Data5D.criticalIndexEquiv
    (S : BoundedSpreadPure23Data5D hU D eU δ) (k : Fin 6) :
    (Σ n : ℕ, Fin (S.slabCount k n)) ≃
      {w : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ S.critIdx w = k} :=
  let grade : CriticalIndex S k → ℕ := fun w => ⌊max 0 (S.r_sm w.1.1)⌋₊
  (Equiv.sigmaCongrRight fun n =>
    ((S.slabCritSet_finite k n).toFinset.equivFin.symm.trans
      { toFun := fun w =>
          let hw := (S.slabCritSet_finite k n).mem_toFinset.mp w.2
          ⟨⟨w.1, hw.1, hw.2.1⟩, hw.2.2⟩
        invFun := fun w => ⟨w.1.1,
          (S.slabCritSet_finite k n).mem_toFinset.mpr ⟨w.1.2.1, w.1.2.2, w.2⟩⟩
        left_inv := fun w => Subtype.ext (rfl : w.1 = w.1)
        right_inv := fun w => Subtype.ext (Subtype.ext (rfl : w.1.1 = w.1.1)) })).trans
    (Equiv.sigmaFiberEquiv grade)

omit [SecondCountableTopology P] in
/-- The bounded-spread input supplies the model-adapted field at either pure critical level. -/
theorem BoundedSpreadPure23Data5D.exists_adapted_morse_field
    (S : BoundedSpreadPure23Data5D hU D eU δ) (k : Fin 6) :
    let I := Σ n : ℕ, Fin (S.slabCount k n)
    let F : CappedInterior U → ℝ := S.F_self ∘ Subtype.val
    let r : CappedInterior U → ℝ := S.r_sm ∘ Subtype.val
    let p : I → CappedInterior U := fun i => (S.criticalIndexEquiv k i).1
    ∃ (Y : SmoothVectorField 5 (CappedInterior U))
      (φ : I → OpenPartialHomeomorph (CappedInterior U) (Euc 5)) (ρ : I → ℝ),
      (∀ i, p i ∈ (φ i).source ∧ φ i (p i) = 0) ∧
      (∀ i, ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (φ i) (φ i).source) ∧
      (∀ i, ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (φ i).symm (φ i).target) ∧
      (∀ i, ∀ y ∈ (φ i).target, F ((φ i).symm y) = (k.1 : ℝ) + morseQuad k.1 5 y) ∧
      (∀ i, 0 < ρ i ∧ Metric.closedBall (0 : Euc 5) (ρ i) ⊆ (φ i).target) ∧
      Pairwise (Disjoint on (fun i => (φ i).symm '' Metric.closedBall (0 : Euc 5) (ρ i))) ∧
      LocallyFinite (fun i => (φ i).symm '' Metric.closedBall (0 : Euc 5) (ρ i)) ∧
      (∀ i, ∀ y ∈ Metric.closedBall (0 : Euc 5) (ρ i / 2),
        chartVec (φ i) Y.toFun y = morseGradVec k.1 5 y) ∧
      (∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U, IsPosCollinearCurveBS Y γ a b →
        |r (γ b) - r (γ a)| ≤ 2 * S.R_spread + 1 / 4) ∧
      (∀ x, 0 ≤ Y.lieDeriv F x) ∧ (∀ x, 0 < Y.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x) ∧
      (∀ x, (∀ i, x ∉ (φ i).symm '' Metric.closedBall (0 : Euc 5) (ρ i)) →
        Y.toFun x = S.X_self.toFun x) := by
  intro I F r p
  have hp : Injective p := Subtype.val_injective.comp (S.criticalIndexEquiv k).injective
  have hc (i : I) : IsCriticalPt 5 F (p i) := (S.criticalIndexEquiv k i).2.1
  have hk (i : I) : S.critIdx (p i) = k := (S.criticalIndexEquiv k i).2.2
  have hv (i : I) : F (p i) = (k.1 : ℝ) := by
    change S.F_self (p i).1 = _
    rw [S.hSameLevel _ (hc i), hk i]
  have hfin (L : ℝ) : {i | r (p i) ≤ L}.Finite :=
    ((S.crit_in_sublevel_finite L).preimage hp.injOn).subset fun i hi => ⟨hc i, hi⟩
  have hmorse (i : I) : ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
      p i ∈ φ.source ∧ φ (p i) = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.target, F (φ.symm y) = (k.1 : ℝ) + morseQuad k.1 5 y := by
    obtain ⟨k', hk', φ, hsrc, hzero, hφ, hφs, hquad⟩ :=
      exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse (p i) (hc i)
    have he := S.critIdx_unique (p i) (hc i) k' hk' φ hsrc hzero
      (hφ.of_le (by simp)) (hφs.of_le (by simp)) hquad
    rw [hk i] at he
    exact ⟨φ, hsrc, hzero, hφ, hφs, fun y hy => by rw [← hv i, ← he]; exact hquad y hy⟩
  choose φ hsrc hzero hφ hφs hquad using hmorse
  obtain ⟨Y, ρ, hρ, hb, hdisj, hlf, hmodel, hspread, hnn, hpos, hout⟩ :=
    exists_boundedSpread_adapted_morse_field_5d hp S.F_self_smooth_int
      (S.r_sm_continuous.comp continuous_subtype_val) hfin S.X_self k.1 hv hc S.X_self_nn
      (fun x => (S.X_self_pos x).mpr) S.X_self_spread φ hsrc hzero hφ hφs hquad
  exact ⟨Y, φ, ρ, fun i => ⟨hsrc i, hzero i⟩, hφ, hφs, hquad, fun i => ⟨hρ i, hb i⟩,
    hdisj, hlf, hmodel, hspread, hnn, hpos, hout⟩

omit [SecondCountableTopology P] in
private lemma criticalIndexEquiv_grade (S : BoundedSpreadPure23Data5D hU D eU δ) (k : Fin 6)
    (i : Σ n : ℕ, Fin (S.slabCount k n)) :
    ⌊max 0 (S.r_sm (S.criticalIndexEquiv k i).1.1)⌋₊ = i.1 :=
  ((S.slabCritSet_finite k i.1).mem_toFinset.mp
    ((S.slabCritSet_finite k i.1).toFinset.equivFin.symm i.2).2).2.2

omit [SecondCountableTopology P] in
private lemma exists_oldSlabBound (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (w : CappedInterior U) : ∃ n : ℕ, S.r_sm w.1 ≤ S.slabCut n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (S.r_sm w.1)
  exact ⟨n, by linarith [(S.slabCut_Ioo n).1]⟩

private def oldGrade (S : WallTrappedSelfIndexedStructure hU D eU δ) (w : CappedInterior U) : ℕ :=
  Nat.find (exists_oldSlabBound S w)

omit [SecondCountableTopology P] in
private lemma oldGrade_spec (S : WallTrappedSelfIndexedStructure hU D eU δ) (w : CappedInterior U) :
    S.r_sm w.1 ≤ S.slabCut (oldGrade S w) ∧ ∀ m < oldGrade S w, S.slabCut m < S.r_sm w.1 :=
  ⟨Nat.find_spec (exists_oldSlabBound S w),
    fun _ hm => lt_of_not_ge (Nat.find_min (exists_oldSlabBound S w) hm)⟩

omit [SecondCountableTopology P] in
private lemma mem_oldSlab_iff (S : WallTrappedSelfIndexedStructure hU D eU δ) (k : Fin 6)
    (n : ℕ) (w : CappedInterior U) :
    w ∈ S.slabCritSet k n ↔
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ S.critIdx w = k ∧ oldGrade S w = n := by
  have hs := oldGrade_spec S w
  cases n with
  | zero =>
    change (_ ∧ _ ∧ S.r_sm w.1 ≤ S.slabCut 0) ↔ _
    constructor
    · rintro ⟨hc, hk, hb⟩
      exact ⟨hc, hk, Nat.eq_zero_of_not_pos fun hm => (hs.2 0 hm).not_ge hb⟩
    · rintro ⟨hc, hk, hg⟩
      exact ⟨hc, hk, hg ▸ hs.1⟩
  | succ n =>
    change (_ ∧ _ ∧ S.slabCut n < S.r_sm w.1 ∧ S.r_sm w.1 ≤ S.slabCut (n + 1)) ↔ _
    constructor
    · rintro ⟨hc, hk, hlo, hhi⟩
      refine ⟨hc, hk, le_antisymm (not_lt.mp fun h => (hs.2 _ h).not_ge hhi) ?_⟩
      by_contra! h
      exact hlo.not_ge (hs.1.trans (S.slabCut_strictMono.monotone (by omega)))
    · rintro ⟨hc, hk, hg⟩
      exact ⟨hc, hk, hs.2 n (by omega), hg ▸ hs.1⟩

private def oldCriticalIndexEquiv (S : WallTrappedSelfIndexedStructure hU D eU δ) (k : Fin 6) :
    (Σ n : ℕ, Fin (S.slabCount k n)) ≃
      {w : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ S.critIdx w = k} :=
  let grade : {w : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ S.critIdx w = k} → ℕ :=
    fun w => oldGrade S w.1
  (Equiv.sigmaCongrRight fun n =>
    ((S.slabCritSet_finite k n).toFinset.equivFin.symm.trans
      { toFun := fun w =>
          let hw := (mem_oldSlab_iff S k n w.1).mp ((S.slabCritSet_finite k n).mem_toFinset.mp w.2)
          ⟨⟨w.1, hw.1, hw.2.1⟩, hw.2.2⟩
        invFun := fun w => ⟨w.1.1,
          (S.slabCritSet_finite k n).mem_toFinset.mpr
            ((mem_oldSlab_iff S k n w.1.1).mpr ⟨w.1.2.1, w.1.2.2, w.2⟩)⟩
        left_inv := fun w => Subtype.ext (rfl : w.1 = w.1)
        right_inv := fun w => Subtype.ext (Subtype.ext (rfl : w.1.1 = w.1.1)) })).trans
    (Equiv.sigmaFiberEquiv grade)

omit [SecondCountableTopology P] in
private lemma oldCriticalIndexEquiv_grade (S : WallTrappedSelfIndexedStructure hU D eU δ) (k : Fin 6)
    (i : Σ n : ℕ, Fin (S.slabCount k n)) :
    oldGrade S (oldCriticalIndexEquiv S k i).1 = i.1 :=
  ((mem_oldSlab_iff S k i.1 _).mp ((S.slabCritSet_finite k i.1).mem_toFinset.mp
    ((S.slabCritSet_finite k i.1).toFinset.equivFin.symm i.2).2)).2.2

omit [SecondCountableTopology P] in
private lemma oldGrade_diff_le_one (S : WallTrappedSelfIndexedStructure hU D eU δ) (w : CappedInterior U) :
    |(oldGrade S w : ℝ) - (⌊max 0 (S.r_sm w.1)⌋₊ : ℝ)| ≤ 1 := by
  let n := oldGrade S w
  let r := max 0 (S.r_sm w.1)
  have hr : 0 ≤ r := le_max_left _ _
  have hlow := Nat.floor_le hr
  have hhigh := Nat.lt_floor_add_one r
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hu : r < (n : ℝ) + 2 := max_lt (by linarith)
    ((oldGrade_spec S w).1.trans_lt ((S.slabCut_Ioo n).2.trans (by linarith)))
  have hl : (n : ℝ) < r + 1 := by
    cases hn : n with
    | zero => simpa [hn] using (show 0 < r + 1 by linarith)
    | succ m =>
      have hm : m < oldGrade S w := by change m < n; omega
      have h := (S.slabCut_Ioo m).1.trans ((oldGrade_spec S w).2 m hm)
      have h' : S.r_sm w.1 ≤ r := le_max_right _ _
      rw [Nat.cast_succ]
      linarith
  change |(n : ℝ) - (⌊r⌋₊ : ℝ)| ≤ 1
  rw [abs_le]
  constructor
  · have h : ⌊r⌋₊ < n + 2 := by exact_mod_cast hlow.trans_lt hu
    have h' : ⌊r⌋₊ ≤ n + 1 := by omega
    have hc : (⌊r⌋₊ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h'
    linarith
  · have h : n < ⌊r⌋₊ + 2 := by
      have h' : (n : ℝ) < (⌊r⌋₊ : ℝ) + 2 := by linarith
      exact_mod_cast h'
    have h' : n ≤ ⌊r⌋₊ + 1 := by omega
    exact sub_le_iff_le_add'.mpr (by exact_mod_cast h')

/-- Transport handle labels and the complement flow domains along index equivalences.
This is the reindexing construction from `BKKPR20_Step2_ParallelBlockPasting5D`. It is kept
private here because the Step 2 import closure defines a conflicting `modelH2EquivModelH3`. -/
private def reindexCobordismForFloorGrading
    {W M₀ M_mid M₁ ι κ ι' κ' : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (eι : ι' ≃ ι) (eκ : κ' ≃ κ) :
    Regular23HandleCobordism5D W M₀ M_mid M₁ ι' κ' :=
  have hU_H2 : (⋃ i' : ι', R.lo.H2 (eι i')) = ⋃ i : ι, R.lo.H2 i := eι.surjective.iUnion_comp _
  have hU_H3 : (⋃ j' : κ', R.hi.H3 (eκ j')) = ⋃ j : κ, R.hi.H3 j := eκ.surjective.iUnion_comp _
  have hdomA :
      ((⋃ i' : ι', (fun q : ModelA2 => (R.lo.attach2 (eι i') q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) =
      ((⋃ i : ι, (fun q : ModelA2 => (R.lo.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) := by
    congr 1; exact eι.surjective.iUnion_comp (fun i => (fun q : ModelA2 => (R.lo.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})
  have hcodB2 :
      ((⋃ i' : ι', R.lo.belt2 (eι i') '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid) =
      ((⋃ i : ι, R.lo.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid) := by
    congr 1; exact eι.surjective.iUnion_comp (fun i => R.lo.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})
  have hdomA3 :
      ((⋃ j' : κ', (fun q : ModelAttach3 => (R.hi.attach3 (eκ j') q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) =
      ((⋃ j : κ, (fun q : ModelAttach3 => (R.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) := by
    congr 1; exact eκ.surjective.iUnion_comp (fun j => (fun q : ModelAttach3 => (R.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})
  have hcodB3 :
      ((⋃ j' : κ', R.hiBelt3 (eκ j') '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) =
      ((⋃ j : κ, R.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) := by
    congr 1; exact eκ.surjective.iUnion_comp (fun j => R.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})
  { C := R.C
    U_bot := R.U_bot
    lo :=
      { collarLo := R.lo.collarLo
        isClosed_collarLo := R.lo.isClosed_collarLo
        collarLoHomeo := R.lo.collarLoHomeo
        H2 := fun i' => R.lo.H2 (eι i')
        isClosed_H2 := fun i' => R.lo.isClosed_H2 (eι i')
        disjoint_H2 := fun _ _ hne => R.lo.disjoint_H2 (eι.injective.ne hne)
        locallyFinite_H2 := R.lo.locallyFinite_H2.comp_injective eι.injective
        h2Chart := fun i' => R.lo.h2Chart (eι i')
        cover_lo := hU_H2.symm ▸ R.lo.cover_lo
        A := fun i' => R.lo.A (eι i')
        isClosed_A := fun i' => R.lo.isClosed_A (eι i')
        disjoint_A := fun _ _ hne => R.lo.disjoint_A (eι.injective.ne hne)
        locallyFinite_A := R.lo.locallyFinite_A.comp_injective eι.injective
        attach2 := fun i' => R.lo.attach2 (eι i')
        h2_attach_eq := fun i' => R.lo.h2_attach_eq (eι i')
        topEmb := R.lo.topEmb
        continuous_topEmb := R.lo.continuous_topEmb
        belt2 := fun i' => R.lo.belt2 (eι i')
        continuous_belt2 := fun i' => R.lo.continuous_belt2 (eι i')
        topEmb_belt2 := fun i' => R.lo.topEmb_belt2 (eι i') }
    hi :=
      { collarHi := R.hi.collarHi
        isClosed_collarHi := R.hi.isClosed_collarHi
        collarHiHomeo := R.hi.collarHiHomeo
        H3 := fun j' => R.hi.H3 (eκ j')
        isClosed_H3 := fun j' => R.hi.isClosed_H3 (eκ j')
        disjoint_H3 := fun _ _ hne => R.hi.disjoint_H3 (eκ.injective.ne hne)
        locallyFinite_H3 := R.hi.locallyFinite_H3.comp_injective eκ.injective
        h3Chart := fun j' => R.hi.h3Chart (eκ j')
        cover_hi := hU_H3.symm ▸ R.hi.cover_hi
        C := fun j' => R.hi.C (eκ j')
        isClosed_C := fun j' => R.hi.isClosed_C (eκ j')
        disjoint_C := fun _ _ hne => R.hi.disjoint_C (eκ.injective.ne hne)
        locallyFinite_C := R.hi.locallyFinite_C.comp_injective eκ.injective
        attach3 := fun j' => R.hi.attach3 (eκ j')
        botEmb := R.hi.botEmb
        continuous_botEmb := R.hi.continuous_botEmb
        botEmb_attach3 := fun j' => R.hi.botEmb_attach3 (eκ j') }
    lo_top_eq := R.lo_top_eq
    hi_bot_eq := R.hi_bot_eq
    loFlow := (Homeomorph.setCongr hdomA).trans (R.loFlow.trans (Homeomorph.setCongr hcodB2).symm)
    loFlow_collar := fun m => R.loFlow_collar ⟨m.1, hdomA ▸ m.2⟩
    loFlow_corner := fun i' q hB hm => R.loFlow_corner (eι i') q hB (hdomA ▸ hm)
    lo_inter_collar_H2 := fun i' => R.lo_inter_collar_H2 (eι i')
    lo_inter_top_collar := fun m₀ t m h => by
      obtain ⟨ht, hm₀, hmEq⟩ := R.lo_inter_top_collar m₀ t m h
      exact ⟨ht, hdomA.symm ▸ hm₀, hmEq⟩
    lo_inter_top_H2 := fun i' => R.lo_inter_top_H2 (eι i')
    hiBelt3 := fun j' => R.hiBelt3 (eκ j')
    continuous_hiBelt3 := fun j' => R.continuous_hiBelt3 (eκ j')
    injective_hiBelt3 := fun j' => R.injective_hiBelt3 (eκ j')
    disjoint_hiBelt3 := fun _ _ hne => R.disjoint_hiBelt3 (eκ.injective.ne hne)
    locallyFinite_hiBelt3 := R.locallyFinite_hiBelt3.comp_injective eκ.injective
    hiBelt3_collar := fun j' => R.hiBelt3_collar (eκ j')
    hiFlow := (Homeomorph.setCongr hdomA3).trans (R.hiFlow.trans (Homeomorph.setCongr hcodB3).symm)
    hiFlow_collar := fun m => R.hiFlow_collar ⟨m.1, hdomA3 ▸ m.2⟩
    hiFlow_corner := fun j' q hB hm => R.hiFlow_corner (eκ j') q hB (hdomA3 ▸ hm)
    hi_inter_collar_H3 := fun j' => R.hi_inter_collar_H3 (eκ j')
    hi_inter_bot_collar := fun m m₁ s h => by
      obtain ⟨hs, hm, hm₁Eq⟩ := R.hi_inter_bot_collar m m₁ s h
      exact ⟨hs, hdomA3.symm ▸ hm, hm₁Eq⟩
    hi_inter_bot_H3 := fun j' => R.hi_inter_bot_H3 (eκ j')
    loTube := fun i' => R.loTube (eι i')
    continuous_loTube := fun i' => R.continuous_loTube (eι i')
    injective_loTube := fun i' => R.injective_loTube (eι i')
    disjoint_loTube := fun _ _ hne => R.disjoint_loTube (eι.injective.ne hne)
    locallyFinite_loTube := R.locallyFinite_loTube.comp_injective eι.injective
    lo_r₀ := fun i' => R.lo_r₀ (eι i')
    lo_r₀_pos := fun i' => R.lo_r₀_pos (eι i')
    loBelt_eq_loTube := fun i' => R.loBelt_eq_loTube (eι i')
    hiTube := fun j' => R.hiTube (eκ j')
    continuous_hiTube := fun j' => R.continuous_hiTube (eκ j')
    injective_hiTube := fun j' => R.injective_hiTube (eκ j')
    disjoint_hiTube := fun _ _ hne => R.disjoint_hiTube (eκ.injective.ne hne)
    locallyFinite_hiTube := R.locallyFinite_hiTube.comp_injective eκ.injective
    hi_r₀ := fun j' => R.hi_r₀ (eκ j')
    hi_r₀_pos := fun j' => R.hi_r₀_pos (eκ j')
    hiAtt_eq_hiTube := fun j' => R.hiAtt_eq_hiTube (eκ j') }

set_option maxHeartbeats 1000000 in
/-- Keep the geometric data of a pure 2/3 cobordism and reindex its handles by radius floor. -/
def BoundedSpreadCobordismPackage5D.ofPure23
    {S : WallTrappedSelfIndexedStructure hU D eU δ}
    (hPure23 : ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
      (S.critIdx w).1 = 2 ∨ (S.critIdx w).1 = 3)
    (hSameLevel : ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
      S.F_self w.1 = ((S.critIdx w).1 : ℝ))
    (pkg : Pure23RegularCobordismPackage5D S) :
    BoundedSpreadCobordismPackage5D (S.toBoundedSpreadPure23 hPure23 hSameLevel) := by
  let S' := S.toBoundedSpreadPure23 hPure23 hSameLevel
  let M := {w : CappedInterior U // S.F_self w.1 = 5 / 2}
  letI : ChartedSpace Euc4 M :=
    regularLevelChartedSpace S.F_self_smooth_int (regular_level_five_halves_5d S)
  letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int (regular_level_five_halves_5d S)).1
  let e (k : Fin 6) : (Σ n : ℕ, Fin (S'.slabCount k n)) ≃ (Σ n : ℕ, Fin (S.slabCount k n)) :=
    (S'.criticalIndexEquiv k).trans (oldCriticalIndexEquiv S k).symm
  have he (k : Fin 6) (i : Σ n : ℕ, Fin (S'.slabCount k n)) :
      |((e k i).1 : ℝ) - (i.1 : ℝ)| ≤ 1 := by
    let w := S'.criticalIndexEquiv k i
    have hw : oldCriticalIndexEquiv S k (e k i) = w := (oldCriticalIndexEquiv S k).apply_symm_apply w
    have hgrade := oldCriticalIndexEquiv_grade S k (e k i)
    rw [hw] at hgrade
    have hf := criticalIndexEquiv_grade S' k i
    change ⌊max 0 (S.r_sm w.1.1)⌋₊ = i.1 at hf
    simpa only [hgrade, hf] using oldGrade_diff_le_one S w.1
  let R := reindexCobordismForFloorGrading pkg.R (e 2) (e 3)
  have hK : (pkg.ctrl.K : ℝ) ≤ ((pkg.ctrl.K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
  let ctrl : Regular23SlabControl5D S.Wctrl R := by
    refine
      { K := pkg.ctrl.K + 1
        bot_eq := pkg.ctrl.bot_eq
        collarLo_ctrl := fun x t => (pkg.ctrl.collarLo_ctrl x t).trans hK
        h2_ctrl := ?_
        collarMid_ctrl := fun m t => (pkg.ctrl.collarMid_ctrl m t).trans hK
        h3_ctrl := ?_
        collarHi_ctrl := fun m s => (pkg.ctrl.collarHi_ctrl m s).trans hK }
    · intro i q
      have h := pkg.ctrl.h2_ctrl (e 2 i) q
      have ht := abs_sub_le ((S.Wctrl.r ((pkg.R.lo.h2Chart (e 2 i)).symm q).1.1).1)
        ((e 2 i).1 : ℝ) (i.1 : ℝ)
      exact ht.trans (by push_cast; linarith [he 2 i])
    · intro j q
      have h := pkg.ctrl.h3_ctrl (e 3 j) q
      have ht := abs_sub_le ((S.Wctrl.r ((pkg.R.hi.h3Chart (e 3 j)).symm q).1.1).1)
        ((e 3 j).1 : ℝ) (j.1 : ℝ)
      exact ht.trans (by push_cast; linarith [he 3 j])
  exact
    { R := R
      ctrl := ctrl
      beltAnn := fun i => pkg.beltAnn (e 2 i)
      attAnn := fun j => pkg.attAnn (e 3 j)
      hloTube_eq := fun i => pkg.hloTube_eq (e 2 i)
      hhiTube_eq := fun j => pkg.hhiTube_eq (e 3 j)
      hS_inj := fun i => pkg.hS_inj (e 2 i)
      hT_inj := fun j => pkg.hT_inj (e 3 j)
      hS_open := fun i => pkg.hS_open (e 2 i)
      hS_bij := fun i => pkg.hS_bij (e 2 i)
      hT_bij := fun j => pkg.hT_bij (e 3 j)
      hmid_emb := pkg.hmid_emb
      bot_eq := bot_eq_of_pure23_regularCobordismPackage_5d pkg }

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.BoundedSpreadPure23Data5D.criticalIndexEquiv
#print axioms Poincare4DModern.Outer.BoundedSpreadCobordismPackage5D.ofPure23
#print axioms Poincare4DModern.Outer.exists_height_barrier_near_critical_5d
#print axioms Poincare4DModern.Outer.exists_boundedSpread_of_local_edits_5d
#print axioms Poincare4DModern.Outer.exists_disjoint_radius_neighborhoods
#print axioms Poincare4DModern.Outer.exists_boundedSpread_adapted_morse_field_5d
#print axioms Poincare4DModern.Outer.BoundedSpreadPure23Data5D.exists_adapted_morse_field
