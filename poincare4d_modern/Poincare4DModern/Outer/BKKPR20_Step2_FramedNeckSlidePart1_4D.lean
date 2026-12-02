import Poincare4DModern.Outer.BKKPR20_Step2_AnnularSlidesCore
import Poincare4DModern.Outer.BKKPR20_Step2_CobordismSlide5D
import Poincare4DModern.DiffTop.GuidingArcChart4D
import Poincare4DModern.Outer.BKKPR20_Step12_HandleTradingAndSlides5D
import Poincare4DModern.Outer.BKKPR20_Step3_AnnularTubingAndNullhomotopy5D

/-!
# BKKPR Ch. 20 Step 2C — Smooth 4D Framed Handle-Slide Diffeotopy (`BKKPR20_Step2_FramedNeckSlide4D`)

Constructs a single elementary smooth framed handle slide of an active handle `a` over a passive
handle `b` (`a ≠ b`, sign `pos : Bool`) inside ANY open window `U ⊆ M_mid`, by composing two
explicit `C^∞` compactly supported Euclidean `ℝ⁴` ambient diffeotopies:

1. **Part 1 — Explicit `C^∞` Compactly Supported Euclidean Diffeotopies (`SmoothAmbientIsotopy4D`)**:
   - `SmoothAmbientIsotopy4D U`: extends `AmbientIsotopy 4 U` with `ContDiff ℝ ∞ (homeo 1)` and
     `∀ x, Function.Bijective (fderiv ℝ (homeo 1) x)`.
   - `SmoothAmbientIsotopy4D.comp` & `SmoothAmbientIsotopy4D.iter` (time-concatenation preserving `C^∞`
     at `t = 1` and compact support inside `U`).
   - `smoothIsotopyOfHalfContraction4D`: lifts ANY `C^∞` compactly supported shift `V : Euc4 → Euc4`
     with `‖fderiv ℝ V x‖ ≤ 1/2` to a `SmoothAmbientIsotopy4D U` (`homeo 1 x = x + V x`).
   - `smoothAxisPush4D`: rigid flat-disc push along the `x₃`-axis in `ℝ⁴`.
   - `smoothSO4Flip4D`: exact closed-form `SO(4)` `(x₀, x₂)`-rotation by `π` flipping `(x₀, x₁)`
     orientation inside `‖x‖ ≤ r/2` while fixing `‖x‖ ≥ r`.
   - `smoothBeltExpand4D`: radial `C^∞` inflation centered at `p_c' = (0, 0, 47/32)` in `B_belt ≃ ℝ³ × ℝ`
     carrying the exact lower spherical cap of `sphere p_c' (1/64)` onto `{‖X‖ = 3/2, θ₂ ≤ 7/8, α = 0}`
     while fixing `{‖X‖ ≥ 97/64 ∨ |α| ≥ π/4}`!

2. **Part 2 — Local Straightening & Single Smooth Framed Handle Slide on `RegularUpper3Half5D`**:
   - Uses `GuidingArcChart4D.exists_smoothChart4D_joining_points_avoiding_2d_trace_4d`,
     `shrinkUpperHalf_5d`, `beltChartUpperHalfPeeled`, `extendIsotopyOfOpenEmbedding`,
     `exists_local_transverse_persistence_6d`, and `slideUpperHalf_5d`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ## Part 1 — Explicit `C^∞` Compactly Supported Euclidean Diffeotopies (`SmoothAmbientIsotopy4D`) -/

section Part1SmoothEuclideanDiffeotopies

/-- An `AmbientIsotopy 4 U` whose time-1 map `homeo 1` is a `C^∞` diffeomorphism of `Euc4`
(smooth everywhere with bijective Fréchet derivative everywhere). -/
structure SmoothAmbientIsotopy4D (U : Set Euc4) where
  toAmbient : AmbientIsotopy 4 U
  contDiff_one : ContDiff ℝ ∞ (toAmbient.homeo 1)
  bijective_fderiv_one : ∀ x : Euc4, Function.Bijective (fderiv ℝ (toAmbient.homeo 1) x)

/-- Identity `SmoothAmbientIsotopy4D U`. -/
def SmoothAmbientIsotopy4D.refl (U : Set Euc4) : SmoothAmbientIsotopy4D U where
  toAmbient := AmbientIsotopy.refl U
  contDiff_one := contDiff_id
  bijective_fderiv_one := fun x => by
    change Function.Bijective (fderiv ℝ (id : Euc4 → Euc4) x)
    rw [fderiv_id]; exact Function.bijective_id

/-- Time-concatenation of two `SmoothAmbientIsotopy4D U`s: at `t = 1`, `homeo 1 = B.homeo 1 ∘ A.homeo 1`! -/
def SmoothAmbientIsotopy4D.comp {U : Set Euc4}
    (A B : SmoothAmbientIsotopy4D U) : SmoothAmbientIsotopy4D U := by
  let h : ℝ → (Euc4 ≃ₜ Euc4) := fun t =>
    if t ≤ 1 / 2 then A.toAmbient.homeo (2 * t)
    else (A.toAmbient.homeo 1).trans (B.toAmbient.homeo (2 * t - 1))
  have h0 : h 0 = Homeomorph.refl Euc4 := by
    dsimp only [h]; rw [if_pos (by norm_num)]; simp [A.toAmbient.homeo_zero]
  have h1 : ∀ x, h 1 x = B.toAmbient.homeo 1 (A.toAmbient.homeo 1 x) := fun x => by
    dsimp only [h]; rw [if_neg (show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num)]
    have h2 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [Homeomorph.trans_apply, h2]
  have hcont_fwd : Continuous (fun p : ℝ × Euc4 => h p.1 p.2) := by
    let S1 : Set (ℝ × Euc4) := {p | p.1 ≤ 1 / 2}
    let S2 : Set (ℝ × Euc4) := {p | 1 / 2 ≤ p.1}
    have hcl1 : IsClosed S1 := isClosed_le continuous_fst continuous_const
    have hcl2 : IsClosed S2 := isClosed_le continuous_const continuous_fst
    have hcov : S1 ∪ S2 = Set.univ := by ext p; simp [S1, S2]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
    · exact (A.toAmbient.continuous_apply.comp
        ((continuous_const.mul continuous_fst).prodMk continuous_snd)).continuousOn.congr fun p hp => by
          change p.1 ≤ 1 / 2 at hp; dsimp only [h]; rw [if_pos hp]; rfl
    · have h2 : Continuous (fun p : ℝ × Euc4 =>
          B.toAmbient.homeo (2 * p.1 - 1) (A.toAmbient.homeo 1 p.2)) :=
        B.toAmbient.continuous_apply.comp
          (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
            ((A.toAmbient.homeo 1).continuous.comp continuous_snd))
      refine h2.continuousOn.congr fun p hp => ?_
      change 1 / 2 ≤ p.1 at hp; dsimp only [h]
      split_ifs with hle
      · have heq : p.1 = 1 / 2 := le_antisymm hle hp
        rw [heq]; norm_num [B.toAmbient.homeo_zero]
      · rfl
  have hcont_bwd : Continuous (fun p : ℝ × Euc4 => (h p.1).symm p.2) := by
    let S1 : Set (ℝ × Euc4) := {p | p.1 ≤ 1 / 2}
    let S2 : Set (ℝ × Euc4) := {p | 1 / 2 ≤ p.1}
    have hcl1 : IsClosed S1 := isClosed_le continuous_fst continuous_const
    have hcl2 : IsClosed S2 := isClosed_le continuous_const continuous_fst
    have hcov : S1 ∪ S2 = Set.univ := by ext p; simp [S1, S2]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
    · exact (A.toAmbient.continuous_symm_apply.comp
        ((continuous_const.mul continuous_fst).prodMk continuous_snd)).continuousOn.congr fun p hp => by
          change p.1 ≤ 1 / 2 at hp; dsimp only [h]; rw [if_pos hp]; rfl
    · have h2 : Continuous (fun p : ℝ × Euc4 =>
          (A.toAmbient.homeo 1).symm ((B.toAmbient.homeo (2 * p.1 - 1)).symm p.2)) :=
        (A.toAmbient.homeo 1).symm.continuous.comp
          (B.toAmbient.continuous_symm_apply.comp
            (((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd))
      refine h2.continuousOn.congr fun p hp => ?_
      change 1 / 2 ≤ p.1 at hp; dsimp only [h]
      split_ifs with hle
      · have heq : p.1 = 1 / 2 := le_antisymm hle hp
        rw [heq]; norm_num [B.toAmbient.homeo_zero]
      · rfl
  have hsupp : ∃ K : Set Euc4, K ⊆ U ∧ IsCompact K ∧ ∀ t x, x ∉ K → h t x = x := by
    obtain ⟨KA, hKA_sub, hKA_comp, hKA_fix⟩ := A.toAmbient.exists_compact_support
    obtain ⟨KB, hKB_sub, hKB_comp, hKB_fix⟩ := B.toAmbient.exists_compact_support
    refine ⟨KA ∪ KB, Set.union_subset hKA_sub hKB_sub, hKA_comp.union hKB_comp, fun t x hx => ?_⟩
    have hxA : x ∉ KA := fun h' => hx (Or.inl h')
    have hxB : x ∉ KB := fun h' => hx (Or.inr h')
    dsimp only [h]; split_ifs
    · exact hKA_fix _ x hxA
    · simp only [Homeomorph.trans_apply, hKA_fix 1 x hxA, hKB_fix _ x hxB]
  let amb : AmbientIsotopy 4 U :=
    { homeo := h
      homeo_zero := h0
      continuous_apply := hcont_fwd
      continuous_symm_apply := hcont_bwd
      exists_compact_support := hsupp }
  have hfun1 : (amb.homeo 1 : Euc4 → Euc4) = (B.toAmbient.homeo 1) ∘ (A.toAmbient.homeo 1) :=
    funext h1
  refine
    { toAmbient := amb
      contDiff_one := by rw [hfun1]; exact B.contDiff_one.comp A.contDiff_one
      bijective_fderiv_one := fun x => by
        rw [hfun1]
        have hdB : DifferentiableAt ℝ (B.toAmbient.homeo 1) (A.toAmbient.homeo 1 x) :=
          B.contDiff_one.differentiable (by simp) _
        have hdA : DifferentiableAt ℝ (A.toAmbient.homeo 1) x :=
          A.contDiff_one.differentiable (by simp) _
        rw [fderiv_comp x hdB hdA]
        exact (B.bijective_fderiv_one (A.toAmbient.homeo 1 x)).comp (A.bijective_fderiv_one x) }

lemma SmoothAmbientIsotopy4D.comp_apply_one {U : Set Euc4}
    (A B : SmoothAmbientIsotopy4D U) (x : Euc4) :
    (A.comp B).toAmbient.homeo 1 x = B.toAmbient.homeo 1 (A.toAmbient.homeo 1 x) := by
  unfold SmoothAmbientIsotopy4D.comp; dsimp only
  rw [if_neg (show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num)]
  have h2 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
  rw [Homeomorph.trans_apply, h2]

/-- Sequential composition of a list of `SmoothAmbientIsotopy4D U`s. -/
def SmoothAmbientIsotopy4D.compList {U : Set Euc4} :
    List (SmoothAmbientIsotopy4D U) → SmoothAmbientIsotopy4D U
  | [] => SmoothAmbientIsotopy4D.refl U
  | A :: rest => A.comp (SmoothAmbientIsotopy4D.compList rest)

lemma SmoothAmbientIsotopy4D.compList_nil_one {U : Set Euc4} (x : Euc4) :
    (SmoothAmbientIsotopy4D.compList (U := U) []).toAmbient.homeo 1 x = x := by
  simp [SmoothAmbientIsotopy4D.compList, SmoothAmbientIsotopy4D.refl, AmbientIsotopy.refl]

lemma SmoothAmbientIsotopy4D.compList_cons_one {U : Set Euc4}
    (A : SmoothAmbientIsotopy4D U) (rest : List (SmoothAmbientIsotopy4D U)) (x : Euc4) :
    (SmoothAmbientIsotopy4D.compList (A :: rest)).toAmbient.homeo 1 x =
      (SmoothAmbientIsotopy4D.compList rest).toAmbient.homeo 1 (A.toAmbient.homeo 1 x) :=
  SmoothAmbientIsotopy4D.comp_apply_one A (SmoothAmbientIsotopy4D.compList rest) x

/-- Linear algebra helper: on finite-dimensional `Euc4`, `id + L` is bijective whenever `‖L‖ ≤ 1/2`. -/
lemma bijective_id_add_of_norm_le_half (L : Euc4 →L[ℝ] Euc4) (hL : ‖L‖ ≤ 1 / 2) :
    Function.Bijective (ContinuousLinearMap.id ℝ Euc4 + L) := by
  have hinj : Function.Injective (ContinuousLinearMap.id ℝ Euc4 + L) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : v = -(L v) := eq_neg_of_add_eq_zero_left hv
    have h2 : ‖v‖ ≤ (1 / 2) * ‖v‖ := by
      calc ‖v‖ = ‖-(L v)‖ := congrArg norm h1
        _ = ‖L v‖ := norm_neg _
        _ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
        _ ≤ (1 / 2) * ‖v‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg v)
    have h0 : ‖v‖ = 0 := by linarith [norm_nonneg v]
    exact norm_eq_zero.mp h0
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

set_option maxHeartbeats 600000 in
/-- **Elementary `C^∞` Half-Contraction Diffeotopy (`smoothIsotopyOfHalfContraction4D`)**:
Given ANY `C^∞` shift `V : Euc4 → Euc4` supported inside compact `K ⊆ U` with `‖fderiv ℝ V x‖ ≤ 1/2`
everywhere, constructs a `SmoothAmbientIsotopy4D U` with `homeo 1 x = x + V x`! -/
def smoothIsotopyOfHalfContraction4D {U K : Set Euc4}
    (hKU : K ⊆ U) (hKc : IsCompact K)
    (V : Euc4 → Euc4) (hV_cd : ContDiff ℝ ∞ V)
    (hV_deriv : ∀ x : Euc4, ‖fderiv ℝ V x‖ ≤ 1 / 2)
    (hV_supp : ∀ x : Euc4, x ∉ K → V x = 0) :
    SmoothAmbientIsotopy4D U := by
  have hV_lip : ∀ x y : Euc4, ‖V x - V y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := fun x y => by
    simpa only [dist_eq_norm] using
      convex_univ.norm_image_sub_le_of_norm_fderivWithin_le (fun z _ => (hV_cd.differentiable (by simp) z).differentiableWithinAt)
        (fun z _ => by rw [fderivWithin_univ]; exact hV_deriv z) (mem_univ y) (mem_univ x)
  let G := globalIsotopyOfHalfContraction V hV_lip
  let clamp : ℝ → unitInterval := fun t => ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let amb : AmbientIsotopy 4 U :=
    { homeo := fun t => G.homeo (clamp t)
      homeo_zero := by
        have h0 : clamp 0 = 0 := Subtype.ext (by simp [clamp])
        rw [h0, G.homeo_zero]
      continuous_apply := G.continuous_fwd.comp ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)
      continuous_symm_apply := G.continuous_bwd.comp ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)
      exists_compact_support := ⟨K, hKU, hKc, fun t x hx => by
        dsimp only [G]
        rw [globalIsotopyOfHalfContraction_apply, hV_supp x hx, smul_zero, add_zero]⟩ }
  have h1 : (amb.homeo 1 : Euc4 → Euc4) = fun x => x + V x := by
    funext x
    have hcl1 : (clamp 1).1 = 1 := by simp [clamp]
    dsimp only [amb, G]
    rw [globalIsotopyOfHalfContraction_apply, hcl1, one_smul]
  refine
    { toAmbient := amb
      contDiff_one := by rw [h1]; exact contDiff_id.add hV_cd
      bijective_fderiv_one := fun x => by
        rw [h1]
        have hfd : fderiv ℝ (fun y : Euc4 => y + V y) x = ContinuousLinearMap.id ℝ Euc4 + fderiv ℝ V x := by
          have h := (hasFDerivAt_id x).add (hV_cd.differentiable (by simp) x).hasFDerivAt
          exact h.fderiv
        rw [hfd]
        exact bijective_id_add_of_norm_le_half (fderiv ℝ V x) (hV_deriv x) }

lemma smoothIsotopyOfHalfContraction4D_apply_one {U K : Set Euc4}
    (hKU : K ⊆ U) (hKc : IsCompact K)
    (V : Euc4 → Euc4) (hV_cd : ContDiff ℝ ∞ V)
    (hV_deriv : ∀ x : Euc4, ‖fderiv ℝ V x‖ ≤ 1 / 2)
    (hV_supp : ∀ x : Euc4, x ∉ K → V x = 0) (x : Euc4) :
    (smoothIsotopyOfHalfContraction4D hKU hKc V hV_cd hV_deriv hV_supp).toAmbient.homeo 1 x = x + V x := by
  unfold smoothIsotopyOfHalfContraction4D; dsimp only
  rw [globalIsotopyOfHalfContraction_apply]
  simp

/-- Any `C^∞` compactly supported vector field `V : Euc4 → Euc4` has a uniform bound `M > 0`
on `‖fderiv ℝ V x‖` across ALL `x : Euc4`. -/
lemma exists_fderiv_bound_of_compact_support {K : Set Euc4} (hKc : IsCompact K)
    (V : Euc4 → Euc4) (hV_cd : ContDiff ℝ ∞ V) (hV_supp : ∀ x : Euc4, x ∉ K → V x = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : Euc4, ‖fderiv ℝ V x‖ ≤ M := by
  have hcont : Continuous (fun x : Euc4 => ‖fderiv ℝ V x‖) :=
    (hV_cd.continuous_fderiv (by simp)).norm
  -- Take a closed ball containing `K`, and bound `‖fderiv ℝ V‖` on that compact ball!
  obtain ⟨R, hKR⟩ := hKc.isBounded.subset_closedBall (0 : Euc4)
  let B := Metric.closedBall (0 : Euc4) (max R 1 + 1)
  have hB_comp : IsCompact B := isCompact_closedBall _ _
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨x₀, _, hx₀_max⟩ := hB_comp.exists_isMaxOn hB_ne hcont.continuousOn
  refine ⟨max (‖fderiv ℝ V x₀‖) 1, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ B
  · exact (hx₀_max hx).trans (le_max_left _ _)
  · have hopen : IsOpen (Metric.closedBall (0 : Euc4) (max R 1))ᶜ := isClosed_closedBall.isOpen_compl
    have hx_out : x ∈ (Metric.closedBall (0 : Euc4) (max R 1))ᶜ := fun hm =>
      hx (Metric.closedBall_subset_closedBall (by linarith) hm)
    have hev : V =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hx_out] with y hy
      exact hV_supp y fun hyK => hy (Metric.closedBall_subset_closedBall (le_max_left R 1) (hKR hyK))
    have hfd0 : fderiv ℝ V x = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : Euc4)
    rw [hfd0, norm_zero]; positivity

set_option maxHeartbeats 600000 in
/-- **Exact Closed-Form `SO(4)` Orientation-Flip Diffeotopy (`smoothSO4Flip4D`)**:
Rotates the `(x₀, x₂)`-plane around `c : Euc4` by `t * π * β(‖x - c‖²)` where `β = 1` on
`‖x - c‖ ≤ r / 2` and `β = 0` on `‖x - c‖ ≥ r`.
- `C^∞` diffeomorphism at ALL `t`, exact inverse = angle `-t * π * β(‖x - c‖²)`,
- Fixes `{‖x - c‖ ≥ r}` pointwise at all `t`,
- On `{‖x - c‖ ≤ r / 2}`, `homeo 1 (c + v) = c + (-v₀, v₁, -v₂, v₃)` (flips `(v₀, v₁)` orientation!). -/
def smoothSO4Flip4D {U : Set Euc4} (c : Euc4) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ U) : SmoothAmbientIsotopy4D U := by
  let β : Euc4 → ℝ := fun x =>
    1 - Real.smoothTransition ((‖x - c‖ ^ 2 - (r / 2) ^ 2) / (r ^ 2 - (r / 2) ^ 2))
  have hden : 0 < r ^ 2 - (r / 2) ^ 2 := by nlinarith
  have hβ_cd : ContDiff ℝ ∞ β := by
    have hnsq : ContDiff ℝ ∞ (fun x : Euc4 => ‖x - c‖ ^ 2) := by
      have heq : (fun x : Euc4 => ‖x - c‖ ^ 2) = fun x => ∑ i : Fin 4, ((x - c) i) ^ 2 := by
        funext x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact ContDiff.sum fun i _ =>
        (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_id.sub contDiff_const)).pow 2)
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp ((hnsq.sub contDiff_const).div_const _))
  have hβ_one : ∀ x, ‖x - c‖ ≤ r / 2 → β x = 1 := fun x hx => by
    dsimp only [β]
    have hnum : ‖x - c‖ ^ 2 - (r / 2) ^ 2 ≤ 0 := by nlinarith [norm_nonneg (x - c)]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le), sub_zero]
  have hβ_zero : ∀ x, r ≤ ‖x - c‖ → β x = 0 := fun x hx => by
    dsimp only [β]
    have h1 : 1 ≤ (‖x - c‖ ^ 2 - (r / 2) ^ 2) / (r ^ 2 - (r / 2) ^ 2) := by
      rw [one_le_div hden]; nlinarith [norm_nonneg (x - c)]
    rw [Real.smoothTransition.one_of_one_le h1, sub_self]
  let rot : ℝ → Euc4 → Euc4 := fun s x =>
    let v := x - c
    let θ := s * Real.pi * β x
    c + WithLp.toLp 2 ![Real.cos θ * v 0 - Real.sin θ * v 2, v 1,
                        Real.sin θ * v 0 + Real.cos θ * v 2, v 3]
  have hrot_norm : ∀ s x, ‖rot s x - c‖ = ‖x - c‖ := fun s x => by
    have hsq : ‖rot s x - c‖ ^ 2 = ‖x - c‖ ^ 2 := by
      dsimp only [rot]; rw [add_sub_cancel_left]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have hcs := Real.cos_sq_add_sin_sq (s * Real.pi * β x)
      linear_combination ((x - c) 0 ^ 2 + (x - c) 2 ^ 2) * hcs
    nlinarith [norm_nonneg (rot s x - c), norm_nonneg (x - c)]
  have hrot_β : ∀ s x, β (rot s x) = β x := fun s x => by
    dsimp only [β]; rw [hrot_norm]
  have hrot_comp : ∀ s₁ s₂ x, rot s₁ (rot s₂ x) = rot (s₁ + s₂) x := fun s₁ s₂ x => by
    dsimp only [rot]
    have hβ' : β (c + WithLp.toLp 2 ![Real.cos (s₂ * Real.pi * β x) * (x - c) 0 -
        Real.sin (s₂ * Real.pi * β x) * (x - c) 2, (x - c) 1,
        Real.sin (s₂ * Real.pi * β x) * (x - c) 0 + Real.cos (s₂ * Real.pi * β x) * (x - c) 2,
        (x - c) 3]) = β x := hrot_β s₂ x
    rw [hβ', add_sub_cancel_left]
    congr 1; ext i; fin_cases i
    · change Real.cos (s₁ * Real.pi * β x) * (Real.cos (s₂ * Real.pi * β x) * (x - c) 0 - Real.sin (s₂ * Real.pi * β x) * (x - c) 2) -
          Real.sin (s₁ * Real.pi * β x) * (Real.sin (s₂ * Real.pi * β x) * (x - c) 0 + Real.cos (s₂ * Real.pi * β x) * (x - c) 2) =
          Real.cos ((s₁ + s₂) * Real.pi * β x) * (x - c) 0 - Real.sin ((s₁ + s₂) * Real.pi * β x) * (x - c) 2
      have ha : (s₁ + s₂) * Real.pi * β x = s₁ * Real.pi * β x + s₂ * Real.pi * β x := by ring
      rw [ha, Real.cos_add, Real.sin_add]; ring
    · rfl
    · change Real.sin (s₁ * Real.pi * β x) * (Real.cos (s₂ * Real.pi * β x) * (x - c) 0 - Real.sin (s₂ * Real.pi * β x) * (x - c) 2) +
          Real.cos (s₁ * Real.pi * β x) * (Real.sin (s₂ * Real.pi * β x) * (x - c) 0 + Real.cos (s₂ * Real.pi * β x) * (x - c) 2) =
          Real.sin ((s₁ + s₂) * Real.pi * β x) * (x - c) 0 + Real.cos ((s₁ + s₂) * Real.pi * β x) * (x - c) 2
      have ha : (s₁ + s₂) * Real.pi * β x = s₁ * Real.pi * β x + s₂ * Real.pi * β x := by ring
      rw [ha, Real.cos_add, Real.sin_add]; ring
    · rfl
  have hrot_zero : ∀ x, rot 0 x = x := fun x => by
    dsimp only [rot]; simp only [zero_mul, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
    have heq : (WithLp.toLp 2 ![(x - c) 0, (x - c) 1, (x - c) 2, (x - c) 3] : Euc4) = x - c := by
      ext i; fin_cases i <;> rfl
    rw [heq, add_sub_cancel]
  have hrot_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => rot p.1 p.2) := by
    have hθ : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => p.1 * Real.pi * β p.2) :=
      (contDiff_fst.mul contDiff_const).mul (hβ_cd.comp contDiff_snd)
    have hv : ∀ i : Fin 4, ContDiff ℝ ∞ (fun p : ℝ × Euc4 => (p.2 - c) i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_snd.sub contDiff_const)
    have hpi : ContDiff ℝ ∞ (fun p : ℝ × Euc4 =>
        ![Real.cos (p.1 * Real.pi * β p.2) * (p.2 - c) 0 - Real.sin (p.1 * Real.pi * β p.2) * (p.2 - c) 2,
          (p.2 - c) 1,
          Real.sin (p.1 * Real.pi * β p.2) * (p.2 - c) 0 + Real.cos (p.1 * Real.pi * β p.2) * (p.2 - c) 2,
          (p.2 - c) 3]) :=
      contDiff_pi.mpr fun i => by
        fin_cases i
        · exact ((Real.contDiff_cos.comp hθ).mul (hv 0)).sub ((Real.contDiff_sin.comp hθ).mul (hv 2))
        · exact hv 1
        · exact ((Real.contDiff_sin.comp hθ).mul (hv 0)).add ((Real.contDiff_cos.comp hθ).mul (hv 2))
        · exact hv 3
    exact contDiff_const.add ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp hpi)
  let amb : AmbientIsotopy 4 U :=
    { homeo := fun t =>
        { toFun := rot t
          invFun := rot (-t)
          left_inv := fun x => by rw [hrot_comp, neg_add_cancel, hrot_zero]
          right_inv := fun x => by rw [hrot_comp, add_neg_cancel, hrot_zero]
          continuous_toFun := hrot_cd.continuous.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hrot_cd.continuous.comp (continuous_const.prodMk continuous_id) }
      homeo_zero := Homeomorph.ext hrot_zero
      continuous_apply := hrot_cd.continuous
      continuous_symm_apply := hrot_cd.continuous.comp (continuous_fst.neg.prodMk continuous_snd)
      exists_compact_support := ⟨Metric.closedBall c r, hball, isCompact_closedBall c r, fun t x hx => by
        have hge : r ≤ ‖x - c‖ := by
          rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx; exact hx.le
        dsimp only [rot]; rw [hβ_zero x hge]; simp only [mul_zero, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
        have heq : (WithLp.toLp 2 ![(x - c) 0, (x - c) 1, (x - c) 2, (x - c) 3] : Euc4) = x - c := by
          ext i; fin_cases i <;> rfl
        rw [heq, add_sub_cancel]⟩ }
  refine
    { toAmbient := amb
      contDiff_one := hrot_cd.comp (contDiff_const.prodMk contDiff_id)
      bijective_fderiv_one := fun x => by
        have hcd1 : ContDiff ℝ ∞ (rot 1) := hrot_cd.comp (contDiff_const.prodMk contDiff_id)
        have hcdm1 : ContDiff ℝ ∞ (rot (-1)) := hrot_cd.comp (contDiff_const.prodMk contDiff_id)
        have hd1 : DifferentiableAt ℝ (rot 1) x := hcd1.differentiable (by simp) x
        have hdm1 : DifferentiableAt ℝ (rot (-1)) (rot 1 x) := hcdm1.differentiable (by simp) (rot 1 x)
        have hcomp : fderiv ℝ (rot (-1)) (rot 1 x) ∘L fderiv ℝ (rot 1) x = ContinuousLinearMap.id ℝ Euc4 := by
          rw [← fderiv_comp x hdm1 hd1]
          have hid : (rot (-1) ∘ rot 1) = id := funext fun y => by
            change rot (-1) (rot 1 y) = y; rw [hrot_comp, neg_add_cancel, hrot_zero]
          rw [hid, fderiv_id]
        have hinj : Function.Injective (fderiv ℝ (rot 1) x) :=
          Function.LeftInverse.injective (g := fderiv ℝ (rot (-1)) (rot 1 x)) fun v => by
            simpa using congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v) hcomp
        exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩ }

lemma smoothSO4Flip4D_apply_inner {U : Set Euc4} (c : Euc4) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ U) {x : Euc4} (hx : ‖x - c‖ ≤ r / 2) :
    (smoothSO4Flip4D c hr hball).toAmbient.homeo 1 x =
      c + WithLp.toLp 2 ![-(x - c) 0, (x - c) 1, -(x - c) 2, (x - c) 3] := by
  unfold smoothSO4Flip4D; dsimp only
  have hden : 0 < r ^ 2 - (r / 2) ^ 2 := by nlinarith
  have hnum : ‖x - c‖ ^ 2 - (r / 2) ^ 2 ≤ 0 := by nlinarith [norm_nonneg (x - c)]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le)]
  simp [Real.cos_pi, Real.sin_pi]

/-- **Elementary `C^∞` Coordinate-Axis Push Diffeotopy (`smoothCoordPush4D`)**:
Moves points along coordinate axis `dir : Fin 4` by an arbitrary smooth profile `H : Euc4 → ℝ`
supported in a compact set `K ⊆ U` (with `H` independent of coordinate `dir`, and multiplied by a
compactly supported cutoff `χ(x dir)` equal to `1` on `[a_min, a_max]`), so that EVERY point
`x` with `x dir = a₀` and `a₀ + H x ∈ [a_min, a_max]` lands at `x + H x • e_dir`!!
Constructed by composing `N` steps of `smoothIsotopyOfHalfContraction4D` — ZERO ODEs! -/
def smoothCoordPush4D {U : Set Euc4} (dir : Fin 4)
    (a_lo a_min a_max a_hi : ℝ) (hlo : a_lo < a_min) (hmid : a_min ≤ a_max) (hhi : a_max < a_hi)
    (R_tr : ℝ) (hR : 0 < R_tr)
    (hBox : {x : Euc4 | (∑ i : Fin 4, if i = dir then 0 else (x i) ^ 2) ≤ R_tr ^ 2 ∧
      a_lo ≤ x dir ∧ x dir ≤ a_hi} ⊆ U)
    (H : Euc4 → ℝ) (hH_cd : ContDiff ℝ ∞ H)
    (hH_indep : ∀ (x : Euc4) (s : ℝ), H (x + s • EuclideanSpace.single dir 1) = H x)
    (hH_supp : ∀ x : Euc4, R_tr ^ 2 ≤ (∑ i : Fin 4, if i = dir then 0 else (x i) ^ 2) → H x = 0) :
    ∃ Φ : SmoothAmbientIsotopy4D U,
      (∀ (x : Euc4),
        (∀ s ∈ Set.Icc (0 : ℝ) 1, a_min ≤ x dir + s * H x ∧ x dir + s * H x ≤ a_max) →
        Φ.toAmbient.homeo 1 x = x + H x • EuclideanSpace.single dir 1) ∧
      (∀ t (x : Euc4),
        (R_tr ^ 2 < (∑ i : Fin 4, if i = dir then 0 else (x i) ^ 2) ∨ x dir < a_lo ∨ a_hi < x dir) →
        Φ.toAmbient.homeo t x = x) ∧
      (∀ (x : Euc4) (i : Fin 4), i ≠ dir → (Φ.toAmbient.homeo 1 x) i = x i) ∧
      (∀ (x : Euc4), x dir + min 0 (H x) ≤ (Φ.toAmbient.homeo 1 x) dir ∧
        (Φ.toAmbient.homeo 1 x) dir ≤ x dir + max 0 (H x)) := by
  let χ : ℝ → ℝ := fun u =>
    Real.smoothTransition ((u - a_lo) / (a_min - a_lo)) *
      (1 - Real.smoothTransition ((u - a_max) / (a_hi - a_max)))
  have hχ_cd : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hχ_one : ∀ u, a_min ≤ u → u ≤ a_max → χ u = 1 := fun u h1 h2 => by
    dsimp only [χ]
    have hge1 : 1 ≤ (u - a_lo) / (a_min - a_lo) := (one_le_div (by linarith)).mpr (by linarith)
    have hle0 : (u - a_max) / (a_hi - a_max) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [Real.smoothTransition.one_of_one_le hge1, Real.smoothTransition.zero_of_nonpos hle0]; norm_num
  have hχ_zero : ∀ u, u ≤ a_lo ∨ a_hi ≤ u → χ u = 0 := fun u hu => by
    dsimp only [χ]; rcases hu with h1 | h2
    · have hle0 : (u - a_lo) / (a_min - a_lo) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      rw [Real.smoothTransition.zero_of_nonpos hle0, zero_mul]
    · have hge1 : 1 ≤ (u - a_max) / (a_hi - a_max) := (one_le_div (by linarith)).mpr (by linarith)
      rw [Real.smoothTransition.one_of_one_le hge1, sub_self, mul_zero]
  let K : Set Euc4 := {x : Euc4 | (∑ i : Fin 4, if i = dir then 0 else (x i) ^ 2) ≤ R_tr ^ 2 ∧
      a_lo ≤ x dir ∧ x dir ≤ a_hi}
  have hK_comp : IsCompact K := by
    have hcl : IsClosed K := by
      have htr : Continuous (fun x : Euc4 => ∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i) ^ 2) :=
        continuous_finset_sum _ fun i _ => by split_ifs; exact continuous_const; exact (PiLp.continuous_apply 2 _ i).pow 2
      exact (isClosed_le htr continuous_const).inter
        ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ dir)).inter
          (isClosed_le (PiLp.continuous_apply 2 _ dir) continuous_const))
    have hsub : K ⊆ Metric.closedBall (0 : Euc4) (R_tr + max |a_lo| |a_hi|) := fun x ⟨h1, h2, h3⟩ => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖x‖ ^ 2 = (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i) ^ 2) + (x dir) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have : ∀ i : Fin 4, ‖x i‖ ^ 2 = (if i = dir then (0 : ℝ) else (x i) ^ 2) + (if i = dir then (x i) ^ 2 else 0) :=
          fun i => by split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
        simp_rw [this]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
      have hdir_le : |x dir| ≤ max |a_lo| |a_hi| := by
        rw [abs_le]; constructor
        · exact (neg_le_neg (le_max_left _ _)).trans (neg_abs_le a_lo |>.trans h2)
        · exact h3.trans ((le_abs_self a_hi).trans (le_max_right _ _))
      have hdir_sq : (x dir) ^ 2 ≤ (max |a_lo| |a_hi|) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x dir)]) hdir_le
      have hmax0 : 0 ≤ max |a_lo| |a_hi| := le_trans (abs_nonneg a_lo) (le_max_left _ _)
      nlinarith [norm_nonneg x, hR, hmax0]
    exact (isCompact_closedBall _ _).of_isClosed_subset hcl hsub
  let V : Euc4 → Euc4 := fun x => (χ (x dir) * H x) • EuclideanSpace.single dir 1
  have hV_cd : ContDiff ℝ ∞ V :=
    ((hχ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) dir).contDiff).mul hH_cd).smul contDiff_const
  have hV_supp : ∀ x, x ∉ K → V x = 0 := fun x hx => by
    dsimp only [V]
    by_cases h1 : (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i) ^ 2) ≤ R_tr ^ 2
    · have h2 : x dir < a_lo ∨ a_hi < x dir := by
        by_contra hnot; push Not at hnot; exact hx ⟨h1, hnot.1, hnot.2⟩
      rw [hχ_zero (x dir) (h2.imp le_of_lt le_of_lt), zero_mul, zero_smul]
    · rw [hH_supp x (le_of_not_ge h1), mul_zero, zero_smul]
  obtain ⟨M, hM_pos, hM_bound⟩ := exists_fderiv_bound_of_compact_support hK_comp V hV_cd hV_supp
  let N : ℕ := Nat.ceil (2 * M) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2M_le : 2 * M ≤ (N : ℝ) := by
    have := Nat.le_ceil (2 * M); push_cast [N]; linarith
  let V_step : Euc4 → Euc4 := fun x => ((N : ℝ)⁻¹) • V x
  have hVs_cd : ContDiff ℝ ∞ V_step := hV_cd.const_smul _
  have hVs_deriv : ∀ x : Euc4, ‖fderiv ℝ V_step x‖ ≤ 1 / 2 := fun x => by
    have hfd : fderiv ℝ V_step x = ((N : ℝ)⁻¹) • fderiv ℝ V x :=
      fderiv_const_smul (hV_cd.differentiable (by simp) x) _
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hN_pos, inv_mul_eq_div]
    rw [div_le_iff₀ hN_pos]; linarith [hM_bound x]
  have hVs_supp : ∀ x, x ∉ K → V_step x = 0 := fun x hx => by
    dsimp only [V_step]; rw [hV_supp x hx, smul_zero]
  let step : SmoothAmbientIsotopy4D U :=
    smoothIsotopyOfHalfContraction4D hBox hK_comp V_step hVs_cd hVs_deriv hVs_supp
  let Φ : SmoothAmbientIsotopy4D U := SmoothAmbientIsotopy4D.compList (List.replicate N step)
  -- Track `k` iterations of `step.homeo 1` on any point whose segment `[0, k/N]` stays in `[a_min, a_max]`:
  have hiter : ∀ (k : ℕ) (x : Euc4),
      (∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)), a_min ≤ x dir + s * H x ∧ x dir + s * H x ≤ a_max) →
      (SmoothAmbientIsotopy4D.compList (List.replicate k step)).toAmbient.homeo 1 x =
        x + (((k : ℝ) / (N : ℝ)) * H x) • EuclideanSpace.single dir 1 := by
    intro k
    induction k with
    | zero => intro x _; simp [SmoothAmbientIsotopy4D.compList_nil_one]
    | succ k ih =>
      intro x hseg
      rw [List.replicate_succ, SmoothAmbientIsotopy4D.compList_cons_one]
      have hstep_x : step.toAmbient.homeo 1 x = x + ((1 / (N : ℝ)) * H x) • EuclideanSpace.single dir 1 := by
        rw [smoothIsotopyOfHalfContraction4D_apply_one]
        dsimp only [V_step, V]
        have hx0 := hseg 0 ⟨le_rfl, div_nonneg (Nat.cast_nonneg _) hN_pos.le⟩
        rw [zero_mul, add_zero] at hx0
        rw [hχ_one (x dir) hx0.1 hx0.2, one_mul, smul_smul, one_div]
      rw [hstep_x]
      set x' := x + ((1 / (N : ℝ)) * H x) • EuclideanSpace.single dir 1
      have hHx' : H x' = H x := hH_indep x ((1 / (N : ℝ)) * H x)
      have hdir_x' : x' dir = x dir + (1 / (N : ℝ)) * H x := by
        dsimp only [x']; simp [EuclideanSpace.single_apply]
      have hseg' : ∀ s ∈ Set.Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),
          a_min ≤ x' dir + s * H x' ∧ x' dir + s * H x' ≤ a_max := by
        intro s ⟨hs0, hsk⟩
        rw [hdir_x', hHx']
        have hlin : x dir + 1 / (N : ℝ) * H x + s * H x = x dir + (1 / (N : ℝ) + s) * H x := by ring
        rw [hlin]
        refine hseg (1 / (N : ℝ) + s) ⟨by positivity, ?_⟩
        push_cast; rw [add_div]; linarith
      rw [ih x' hseg', hHx']
      dsimp only [x']; rw [add_assoc, ← add_smul]
      congr 2; push_cast; ring
  have hfix : ∀ (k : ℕ) (t : ℝ) (x : Euc4), x ∉ K →
      (SmoothAmbientIsotopy4D.compList (List.replicate k step)).toAmbient.homeo t x = x := by
    intro k
    induction k with
    | zero => intro t x _; rfl
    | succ k ih =>
      intro t x hx
      rw [List.replicate_succ]
      unfold SmoothAmbientIsotopy4D.compList SmoothAmbientIsotopy4D.comp; dsimp only
      have hstep_fix : ∀ s : ℝ, step.toAmbient.homeo s x = x := fun s => by
        dsimp only [step, smoothIsotopyOfHalfContraction4D]
        change x + (max 0 (min 1 s)) • V_step x = x
        rw [hVs_supp x hx, smul_zero, add_zero]
      split_ifs
      · exact hstep_fix (2 * t)
      · rw [Homeomorph.trans_apply, hstep_fix 1]; exact ih (2 * t - 1) x hx
  have hχ_bounds : ∀ u : ℝ, 0 ≤ χ u ∧ χ u ≤ 1 := fun u => by
    dsimp only [χ]
    have h10 := Real.smoothTransition.nonneg ((u - a_lo) / (a_min - a_lo))
    have h11 := Real.smoothTransition.le_one ((u - a_lo) / (a_min - a_lo))
    have h20 := Real.smoothTransition.nonneg ((u - a_max) / (a_hi - a_max))
    have h21 := Real.smoothTransition.le_one ((u - a_max) / (a_hi - a_max))
    exact ⟨mul_nonneg h10 (by linarith), by nlinarith⟩
  have hstep_coords : ∀ (k : ℕ) (x : Euc4),
      let y := (SmoothAmbientIsotopy4D.compList (List.replicate k step)).toAmbient.homeo 1 x
      (∀ i : Fin 4, i ≠ dir → y i = x i) ∧
      H y = H x ∧
      x dir + ((k : ℝ) / (N : ℝ)) * min 0 (H x) ≤ y dir ∧
      y dir ≤ x dir + ((k : ℝ) / (N : ℝ)) * max 0 (H x) := by
    intro k
    induction k with
    | zero =>
      intro x
      simp [SmoothAmbientIsotopy4D.compList_nil_one]
    | succ k ih =>
      intro x
      rw [List.replicate_succ, SmoothAmbientIsotopy4D.compList_cons_one]
      let x1 : Euc4 := step.toAmbient.homeo 1 x
      have hx1_eq : x1 = x + (((1 : ℝ) / (N : ℝ)) * (χ (x dir) * H x)) • EuclideanSpace.single dir 1 := by
        dsimp only [x1, step]; rw [smoothIsotopyOfHalfContraction4D_apply_one]; simp [V_step, smul_smul]
      have hx1_other : ∀ i : Fin 4, i ≠ dir → x1 i = x i := fun i hi => by
        rw [hx1_eq]; simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, hi]
      have hx1_H : H x1 = H x := by rw [hx1_eq]; exact hH_indep x _
      have hx1_dir : x1 dir = x dir + ((1 : ℝ) / (N : ℝ)) * (χ (x dir) * H x) := by
        rw [hx1_eq]; simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
      have hχb := hχ_bounds (x dir)
      have hx1_lo : x dir + (1 / (N : ℝ)) * min 0 (H x) ≤ x1 dir := by
        rw [hx1_dir]
        have h1 : min 0 (H x) ≤ χ (x dir) * H x := by
          by_cases hH : 0 ≤ H x
          · rw [min_eq_left hH]; exact mul_nonneg hχb.1 hH
          · push Not at hH; rw [min_eq_right hH.le]; nlinarith
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
        linarith
      have hx1_hi : x1 dir ≤ x dir + (1 / (N : ℝ)) * max 0 (H x) := by
        rw [hx1_dir]
        have h1 : χ (x dir) * H x ≤ max 0 (H x) := by
          by_cases hH : 0 ≤ H x
          · rw [max_eq_right hH]; nlinarith
          · push Not at hH; rw [max_eq_left hH.le]; nlinarith
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
        linarith
      obtain ⟨hother, hHy, hlo_y, hhi_y⟩ := ih x1
      refine ⟨fun i hi => (hother i hi).trans (hx1_other i hi), hHy.trans hx1_H, ?_, ?_⟩
      · rw [hx1_H] at hlo_y
        have hcast : ((k + 1 : ℕ) : ℝ) / (N : ℝ) = 1 / (N : ℝ) + (k : ℝ) / (N : ℝ) := by
          push_cast; ring
        rw [hcast]; linarith
      · rw [hx1_H] at hhi_y
        have hcast : ((k + 1 : ℕ) : ℝ) / (N : ℝ) = 1 / (N : ℝ) + (k : ℝ) / (N : ℝ) := by
          push_cast; ring
        rw [hcast]; linarith
  refine ⟨Φ, fun x hseg => ?_, fun t x hx => ?_, fun x i hi => (hstep_coords N x).1 i hi, fun x => ?_⟩
  · have h1 := hiter N x (by simpa [div_self hN_pos.ne'] using hseg)
    simpa [div_self hN_pos.ne'] using h1
  · refine hfix N t x fun ⟨h1, h2, h3⟩ => ?_
    rcases hx with h | h | h <;> linarith
  · have hN := (hstep_coords N x).2.2
    rw [div_self hN_pos.ne', one_mul, one_mul] at hN; exact hN

/-- **Exact Spherical-Cap Dent Diffeotopy (`smoothVerticalDent4D`)** in `B_belt` coordinates
`(x₀, x₁, x₂, α) ∈ Euc4`:
Pushes the horizontal disc `{x₂ = 13/8, α = 0}` downward along `x₂` (fixing `{ρ ≥ 1/32 ∨ x₂ ∉ [91/64, 7/4] ∨ |α| ≥ π/8}`)
onto a smooth `C^∞` surface `x₂ = dentProfile(x₀, x₁)` such that:
1. For `ρ ≤ 7/512`: `(x₀, x₁, dentProfile)` lies **EXACTLY** on the lower hemisphere of
   `sphere (0, 0, 47/32) (1/64)`!
2. Everywhere (`∀ x₀ x₁`): `x₀² + x₁² + (dentProfile - 47/32)² ≥ (1/64)²` (100% outside `ball (0, 0, 47/32) (1/64)`)!
3. For `ρ ≥ 7/512`: `dentProfile(x₀, x₁) ≥ 47/32 - √((1/64)² - (7/512)²)`, so every point of the
   transition skirt has `ω₂ ≥ -√15/8 > -1/2`! -/
def dentCapSEff (s : ℝ) : ℝ :=
  let t := Real.smoothTransition ((s - (7 / 512 : ℝ) ^ 2) / ((15 / 1024 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2))
  s * (1 - t) + (7 / 512 : ℝ) ^ 2 * t

lemma dentCapSEff_contDiff : ContDiff ℝ ∞ dentCapSEff := by
  unfold dentCapSEff
  have ht : ContDiff ℝ ∞ (fun s : ℝ =>
      Real.smoothTransition ((s - (7 / 512 : ℝ) ^ 2) / ((15 / 1024 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact (contDiff_id.mul (contDiff_const.sub ht)).add (contDiff_const.mul ht)

lemma dentCapSEff_eq_self {s : ℝ} (hs : s ≤ (7 / 512 : ℝ) ^ 2) : dentCapSEff s = s := by
  unfold dentCapSEff; dsimp only
  have hden : 0 < (15 / 1024 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2 := by norm_num
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)]
  ring

lemma dentCapSEff_le_self {s : ℝ} (hs : 0 ≤ s) : dentCapSEff s ≤ s := by
  by_cases h : s ≤ (7 / 512 : ℝ) ^ 2
  · rw [dentCapSEff_eq_self h]
  · push Not at h
    unfold dentCapSEff; dsimp only
    have ht0 := Real.smoothTransition.nonneg ((s - (7 / 512 : ℝ) ^ 2) / ((15 / 1024 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2))
    nlinarith

lemma dentCapSEff_le_bound (s : ℝ) : dentCapSEff s ≤ (15 / 1024 : ℝ) ^ 2 := by
  unfold dentCapSEff; dsimp only
  have hden : 0 < (15 / 1024 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2 := by norm_num
  by_cases h : (15 / 1024 : ℝ) ^ 2 ≤ s
  · have h1 : 1 ≤ (s - (7 / 512 : ℝ) ^ 2) / ((15 / 1024 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2) :=
      (one_le_div hden).mpr (by linarith)
    rw [Real.smoothTransition.one_of_one_le h1]; norm_num
  · push Not at h
    have ht0 := Real.smoothTransition.nonneg ((s - (7 / 512 : ℝ) ^ 2) / ((15 / 1024 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2))
    have ht1 := Real.smoothTransition.le_one ((s - (7 / 512 : ℝ) ^ 2) / ((15 / 1024 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2))
    nlinarith

lemma dentCapSEff_ge_of_ge {s : ℝ} (hs : (7 / 512 : ℝ) ^ 2 ≤ s) :
    (7 / 512 : ℝ) ^ 2 ≤ dentCapSEff s := by
  unfold dentCapSEff; dsimp only
  have ht1 := Real.smoothTransition.le_one ((s - (7 / 512 : ℝ) ^ 2) / ((15 / 1024 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2))
  nlinarith

/-- Smooth `C^∞` dent height profile `dentProfile (x₀, x₁) ∈ [93/64, 13/8]`. -/
def dentProfile (x₀ x₁ : ℝ) : ℝ :=
  let s := x₀ ^ 2 + x₁ ^ 2
  let h_bot := (47 / 32 : ℝ) - Real.sqrt ((1 / 64 : ℝ) ^ 2 - dentCapSEff s)
  let σ := Real.smoothTransition ((s - (1 / 64 : ℝ) ^ 2) / ((1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2))
  h_bot * (1 - σ) + (13 / 8 : ℝ) * σ

lemma dentProfile_contDiff : ContDiff ℝ ∞ (fun p : ℝ × ℝ => dentProfile p.1 p.2) := by
  unfold dentProfile
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) :=
    (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  have harg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (1 / 64 : ℝ) ^ 2 - dentCapSEff (p.1 ^ 2 + p.2 ^ 2)) :=
    contDiff_const.sub (dentCapSEff_contDiff.comp hs)
  have harg_pos : ∀ p : ℝ × ℝ, (1 / 64 : ℝ) ^ 2 - dentCapSEff (p.1 ^ 2 + p.2 ^ 2) ≠ 0 := fun p => by
    have hle := dentCapSEff_le_bound (p.1 ^ 2 + p.2 ^ 2)
    have hlt : (15 / 1024 : ℝ) ^ 2 < (1 / 64 : ℝ) ^ 2 := by norm_num
    linarith
  have hbot : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (47 / 32 : ℝ) - Real.sqrt ((1 / 64 : ℝ) ^ 2 - dentCapSEff (p.1 ^ 2 + p.2 ^ 2))) :=
    contDiff_const.sub (harg.sqrt harg_pos)
  have hσ : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      Real.smoothTransition (((p.1 ^ 2 + p.2 ^ 2) - (1 / 64 : ℝ) ^ 2) / ((1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2))) :=
    Real.smoothTransition.contDiff.comp ((hs.sub contDiff_const).div_const _)
  exact (hbot.mul (contDiff_const.sub hσ)).add (contDiff_const.mul hσ)

lemma dentProfile_bounds (x₀ x₁ : ℝ) :
    (93 / 64 : ℝ) ≤ dentProfile x₀ x₁ ∧ dentProfile x₀ x₁ ≤ 13 / 8 := by
  set s := x₀ ^ 2 + x₁ ^ 2
  change (93 / 64 : ℝ) ≤ (47 / 32 - Real.sqrt ((1 / 64 : ℝ) ^ 2 - dentCapSEff s)) *
      (1 - Real.smoothTransition ((s - (1 / 64 : ℝ) ^ 2) / ((1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2))) +
      (13 / 8 : ℝ) * Real.smoothTransition ((s - (1 / 64 : ℝ) ^ 2) / ((1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2)) ∧
    (47 / 32 - Real.sqrt ((1 / 64 : ℝ) ^ 2 - dentCapSEff s)) *
      (1 - Real.smoothTransition ((s - (1 / 64 : ℝ) ^ 2) / ((1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2))) +
      (13 / 8 : ℝ) * Real.smoothTransition ((s - (1 / 64 : ℝ) ^ 2) / ((1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2)) ≤ 13 / 8
  have hsq : Real.sqrt ((1 / 64 : ℝ) ^ 2 - dentCapSEff s) ≤ 1 / 64 := by
    have h0 : 0 ≤ dentCapSEff s := by
      unfold dentCapSEff; dsimp only
      have ht0 := Real.smoothTransition.nonneg ((s - (7 / 512 : ℝ) ^ 2) / ((15 / 1024 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2))
      have ht1 := Real.smoothTransition.le_one ((s - (7 / 512 : ℝ) ^ 2) / ((15 / 1024 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2))
      have hs0 : 0 ≤ s := by positivity
      nlinarith
    have hle : (1 / 64 : ℝ) ^ 2 - dentCapSEff s ≤ (1 / 64 : ℝ) ^ 2 := by linarith
    calc Real.sqrt ((1 / 64 : ℝ) ^ 2 - dentCapSEff s) ≤ Real.sqrt ((1 / 64 : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 1 / 64 := Real.sqrt_sq (by norm_num)
  have hnn : 0 ≤ Real.sqrt ((1 / 64 : ℝ) ^ 2 - dentCapSEff s) := Real.sqrt_nonneg _
  have hσ0 := Real.smoothTransition.nonneg ((s - (1 / 64 : ℝ) ^ 2) / ((1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2))
  have hσ1 := Real.smoothTransition.le_one ((s - (1 / 64 : ℝ) ^ 2) / ((1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2))
  constructor <;> nlinarith

lemma dentProfile_on_cap {x₀ x₁ : ℝ} (h : x₀ ^ 2 + x₁ ^ 2 ≤ (7 / 512 : ℝ) ^ 2) :
    dentProfile x₀ x₁ = (47 / 32 : ℝ) - Real.sqrt ((1 / 64 : ℝ) ^ 2 - (x₀ ^ 2 + x₁ ^ 2)) := by
  unfold dentProfile; dsimp only
  have hden : 0 < (1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2 := by norm_num
  have hle0 : (x₀ ^ 2 + x₁ ^ 2 - (1 / 64 : ℝ) ^ 2) / ((1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden.le
  rw [Real.smoothTransition.zero_of_nonpos hle0, dentCapSEff_eq_self h]; ring

lemma dentProfile_outside {x₀ x₁ : ℝ} (h : (1 / 32 : ℝ) ^ 2 ≤ x₀ ^ 2 + x₁ ^ 2) :
    dentProfile x₀ x₁ = 13 / 8 := by
  unfold dentProfile; dsimp only
  have hden : 0 < (1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2 := by norm_num
  have hge1 : 1 ≤ (x₀ ^ 2 + x₁ ^ 2 - (1 / 64 : ℝ) ^ 2) / ((1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2) :=
    (one_le_div hden).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le hge1]; ring

lemma dentProfile_outside_ball (x₀ x₁ : ℝ) :
    (1 / 64 : ℝ) ^ 2 ≤ x₀ ^ 2 + x₁ ^ 2 + (dentProfile x₀ x₁ - 47 / 32) ^ 2 := by
  set s := x₀ ^ 2 + x₁ ^ 2
  by_cases h : (1 / 64 : ℝ) ^ 2 ≤ s
  · nlinarith [sq_nonneg (dentProfile x₀ x₁ - 47 / 32)]
  · push Not at h
    unfold dentProfile; dsimp only
    have hden : 0 < (1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2 := by norm_num
    have hle0 : (s - (1 / 64 : ℝ) ^ 2) / ((1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
    rw [Real.smoothTransition.zero_of_nonpos hle0]
    have harg_nn : 0 ≤ (1 / 64 : ℝ) ^ 2 - dentCapSEff s := by
      have := dentCapSEff_le_bound s; linarith [show (15 / 1024 : ℝ) ^ 2 < (1 / 64 : ℝ) ^ 2 by norm_num]
    have hsq : ((47 / 32 - Real.sqrt ((1 / 64 : ℝ) ^ 2 - dentCapSEff s)) * (1 - 0) + 13 / 8 * 0 - 47 / 32) ^ 2 =
        (1 / 64 : ℝ) ^ 2 - dentCapSEff s := by
      have heq : (47 / 32 - Real.sqrt ((1 / 64 : ℝ) ^ 2 - dentCapSEff s)) * (1 - 0) + 13 / 8 * 0 - 47 / 32 =
          -(Real.sqrt ((1 / 64 : ℝ) ^ 2 - dentCapSEff s)) := by ring
      rw [heq, neg_sq, Real.sq_sqrt harg_nn]
    rw [hsq]
    linarith [dentCapSEff_le_self (by positivity : (0 : ℝ) ≤ s)]

lemma dentProfile_skirt_ge {x₀ x₁ : ℝ} (h : (7 / 512 : ℝ) ^ 2 ≤ x₀ ^ 2 + x₁ ^ 2) :
    (47 / 32 : ℝ) - Real.sqrt ((1 / 64 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2) ≤ dentProfile x₀ x₁ := by
  set s := x₀ ^ 2 + x₁ ^ 2
  change (47 / 32 : ℝ) - Real.sqrt ((1 / 64 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2) ≤
    (47 / 32 - Real.sqrt ((1 / 64 : ℝ) ^ 2 - dentCapSEff s)) *
      (1 - Real.smoothTransition ((s - (1 / 64 : ℝ) ^ 2) / ((1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2))) +
      (13 / 8 : ℝ) * Real.smoothTransition ((s - (1 / 64 : ℝ) ^ 2) / ((1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2))
  have hge := dentCapSEff_ge_of_ge h
  have hsqrt_le : Real.sqrt ((1 / 64 : ℝ) ^ 2 - dentCapSEff s) ≤ Real.sqrt ((1 / 64 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsqrt_nn : 0 ≤ Real.sqrt ((1 / 64 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2) := Real.sqrt_nonneg _
  have hσ0 := Real.smoothTransition.nonneg ((s - (1 / 64 : ℝ) ^ 2) / ((1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2))
  have hσ1 := Real.smoothTransition.le_one ((s - (1 / 64 : ℝ) ^ 2) / ((1 / 32 : ℝ) ^ 2 - (1 / 64 : ℝ) ^ 2))
  nlinarith

/-- **Radial `C^∞` Belt-Ball Inflation Diffeotopy (`smoothBeltExpand4D`)** in `B_belt` coordinates
`(x₀, x₁, x₂, α) ∈ Euc4`:
Stretches the sphere `sphere (0, 0, 47/32) (1/64)` radially along rays from `p_c' = (0, 0, 47/32)`
**EXACTLY ONTO** the target sphere `{‖X‖ = 3/2}` (for `|α| ≤ π/8`), while fixing
`{‖X - p_c'‖ ≤ 1/128}` AND `{‖X‖ ≥ 99/64 ∨ |α| ≥ π/4}`! -/
def beltRayRadius (R : ℝ) (ω₂ : ℝ) : ℝ :=
  -(47 / 32 : ℝ) * ω₂ + Real.sqrt (((47 / 32 : ℝ) * ω₂) ^ 2 + (R ^ 2 - (47 / 32 : ℝ) ^ 2))

lemma beltRayRadius_sq_eq {R : ℝ} (hR : 47 / 32 < R) (ω : Euc 3) (hω : ‖ω‖ = 1) :
    let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
    ‖pc + beltRayRadius R (ω 2) • ω‖ = R := by
  intro pc
  have hRpos : 0 < R := by linarith
  have hdisc : 0 < ((47 / 32 : ℝ) * ω 2) ^ 2 + (R ^ 2 - (47 / 32 : ℝ) ^ 2) := by
    have : 0 < R ^ 2 - (47 / 32 : ℝ) ^ 2 := by nlinarith
    positivity
  have hrad_eq : (beltRayRadius R (ω 2)) ^ 2 + 2 * (47 / 32) * ω 2 * beltRayRadius R (ω 2) + (47 / 32) ^ 2 = R ^ 2 := by
    unfold beltRayRadius
    have hsq := Real.sq_sqrt hdisc.le
    nlinarith
  have hsq_norm : ‖pc + beltRayRadius R (ω 2) • ω‖ ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hω_sq : (ω 0) ^ 2 + (ω 1) ^ 2 + (ω 2) ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq ω
      rw [hω, one_pow, Fin.sum_univ_three] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1.symm
    simp only [pc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      zero_add, Real.norm_eq_abs, sq_abs]
    linear_combination (beltRayRadius R (ω 2)) ^ 2 * hω_sq + hrad_eq
  nlinarith [norm_nonneg (pc + beltRayRadius R (ω 2) • ω)]

lemma beltRayRadius_bounds {R : ℝ} (hR : 47 / 32 < R) {ω₂ : ℝ} (hω : |ω₂| ≤ 1) :
    R - 47 / 32 ≤ beltRayRadius R ω₂ ∧ beltRayRadius R ω₂ ≤ R + 47 / 32 := by
  unfold beltRayRadius
  have hω_ab := abs_le.mp hω
  have hdisc_nn : 0 ≤ ((47 / 32 : ℝ) * ω₂) ^ 2 + (R ^ 2 - (47 / 32 : ℝ) ^ 2) := by
    have : 0 ≤ R ^ 2 - (47 / 32 : ℝ) ^ 2 := by nlinarith
    positivity
  have hsq := Real.sq_sqrt hdisc_nn
  have hnn := Real.sqrt_nonneg (((47 / 32 : ℝ) * ω₂) ^ 2 + (R ^ 2 - (47 / 32 : ℝ) ^ 2))
  constructor
  · have h1 : (R - 47 / 32 + 47 / 32 * ω₂) ^ 2 ≤ ((47 / 32 : ℝ) * ω₂) ^ 2 + (R ^ 2 - (47 / 32 : ℝ) ^ 2) := by
      nlinarith
    have h2 : R - 47 / 32 + 47 / 32 * ω₂ ≤ Real.sqrt (((47 / 32 : ℝ) * ω₂) ^ 2 + (R ^ 2 - (47 / 32 : ℝ) ^ 2)) := by
      by_cases hpos : 0 ≤ R - 47 / 32 + 47 / 32 * ω₂
      · nlinarith
      · linarith
    linarith
  · have h1 : ((47 / 32 : ℝ) * ω₂) ^ 2 + (R ^ 2 - (47 / 32 : ℝ) ^ 2) ≤ (R + 47 / 32 + 47 / 32 * ω₂) ^ 2 := by
      nlinarith
    have hpos : 0 ≤ R + 47 / 32 + 47 / 32 * ω₂ := by nlinarith
    nlinarith

lemma beltRayRadius_gap {ω₂ : ℝ} (hω : |ω₂| ≤ 1) :
    (3 / 64 : ℝ) ≤ beltRayRadius (99 / 64) ω₂ - beltRayRadius (3 / 2) ω₂ := by
  unfold beltRayRadius
  have h1 : 0 ≤ ((47 / 32 : ℝ) * ω₂) ^ 2 + ((3 / 2 : ℝ) ^ 2 - (47 / 32 : ℝ) ^ 2) := by positivity
  have h2 : 0 ≤ ((47 / 32 : ℝ) * ω₂) ^ 2 + ((99 / 64 : ℝ) ^ 2 - (47 / 32 : ℝ) ^ 2) := by positivity
  have hs1 := Real.sq_sqrt h1
  have hs2 := Real.sq_sqrt h2
  have hn1 := Real.sqrt_nonneg (((47 / 32 : ℝ) * ω₂) ^ 2 + ((3 / 2 : ℝ) ^ 2 - (47 / 32 : ℝ) ^ 2))
  have hn2 := Real.sqrt_nonneg (((47 / 32 : ℝ) * ω₂) ^ 2 + ((99 / 64 : ℝ) ^ 2 - (47 / 32 : ℝ) ^ 2))
  have hω_sq : ω₂ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ω₂]
  have hsum_le : Real.sqrt (((47 / 32 : ℝ) * ω₂) ^ 2 + ((3 / 2 : ℝ) ^ 2 - (47 / 32 : ℝ) ^ 2)) +
      Real.sqrt (((47 / 32 : ℝ) * ω₂) ^ 2 + ((99 / 64 : ℝ) ^ 2 - (47 / 32 : ℝ) ^ 2)) ≤ 99 / 64 + 3 / 2 := by
    have ha : Real.sqrt (((47 / 32 : ℝ) * ω₂) ^ 2 + ((3 / 2 : ℝ) ^ 2 - (47 / 32 : ℝ) ^ 2)) ≤ 3 / 2 := by
      nlinarith
    have hb : Real.sqrt (((47 / 32 : ℝ) * ω₂) ^ 2 + ((99 / 64 : ℝ) ^ 2 - (47 / 32 : ℝ) ^ 2)) ≤ 99 / 64 := by
      nlinarith
    linarith
  nlinarith

/-- **Radial `C^∞` Belt-Ball Expansion Diffeotopy (`exists_smoothBeltExpand4D`)** in `B_belt` coordinates
`x = (X₀, X₁, X₂, α) ∈ Euc4`:
Constructs `Φ : SmoothAmbientIsotopy4D U` (where `U` contains `{‖X‖ ≤ 99/64 ∧ |α| ≤ π/4}`) such that:
1. `Φ` fixes `{‖X‖ ≥ 99/64 ∨ |α| ≥ π/4}` AND `{‖X - p_c'‖ ≤ 1/128}` pointwise at all times `t`,
2. For EVERY `X ∈ sphere p_c' (1/64)` and `|α| ≤ π/8`, `Φ.homeo 1 (X, α) = (p_c' + R_{3/2}(ω) • ω, α)`
   which satisfies **`‖X'‖ = 3/2`**!!
3. For EVERY `(X, α)` with `‖X - p_c'‖ ≥ 1/64` and `|α| ≤ π/8`, `Φ.homeo 1 (X, α)` stays on the
   EXACT SAME RAY `p_c' + r' • ω` with `r' ≥ R_{3/2}(ω)` (hence `‖X'‖ ≥ 3/2`) AND `r' ≤ max r (R_{99/64}(ω))`! -/
theorem exists_smoothBeltExpand4D {U : Set Euc4}
    (hU : {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4} ⊆ U) :
    ∃ Φ : SmoothAmbientIsotopy4D U,
      (∀ t (x : Euc4), ((99 / 64 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
        Φ.toAmbient.homeo t x = x) ∧
      (∀ (ω : Euc 3), ‖ω‖ = 1 → ∀ (α : ℝ), |α| ≤ Real.pi / 8 →
        let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
        let xin : Euc4 := WithLp.toLp 2 ![(pc + (1 / 64 : ℝ) • ω) 0, (pc + (1 / 64 : ℝ) • ω) 1,
          (pc + (1 / 64 : ℝ) • ω) 2, α]
        let xout : Euc4 := WithLp.toLp 2 ![(pc + beltRayRadius (3 / 2) (ω 2) • ω) 0,
          (pc + beltRayRadius (3 / 2) (ω 2) • ω) 1, (pc + beltRayRadius (3 / 2) (ω 2) • ω) 2, α]
        Φ.toAmbient.homeo 1 xin = xout) ∧
      (∀ (ω : Euc 3), ‖ω‖ = 1 → ∀ (r α : ℝ), (1 / 64 : ℝ) ≤ r → |α| ≤ Real.pi / 8 →
        let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
        let x : Euc4 := WithLp.toLp 2 ![(pc + r • ω) 0, (pc + r • ω) 1, (pc + r • ω) 2, α]
        ∃ r' : ℝ, beltRayRadius (3 / 2) (ω 2) ≤ r' ∧ r' ≤ max r (beltRayRadius (99 / 64) (ω 2)) ∧
          Φ.toAmbient.homeo 1 x = WithLp.toLp 2 ![(pc + r' • ω) 0, (pc + r' • ω) 1, (pc + r' • ω) 2, α]) := by
  let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
  let toX : Euc4 → Euc 3 := fun x => WithLp.toLp 2 ![x 0, x 1, x 2]
  have htoX_cd : ContDiff ℝ ∞ toX :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)
  let χ_α : ℝ → ℝ := fun α =>
    1 - Real.smoothTransition ((α ^ 2 - (Real.pi / 8) ^ 2) / ((Real.pi / 4) ^ 2 - (Real.pi / 8) ^ 2))
  have hχα_cd : ContDiff ℝ ∞ χ_α :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _))
  have hχα_one : ∀ α, |α| ≤ Real.pi / 8 → χ_α α = 1 := fun α hα => by
    dsimp only [χ_α]
    have hden : 0 < (Real.pi / 4) ^ 2 - (Real.pi / 8) ^ 2 := by nlinarith [Real.pi_pos]
    have hnum : α ^ 2 - (Real.pi / 8) ^ 2 ≤ 0 := by rw [← sq_abs]; nlinarith [abs_nonneg α, Real.pi_pos]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le), sub_zero]
  have hχα_zero : ∀ α, Real.pi / 4 ≤ |α| → χ_α α = 0 := fun α hα => by
    dsimp only [χ_α]
    have hden : 0 < (Real.pi / 4) ^ 2 - (Real.pi / 8) ^ 2 := by nlinarith [Real.pi_pos]
    have h1 : 1 ≤ (α ^ 2 - (Real.pi / 8) ^ 2) / ((Real.pi / 4) ^ 2 - (Real.pi / 8) ^ 2) := by
      have hα2 : (Real.pi / 4) ^ 2 ≤ α ^ 2 := by
        rw [← sq_abs α]; nlinarith [abs_nonneg α, Real.pi_pos]
      rw [one_le_div hden]; linarith
    rw [Real.smoothTransition.one_of_one_le h1, sub_self]
  let K : Set Euc4 := {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4}
  have hK_comp : IsCompact K := by
    have hcl : IsClosed K :=
      (isClosed_le ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.pow 2)).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.pow 2)) continuous_const).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs continuous_const)
    have hsub : K ⊆ Metric.closedBall (0 : Euc4) (2 + Real.pi) := fun x ⟨h1, h2⟩ => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + (x 3) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]; ring
      have h3 : (x 3) ^ 2 ≤ (Real.pi / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 3), Real.pi_pos]
      nlinarith [norm_nonneg x, Real.pi_pos]
    exact (isCompact_closedBall _ _).of_isClosed_subset hcl hsub
  -- Construct a smooth radial bump `V : Euc4 → Euc4` equal to `0` on `‖X - pc‖ ≤ 1/128` AND on
  -- `‖X‖ ≥ 99/64 ∨ |α| ≥ π/4`, and equal to `(R_{3/2}(ω) - 1/64) • ω` on `‖X - pc‖ ∈ [1/64, R_{3/2}(ω)]`, `|α| ≤ π/8`!
  -- Wait: use `N` steps of `r ↦ r + (1/N) * χ_α(α) * B(r, ω) * (R_{3/2}(ω) - 1/64)` where
  -- `B(r, ω) = smoothTransition((r - 1/128)/(1/128)) * (1 - smoothTransition((r - R_{3/2}(ω))/(R_{99/64}(ω) - R_{3/2}(ω))))`!
  -- CHECK `B(r, ω)`:
  -- - On `r ∈ [1/64, R_{3/2}(ω)]`: **`B(r, ω) = 1` IDENTICALLY!!**
  -- - On `r ≤ 1/128`: `B(r, ω) = 0` (smooth at `pc`!)!
  -- - On `r ≥ R_{99/64}(ω)` (which is `‖X‖ ≥ 99/64`!): `B(r, ω) = 0` (supported inside `K`!)!
  -- - For ALL `r`: `0 ≤ B(r, ω) ≤ 1`, AND `V_step` is a SINGLE FIXED `C^∞` vector field independent of step `k`!
  let V : Euc4 → Euc4 := fun x =>
    let d := toX x - pc
    let r := ‖d‖
    if hr : r ≤ 1 / 128 then 0
    else
      let ω := r⁻¹ • d
      let R1 := beltRayRadius (3 / 2) (ω 2)
      let R2 := beltRayRadius (99 / 64) (ω 2)
      let B := Real.smoothTransition ((r - 3 / 256) / (1 / 256)) *
        (1 - Real.smoothTransition ((r - R1) / (R2 - R1)))
      let mag := χ_α (x 3) * B * (R1 - 1 / 64)
      WithLp.toLp 2 ![mag * ω 0, mag * ω 1, mag * ω 2, 0]
  have hV_cd : ContDiff ℝ ∞ V := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hlt : ‖toX x - pc‖ < 3 / 256
    · have hopen : IsOpen {y : Euc4 | ‖toX y - pc‖ < 3 / 256} :=
        isOpen_lt (htoX_cd.continuous.sub continuous_const).norm continuous_const
      have hev : V =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen.mem_nhds hlt] with y hy
        dsimp only [V]
        split_ifs with h1
        · rfl
        · have hle0 : (‖toX y - pc‖ - 3 / 256) / (1 / 256 : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith [show ‖toX y - pc‖ < 3 / 256 from hy]) (by norm_num)
          rw [Real.smoothTransition.zero_of_nonpos hle0, zero_mul, mul_zero, zero_mul]
          ext i; fin_cases i <;> simp
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hgt : 1 / 128 < ‖toX x - pc‖ := by linarith [not_lt.mp hlt]
      have hopen : IsOpen {y : Euc4 | 1 / 128 < ‖toX y - pc‖} :=
        isOpen_lt continuous_const (htoX_cd.continuous.sub continuous_const).norm
      have hne : toX x - pc ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hgt; linarith
      have hr_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => ‖toX y - pc‖) x :=
        (contDiffAt_norm ℝ hne).comp x (htoX_cd.contDiffAt.sub contDiffAt_const)
      have hω_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => ‖toX y - pc‖⁻¹ • (toX y - pc)) x :=
        ((contDiffAt_inv (𝕜 := ℝ) (by linarith : ‖toX x - pc‖ ≠ 0)).comp x hr_cd).smul
          (htoX_cd.contDiffAt.sub contDiffAt_const)
      have hω2_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => (‖toX y - pc‖⁻¹ • (toX y - pc)) 2) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp x hω_cd
      have hR_cd : ∀ R : ℝ, 47 / 32 < R →
          ContDiffAt ℝ ∞ (fun y : Euc4 => beltRayRadius R ((‖toX y - pc‖⁻¹ • (toX y - pc)) 2)) x := fun R hR => by
        unfold beltRayRadius
        have harg_ne : ((47 / 32 : ℝ) * (‖toX x - pc‖⁻¹ • (toX x - pc)) 2) ^ 2 + (R ^ 2 - (47 / 32 : ℝ) ^ 2) ≠ 0 := by
          have : 0 < R ^ 2 - (47 / 32 : ℝ) ^ 2 := by nlinarith
          positivity
        exact (contDiffAt_const.mul hω2_cd).add
          ((((contDiffAt_const.mul hω2_cd).pow 2).add contDiffAt_const).sqrt harg_ne)
      have hR1_cd := hR_cd (3 / 2) (by norm_num)
      have hR2_cd := hR_cd (99 / 64) (by norm_num)
      have hgap_ne : beltRayRadius (99 / 64) ((‖toX x - pc‖⁻¹ • (toX x - pc)) 2) -
          beltRayRadius (3 / 2) ((‖toX x - pc‖⁻¹ • (toX x - pc)) 2) ≠ 0 := by
        have hω1 : ‖‖toX x - pc‖⁻¹ • (toX x - pc)‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
        have hω2_le : |(‖toX x - pc‖⁻¹ • (toX x - pc)) 2| ≤ 1 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (‖toX x - pc‖⁻¹ • (toX x - pc)) (2 : Fin 3)).trans hω1.le
        linarith [beltRayRadius_gap hω2_le]
      have hB_cd : ContDiffAt ℝ ∞ (fun y : Euc4 =>
          Real.smoothTransition ((‖toX y - pc‖ - 3 / 256) / (1 / 256)) *
            (1 - Real.smoothTransition ((‖toX y - pc‖ - beltRayRadius (3 / 2) ((‖toX y - pc‖⁻¹ • (toX y - pc)) 2)) /
              (beltRayRadius (99 / 64) ((‖toX y - pc‖⁻¹ • (toX y - pc)) 2) -
                beltRayRadius (3 / 2) ((‖toX y - pc‖⁻¹ • (toX y - pc)) 2))))) x :=
        (Real.smoothTransition.contDiff.contDiffAt.comp x ((hr_cd.sub contDiffAt_const).div_const _)).mul
          (contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp x
            ((hr_cd.sub hR1_cd).div (hR2_cd.sub hR1_cd) hgap_ne)))
      have hmag_cd : ContDiffAt ℝ ∞ (fun y : Euc4 =>
          χ_α (y 3) *
            (Real.smoothTransition ((‖toX y - pc‖ - 3 / 256) / (1 / 256)) *
              (1 - Real.smoothTransition ((‖toX y - pc‖ - beltRayRadius (3 / 2) ((‖toX y - pc‖⁻¹ • (toX y - pc)) 2)) /
                (beltRayRadius (99 / 64) ((‖toX y - pc‖⁻¹ • (toX y - pc)) 2) -
                  beltRayRadius (3 / 2) ((‖toX y - pc‖⁻¹ • (toX y - pc)) 2))))) *
            (beltRayRadius (3 / 2) ((‖toX y - pc‖⁻¹ • (toX y - pc)) 2) - 1 / 64)) x :=
        ((hχα_cd.contDiffAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt).mul hB_cd).mul
          (hR1_cd.sub contDiffAt_const)
      have hcd_out : ContDiffAt ℝ ∞ (fun y : Euc4 =>
          let ω := ‖toX y - pc‖⁻¹ • (toX y - pc)
          let R1 := beltRayRadius (3 / 2) (ω 2)
          let R2 := beltRayRadius (99 / 64) (ω 2)
          let B := Real.smoothTransition ((‖toX y - pc‖ - 3 / 256) / (1 / 256)) *
            (1 - Real.smoothTransition ((‖toX y - pc‖ - R1) / (R2 - R1)))
          let mag := χ_α (y 3) * B * (R1 - 1 / 64)
          WithLp.toLp 2 ![mag * ω 0, mag * ω 1, mag * ω 2, 0]) x :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.contDiffAt.comp x
          (contDiffAt_pi.mpr fun i => by
            fin_cases i
            · exact hmag_cd.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp x hω_cd)
            · exact hmag_cd.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp x hω_cd)
            · exact hmag_cd.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp x hω_cd)
            · exact contDiffAt_const)
      have hev : V =ᶠ[𝓝 x] _ := by
        filter_upwards [hopen.mem_nhds hgt] with y hy
        dsimp only [V]; rw [dif_neg (not_le.mpr hy)]
      exact hcd_out.congr_of_eventuallyEq hev
  have hV_supp : ∀ x, x ∉ K → V x = 0 := fun x hx => by
    dsimp only [V]
    split_ifs with h1
    · rfl
    · push Not at h1
      by_cases hα : Real.pi / 4 ≤ |x 3|
      · rw [hχα_zero (x 3) hα, zero_mul, zero_mul]; ext i; fin_cases i <;> simp
      · push Not at hα
        have hXgt : (99 / 64 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
          by_contra hle; push Not at hle; exact hx ⟨hle, hα.le⟩
        have hX_norm : 99 / 64 < ‖toX x‖ := by
          have hsq : ‖toX x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [toX, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (toX x)]
        set r := ‖toX x - pc‖
        set ω := r⁻¹ • (toX x - pc)
        have hω1 : ‖ω‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
        have hω2_le : |ω 2| ≤ 1 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le ω (2 : Fin 3)).trans hω1.le
        have htoX_eq : toX x = pc + r • ω := by
          dsimp only [ω]; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul, add_sub_cancel]
        have hr_ge : beltRayRadius (99 / 64) (ω 2) ≤ r := by
          by_contra hlt; push Not at hlt
          -- By convexity of `closedBall 0 (99/64)` containing `pc` and `pc + R₂ • ω`, `‖pc + r • ω‖ ≤ 99/64`!
          have hR2_pos : 0 < beltRayRadius (99 / 64) (ω 2) := by
            linarith [(beltRayRadius_bounds (by norm_num : (47 / 32 : ℝ) < 99 / 64) hω2_le).1]
          have hpc_le : ‖pc‖ ≤ 99 / 64 := by
            have hsq : ‖pc‖ ^ 2 = (47 / 32 : ℝ) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [pc, Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg pc]
          have hR2_eq : ‖pc + beltRayRadius (99 / 64) (ω 2) • ω‖ = 99 / 64 :=
            beltRayRadius_sq_eq (by norm_num) ω hω1
          set t : ℝ := r / beltRayRadius (99 / 64) (ω 2)
          have ht0 : 0 ≤ t := div_nonneg (by linarith) hR2_pos.le
          have ht1 : t ≤ 1 := (div_le_one hR2_pos).mpr hlt.le
          have hconv : toX x = (1 - t) • pc + t • (pc + beltRayRadius (99 / 64) (ω 2) • ω) := by
            rw [smul_add, smul_smul, div_mul_cancel₀ r hR2_pos.ne', ← add_assoc, ← add_smul]
            simp [htoX_eq]
          have hle : ‖toX x‖ ≤ 99 / 64 := by
            rw [hconv]
            calc ‖(1 - t) • pc + t • (pc + beltRayRadius (99 / 64) (ω 2) • ω)‖
                ≤ ‖(1 - t) • pc‖ + ‖t • (pc + beltRayRadius (99 / 64) (ω 2) • ω)‖ := norm_add_le _ _
              _ = (1 - t) * ‖pc‖ + t * ‖pc + beltRayRadius (99 / 64) (ω 2) • ω‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
              _ ≤ (1 - t) * (99 / 64) + t * (99 / 64) := by rw [hR2_eq]; nlinarith
              _ = 99 / 64 := by ring
          linarith
        have hgap : 0 < beltRayRadius (99 / 64) (ω 2) - beltRayRadius (3 / 2) (ω 2) := by
          linarith [beltRayRadius_gap hω2_le]
        have hge1 : 1 ≤ (r - beltRayRadius (3 / 2) (ω 2)) /
            (beltRayRadius (99 / 64) (ω 2) - beltRayRadius (3 / 2) (ω 2)) :=
          (one_le_div hgap).mpr (by linarith)
        rw [Real.smoothTransition.one_of_one_le hge1, sub_self, mul_zero, mul_zero, zero_mul]
        ext i; fin_cases i <;> simp
  obtain ⟨M, hM_pos, hM_bound⟩ := exists_fderiv_bound_of_compact_support hK_comp V hV_cd hV_supp
  let N : ℕ := Nat.ceil (2 * M) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2M_le : 2 * M ≤ (N : ℝ) := by
    have := Nat.le_ceil (2 * M); push_cast [N]; linarith
  let V_step : Euc4 → Euc4 := fun x => ((N : ℝ)⁻¹) • V x
  have hVs_cd : ContDiff ℝ ∞ V_step := hV_cd.const_smul _
  have hVs_deriv : ∀ x : Euc4, ‖fderiv ℝ V_step x‖ ≤ 1 / 2 := fun x => by
    have hfd : fderiv ℝ V_step x = ((N : ℝ)⁻¹) • fderiv ℝ V x :=
      fderiv_const_smul (hV_cd.differentiable (by simp) x) _
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hN_pos, inv_mul_eq_div]
    rw [div_le_iff₀ hN_pos]; linarith [hM_bound x]
  have hVs_supp : ∀ x, x ∉ K → V_step x = 0 := fun x hx => by
    dsimp only [V_step]; rw [hV_supp x hx, smul_zero]
  let step : SmoothAmbientIsotopy4D U :=
    smoothIsotopyOfHalfContraction4D hU hK_comp V_step hVs_cd hVs_deriv hVs_supp
  let Φ : SmoothAmbientIsotopy4D U := SmoothAmbientIsotopy4D.compList (List.replicate N step)
  -- Action of 1 step along ray `(pc + r • ω, α)` for `r ≥ 1/64`, `|α| ≤ π/8`:
  let rayPt : Euc 3 → ℝ → ℝ → Euc4 := fun ω r α =>
    WithLp.toLp 2 ![(pc + r • ω) 0, (pc + r • ω) 1, (pc + r • ω) 2, α]
  let rayStep : ℝ → ℝ → ℝ := fun ω₂ r =>
    let R1 := beltRayRadius (3 / 2) ω₂
    let R2 := beltRayRadius (99 / 64) ω₂
    r + (N : ℝ)⁻¹ * ((1 - Real.smoothTransition ((r - R1) / (R2 - R1))) * (R1 - 1 / 64))
  have hstep_ray : ∀ (ω : Euc 3), ‖ω‖ = 1 → ∀ (r α : ℝ), 1 / 64 ≤ r → |α| ≤ Real.pi / 8 →
      step.toAmbient.homeo 1 (rayPt ω r α) = rayPt ω (rayStep (ω 2) r) α := fun ω hω r α hr hα => by
    rw [smoothIsotopyOfHalfContraction4D_apply_one]
    have hd : toX (rayPt ω r α) - pc = r • ω := by
      ext i; fin_cases i <;> simp [toX, rayPt, pc]
    have hr_norm : ‖toX (rayPt ω r α) - pc‖ = r := by
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hω, mul_one]
    have hω_eq : ‖toX (rayPt ω r α) - pc‖⁻¹ • (toX (rayPt ω r α) - pc) = ω := by
      rw [hr_norm, hd, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
    have hgt : ¬ (‖toX (rayPt ω r α) - pc‖ ≤ 1 / 128) := by rw [hr_norm]; linarith
    have hst1 : Real.smoothTransition ((r - 3 / 256) / (1 / 256 : ℝ)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    dsimp only [V_step, V]; rw [dif_neg hgt, hr_norm, hω_eq, hst1, one_mul]
    have h3 : (rayPt ω r α) 3 = α := rfl
    rw [h3, hχα_one α hα, one_mul]
    ext i; fin_cases i <;> simp [rayPt, rayStep, pc] <;> ring
  have hrayStep_mono : ∀ (ω : Euc 3), ‖ω‖ = 1 → ∀ (r₁ r₂ : ℝ), 1 / 64 ≤ r₁ → r₁ ≤ r₂ →
      rayStep (ω 2) r₁ ≤ rayStep (ω 2) r₂ := fun ω hω r₁ r₂ hr₁ hle => by
    -- Directly from `‖V_step (rayPt ω r₂ 0) - V_step (rayPt ω r₁ 0)‖ ≤ (1/2) * ‖rayPt ω r₂ 0 - rayPt ω r₁ 0‖`!
    have hlip : ‖V_step (rayPt ω r₂ 0) - V_step (rayPt ω r₁ 0)‖ ≤ (1 / 2 : ℝ) * ‖rayPt ω r₂ 0 - rayPt ω r₁ 0‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderivWithin_le
        (fun z _ => (hVs_cd.differentiable (by simp) z).differentiableWithinAt)
        (fun z _ => by rw [fderivWithin_univ]; exact hVs_deriv z) (mem_univ _) (mem_univ _)
    have hdiff_in : ‖rayPt ω r₂ 0 - rayPt ω r₁ 0‖ = r₂ - r₁ := by
      have hsq : ‖rayPt ω r₂ 0 - rayPt ω r₁ 0‖ ^ 2 = (r₂ - r₁) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hω_sq : (ω 0) ^ 2 + (ω 1) ^ 2 + (ω 2) ^ 2 = 1 := by
          have h1 := EuclideanSpace.norm_sq_eq ω
          rw [hω, one_pow, Fin.sum_univ_three] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1.symm
        simp only [rayPt, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, sub_self, Real.norm_eq_abs, sq_abs]
        linear_combination (r₂ - r₁) ^ 2 * hω_sq
      nlinarith [norm_nonneg (rayPt ω r₂ 0 - rayPt ω r₁ 0)]
    have hV1 : V_step (rayPt ω r₁ 0) = rayPt ω (rayStep (ω 2) r₁) 0 - rayPt ω r₁ 0 := by
      have h := hstep_ray ω hω r₁ 0 hr₁ (by simp; linarith [Real.pi_pos])
      rw [smoothIsotopyOfHalfContraction4D_apply_one] at h
      exact eq_sub_of_add_eq' h
    have hV2 : V_step (rayPt ω r₂ 0) = rayPt ω (rayStep (ω 2) r₂) 0 - rayPt ω r₂ 0 := by
      have h := hstep_ray ω hω r₂ 0 (by linarith) (by simp; linarith [Real.pi_pos])
      rw [smoothIsotopyOfHalfContraction4D_apply_one] at h
      exact eq_sub_of_add_eq' h
    set δ₁ := rayStep (ω 2) r₁ - r₁
    set δ₂ := rayStep (ω 2) r₂ - r₂
    have hdiff_out : ‖V_step (rayPt ω r₂ 0) - V_step (rayPt ω r₁ 0)‖ = |δ₂ - δ₁| := by
      rw [hV2, hV1]
      have hsq : ‖(rayPt ω (rayStep (ω 2) r₂) 0 - rayPt ω r₂ 0) - (rayPt ω (rayStep (ω 2) r₁) 0 - rayPt ω r₁ 0)‖ ^ 2 =
          (δ₂ - δ₁) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hω_sq : (ω 0) ^ 2 + (ω 1) ^ 2 + (ω 2) ^ 2 = 1 := by
          have h1 := EuclideanSpace.norm_sq_eq ω
          rw [hω, one_pow, Fin.sum_univ_three] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1.symm
        simp only [rayPt, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, sub_self, Real.norm_eq_abs, sq_abs]
        dsimp only [δ₁, δ₂]
        linear_combination (rayStep (ω 2) r₂ - r₂ - (rayStep (ω 2) r₁ - r₁)) ^ 2 * hω_sq
      have hsq2 : |δ₂ - δ₁| ^ 2 = (δ₂ - δ₁) ^ 2 := sq_abs _
      nlinarith [norm_nonneg ((rayPt ω (rayStep (ω 2) r₂) 0 - rayPt ω r₂ 0) - (rayPt ω (rayStep (ω 2) r₁) 0 - rayPt ω r₁ 0)),
        abs_nonneg (δ₂ - δ₁)]
    rw [hdiff_out, hdiff_in] at hlip
    have habs := abs_le.mp hlip
    dsimp only [δ₁, δ₂] at habs; linarith
  have hrayStep_exact : ∀ (ω : Euc 3), ‖ω‖ = 1 → ∀ (r : ℝ), 1 / 64 ≤ r → r ≤ beltRayRadius (3 / 2) (ω 2) →
      rayStep (ω 2) r = r + (N : ℝ)⁻¹ * (beltRayRadius (3 / 2) (ω 2) - 1 / 64) := fun ω hω r hr hr1 => by
    have hω2_le : |ω 2| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le ω (2 : Fin 3)).trans hω.le
    have hgap : 0 < beltRayRadius (99 / 64) (ω 2) - beltRayRadius (3 / 2) (ω 2) := by linarith [beltRayRadius_gap hω2_le]
    dsimp only [rayStep]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hgap.le), sub_zero, one_mul]
  have hrayStep_fix : ∀ (ω : Euc 3), ‖ω‖ = 1 → ∀ (r : ℝ), beltRayRadius (99 / 64) (ω 2) ≤ r →
      rayStep (ω 2) r = r := fun ω hω r hr2 => by
    have hω2_le : |ω 2| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le ω (2 : Fin 3)).trans hω.le
    have hgap : 0 < beltRayRadius (99 / 64) (ω 2) - beltRayRadius (3 / 2) (ω 2) := by linarith [beltRayRadius_gap hω2_le]
    dsimp only [rayStep]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hgap).mpr (by linarith)), sub_self, zero_mul, mul_zero, add_zero]
  have hiter_exact : ∀ (k : ℕ) (ω : Euc 3), ‖ω‖ = 1 → ∀ (α : ℝ), |α| ≤ Real.pi / 8 → k ≤ N →
      (SmoothAmbientIsotopy4D.compList (List.replicate k step)).toAmbient.homeo 1 (rayPt ω (1 / 64) α) =
        rayPt ω (1 / 64 + ((k : ℝ) / (N : ℝ)) * (beltRayRadius (3 / 2) (ω 2) - 1 / 64)) α := by
    intro k
    induction k with
    | zero => intro ω _ α _ _; simp [SmoothAmbientIsotopy4D.compList_nil_one]
    | succ k ih =>
      intro ω hω α hα hkN
      -- Use reverse-list or simply track `k` steps then 1 step! Better: generalize starting `r`:
      have hω2_le : |ω 2| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le ω (2 : Fin 3)).trans hω.le
      have hR1_ge : 1 / 64 < beltRayRadius (3 / 2) (ω 2) := by
        linarith [(beltRayRadius_bounds (by norm_num : (47 / 32 : ℝ) < 3 / 2) hω2_le).1]
      have hiter_gen : ∀ (m : ℕ) (r : ℝ), 1 / 64 ≤ r →
          r + ((m : ℝ) / (N : ℝ)) * (beltRayRadius (3 / 2) (ω 2) - 1 / 64) ≤ beltRayRadius (3 / 2) (ω 2) →
          (SmoothAmbientIsotopy4D.compList (List.replicate m step)).toAmbient.homeo 1 (rayPt ω r α) =
            rayPt ω (r + ((m : ℝ) / (N : ℝ)) * (beltRayRadius (3 / 2) (ω 2) - 1 / 64)) α := by
        intro m
        induction m with
        | zero => intro r _ _; simp [SmoothAmbientIsotopy4D.compList_nil_one]
        | succ m ihm =>
          intro r hr hle
          rw [List.replicate_succ, SmoothAmbientIsotopy4D.compList_cons_one, hstep_ray ω hω r α hr hα]
          have hr_le : r ≤ beltRayRadius (3 / 2) (ω 2) := by
            have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (N : ℝ) * (beltRayRadius (3 / 2) (ω 2) - 1 / 64) :=
              mul_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le) (by linarith)
            linarith
          rw [hrayStep_exact ω hω r hr hr_le]
          have hr'_ge : 1 / 64 ≤ r + (N : ℝ)⁻¹ * (beltRayRadius (3 / 2) (ω 2) - 1 / 64) := by
            have : 0 ≤ (N : ℝ)⁻¹ * (beltRayRadius (3 / 2) (ω 2) - 1 / 64) :=
              mul_nonneg (inv_nonneg.mpr hN_pos.le) (by linarith)
            linarith
          have hr'_le : r + (N : ℝ)⁻¹ * (beltRayRadius (3 / 2) (ω 2) - 1 / 64) +
              ((m : ℝ) / (N : ℝ)) * (beltRayRadius (3 / 2) (ω 2) - 1 / 64) ≤ beltRayRadius (3 / 2) (ω 2) := by
            have heq : r + (N : ℝ)⁻¹ * (beltRayRadius (3 / 2) (ω 2) - 1 / 64) +
                ((m : ℝ) / (N : ℝ)) * (beltRayRadius (3 / 2) (ω 2) - 1 / 64) =
                r + (((m + 1 : ℕ) : ℝ) / (N : ℝ)) * (beltRayRadius (3 / 2) (ω 2) - 1 / 64) := by
              push_cast; field_simp [hN_pos.ne']; ring
            linarith
          rw [ihm _ hr'_ge hr'_le]
          congr 1; push_cast; field_simp [hN_pos.ne']; ring
      refine hiter_gen (k + 1) (1 / 64) le_rfl ?_
      have hk1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hkN)
      nlinarith
  have hiter_monotone : ∀ (k : ℕ) (ω : Euc 3), ‖ω‖ = 1 → ∀ (r α : ℝ), 1 / 64 ≤ r → |α| ≤ Real.pi / 8 →
      ∃ r' : ℝ, (rayStep (ω 2))^[k] (1 / 64) ≤ r' ∧ r' ≤ max r (beltRayRadius (99 / 64) (ω 2)) ∧
        r' = (rayStep (ω 2))^[k] r ∧
        (SmoothAmbientIsotopy4D.compList (List.replicate k step)).toAmbient.homeo 1 (rayPt ω r α) = rayPt ω r' α := by
    intro k
    induction k with
    | zero =>
      intro ω _ r α _ _
      exact ⟨r, by simp [hr], le_max_left _ _, rfl, SmoothAmbientIsotopy4D.compList_nil_one _⟩
    | succ k ih =>
      intro ω hω r α hr hα
      have hω2_le : |ω 2| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le ω (2 : Fin 3)).trans hω.le
      have hR1_ge : 1 / 64 < beltRayRadius (3 / 2) (ω 2) := by
        linarith [(beltRayRadius_bounds (by norm_num : (47 / 32 : ℝ) < 3 / 2) hω2_le).1]
      have hge164 : 1 / 64 ≤ rayStep (ω 2) r := by
        calc (1 / 64 : ℝ) ≤ 1 / 64 + (N : ℝ)⁻¹ * (beltRayRadius (3 / 2) (ω 2) - 1 / 64) := by
              have : 0 ≤ (N : ℝ)⁻¹ * (beltRayRadius (3 / 2) (ω 2) - 1 / 64) :=
                mul_nonneg (inv_nonneg.mpr hN_pos.le) (by linarith)
              linarith
          _ = rayStep (ω 2) (1 / 64) := (hrayStep_exact ω hω (1 / 64) le_rfl hR1_ge.le).symm
          _ ≤ rayStep (ω 2) r := hrayStep_mono ω hω (1 / 64) r le_rfl hr
      have hle_max : rayStep (ω 2) r ≤ max r (beltRayRadius (99 / 64) (ω 2)) := by
        calc rayStep (ω 2) r ≤ rayStep (ω 2) (max r (beltRayRadius (99 / 64) (ω 2))) :=
              hrayStep_mono ω hω r _ hr (le_max_left _ _)
          _ = max r (beltRayRadius (99 / 64) (ω 2)) := hrayStep_fix ω hω _ (le_max_right _ _)
      obtain ⟨r', hr'_lo, hr'_hi, hr'_eq, hcomp⟩ := ih ω hω (rayStep (ω 2) r) α hge164 hα
      have hlo_iter : (rayStep (ω 2))^[k + 1] (1 / 64) ≤ r' := by
        rw [Function.iterate_succ_apply, hr'_eq]
        have hstep_le : rayStep (ω 2) (1 / 64) ≤ rayStep (ω 2) r := hrayStep_mono ω hω (1 / 64) r le_rfl hr
        have hmono_k : ∀ (m : ℕ) (a b : ℝ), 1 / 64 ≤ a → a ≤ b →
            (rayStep (ω 2))^[m] a ≤ (rayStep (ω 2))^[m] b := by
          intro m
          induction m with
          | zero => intro a b _ hab; exact hab
          | succ m ihm =>
            intro a b ha hab
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
            have ha' : 1 / 64 ≤ rayStep (ω 2) a := by
              calc (1 / 64 : ℝ) ≤ rayStep (ω 2) (1 / 64) := by
                    rw [hrayStep_exact ω hω (1 / 64) le_rfl hR1_ge.le]
                    have : 0 ≤ (N : ℝ)⁻¹ * (beltRayRadius (3 / 2) (ω 2) - 1 / 64) :=
                      mul_nonneg (inv_nonneg.mpr hN_pos.le) (by linarith)
                    linarith
                _ ≤ rayStep (ω 2) a := hrayStep_mono ω hω (1 / 64) a le_rfl ha
            exact ihm _ _ ha' (hrayStep_mono ω hω a b ha hab)
        have h164' : 1 / 64 ≤ rayStep (ω 2) (1 / 64) := by
          rw [hrayStep_exact ω hω (1 / 64) le_rfl hR1_ge.le]
          have : 0 ≤ (N : ℝ)⁻¹ * (beltRayRadius (3 / 2) (ω 2) - 1 / 64) :=
            mul_nonneg (inv_nonneg.mpr hN_pos.le) (by linarith)
          linarith
        exact hmono_k k _ _ h164' hstep_le
      have hhi_iter : r' ≤ max r (beltRayRadius (99 / 64) (ω 2)) :=
        hr'_hi.trans (max_le hle_max (le_max_right _ _))
      refine ⟨r', hlo_iter, hhi_iter, by rw [Function.iterate_succ_apply, hr'_eq], ?_⟩
      rw [List.replicate_succ, SmoothAmbientIsotopy4D.compList_cons_one, hstep_ray ω hω r α hr hα, hcomp]
  have hfix : ∀ (k : ℕ) (t : ℝ) (x : Euc4), x ∉ K →
      (SmoothAmbientIsotopy4D.compList (List.replicate k step)).toAmbient.homeo t x = x := by
    intro k
    induction k with
    | zero => intro t x _; rfl
    | succ k ih =>
      intro t x hx
      rw [List.replicate_succ]
      unfold SmoothAmbientIsotopy4D.compList SmoothAmbientIsotopy4D.comp; dsimp only
      have hstep_fix : ∀ s : ℝ, step.toAmbient.homeo s x = x := fun s => by
        dsimp only [step, smoothIsotopyOfHalfContraction4D]
        change x + (max 0 (min 1 s)) • V_step x = x
        rw [hVs_supp x hx, smul_zero, add_zero]
      split_ifs
      · exact hstep_fix (2 * t)
      · rw [Homeomorph.trans_apply, hstep_fix 1]; exact ih (2 * t - 1) x hx
  refine ⟨Φ, fun t x hx => hfix N t x fun ⟨h1, h2⟩ => by rcases hx with h | h <;> linarith,
    fun ω hω α hα => ?_, fun ω hω r α hr hα => ?_⟩
  · have h1 := hiter_exact N ω hω α hα le_rfl
    simpa [div_self hN_pos.ne'] using h1
  · obtain ⟨r', hlo, hhi, _, hEq⟩ := hiter_monotone N ω hω r α hr hα
    have hiter_164 : (rayStep (ω 2))^[N] (1 / 64) = beltRayRadius (3 / 2) (ω 2) := by
      obtain ⟨r0, _, _, hr0_eq, hr0_pt⟩ := hiter_monotone N ω hω (1 / 64) 0 le_rfl (by simp; linarith [Real.pi_pos])
      have hex := hiter_exact N ω hω 0 (by simp; linarith [Real.pi_pos]) le_rfl
      rw [div_self hN_pos.ne', one_mul, add_sub_cancel] at hex
      have hpt : rayPt ω r0 0 = rayPt ω (beltRayRadius (3 / 2) (ω 2)) 0 := hr0_pt.symm.trans hex
      have hX : toX (rayPt ω r0 0) - pc = toX (rayPt ω (beltRayRadius (3 / 2) (ω 2)) 0) - pc := by
        rw [hpt]
      have hd1 : toX (rayPt ω r0 0) - pc = r0 • ω := by ext i; fin_cases i <;> simp [toX, rayPt, pc]
      have hd2 : toX (rayPt ω (beltRayRadius (3 / 2) (ω 2)) 0) - pc = beltRayRadius (3 / 2) (ω 2) • ω := by
        ext i; fin_cases i <;> simp [toX, rayPt, pc]
      rw [hd1, hd2] at hX
      have hne : ω ≠ 0 := by intro h0; rw [h0, norm_zero] at hω; norm_num at hω
      rw [← hr0_eq]; exact smul_left_injective ℝ hne hX
    exact ⟨r', hiter_164 ▸ hlo, hhi, hEq⟩

/-! ### Part 1B — Inverse, General `SO(4)` Givens Rotations, Local Graph Flattening & Dent Isotopy -/

/-- Inverse `SmoothAmbientIsotopy4D`: at every `t`, `homeo t = (A.toAmbient.homeo t).symm`!
Smoothness and bijective Fréchet derivative at `t = 1` follow directly from the `C^∞` Inverse
Function Theorem (`ContDiffAt.to_localInverse`). -/
def SmoothAmbientIsotopy4D.inv {U : Set Euc4}
    (A : SmoothAmbientIsotopy4D U) : SmoothAmbientIsotopy4D U := by
  let amb : AmbientIsotopy 4 U :=
    { homeo := fun t => (A.toAmbient.homeo t).symm
      homeo_zero := by rw [A.toAmbient.homeo_zero]; rfl
      continuous_apply := A.toAmbient.continuous_symm_apply
      continuous_symm_apply := by
        simpa only [Homeomorph.symm_symm] using A.toAmbient.continuous_apply
      exists_compact_support := by
        obtain ⟨K, hKU, hKc, hfix⟩ := A.toAmbient.exists_compact_support
        refine ⟨K, hKU, hKc, fun t x hx => ?_⟩
        apply (A.toAmbient.homeo t).injective
        rw [(A.toAmbient.homeo t).apply_symm_apply, hfix t x hx] }
  have hcd_inv : ContDiff ℝ ∞ (A.toAmbient.homeo 1).symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x := (A.toAmbient.homeo 1).symm y
    have hbij := A.bijective_fderiv_one x
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (A.toAmbient.homeo 1) x).toLinearMap hbij).toContinuousLinearEquiv
    have hfd : HasFDerivAt (A.toAmbient.homeo 1) (L : Euc4 →L[ℝ] Euc4) x :=
      (A.contDiff_one.differentiable (by simp) x).hasFDerivAt
    let hloc := A.contDiff_one.contDiffAt.toOpenPartialHomeomorph (A.toAmbient.homeo 1) hfd (by simp)
    have hcd_loc : ContDiffAt ℝ ∞ hloc.symm y := by
      have hcd_x : ContDiffAt ℝ ∞ (A.toAmbient.homeo 1) x := A.contDiff_one.contDiffAt
      have hxy : (A.toAmbient.homeo 1) x = y := (A.toAmbient.homeo 1).apply_symm_apply y
      have h := hcd_x.to_localInverse hfd (by simp)
      rwa [hxy] at h
    have hev : (A.toAmbient.homeo 1).symm =ᶠ[𝓝 y] hloc.symm := by
      have hy_tgt : y ∈ hloc.target := by
        have hxy : (A.toAmbient.homeo 1) x = y := (A.toAmbient.homeo 1).apply_symm_apply y
        rw [← hxy]; exact hloc.map_source (A.contDiff_one.contDiffAt.mem_toOpenPartialHomeomorph_source hfd (by simp))
      filter_upwards [hloc.open_target.mem_nhds hy_tgt] with z hz
      apply (A.toAmbient.homeo 1).injective
      rw [(A.toAmbient.homeo 1).apply_symm_apply]
      exact (hloc.right_inv hz).symm
    exact hcd_loc.congr_of_eventuallyEq hev
  refine
    { toAmbient := amb
      contDiff_one := hcd_inv
      bijective_fderiv_one := fun y => by
        let x := (A.toAmbient.homeo 1).symm y
        have hd1 : DifferentiableAt ℝ (A.toAmbient.homeo 1) x :=
          A.contDiff_one.differentiable (by simp) x
        have hd2 : DifferentiableAt ℝ (A.toAmbient.homeo 1).symm y :=
          hcd_inv.differentiable (by simp) y
        have hcomp : fderiv ℝ (A.toAmbient.homeo 1) x ∘L fderiv ℝ (A.toAmbient.homeo 1).symm y =
            ContinuousLinearMap.id ℝ Euc4 := by
          have hfc := fderiv_comp (f := (A.toAmbient.homeo 1).symm) (g := A.toAmbient.homeo 1) y hd1 hd2
          rw [← hfc]
          have hid : ((A.toAmbient.homeo 1) ∘ (A.toAmbient.homeo 1).symm) = id :=
            funext fun z => (A.toAmbient.homeo 1).apply_symm_apply z
          rw [hid, fderiv_id]
        have hinj : Function.Injective (fderiv ℝ (A.toAmbient.homeo 1).symm y) :=
          Function.LeftInverse.injective (g := fderiv ℝ (A.toAmbient.homeo 1) x) fun v => by
            simpa using congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v) hcomp
        exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩ }

lemma SmoothAmbientIsotopy4D.inv_apply_one {U : Set Euc4}
    (A : SmoothAmbientIsotopy4D U) (x : Euc4) :
    A.inv.toAmbient.homeo 1 x = (A.toAmbient.homeo 1).symm x := rfl

/-- Linear Givens rotation in the `(i, j)` coordinate 2-plane (`i ≠ j`) by angle `θ : ℝ` on `Euc4`. -/
def givensRot4D (i j : Fin 4) (θ : ℝ) (v : Euc4) : Euc4 :=
  WithLp.toLp 2 fun k : Fin 4 =>
    if k = i then Real.cos θ * v i - Real.sin θ * v j
    else if k = j then Real.sin θ * v i + Real.cos θ * v j
    else v k

lemma givensRot4D_norm {i j : Fin 4} (hij : i ≠ j) (θ : ℝ) (v : Euc4) :
    ‖givensRot4D i j θ v‖ = ‖v‖ := by
  have hsq : ‖givensRot4D i j θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hterm : ∀ k : Fin 4, ‖(givensRot4D i j θ v) k‖ ^ 2 =
        if k = i then (Real.cos θ * v i - Real.sin θ * v j) ^ 2
        else if k = j then (Real.sin θ * v i + Real.cos θ * v j) ^ 2
        else (v k) ^ 2 := fun k => by
      simp only [givensRot4D, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
      split_ifs <;> rfl
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hpair : (Real.cos θ * v i - Real.sin θ * v j) ^ 2 + (Real.sin θ * v i + Real.cos θ * v j) ^ 2 =
        v i ^ 2 + v j ^ 2 := by
      linear_combination (v i ^ 2 + v j ^ 2) * hcs
    simp_rw [hterm, Real.norm_eq_abs, sq_abs]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_four] <;> linarith
  nlinarith [norm_nonneg (givensRot4D i j θ v), norm_nonneg v]

lemma givensRot4D_add {i j : Fin 4} (hij : i ≠ j) (θ₁ θ₂ : ℝ) (v : Euc4) :
    givensRot4D i j θ₁ (givensRot4D i j θ₂ v) = givensRot4D i j (θ₁ + θ₂) v := by
  ext k
  simp only [givensRot4D, WithLp.ofLp_toLp]
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte, hij.symm, Real.cos_add, Real.sin_add]; ring
  · by_cases hkj : k = j
    · subst hkj; simp only [hij, hij.symm, ↓reduceIte, Real.cos_add, Real.sin_add]; ring
    · simp only [hki, hkj, ↓reduceIte]

lemma givensRot4D_zero {i j : Fin 4} (v : Euc4) : givensRot4D i j 0 v = v := by
  ext k; simp only [givensRot4D, WithLp.ofLp_toLp, Real.cos_zero, Real.sin_zero]
  split_ifs with h1 h2
  · subst h1; ring
  · subst h2; ring
  · rfl

lemma givensRot4D_linear {i j : Fin 4} (θ : ℝ) (u v : Euc4) (a : ℝ) :
    givensRot4D i j θ (u + a • v) = givensRot4D i j θ u + a • givensRot4D i j θ v := by
  ext k; simp only [givensRot4D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  split_ifs <;> ring

set_option maxHeartbeats 600000 in
/-- **Compactly Supported `C^∞` Givens `SO(4)` Rotation Diffeotopy (`smoothGivensRot4D`)**:
Rotates by angle `θ` in the `(i, j)` coordinate 2-plane (`i ≠ j`) around `c` inside `‖x - c‖ ≤ r / 2`,
while fixing `{‖x - c‖ ≥ r}` pointwise at all `t`! -/
def smoothGivensRot4D {U : Set Euc4} {i j : Fin 4} (hij : i ≠ j) (θ : ℝ)
    (c : Euc4) {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall c r ⊆ U) :
    SmoothAmbientIsotopy4D U := by
  let β : Euc4 → ℝ := fun x =>
    1 - Real.smoothTransition ((‖x - c‖ ^ 2 - (r / 2) ^ 2) / (r ^ 2 - (r / 2) ^ 2))
  have hden : 0 < r ^ 2 - (r / 2) ^ 2 := by nlinarith
  have hβ_cd : ContDiff ℝ ∞ β := by
    have hnsq : ContDiff ℝ ∞ (fun x : Euc4 => ‖x - c‖ ^ 2) := by
      have heq : (fun x : Euc4 => ‖x - c‖ ^ 2) = fun x => ∑ k : Fin 4, ((x - c) k) ^ 2 := by
        funext x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact ContDiff.sum fun k _ =>
        (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp (contDiff_id.sub contDiff_const)).pow 2)
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp ((hnsq.sub contDiff_const).div_const _))
  have hβ_zero : ∀ x, r ≤ ‖x - c‖ → β x = 0 := fun x hx => by
    dsimp only [β]
    have h1 : 1 ≤ (‖x - c‖ ^ 2 - (r / 2) ^ 2) / (r ^ 2 - (r / 2) ^ 2) := by
      rw [one_le_div hden]; nlinarith [norm_nonneg (x - c)]
    rw [Real.smoothTransition.one_of_one_le h1, sub_self]
  let rot : ℝ → Euc4 → Euc4 := fun s x => c + givensRot4D i j (s * θ * β x) (x - c)
  have hrot_norm : ∀ s x, ‖rot s x - c‖ = ‖x - c‖ := fun s x => by
    dsimp only [rot]; rw [add_sub_cancel_left]; exact givensRot4D_norm hij _ _
  have hrot_β : ∀ s x, β (rot s x) = β x := fun s x => by dsimp only [β]; rw [hrot_norm]
  have hrot_comp : ∀ s₁ s₂ x, rot s₁ (rot s₂ x) = rot (s₁ + s₂) x := fun s₁ s₂ x => by
    dsimp only [rot]; rw [hrot_β s₂ x, add_sub_cancel_left, givensRot4D_add hij]
    congr 2; ring
  have hrot_zero : ∀ x, rot 0 x = x := fun x => by
    dsimp only [rot]; rw [zero_mul, zero_mul, givensRot4D_zero, add_sub_cancel]
  have hrot_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => rot p.1 p.2) := by
    have hα : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => p.1 * θ * β p.2) :=
      (contDiff_fst.mul contDiff_const).mul (hβ_cd.comp contDiff_snd)
    have hv : ∀ k : Fin 4, ContDiff ℝ ∞ (fun p : ℝ × Euc4 => (p.2 - c) k) := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp (contDiff_snd.sub contDiff_const)
    have hpi : ContDiff ℝ ∞ (fun p : ℝ × Euc4 => fun k : Fin 4 =>
        if k = i then Real.cos (p.1 * θ * β p.2) * (p.2 - c) i - Real.sin (p.1 * θ * β p.2) * (p.2 - c) j
        else if k = j then Real.sin (p.1 * θ * β p.2) * (p.2 - c) i + Real.cos (p.1 * θ * β p.2) * (p.2 - c) j
        else (p.2 - c) k) :=
      contDiff_pi.mpr fun k => by
        by_cases hki : k = i
        · simp only [if_pos hki]
          exact ((Real.contDiff_cos.comp hα).mul (hv i)).sub ((Real.contDiff_sin.comp hα).mul (hv j))
        · by_cases hkj : k = j
          · simp only [if_neg hki, if_pos hkj]
            exact ((Real.contDiff_sin.comp hα).mul (hv i)).add ((Real.contDiff_cos.comp hα).mul (hv j))
          · simp only [if_neg hki, if_neg hkj]; exact hv k
    exact contDiff_const.add ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp hpi)
  let amb : AmbientIsotopy 4 U :=
    { homeo := fun t =>
        { toFun := rot t
          invFun := rot (-t)
          left_inv := fun x => by rw [hrot_comp, neg_add_cancel, hrot_zero]
          right_inv := fun x => by rw [hrot_comp, add_neg_cancel, hrot_zero]
          continuous_toFun := hrot_cd.continuous.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hrot_cd.continuous.comp (continuous_const.prodMk continuous_id) }
      homeo_zero := Homeomorph.ext hrot_zero
      continuous_apply := hrot_cd.continuous
      continuous_symm_apply := hrot_cd.continuous.comp (continuous_fst.neg.prodMk continuous_snd)
      exists_compact_support := ⟨Metric.closedBall c r, hball, isCompact_closedBall c r, fun t x hx => by
        have hge : r ≤ ‖x - c‖ := by rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx; exact hx.le
        dsimp only [rot]; rw [hβ_zero x hge, mul_zero, givensRot4D_zero, add_sub_cancel]⟩ }
  refine
    { toAmbient := amb
      contDiff_one := hrot_cd.comp (contDiff_const.prodMk contDiff_id)
      bijective_fderiv_one := fun x => by
        have hcd1 : ContDiff ℝ ∞ (rot 1) := hrot_cd.comp (contDiff_const.prodMk contDiff_id)
        have hcdm1 : ContDiff ℝ ∞ (rot (-1)) := hrot_cd.comp (contDiff_const.prodMk contDiff_id)
        have hd1 : DifferentiableAt ℝ (rot 1) x := hcd1.differentiable (by simp) x
        have hdm1 : DifferentiableAt ℝ (rot (-1)) (rot 1 x) := hcdm1.differentiable (by simp) (rot 1 x)
        have hcomp : fderiv ℝ (rot (-1)) (rot 1 x) ∘L fderiv ℝ (rot 1) x = ContinuousLinearMap.id ℝ Euc4 := by
          rw [← fderiv_comp x hdm1 hd1]
          have hid : (rot (-1) ∘ rot 1) = id := funext fun y => by
            change rot (-1) (rot 1 y) = y; rw [hrot_comp, neg_add_cancel, hrot_zero]
          rw [hid, fderiv_id]
        have hinj : Function.Injective (fderiv ℝ (rot 1) x) :=
          Function.LeftInverse.injective (g := fderiv ℝ (rot (-1)) (rot 1 x)) fun v => by
            simpa using congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v) hcomp
        exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩ }

lemma smoothGivensRot4D_apply_inner {U : Set Euc4} {i j : Fin 4} (hij : i ≠ j) (θ : ℝ)
    (c : Euc4) {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall c r ⊆ U)
    {x : Euc4} (hx : ‖x - c‖ ≤ r / 2) :
    (smoothGivensRot4D hij θ c hr hball).toAmbient.homeo 1 x = c + givensRot4D i j θ (x - c) := by
  unfold smoothGivensRot4D; dsimp only
  have hden : 0 < r ^ 2 - (r / 2) ^ 2 := by nlinarith
  have hnum : ‖x - c‖ ^ 2 - (r / 2) ^ 2 ≤ 0 := by nlinarith [norm_nonneg (x - c)]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le), sub_zero, one_mul, mul_one]

lemma smoothGivensRot4D_apply_other {U : Set Euc4} {i j : Fin 4} (hij : i ≠ j) (θ : ℝ)
    (c : Euc4) {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall c r ⊆ U)
    (t : ℝ) (x : Euc4) {k : Fin 4} (hki : k ≠ i) (hkj : k ≠ j) :
    (smoothGivensRot4D hij θ c hr hball).toAmbient.homeo t x k = x k := by
  unfold smoothGivensRot4D; dsimp only
  simp [givensRot4D, hki, hkj, PiLp.add_apply, PiLp.sub_apply]

lemma smoothGivensRot4D_norm {U : Set Euc4} {i j : Fin 4} (hij : i ≠ j) (θ : ℝ)
    (c : Euc4) {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall c r ⊆ U)
    (t : ℝ) (x : Euc4) :
    ‖(smoothGivensRot4D hij θ c hr hball).toAmbient.homeo t x - c‖ = ‖x - c‖ := by
  unfold smoothGivensRot4D; dsimp only
  rw [add_sub_cancel_left]; exact givensRot4D_norm hij _ (x - c)

/-- **Horizontal `SO(3)` Alignment Fixing `x 2` Identically (`exists_SO3_align_e0e1_fix_x2`)**:
Given orthonormal `w₀, w₁ ∈ Euc4` with `w₀ 2 = 0` and `w₁ 2 = 0`, aligns `w₀ ↦ e₀`, `w₁ ↦ e₁` via
3 Givens rotations in `(1,3), (0,1), (1,3)`, fixing `x 2` IDENTICALLY at EVERY `t, x`! -/
theorem exists_SO3_align_e0e1_fix_x2 {U : Set Euc4} (c : Euc4) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ U) (w₀ w₁ : Euc4)
    (hw₀ : ‖w₀‖ = 1) (hw₁ : ‖w₁‖ = 1) (horth : ⟪w₀, w₁⟫_ℝ = 0)
    (hw₀2 : w₀ 2 = 0) (hw₁2 : w₁ 2 = 0) :
    ∃ (Φ : SmoothAmbientIsotopy4D U) (Q : Euc4 ≃ₗᵢ[ℝ] Euc4),
      (∀ t x, r ≤ ‖x - c‖ → Φ.toAmbient.homeo t x = x) ∧
      (∀ t x, (Φ.toAmbient.homeo t x) 2 = x 2) ∧
      (∀ t x, ‖Φ.toAmbient.homeo t x - c‖ = ‖x - c‖) ∧
      (∀ x, ‖x - c‖ ≤ r / 2 → Φ.toAmbient.homeo 1 x = c + Q (x - c)) ∧
      (∀ v : Euc4, (Q v) 2 = v 2) ∧
      Q w₀ = EuclideanSpace.single (0 : Fin 4) 1 ∧
      Q w₁ = EuclideanSpace.single (1 : Fin 4) 1 := by
  obtain ⟨θ₁, h1z, _⟩ := exists_givens_zero_coord (i := (1 : Fin 4)) (j := 3) (by decide) w₀
  let u₁ := givensRot4D 1 3 θ₁ w₀
  obtain ⟨θ₂, h2z, h2p⟩ := exists_givens_zero_coord (i := (0 : Fin 4)) (j := 1) (by decide) u₁
  let u₂ := givensRot4D 0 1 θ₂ u₁
  have hu₂_eq : u₂ = EuclideanSpace.single (0 : Fin 4) 1 := by
    have h2_3 : u₂ 3 = 0 := by simp [u₂, givensRot4D, h1z]
    have h2_2 : u₂ 2 = 0 := by simp [u₂, u₁, givensRot4D, hw₀2]
    have h2_1 : u₂ 1 = 0 := h2z
    have hn : ‖u₂‖ = 1 := by rw [givensRot4D_norm (by decide), givensRot4D_norm (by decide), hw₀]
    have h0sq : u₂ 0 ^ 2 = 1 := by
      have hsq := congrArg (fun t : ℝ => t ^ 2) hn
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hsq
      simp [Real.norm_eq_abs, sq_abs, h2_1, h2_2, h2_3] at hsq; linarith
    have h0_eq : u₂ 0 = 1 := by nlinarith
    ext k; fin_cases k <;> simp [h0_eq, h2_1, h2_2, h2_3]
  let v₂ := givensRot4D 0 1 θ₂ (givensRot4D 1 3 θ₁ w₁)
  obtain ⟨θ₃, h3z, h3p⟩ := exists_givens_zero_coord (i := (1 : Fin 4)) (j := 3) (by decide) v₂
  let v₃ := givensRot4D 1 3 θ₃ v₂
  have hv₂_0 : v₂ 0 = 0 := by
    have h1 := givensRot4D_inner (by decide : (0 : Fin 4) ≠ 1) θ₂ u₁ (givensRot4D 1 3 θ₁ w₁)
    have h2 := givensRot4D_inner (by decide : (1 : Fin 4) ≠ 3) θ₁ w₀ w₁
    have h0 : ⟪u₂, v₂⟫_ℝ = 0 := by rw [h1, h2, horth]
    rw [hu₂_eq, EuclideanSpace.inner_single_left] at h0; simpa using h0
  have hv₃_eq : v₃ = EuclideanSpace.single (1 : Fin 4) 1 := by
    have h3_0 : v₃ 0 = 0 := by simp [v₃, givensRot4D, hv₂_0]
    have h3_2 : v₃ 2 = 0 := by simp [v₃, v₂, givensRot4D, hw₁2]
    have h3_3 : v₃ 3 = 0 := h3z
    have hn : ‖v₃‖ = 1 := by
      rw [givensRot4D_norm (by decide), givensRot4D_norm (by decide), givensRot4D_norm (by decide), hw₁]
    have h1sq : v₃ 1 ^ 2 = 1 := by
      have hsq := congrArg (fun t : ℝ => t ^ 2) hn
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hsq
      simp [Real.norm_eq_abs, sq_abs, h3_0, h3_2, h3_3] at hsq; linarith
    have h1_eq : v₃ 1 = 1 := by nlinarith
    ext k; fin_cases k <;> simp [h3_0, h1_eq, h3_2, h3_3]
  let Q1 := givensRot4DLI (by decide : (1 : Fin 4) ≠ 3) θ₁
  let Q2 := givensRot4DLI (by decide : (0 : Fin 4) ≠ 1) θ₂
  let Q3 := givensRot4DLI (by decide : (1 : Fin 4) ≠ 3) θ₃
  let Q : Euc4 ≃ₗᵢ[ℝ] Euc4 := Q1.trans (Q2.trans Q3)
  let Φ1 := smoothGivensRot4D (by decide : (1 : Fin 4) ≠ 3) θ₁ c hr hball
  let Φ2 := smoothGivensRot4D (by decide : (0 : Fin 4) ≠ 1) θ₂ c hr hball
  let Φ3 := smoothGivensRot4D (by decide : (1 : Fin 4) ≠ 3) θ₃ c hr hball
  let Φ : SmoothAmbientIsotopy4D U := Φ1.comp (Φ2.comp Φ3)
  have hcomp_x2 : ∀ (A B : SmoothAmbientIsotopy4D U),
      (∀ t x, (A.toAmbient.homeo t x) 2 = x 2) →
      (∀ t x, (B.toAmbient.homeo t x) 2 = x 2) →
      ∀ t x, ((A.comp B).toAmbient.homeo t x) 2 = x 2 := fun A B hA hB t x => by
    unfold SmoothAmbientIsotopy4D.comp; dsimp only; split_ifs
    · exact hA _ x
    · rw [Homeomorph.trans_apply, hB _ (A.toAmbient.homeo 1 x), hA 1 x]
  have hcomp_out : ∀ (A B : SmoothAmbientIsotopy4D U) (x : Euc4),
      (∀ t, A.toAmbient.homeo t x = x) → (∀ t, B.toAmbient.homeo t x = x) →
      ∀ t, (A.comp B).toAmbient.homeo t x = x := fun A B x hA hB t => by
    unfold SmoothAmbientIsotopy4D.comp; dsimp only; split_ifs
    · exact hA _
    · rw [Homeomorph.trans_apply, hA 1, hB _]
  have hΦ_out : ∀ t x, r ≤ ‖x - c‖ → Φ.toAmbient.homeo t x = x := fun t x hx =>
    hcomp_out Φ1 (Φ2.comp Φ3) x (fun s => smoothGivensRot4D_apply_outer _ _ _ _ _ s x hx)
      (hcomp_out Φ2 Φ3 x (fun s => smoothGivensRot4D_apply_outer _ _ _ _ _ s x hx)
        (fun s => smoothGivensRot4D_apply_outer _ _ _ _ _ s x hx)) t
  have hΦ_x2 : ∀ t x, (Φ.toAmbient.homeo t x) 2 = x 2 :=
    hcomp_x2 Φ1 (Φ2.comp Φ3)
      (fun t x => smoothGivensRot4D_apply_other (by decide) θ₁ c hr hball t x (by decide) (by decide))
      (hcomp_x2 Φ2 Φ3
        (fun t x => smoothGivensRot4D_apply_other (by decide) θ₂ c hr hball t x (by decide) (by decide))
        (fun t x => smoothGivensRot4D_apply_other (by decide) θ₃ c hr hball t x (by decide) (by decide)))
  have hcomp_norm : ∀ (A B : SmoothAmbientIsotopy4D U),
      (∀ t x, ‖A.toAmbient.homeo t x - c‖ = ‖x - c‖) →
      (∀ t x, ‖B.toAmbient.homeo t x - c‖ = ‖x - c‖) →
      ∀ t x, ‖(A.comp B).toAmbient.homeo t x - c‖ = ‖x - c‖ := fun A B hA hB t x => by
    unfold SmoothAmbientIsotopy4D.comp; dsimp only; split_ifs
    · exact hA _ x
    · rw [Homeomorph.trans_apply, hB _ (A.toAmbient.homeo 1 x), hA 1 x]
  have hΦ_norm : ∀ t x, ‖Φ.toAmbient.homeo t x - c‖ = ‖x - c‖ :=
    hcomp_norm Φ1 (Φ2.comp Φ3)
      (fun t x => smoothGivensRot4D_norm (by decide) θ₁ c hr hball t x)
      (hcomp_norm Φ2 Φ3
        (fun t x => smoothGivensRot4D_norm (by decide) θ₂ c hr hball t x)
        (fun t x => smoothGivensRot4D_norm (by decide) θ₃ c hr hball t x))
  refine ⟨Φ, Q, hΦ_out, hΦ_x2, hΦ_norm, fun x hx => ?_, fun v => ?_, ?_, ?_⟩
  · rw [SmoothAmbientIsotopy4D.comp_apply_one, SmoothAmbientIsotopy4D.comp_apply_one]
    rw [smoothGivensRot4D_apply_inner (by decide) θ₁ c hr hball hx]
    have hx1 : ‖(c + givensRot4D 1 3 θ₁ (x - c)) - c‖ ≤ r / 2 := by
      rw [add_sub_cancel_left, givensRot4D_norm (by decide)]; exact hx
    rw [smoothGivensRot4D_apply_inner (by decide) θ₂ c hr hball hx1, add_sub_cancel_left]
    have hx2 : ‖(c + givensRot4D 0 1 θ₂ (givensRot4D 1 3 θ₁ (x - c))) - c‖ ≤ r / 2 := by
      rw [add_sub_cancel_left, givensRot4D_norm (by decide), givensRot4D_norm (by decide)]; exact hx
    rw [smoothGivensRot4D_apply_inner (by decide) θ₃ c hr hball hx2, add_sub_cancel_left]; rfl
  · change (givensRot4D 1 3 θ₃ (givensRot4D 0 1 θ₂ (givensRot4D 1 3 θ₁ v))) 2 = v 2
    simp [givensRot4D]
  · change givensRot4D 1 3 θ₃ u₂ = EuclideanSpace.single (0 : Fin 4) 1
    rw [hu₂_eq]; ext k; fin_cases k <;> simp [givensRot4D]
  · exact hv₃_eq

lemma smoothGivensRot4D_fix_outer {U : Set Euc4} {i j : Fin 4} (hij : i ≠ j) (θ : ℝ)
    (c : Euc4) {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall c r ⊆ U)
    (t : ℝ) {x : Euc4} (hx : r ≤ ‖x - c‖) :
    (smoothGivensRot4D hij θ c hr hball).toAmbient.homeo t x = x := by
  unfold smoothGivensRot4D; dsimp only
  have hden : 0 < r ^ 2 - (r / 2) ^ 2 := by nlinarith
  have h1 : 1 ≤ (‖x - c‖ ^ 2 - (r / 2) ^ 2) / (r ^ 2 - (r / 2) ^ 2) := by
    rw [one_le_div hden]; nlinarith [norm_nonneg (x - c)]
  rw [Real.smoothTransition.one_of_one_le h1, sub_self, mul_zero, givensRot4D_zero, add_sub_cancel]

lemma exists_givens_zero_coord {i j : Fin 4} (hij : i ≠ j) (v : Euc4) :
    ∃ θ : ℝ, (givensRot4D i j θ v) j = 0 ∧ 0 ≤ (givensRot4D i j θ v) i := by
  let a := v i
  let b := v j
  let R := Real.sqrt (a ^ 2 + b ^ 2)
  by_cases hR : R = 0
  · refine ⟨0, ?_, ?_⟩
    · have hab : a ^ 2 + b ^ 2 = 0 := by
        have := congrArg (fun t : ℝ => t ^ 2) hR
        rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
      have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      simp [givensRot4D, hij, hij.symm, hb0, b]
    · have hab : a ^ 2 + b ^ 2 = 0 := by
        have := congrArg (fun t : ℝ => t ^ 2) hR
        rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
      have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      simp [givensRot4D, ha0, a]
  · have hR_pos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR)
    have hsq : (a / R) ^ 2 + (-b / R) ^ 2 = 1 := by
      have hRsq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hR_pos.ne']; linarith
    let z : Complex := ⟨a / R, -b / R⟩
    have hz_norm : ‖z‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      show Real.sqrt ((a / R) ^ 2 + (-b / R) ^ 2) = 1
      rw [hsq, Real.sqrt_one]
    let θ := Complex.arg z
    have hcos : Real.cos θ = a / R := by
      have h := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm)
      simpa [θ, hz_norm, z] using h
    have hsin : Real.sin θ = -b / R := by
      have h := Complex.sin_arg z
      simpa [θ, hz_norm, z] using h
    refine ⟨θ, ?_, ?_⟩
    · simp only [givensRot4D, WithLp.ofLp_toLp, hij.symm, ↓reduceIte, hcos, hsin]
      change (-b / R) * a + (a / R) * b = 0; ring
    · simp only [givensRot4D, WithLp.ofLp_toLp, ↓reduceIte, hcos, hsin]
      change 0 ≤ (a / R) * a - (-b / R) * b
      have : (a / R) * a - (-b / R) * b = (a ^ 2 + b ^ 2) / R := by ring
      rw [this]; positivity

/-- **Compactly Supported `SO(4)` Alignment of Any 2-Plane onto `span(e₀, e₁)` (`exists_smoothSO4_align_e0e1`)**:
Given any two orthonormal vectors `w₀, w₁ ∈ Euc4` and a ball `Metric.closedBall c r ⊆ U`, constructs a
`SmoothAmbientIsotopy4D U` supported in `Metric.closedBall c r` whose time-1 map is a rigid `SO(4)`
rotation `Q` on `Metric.closedBall c (r / 2)` carrying `w₀ ↦ e₀` and `w₁ ↦ e₁`! -/
theorem exists_smoothSO4_align_e0e1 {U : Set Euc4} (c : Euc4) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ U) (w₀ w₁ : Euc4)
    (hw₀ : ‖w₀‖ = 1) (hw₁ : ‖w₁‖ = 1) (horth : ⟪w₀, w₁⟫_ℝ = 0) :
    ∃ (Φ : SmoothAmbientIsotopy4D U) (Q : Euc4 ≃ₗᵢ[ℝ] Euc4),
      (∀ t x, r ≤ ‖x - c‖ → Φ.toAmbient.homeo t x = x) ∧
      (∀ x, ‖x - c‖ ≤ r / 2 → Φ.toAmbient.homeo 1 x = c + Q (x - c)) ∧
      Q w₀ = EuclideanSpace.single (0 : Fin 4) 1 ∧
      Q w₁ = EuclideanSpace.single (1 : Fin 4) 1 := by
  -- Step 1: Zero out coordinates 3, 2, 1 of `w₀` via 3 Givens rotations `(2,3), (1,2), (0,1)` -> `w₀ ↦ e₀`!
  obtain ⟨θ₁, h1z, _⟩ := exists_givens_zero_coord (i := (2 : Fin 4)) (j := 3) (by decide) w₀
  let u₁ := givensRot4D 2 3 θ₁ w₀
  obtain ⟨θ₂, h2z, _⟩ := exists_givens_zero_coord (i := (1 : Fin 4)) (j := 2) (by decide) u₁
  let u₂ := givensRot4D 1 2 θ₂ u₁
  obtain ⟨θ₃, h3z, h3p⟩ := exists_givens_zero_coord (i := (0 : Fin 4)) (j := 1) (by decide) u₂
  let u₃ := givensRot4D 0 1 θ₃ u₂
  have hu₃_eq : u₃ = EuclideanSpace.single (0 : Fin 4) 1 := by
    have h3_3 : u₃ 3 = 0 := by simp [u₃, u₂, givensRot4D, h1z]
    have h3_2 : u₃ 2 = 0 := by simp [u₃, givensRot4D, h2z]
    have h3_1 : u₃ 1 = 0 := h3z
    have hn : ‖u₃‖ = 1 := by
      rw [givensRot4D_norm (by decide), givensRot4D_norm (by decide), givensRot4D_norm (by decide), hw₀]
    have h0sq : u₃ 0 ^ 2 = 1 := by
      have hsq := congrArg (fun t : ℝ => t ^ 2) hn
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hsq
      simp [Real.norm_eq_abs, sq_abs, h3_1, h3_2, h3_3] at hsq; linarith
    have h0 : u₃ 0 = 1 := by nlinarith [h3p]
    ext k; fin_cases k <;> simp [h0, h3_1, h3_2, h3_3, EuclideanSpace.single_apply]
  -- Step 2: Apply the same 3 rotations to `w₁`; its 0-th coordinate is `0` by orthogonality!
  let v₁ := givensRot4D 2 3 θ₁ w₁
  let v₂ := givensRot4D 1 2 θ₂ v₁
  let v₃ := givensRot4D 0 1 θ₃ v₂
  have hv₃_0 : v₃ 0 = 0 := by
    have hinner_rot : ∀ (i j : Fin 4) (hij : i ≠ j) (θ : ℝ) (a b : Euc4),
        ⟪givensRot4D i j θ a, givensRot4D i j θ b⟫_ℝ = ⟪a, b⟫_ℝ := fun i j hij θ a b => by
      have h1 := givensRot4D_norm hij θ (a + b)
      have h2 := givensRot4D_norm hij θ a
      have h3 := givensRot4D_norm hij θ b
      have hlin : givensRot4D i j θ (a + b) = givensRot4D i j θ a + givensRot4D i j θ b := by
        simpa [one_smul] using givensRot4D_linear θ a b 1
      rw [hlin] at h1
      have hsq1 := congrArg (fun t : ℝ => t ^ 2) h1
      rw [norm_add_sq_real, norm_add_sq_real, h2, h3] at hsq1; linarith
    have h0 : ⟪u₃, v₃⟫_ℝ = 0 := by
      rw [hinner_rot 0 1 (by decide), hinner_rot 1 2 (by decide), hinner_rot 2 3 (by decide), horth]
    rw [hu₃_eq] at h0
    rw [EuclideanSpace.inner_single_left] at h0; simpa using h0
  -- Step 3: Zero out coordinates 3 and 2 of `v₃` via `(2,3)` and `(1,2)` (both fix coordinate `0`!) -> `v₃ ↦ e₁`!
  obtain ⟨θ₄, h4z, _⟩ := exists_givens_zero_coord (i := (2 : Fin 4)) (j := 3) (by decide) v₃
  let v₄ := givensRot4D 2 3 θ₄ v₃
  obtain ⟨θ₅, h5z, h5p⟩ := exists_givens_zero_coord (i := (1 : Fin 4)) (j := 2) (by decide) v₄
  let v₅ := givensRot4D 1 2 θ₅ v₄
  have hv₅_eq : v₅ = EuclideanSpace.single (1 : Fin 4) 1 := by
    have h5_0 : v₅ 0 = 0 := by simp [v₅, v₄, givensRot4D, hv₃_0]
    have h5_3 : v₅ 3 = 0 := by simp [v₅, givensRot4D, h4z]
    have h5_2 : v₅ 2 = 0 := h5z
    have hn : ‖v₅‖ = 1 := by
      rw [givensRot4D_norm (by decide), givensRot4D_norm (by decide),
        givensRot4D_norm (by decide), givensRot4D_norm (by decide), givensRot4D_norm (by decide), hw₁]
    have h1sq : v₅ 1 ^ 2 = 1 := by
      have hsq := congrArg (fun t : ℝ => t ^ 2) hn
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hsq
      simp [Real.norm_eq_abs, sq_abs, h5_0, h5_2, h5_3] at hsq; linarith
    have h1 : v₅ 1 = 1 := by nlinarith [h5p]
    ext k; fin_cases k <;> simp [h5_0, h1, h5_2, h5_3, EuclideanSpace.single_apply]
  -- Compose the 5 Givens isotopies!
  let Φ₁ := smoothGivensRot4D (i := (2 : Fin 4)) (j := 3) (by decide) θ₁ c hr hball
  let Φ₂ := smoothGivensRot4D (i := (1 : Fin 4)) (j := 2) (by decide) θ₂ c hr hball
  let Φ₃ := smoothGivensRot4D (i := (0 : Fin 4)) (j := 1) (by decide) θ₃ c hr hball
  let Φ₄ := smoothGivensRot4D (i := (2 : Fin 4)) (j := 3) (by decide) θ₄ c hr hball
  let Φ₅ := smoothGivensRot4D (i := (1 : Fin 4)) (j := 2) (by decide) θ₅ c hr hball
  let Φ := SmoothAmbientIsotopy4D.compList [Φ₁, Φ₂, Φ₃, Φ₄, Φ₅]
  let mkLI : ∀ {i j : Fin 4}, i ≠ j → ℝ → (Euc4 ≃ₗᵢ[ℝ] Euc4) := fun {i j} hij θ =>
    { toFun := givensRot4D i j θ
      map_add' := fun a b => by simpa [one_smul] using givensRot4D_linear θ a b 1
      map_smul' := fun a b => by
        have h := givensRot4D_linear (i := i) (j := j) θ 0 b a
        have h0 : givensRot4D i j θ 0 = 0 := by ext k; simp [givensRot4D]
        simpa [h0] using h
      invFun := givensRot4D i j (-θ)
      left_inv := fun v => by rw [givensRot4D_add hij, neg_add_cancel, givensRot4D_zero]
      right_inv := fun v => by rw [givensRot4D_add hij, add_neg_cancel, givensRot4D_zero]
      norm_map' := givensRot4D_norm hij θ }
  let Q : Euc4 ≃ₗᵢ[ℝ] Euc4 :=
    ((((mkLI (by decide : (2 : Fin 4) ≠ 3) θ₁).trans (mkLI (by decide : (1 : Fin 4) ≠ 2) θ₂)).trans
      (mkLI (by decide : (0 : Fin 4) ≠ 1) θ₃)).trans (mkLI (by decide : (2 : Fin 4) ≠ 3) θ₄)).trans
      (mkLI (by decide : (1 : Fin 4) ≠ 2) θ₅)
  have hQ_fix_e0 : givensRot4D 1 2 θ₅ (givensRot4D 2 3 θ₄ (EuclideanSpace.single (0 : Fin 4) 1)) =
      EuclideanSpace.single (0 : Fin 4) 1 := by
    ext k; fin_cases k <;> simp [givensRot4D, EuclideanSpace.single_apply]
  have hfix : ∀ t x, r ≤ ‖x - c‖ → Φ.toAmbient.homeo t x = x := by
    have hcomp_fix : ∀ (A B : SmoothAmbientIsotopy4D U) (x : Euc4),
        (∀ s, A.toAmbient.homeo s x = x) → (∀ s, B.toAmbient.homeo s x = x) →
        ∀ s, (A.comp B).toAmbient.homeo s x = x := fun A B x hA hB s => by
      unfold SmoothAmbientIsotopy4D.comp; dsimp only; split_ifs
      · exact hA _
      · rw [Homeomorph.trans_apply, hA 1, hB _]
    intro t x hx
    exact hcomp_fix Φ₁ _ x (fun s => smoothGivensRot4D_fix_outer _ _ _ _ _ s hx)
      (hcomp_fix Φ₂ _ x (fun s => smoothGivensRot4D_fix_outer _ _ _ _ _ s hx)
        (hcomp_fix Φ₃ _ x (fun s => smoothGivensRot4D_fix_outer _ _ _ _ _ s hx)
          (hcomp_fix Φ₄ _ x (fun s => smoothGivensRot4D_fix_outer _ _ _ _ _ s hx)
            (hcomp_fix Φ₅ _ x (fun s => smoothGivensRot4D_fix_outer _ _ _ _ _ s hx)
              (fun _ => rfl))))) t
  refine ⟨Φ, Q, hfix, fun x hx => ?_, ?_, ?_⟩
  · simp only [Φ, SmoothAmbientIsotopy4D.compList_cons_one, SmoothAmbientIsotopy4D.compList_nil_one]
    rw [smoothGivensRot4D_apply_inner _ _ _ _ _ hx]
    have h1 : ‖c + givensRot4D 2 3 θ₁ (x - c) - c‖ ≤ r / 2 := by
      rw [add_sub_cancel_left, givensRot4D_norm (by decide)]; exact hx
    rw [smoothGivensRot4D_apply_inner _ _ _ _ _ h1, add_sub_cancel_left]
    have h2 : ‖c + givensRot4D 1 2 θ₂ (givensRot4D 2 3 θ₁ (x - c)) - c‖ ≤ r / 2 := by
      rw [add_sub_cancel_left, givensRot4D_norm (by decide), givensRot4D_norm (by decide)]; exact hx
    rw [smoothGivensRot4D_apply_inner _ _ _ _ _ h2, add_sub_cancel_left]
    have h3 : ‖c + givensRot4D 0 1 θ₃ (givensRot4D 1 2 θ₂ (givensRot4D 2 3 θ₁ (x - c))) - c‖ ≤ r / 2 := by
      rw [add_sub_cancel_left, givensRot4D_norm (by decide), givensRot4D_norm (by decide), givensRot4D_norm (by decide)]; exact hx
    rw [smoothGivensRot4D_apply_inner _ _ _ _ _ h3, add_sub_cancel_left]
    have h4 : ‖c + givensRot4D 2 3 θ₄ (givensRot4D 0 1 θ₃ (givensRot4D 1 2 θ₂ (givensRot4D 2 3 θ₁ (x - c)))) - c‖ ≤ r / 2 := by
      rw [add_sub_cancel_left, givensRot4D_norm (by decide), givensRot4D_norm (by decide),
        givensRot4D_norm (by decide), givensRot4D_norm (by decide)]; exact hx
    rw [smoothGivensRot4D_apply_inner _ _ _ _ _ h4, add_sub_cancel_left]; rfl
  · change givensRot4D 1 2 θ₅ (givensRot4D 2 3 θ₄ u₃) = _
    rw [hu₃_eq, hQ_fix_e0]
  · exact hv₅_eq

/-- **Exact `C^∞` Dent Isotopy (`exists_dentIsotopy4D`)**:
Supported inside `{x₀² + x₁² + x₃² ≤ (1/16)², 23/16 ≤ x₂ ≤ 105/64}` (strictly inside `{1 < ‖X‖ < 2, |α| < π/4}`!),
pushes the flat horizontal disc `{(x₀, x₁, 13/8, 0) : x₀² + x₁² ≤ (1/32)²}` vertically down onto
`{(x₀, x₁, dentProfile x₀ x₁, 0)}` — matching `exists_smoothBeltExpand4D` on the nose! -/
theorem exists_dentIsotopy4D {U : Set Euc4}
    (hU : {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 ∧
      23 / 16 ≤ x 2 ∧ x 2 ≤ 105 / 64} ⊆ U) :
    ∃ Φ : SmoothAmbientIsotopy4D U,
      (∀ t (x : Euc4),
        ((1 / 16 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ∨ x 2 < 23 / 16 ∨ 105 / 64 < x 2) →
        Φ.toAmbient.homeo t x = x) ∧
      (∀ (x₀ x₁ : ℝ),
        Φ.toAmbient.homeo 1 (WithLp.toLp 2 ![x₀, x₁, 13 / 8, 0]) =
          WithLp.toLp 2 ![x₀, x₁, dentProfile x₀ x₁, 0]) := by
  let χ₃ : ℝ → ℝ := fun u =>
    1 - Real.smoothTransition ((u ^ 2 - (1 / 32 : ℝ) ^ 2) / ((3 / 64 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2))
  have hden3 : (0 : ℝ) < (3 / 64 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2 := by norm_num
  have hχ₃_cd : ContDiff ℝ ∞ χ₃ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _))
  have hχ₃_zero_at : χ₃ 0 = 1 := by
    dsimp only [χ₃]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) hden3.le), sub_zero]
  have hχ₃_supp : ∀ u : ℝ, (3 / 64 : ℝ) ^ 2 ≤ u ^ 2 → χ₃ u = 0 := fun u hu => by
    dsimp only [χ₃]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hden3).mpr (by linarith)), sub_self]
  let H : Euc4 → ℝ := fun x => χ₃ (x 3) * (dentProfile (x 0) (x 1) - 13 / 8)
  have hH_cd : ContDiff ℝ ∞ H :=
    (hχ₃_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).mul
      ((dentProfile_contDiff.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff))).sub contDiff_const)
  have htr_eq : ∀ x : Euc4, (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i) ^ 2) =
      x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 := fun x => by
    rw [Fin.sum_univ_four]; simp
  have hBox : {x : Euc4 | (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i) ^ 2) ≤ (1 / 16 : ℝ) ^ 2 ∧
      23 / 16 ≤ x 2 ∧ x 2 ≤ 105 / 64} ⊆ U := by
    intro x ⟨h1, h2, h3⟩; rw [htr_eq] at h1; exact hU ⟨h1, h2, h3⟩
  have hH_indep : ∀ (x : Euc4) (s : ℝ), H (x + s • EuclideanSpace.single (2 : Fin 4) 1) = H x := fun x s => by
    dsimp only [H]; simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]
  have hH_supp : ∀ x : Euc4, (1 / 16 : ℝ) ^ 2 ≤ (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i) ^ 2) →
      H x = 0 := fun x hx => by
    rw [htr_eq] at hx
    dsimp only [H]
    by_cases h01 : (1 / 32 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2
    · rw [dentProfile_outside h01, sub_self, mul_zero]
    · have h3 : (3 / 64 : ℝ) ^ 2 ≤ x 3 ^ 2 := by nlinarith
      rw [hχ₃_supp (x 3) h3, zero_mul]
  obtain ⟨Φ, hΦ_push, hΦ_fix, _, _⟩ := smoothCoordPush4D (2 : Fin 4)
    (23 / 16) (93 / 64) (13 / 8) (105 / 64) (by norm_num) (by norm_num) (by norm_num)
    (1 / 16) (by norm_num) hBox H hH_cd hH_indep hH_supp
  refine ⟨Φ, fun t x hx => hΦ_fix t x (by rw [htr_eq]; exact hx), fun x₀ x₁ => ?_⟩
  let x : Euc4 := WithLp.toLp 2 ![x₀, x₁, 13 / 8, 0]
  have hHx : H x = dentProfile x₀ x₁ - 13 / 8 := by
    dsimp only [H, x]; simp [hχ₃_zero_at]
  have hbd := dentProfile_bounds x₀ x₁
  have h1 := hΦ_push x (fun s hs => by
    have hx2 : x 2 = 13 / 8 := rfl
    rw [hx2, hHx]
    constructor <;> nlinarith [hs.1, hs.2, hbd.1, hbd.2])
  rw [h1, hHx]
  ext i; fin_cases i <;> simp [x, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]

/-- **Local `C^∞` 2-Surface Graph Flattening Isotopy (`exists_graphFlattenIsotopy4D`)**:
Given a `C^∞` graph `u ↦ (u₀, u₁, g₀ u, g₁ u)` (`g : Euc 2 → Euc 2`, `g 0 = 0`, `‖g u‖ < r/4` on `‖u‖ ≤ r/2`)
centered at `0 ∈ Euc4`, constructs a `SmoothAmbientIsotopy4D U` supported in `Metric.closedBall 0 r`
sending `(u₀, u₁, g₀ u, g₁ u) ↦ (u₀, u₁, 0, 0)` for ALL `‖u‖ ≤ r / 4`! -/
theorem exists_graphFlattenIsotopy4D {U : Set Euc4} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : Euc4) r ⊆ U)
    (g : Euc 2 → Euc 2) (hg_cd : ContDiff ℝ ∞ g)
    (hg_bd : ∀ u : Euc 2, ‖u‖ ≤ r / 2 → |g u 0| ≤ r / 4 ∧ |g u 1| ≤ r / 4) :
    ∃ Φ : SmoothAmbientIsotopy4D U,
      (∀ t x, r < ‖x‖ → Φ.toAmbient.homeo t x = x) ∧
      (∀ u : Euc 2, ‖u‖ ≤ r / 4 →
        Φ.toAmbient.homeo 1 (WithLp.toLp 2 ![u 0, u 1, g u 0, g u 1]) =
          WithLp.toLp 2 ![u 0, u 1, 0, 0]) ∧
      (∀ x : Euc4, 0 ≤ g (WithLp.toLp 2 ![x 0, x 1]) 0 → g (WithLp.toLp 2 ![x 0, x 1]) 0 ≤ x 2 →
        0 ≤ (Φ.toAmbient.homeo 1 x) 2) := by
  let Rtr : ℝ := r / 2
  have hRtr_pos : 0 < Rtr := by positivity
  let a_lo : ℝ := -(r / 2)
  let a_min : ℝ := -(r / 4)
  let a_max : ℝ := r / 4
  let a_hi : ℝ := r / 2
  have hden : (0 : ℝ) < (r / 2) ^ 2 - (r / 4) ^ 2 := by nlinarith
  let χ : ℝ → ℝ := fun s =>
    1 - Real.smoothTransition ((s - (r / 4) ^ 2) / ((r / 2) ^ 2 - (r / 4) ^ 2))
  have hχ_cd : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hχ_one : ∀ s, s ≤ (r / 4) ^ 2 → χ s = 1 := fun s hs => by
    dsimp only [χ]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le), sub_zero]
  have hχ_zero : ∀ s, (r / 2) ^ 2 ≤ s → χ s = 0 := fun s hs => by
    dsimp only [χ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith)), sub_self]
  have hχ_mem : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1 := fun s => by
    dsimp only [χ]
    exact ⟨by linarith [Real.smoothTransition.le_one ((s - (r / 4) ^ 2) / ((r / 2) ^ 2 - (r / 4) ^ 2))],
           by linarith [Real.smoothTransition.nonneg ((s - (r / 4) ^ 2) / ((r / 2) ^ 2 - (r / 4) ^ 2))]⟩
  have hbox_sub : ∀ (dir : Fin 4),
      {x : Euc4 | (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i) ^ 2) ≤ Rtr ^ 2 ∧
        a_lo ≤ x dir ∧ x dir ≤ a_hi} ⊆ U := fun dir x ⟨h1, h2, h3⟩ => by
    apply hball; rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 = (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i) ^ 2) + (x dir) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have : ∀ i : Fin 4, ‖x i‖ ^ 2 = (if i = dir then (0 : ℝ) else (x i) ^ 2) + (if i = dir then (x i) ^ 2 else 0) :=
        fun i => by split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
      simp_rw [this]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    have hd : (x dir) ^ 2 ≤ (r / 2) ^ 2 := by nlinarith [h2, h3]
    nlinarith [norm_nonneg x, hsq, h1, hd]
  let proj01 : Euc4 → Euc 2 := fun x => WithLp.toLp 2 ![x 0, x 1]
  have hproj01_cd : ContDiff ℝ ∞ proj01 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff)
  -- Push 1 (`dir = 2`): flatten `x 2 = g(x₀, x₁) 0` to `0` (with cutoff in `x 0^2 + x 1^2 + x 3^2`)!
  have hden2 : (0 : ℝ) < (r / 2) ^ 2 - (3 * r / 8) ^ 2 := by nlinarith
  let χ₂ : ℝ → ℝ := fun s =>
    1 - Real.smoothTransition ((s - (3 * r / 8) ^ 2) / ((r / 2) ^ 2 - (3 * r / 8) ^ 2))
  have hχ₂_cd : ContDiff ℝ ∞ χ₂ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hχ₂_one : ∀ s, s ≤ (3 * r / 8) ^ 2 → χ₂ s = 1 := fun s hs => by
    dsimp only [χ₂]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden2.le), sub_zero]
  have hχ₂_zero : ∀ s, (r / 2) ^ 2 ≤ s → χ₂ s = 0 := fun s hs => by
    dsimp only [χ₂]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hden2).mpr (by linarith)), sub_self]
  let H₁ : Euc4 → ℝ := fun x => -(χ₂ (x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2) * (g (proj01 x) 0))
  have hH₁_cd : ContDiff ℝ ∞ H₁ :=
    ((hχ₂_cd.comp ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (hg_cd.comp hproj01_cd))).neg
  have htr2 : ∀ x : Euc4, (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i) ^ 2) =
      x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 := fun x => by rw [Fin.sum_univ_four]; simp; ring
  have hH₁_indep : ∀ (x : Euc4) (s : ℝ), H₁ (x + s • EuclideanSpace.single (2 : Fin 4) 1) = H₁ x := fun x s => by
    have hp : proj01 (x + s • EuclideanSpace.single (2 : Fin 4) 1) = proj01 x := by
      ext k; fin_cases k <;> simp [proj01, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
    dsimp only [H₁]; rw [hp]; simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
  have hH₁_supp : ∀ x : Euc4, Rtr ^ 2 ≤ (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i) ^ 2) →
      H₁ x = 0 := fun x hx => by
    rw [htr2] at hx; dsimp only [H₁]; rw [hχ₂_zero _ hx, zero_mul, neg_zero]
  obtain ⟨Φ₁, hΦ₁_push, hΦ₁_fix, _, hΦ₁_bd⟩ := smoothCoordPush4D (2 : Fin 4)
    a_lo a_min a_max a_hi (by dsimp [a_lo, a_min]; linarith) (by dsimp [a_min, a_max]; linarith)
    (by dsimp [a_max, a_hi]; linarith) Rtr hRtr_pos (hbox_sub 2) H₁ hH₁_cd hH₁_indep hH₁_supp
  -- Push 2 (`dir = 3`): flatten `x 3 = g(x₀, x₁) 1` to `0` (with cutoff in `x 0^2 + x 1^2 + x 2^2`)!
  let H₂ : Euc4 → ℝ := fun x => -(χ₂ (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (g (proj01 x) 1))
  have hH₂_cd : ContDiff ℝ ∞ H₂ :=
    ((hχ₂_cd.comp ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.pow 2))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (hg_cd.comp hproj01_cd))).neg
  have htr3 : ∀ x : Euc4, (∑ i : Fin 4, if i = (3 : Fin 4) then (0 : ℝ) else (x i) ^ 2) =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := fun x => by rw [Fin.sum_univ_four]; simp; ring
  have hH₂_indep : ∀ (x : Euc4) (s : ℝ), H₂ (x + s • EuclideanSpace.single (3 : Fin 4) 1) = H₂ x := fun x s => by
    have hp : proj01 (x + s • EuclideanSpace.single (3 : Fin 4) 1) = proj01 x := by
      ext k; fin_cases k <;> simp [proj01, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
    dsimp only [H₂]; rw [hp]; simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
  have hH₂_supp : ∀ x : Euc4, Rtr ^ 2 ≤ (∑ i : Fin 4, if i = (3 : Fin 4) then (0 : ℝ) else (x i) ^ 2) →
      H₂ x = 0 := fun x hx => by
    rw [htr3] at hx; dsimp only [H₂]; rw [hχ₂_zero _ hx, zero_mul, neg_zero]
  obtain ⟨Φ₂, hΦ₂_push, hΦ₂_fix, hΦ₂_other, _⟩ := smoothCoordPush4D (3 : Fin 4)
    a_lo a_min a_max a_hi (by dsimp [a_lo, a_min]; linarith) (by dsimp [a_min, a_max]; linarith)
    (by dsimp [a_max, a_hi]; linarith) Rtr hRtr_pos (hbox_sub 3) H₂ hH₂_cd hH₂_indep hH₂_supp
  refine ⟨Φ₁.comp Φ₂, fun t x hx => ?_, fun u hu => ?_, fun x hg0 hx2 => ?_⟩
  · have hfix_of : ∀ (dir : Fin 4),
        Rtr ^ 2 < (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i) ^ 2) ∨ x dir < a_lo ∨ a_hi < x dir := fun dir => by
      by_contra hnot; push Not at hnot
      have hsq : ‖x‖ ^ 2 = (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i) ^ 2) + (x dir) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have : ∀ i : Fin 4, ‖x i‖ ^ 2 = (if i = dir then (0 : ℝ) else (x i) ^ 2) + (if i = dir then (x i) ^ 2 else 0) :=
          fun i => by split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
        simp_rw [this]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
      have hd : (x dir) ^ 2 ≤ (r / 2) ^ 2 := by nlinarith [hnot.2.1, hnot.2.2]
      nlinarith [norm_nonneg x, hsq, hnot.1, hd]
    unfold SmoothAmbientIsotopy4D.comp; dsimp only; split_ifs
    · exact hΦ₁_fix _ x (hfix_of 2)
    · rw [Homeomorph.trans_apply, hΦ₁_fix 1 x (hfix_of 2), hΦ₂_fix _ x (hfix_of 3)]
  · rw [SmoothAmbientIsotopy4D.comp_apply_one]
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    have hg01 := hg_bd u (by linarith)
    have hbd0 : -(r / 4) ≤ g u 0 ∧ g u 0 ≤ r / 4 := abs_le.mp hg01.1
    have hbd1 : -(r / 4) ≤ g u 1 ∧ g u 1 ≤ r / 4 := abs_le.mp hg01.2
    let x₁ : Euc4 := WithLp.toLp 2 ![u 0, u 1, g u 0, g u 1]
    have hp1 : proj01 x₁ = u := by ext k; fin_cases k <;> rfl
    have hsq1 : x₁ 0 ^ 2 + x₁ 1 ^ 2 + x₁ 3 ^ 2 ≤ (3 * r / 8) ^ 2 := by
      have h0 : x₁ 0 = u 0 := rfl; have h1 : x₁ 1 = u 1 := rfl; have h3 : x₁ 3 = g u 1 := rfl
      rw [h0, h1, h3, hu_sq]
      nlinarith [norm_nonneg u, hbd1.1, hbd1.2]
    have hH₁x : H₁ x₁ = -(g u 0) := by
      dsimp only [H₁]; rw [hp1, hχ₂_one _ hsq1, one_mul]
    have hstep1 : Φ₁.toAmbient.homeo 1 x₁ = WithLp.toLp 2 ![u 0, u 1, 0, g u 1] := by
      rw [hΦ₁_push x₁ (fun s hs => by
        have hx2 : x₁ 2 = g u 0 := rfl
        rw [hx2, hH₁x]
        dsimp only [a_min, a_max]
        constructor <;> nlinarith [hs.1, hs.2, hbd0.1, hbd0.2])]
      rw [hH₁x]; ext k; fin_cases k <;> simp [x₁, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
    rw [hstep1]
    let x₂ : Euc4 := WithLp.toLp 2 ![u 0, u 1, 0, g u 1]
    have hp2 : proj01 x₂ = u := by ext k; fin_cases k <;> rfl
    have hsq2 : x₂ 0 ^ 2 + x₂ 1 ^ 2 + x₂ 2 ^ 2 ≤ (3 * r / 8) ^ 2 := by
      have h0 : x₂ 0 = u 0 := rfl; have h1 : x₂ 1 = u 1 := rfl; have h2 : x₂ 2 = 0 := rfl
      rw [h0, h1, h2, hu_sq]
      nlinarith [norm_nonneg u]
    have hH₂x : H₂ x₂ = -(g u 1) := by
      dsimp only [H₂]; rw [hp2, hχ₂_one _ hsq2, one_mul]
    rw [hΦ₂_push x₂ (fun s hs => by
      have hx3 : x₂ 3 = g u 1 := rfl
      rw [hx3, hH₂x]
      dsimp only [a_min, a_max]
      constructor <;> nlinarith [hs.1, hs.2, hbd1.1, hbd1.2])]
    rw [hH₂x]; ext k; fin_cases k <;> simp [x₂, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
  · rw [SmoothAmbientIsotopy4D.comp_apply_one, hΦ₂_other _ (2 : Fin 4) (by decide)]
    have hbd := (hΦ₁_bd x).1
    have hχ₂_le1 : χ₂ (x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2) ≤ 1 := by
      dsimp only [χ₂]; linarith [Real.smoothTransition.nonneg
        (((x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2) - (3 * r / 8) ^ 2) / ((r / 2) ^ 2 - (3 * r / 8) ^ 2))]
    have hχ₂_ge0 : 0 ≤ χ₂ (x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2) := by
      dsimp only [χ₂]; linarith [Real.smoothTransition.le_one
        (((x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2) - (3 * r / 8) ^ 2) / ((r / 2) ^ 2 - (3 * r / 8) ^ 2))]
    have hH₁_ge : -(g (proj01 x) 0) ≤ H₁ x := by dsimp only [H₁]; nlinarith
    have hH₁_le : H₁ x ≤ 0 := by dsimp only [H₁]; nlinarith
    rw [min_eq_right hH₁_le] at hbd
    linarith

/-! ### Part 1C — Planar Radial Expansion & Dent+BeltExpand Exact Geometry Lemmas -/

/-- **Smooth Planar Radial Expansion (`exists_smoothPlanarExpand4D`)**:
Supported inside the cylinder `{x | (x 0 - c 0)^2 + (x 1 - c 1)^2 ≤ r_out^2 ∧ |x 2 - c 2| ≤ h_z ∧ |x 3 - c 3| ≤ h_z}`,
expands the flat 2-disc `{(c 0 + u₀, c 1 + u₁, c 2, c 3) : u₀^2 + u₁^2 ≤ r₀^2}` linearly by factor
`r₁ / r₀ > 1` onto `{(c 0 + v₀, c 1 + v₁, c 2, c 3) : v₀^2 + v₁^2 ≤ r₁^2}` while preserving `{x 2 = c 2, x 3 = c 3}`! -/
theorem exists_smoothPlanarExpand4D {U : Set Euc4} (c : Euc4)
    {r₀ r₁ r_out h_z : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₁o : r₁ < r_out) (hhz : 0 < h_z)
    (hU : {x : Euc4 | (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 ≤ r_out ^ 2 ∧
      |x 2 - c 2| ≤ h_z ∧ |x 3 - c 3| ≤ h_z} ⊆ U) :
    ∃ Φ : SmoothAmbientIsotopy4D U,
      (∀ t (x : Euc4),
        (r_out ^ 2 < (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 ∨ h_z < |x 2 - c 2| ∨ h_z < |x 3 - c 3|) →
        Φ.toAmbient.homeo t x = x) ∧
      (∀ (u₀ u₁ x₂ x₃ : ℝ), u₀ ^ 2 + u₁ ^ 2 ≤ r₀ ^ 2 →
        |x₂ - c 2| ≤ h_z / 2 → |x₃ - c 3| ≤ h_z / 2 →
        Φ.toAmbient.homeo 1 (WithLp.toLp 2 ![c 0 + u₀, c 1 + u₁, x₂, x₃]) =
          WithLp.toLp 2 ![c 0 + (r₁ / r₀) * u₀, c 1 + (r₁ / r₀) * u₁, x₂, x₃]) ∧
      (∀ x : Euc4, (Φ.toAmbient.homeo 1 x) 2 = x 2 ∧ (Φ.toAmbient.homeo 1 x) 3 = x 3) := by
  let K : Set Euc4 := {x : Euc4 | (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 ≤ r_out ^ 2 ∧
    |x 2 - c 2| ≤ h_z ∧ |x 3 - c 3| ≤ h_z}
  have hK_cl : IsClosed K :=
    (isClosed_le ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.sub continuous_const).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.sub continuous_const).pow 2)) continuous_const).inter
      ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.sub continuous_const).abs continuous_const).inter
        (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.sub continuous_const).abs continuous_const))
  have hK_comp : IsCompact K := by
    refine (isCompact_closedBall c (r_out + 2 * h_z)).of_isClosed_subset hK_cl fun x ⟨h1, h2, h3⟩ => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖x - c‖ ^ 2 = (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 + (x 2 - c 2) ^ 2 + (x 3 - c 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
    have h2s : (x 2 - c 2) ^ 2 ≤ h_z ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 2 - c 2)]
    have h3s : (x 3 - c 3) ^ 2 ≤ h_z ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 3 - c 3)]
    nlinarith [norm_nonneg (x - c)]
  have hden_r : (0 : ℝ) < r_out ^ 2 - r₁ ^ 2 := by nlinarith
  have hden_z : (0 : ℝ) < h_z ^ 2 - (h_z / 2) ^ 2 := by nlinarith
  let χ_r : ℝ → ℝ := fun s => 1 - Real.smoothTransition ((s - r₁ ^ 2) / (r_out ^ 2 - r₁ ^ 2))
  let χ_z : ℝ → ℝ := fun s => 1 - Real.smoothTransition ((s - (h_z / 2) ^ 2) / (h_z ^ 2 - (h_z / 2) ^ 2))
  have hχr_cd : ContDiff ℝ ∞ χ_r :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hχz_cd : ContDiff ℝ ∞ χ_z :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hχr_one : ∀ s, s ≤ r₁ ^ 2 → χ_r s = 1 := fun s hs => by
    dsimp only [χ_r]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden_r.le), sub_zero]
  have hχr_zero : ∀ s, r_out ^ 2 ≤ s → χ_r s = 0 := fun s hs => by
    dsimp only [χ_r]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hden_r).mpr (by linarith)), sub_self]
  have hχz_one : ∀ s, s ≤ (h_z / 2) ^ 2 → χ_z s = 1 := fun s hs => by
    dsimp only [χ_z]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden_z.le), sub_zero]
  have hχz_supp : ∀ s, h_z ^ 2 ≤ s → χ_z s = 0 := fun s hs => by
    dsimp only [χ_z]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hden_z).mpr (by linarith)), sub_self]
  let V : Euc4 → Euc4 := fun x =>
    let w := χ_r ((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2) * χ_z ((x 2 - c 2) ^ 2) * χ_z ((x 3 - c 3) ^ 2)
    WithLp.toLp 2 ![w * (x 0 - c 0), w * (x 1 - c 1), 0, 0]
  have hV_cd : ContDiff ℝ ∞ V := by
    have hw : ContDiff ℝ ∞ (fun x : Euc4 =>
        χ_r ((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2) * χ_z ((x 2 - c 2) ^ 2) * χ_z ((x 3 - c 3) ^ 2)) :=
      ((hχr_cd.comp ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.sub contDiff_const).pow 2).add
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.sub contDiff_const).pow 2))).mul
        (hχz_cd.comp (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.sub contDiff_const).pow 2))).mul
        (hχz_cd.comp (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.sub contDiff_const).pow 2))
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact hw.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.sub contDiff_const)
    · exact hw.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.sub contDiff_const)
    · exact contDiff_const
    · exact contDiff_const
  have hV_supp : ∀ x, x ∉ K → V x = 0 := fun x hx => by
    have hor : r_out ^ 2 < (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 ∨ h_z < |x 2 - c 2| ∨ h_z < |x 3 - c 3| := by
      by_contra hnot; push Not at hnot; exact hx ⟨hnot.1, hnot.2.1, hnot.2.2⟩
    have hw0 : χ_r ((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2) * χ_z ((x 2 - c 2) ^ 2) * χ_z ((x 3 - c 3) ^ 2) = 0 := by
      rcases hor with h1 | h2 | h3
      · rw [hχr_zero _ h1.le, zero_mul, zero_mul]
      · have : h_z ^ 2 ≤ (x 2 - c 2) ^ 2 := by rw [← sq_abs (x 2 - c 2)]; nlinarith [abs_nonneg (x 2 - c 2), h2, hhz]
        rw [hχz_supp _ this, mul_zero, zero_mul]
      · have : h_z ^ 2 ≤ (x 3 - c 3) ^ 2 := by rw [← sq_abs (x 3 - c 3)]; nlinarith [abs_nonneg (x 3 - c 3), h3, hhz]
        rw [hχz_supp _ this, mul_zero]
    dsimp only [V]; rw [hw0]; ext i; fin_cases i <;> simp
  obtain ⟨M, hM_pos, hM_bd⟩ := exists_fderiv_bound_of_compact_support hK_comp V hV_cd hV_supp
  -- Choose `N ≥ 1` so `s := (r₁ / r₀)^(1 / N) - 1` satisfies `s * M ≤ 1 / 2`:
  let ratio : ℝ := r₁ / r₀
  have hratio_gt : 1 < ratio := (one_lt_div hr₀).mpr hr₀₁
  have hlog_pos : 0 < Real.log ratio := Real.log_pos hratio_gt
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (4 * Real.log ratio * (M + 1)))
  have hN_pos : (0 : ℝ) < N := lt_of_le_of_lt (le_trans (by norm_num) (le_max_left _ _)) hN_gt
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let α : ℝ := ratio ^ ((1 : ℝ) / (N : ℝ))
  let s : ℝ := α - 1
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by linarith) _
  have hs_pos : 0 < s := by
    dsimp only [s, α]; linarith [Real.one_lt_rpow hratio_gt (one_div_pos.mpr hN_pos)]
  have hlog_div : Real.log ratio / (N : ℝ) ≤ 1 / (4 * (M + 1)) := by
    have h1 : 4 * Real.log ratio * (M + 1) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    rw [div_le_div_iff₀ hN_pos (by positivity)]
    nlinarith
  have hs_le : s ≤ 1 / (2 * (M + 1)) := by
    have hα_eq : α = Real.exp (Real.log ratio / (N : ℝ)) := by
      dsimp only [α]; rw [Real.rpow_def_of_pos (by linarith), mul_one_div]
    have h1 : Real.log ratio / (N : ℝ) ≤ 1 / 2 := by
      have : 1 / (4 * (M + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hexp := Real.exp_bound (x := Real.log ratio / (N : ℝ)) (n := 1) (by
      rw [abs_of_nonneg (div_nonneg hlog_pos.le hN_pos.le)]; linarith) (by norm_num)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one] at hexp
    have habs := abs_sub_le_iff.mp hexp
    dsimp only [s]; rw [hα_eq]
    have h2 : Real.log ratio / (N : ℝ) * ((1 + 1) / ((1 : ℝ) * 1)) = 2 * (Real.log ratio / (N : ℝ)) := by ring
    have h3 : |Real.log ratio / (N : ℝ)| = Real.log ratio / (N : ℝ) :=
      abs_of_nonneg (div_nonneg hlog_pos.le hN_pos.le)
    rw [h3] at habs
    have h4 : Real.exp (Real.log ratio / (N : ℝ)) - 1 ≤ 2 * (Real.log ratio / (N : ℝ)) := by linarith [habs.1]
    have h5 : 2 * (1 / (4 * (M + 1))) = 1 / (2 * (M + 1)) := by field_simp [show (M + 1) ≠ 0 by linarith]; ring
    linarith
  have hsM_le : ∀ x : Euc4, ‖fderiv ℝ (fun y => s • V y) x‖ ≤ 1 / 2 := fun x => by
    change ‖fderiv ℝ (s • V) x‖ ≤ 1 / 2
    rw [fderiv_const_smul (hV_cd.differentiable (by simp) x), norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    have h1 : s * M ≤ (1 / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right hs_le hM_pos.le
    have h2 : (1 / (2 * (M + 1))) * M ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left (hM_bd x) hs_pos.le) (le_trans h1 h2)
  let Φ_step : SmoothAmbientIsotopy4D U :=
    smoothIsotopyOfHalfContraction4D hU hK_comp (fun y => s • V y)
      (hV_cd.const_smul s) hsM_le (fun x hx => by rw [hV_supp x hx, smul_zero])
  let Φ : SmoothAmbientIsotopy4D U := SmoothAmbientIsotopy4D.compList (List.replicate N Φ_step)
  have hcomp_fix : ∀ (k : ℕ) (t : ℝ) (x : Euc4), x ∉ K →
      (SmoothAmbientIsotopy4D.compList (List.replicate k Φ_step)).toAmbient.homeo t x = x := by
    intro k
    induction k with
    | zero => intro t x _; simp [SmoothAmbientIsotopy4D.compList, SmoothAmbientIsotopy4D.refl, AmbientIsotopy.refl]
    | succ k ih =>
      intro t x hx
      change (Φ_step.comp (SmoothAmbientIsotopy4D.compList (List.replicate k Φ_step))).toAmbient.homeo t x = x
      unfold SmoothAmbientIsotopy4D.comp; dsimp only; split_ifs
      · dsimp only [Φ_step]; unfold smoothIsotopyOfHalfContraction4D; dsimp only
        rw [globalIsotopyOfHalfContraction_apply, hV_supp x hx, smul_zero, smul_zero, add_zero]
      · have h1 : Φ_step.toAmbient.homeo 1 x = x := by
          rw [smoothIsotopyOfHalfContraction4D_apply_one, hV_supp x hx, smul_zero, add_zero]
        rw [Homeomorph.trans_apply, h1]; exact ih _ x hx
  have hstep_disc : ∀ (k : ℕ) (u₀ u₁ x₂ x₃ : ℝ), (α ^ k) ^ 2 * (u₀ ^ 2 + u₁ ^ 2) ≤ r₁ ^ 2 →
      |x₂ - c 2| ≤ h_z / 2 → |x₃ - c 3| ≤ h_z / 2 →
      (SmoothAmbientIsotopy4D.compList (List.replicate k Φ_step)).toAmbient.homeo 1
        (WithLp.toLp 2 ![c 0 + u₀, c 1 + u₁, x₂, x₃]) =
      WithLp.toLp 2 ![c 0 + α ^ k * u₀, c 1 + α ^ k * u₁, x₂, x₃] := by
    intro k
    induction k with
    | zero =>
      intro u₀ u₁ x₂ x₃ _ _ _
      simp [SmoothAmbientIsotopy4D.compList_nil_one]
    | succ k ih =>
      intro u₀ u₁ x₂ x₃ hrad hx2 hx3
      rw [List.replicate_succ, SmoothAmbientIsotopy4D.compList_cons_one]
      have hα_ge1 : 1 ≤ α := by linarith
      have hα_sq_ge1 : 1 ≤ (α ^ (k + 1)) ^ 2 := by
        have : 1 ≤ α ^ (k + 1) := one_le_pow₀ hα_ge1
        nlinarith
      have hu_r1 : u₀ ^ 2 + u₁ ^ 2 ≤ r₁ ^ 2 := by nlinarith [sq_nonneg u₀, sq_nonneg u₁]
      have hx2_sq : (x₂ - c 2) ^ 2 ≤ (h_z / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x₂ - c 2)]
      have hx3_sq : (x₃ - c 3) ^ 2 ≤ (h_z / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x₃ - c 3)]
      let x₀ : Euc4 := WithLp.toLp 2 ![c 0 + u₀, c 1 + u₁, x₂, x₃]
      have hx₀_step : Φ_step.toAmbient.homeo 1 x₀ = WithLp.toLp 2 ![c 0 + α * u₀, c 1 + α * u₁, x₂, x₃] := by
        rw [smoothIsotopyOfHalfContraction4D_apply_one]
        have hV0 : V x₀ = WithLp.toLp 2 ![u₀, u₁, 0, 0] := by
          dsimp only [V, x₀]
          have hsub0 : (c 0 + u₀) - c 0 = u₀ := by ring
          have hsub1 : (c 1 + u₁) - c 1 = u₁ := by ring
          simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hsub0, hsub1,
            hχz_one _ hx2_sq, hχz_one _ hx3_sq, mul_one, hχr_one _ hu_r1, one_mul]
        rw [hV0]; ext i; fin_cases i <;> simp [x₀, s, PiLp.add_apply, PiLp.smul_apply] <;> ring
      rw [hx₀_step]
      have hrad' : (α ^ k) ^ 2 * ((α * u₀) ^ 2 + (α * u₁) ^ 2) ≤ r₁ ^ 2 := by
        have heq : (α ^ k) ^ 2 * ((α * u₀) ^ 2 + (α * u₁) ^ 2) = (α ^ (k + 1)) ^ 2 * (u₀ ^ 2 + u₁ ^ 2) := by
          rw [pow_succ]; ring
        rwa [heq]
      rw [ih (α * u₀) (α * u₁) x₂ x₃ hrad' hx2 hx3]
      ext i; fin_cases i <;> simp [pow_succ] <;> ring
  have hstep_z : ∀ (k : ℕ) (x : Euc4),
      ((SmoothAmbientIsotopy4D.compList (List.replicate k Φ_step)).toAmbient.homeo 1 x) 2 = x 2 ∧
      ((SmoothAmbientIsotopy4D.compList (List.replicate k Φ_step)).toAmbient.homeo 1 x) 3 = x 3 := by
    intro k
    induction k with
    | zero => intro x; simp [SmoothAmbientIsotopy4D.compList_nil_one]
    | succ k ih =>
      intro x; rw [List.replicate_succ, SmoothAmbientIsotopy4D.compList_cons_one]
      have h1 := ih (Φ_step.toAmbient.homeo 1 x)
      rw [smoothIsotopyOfHalfContraction4D_apply_one] at h1
      simpa [V, PiLp.add_apply, PiLp.smul_apply] using h1
  refine ⟨Φ, fun t x hx => hcomp_fix N t x (fun hK => by rcases hx with h | h | h <;> linarith [hK.1, hK.2.1, hK.2.2]),
    fun u₀ u₁ x₂ x₃ hu hx2 hx3 => ?_, hstep_z N⟩
  have hαN : α ^ N = r₁ / r₀ := by
    dsimp only [α, ratio]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel hN_ne, Real.rpow_one]
  have hradN : (α ^ N) ^ 2 * (u₀ ^ 2 + u₁ ^ 2) ≤ r₁ ^ 2 := by
    rw [hαN]
    have hmul : (r₁ / r₀) ^ 2 * r₀ ^ 2 = r₁ ^ 2 := by field_simp [hr₀.ne']
    nlinarith [sq_nonneg (r₁ / r₀)]
  have hN := hstep_disc N u₀ u₁ x₂ x₃ hradN hx2 hx3
  rwa [hαN] at hN

/-- **Algebraic Guard for the Transition Skirt & Upper Zone (`beltExpand_y2_pos_of_omega2_ge_neg_half`)**:
For ANY unit vector `ω : Euc 3` (`‖ω‖ = 1`) with `-(1 / 2) ≤ ω 2` and ANY radius `r'` with
`beltRayRadius (3 / 2) (ω 2) ≤ r'` and `r' ≤ beltRayRadius (99 / 64) (ω 2)`, the point
`Y' := (0, 0, 47/32) + r' • ω` satisfies **`3 / 2 ≤ ‖Y'‖`** AND **`1 / 2 < Y' 2`**! -/
lemma beltExpand_y2_pos_of_omega2_ge_neg_half {ω : Euc 3} (hω : ‖ω‖ = 1) (hω2 : -(1 / 2 : ℝ) ≤ ω 2)
    {r' : ℝ} (hr1 : beltRayRadius (3 / 2) (ω 2) ≤ r') (hr2 : r' ≤ beltRayRadius (99 / 64) (ω 2)) :
    let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
    (3 / 2 : ℝ) ≤ ‖pc + r' • ω‖ ∧ (1 / 2 : ℝ) < (pc + r' • ω) 2 := by
  intro pc
  have hω2_abs : |ω 2| ≤ 1 := by
    have hsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
      have := congrArg (fun t : ℝ => t ^ 2) hω
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)],
      by nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)]⟩
  have hR1_pos : 0 < beltRayRadius (3 / 2) (ω 2) := by
    linarith [(beltRayRadius_bounds (R := 3 / 2) (by norm_num) hω2_abs).1]
  have hr'_pos : 0 < r' := lt_of_lt_of_le hR1_pos hr1
  have hnorm_ge : (3 / 2 : ℝ) ≤ ‖pc + r' • ω‖ := by
    have hsq : ‖pc + r' • ω‖ ^ 2 = (47 / 32 : ℝ) ^ 2 + 2 * (47 / 32) * (ω 2) * r' + r' ^ 2 := by
      have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
        have := congrArg (fun t : ℝ => t ^ 2) hω
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [pc, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
        Real.norm_eq_abs, sq_abs]
      nlinarith [hωsq]
    have hsq1 := beltRayRadius_sq_eq (R := 3 / 2) (by norm_num) ω hω
    have hsq1' : (47 / 32 : ℝ) ^ 2 + 2 * (47 / 32) * (ω 2) * beltRayRadius (3 / 2) (ω 2) +
        (beltRayRadius (3 / 2) (ω 2)) ^ 2 = (3 / 2) ^ 2 := by
      have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
        have := congrArg (fun t : ℝ => t ^ 2) hω
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      dsimp only at hsq1
      have hsq1_sq := congrArg (fun t : ℝ => t ^ 2) hsq1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq1_sq
      simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
        Real.norm_eq_abs, sq_abs] at hsq1_sq
      nlinarith [hωsq, hsq1_sq]
    have hmono : (3 / 2 : ℝ) ^ 2 ≤ ‖pc + r' • ω‖ ^ 2 := by
      have hR1_def : beltRayRadius (3 / 2) (ω 2) = -(47 / 32) * ω 2 +
          Real.sqrt (((47 / 32) * ω 2) ^ 2 + ((3 / 2) ^ 2 - (47 / 32) ^ 2)) := rfl
      have hge0 : 0 ≤ beltRayRadius (3 / 2) (ω 2) + (47 / 32) * ω 2 := by
        rw [hR1_def]; linarith [Real.sqrt_nonneg (((47 / 32) * ω 2) ^ 2 + ((3 / 2) ^ 2 - (47 / 32) ^ 2))]
      nlinarith [hsq, hsq1', hr1, hge0]
    nlinarith [norm_nonneg (pc + r' • ω)]
  refine ⟨hnorm_ge, ?_⟩
  change (47 / 32 : ℝ) + r' * ω 2 > 1 / 2
  by_cases h0 : 0 ≤ ω 2
  · nlinarith
  · push Not at h0
    set t : ℝ := -(ω 2)
    have ht0 : 0 < t := by linarith
    have ht12 : t ≤ 1 / 2 := by linarith
    have hR2_le : beltRayRadius (99 / 64) (ω 2) ≤ (47 / 32 : ℝ) * t + 57 / 64 := by
      unfold beltRayRadius
      have h1 : -(47 / 32 : ℝ) * ω 2 = (47 / 32) * t := by dsimp only [t]; ring
      have hsq : ((47 / 32 : ℝ) * ω 2) ^ 2 + ((99 / 64) ^ 2 - (47 / 32) ^ 2) ≤ (57 / 64) ^ 2 := by
        have ht2 : (ω 2) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
        nlinarith
      have hrt : Real.sqrt (((47 / 32 : ℝ) * ω 2) ^ 2 + ((99 / 64) ^ 2 - (47 / 32) ^ 2)) ≤ 57 / 64 :=
        (Real.sqrt_le_iff).mpr ⟨by norm_num, hsq⟩
      linarith
    have hr'_t : r' * t ≤ (13 / 16 : ℝ) := by
      have h1 : r' ≤ (47 / 32 : ℝ) * (1 / 2) + 57 / 64 := by nlinarith
      nlinarith
    have hmul : r' * ω 2 = -(r' * t) := by dsimp only [t]; ring
    linarith

/-- **Explicit Radial Cap Map `capRayMap : Euc 2 → Euc 3`**:
Maps `(x₀, x₁)` with `x₀² + x₁² ≤ (7/512)²` to `(2 / 3) • (pc + R_{3/2}(ω₂) • ω) ∈ SphereS2`,
where `ω = (64 x₀, 64 x₁, -√(1 - (64 x₀)² - (64 x₁)²))`! -/
def capRayMap (u : Euc 2) : Euc 3 :=
  let s : ℝ := (64 * u 0) ^ 2 + (64 * u 1) ^ 2
  let ω₂ : ℝ := -Real.sqrt (1 - s)
  let R : ℝ := beltRayRadius (3 / 2) ω₂
  WithLp.toLp 2 ![(2 / 3 : ℝ) * (R * (64 * u 0)),
                  (2 / 3 : ℝ) * (R * (64 * u 1)),
                  (2 / 3 : ℝ) * (47 / 32 + R * ω₂)]

lemma capRayMap_mem_sphere {u : Euc 2} (hu : u 0 ^ 2 + u 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2) :
    capRayMap u ∈ SphereS2 := by
  let s : ℝ := (64 * u 0) ^ 2 + (64 * u 1) ^ 2
  have hs_le : s ≤ (7 / 8 : ℝ) ^ 2 := by dsimp only [s]; nlinarith
  have h1s : 0 ≤ 1 - s := by nlinarith
  let ω : Euc 3 := WithLp.toLp 2 ![64 * u 0, 64 * u 1, -Real.sqrt (1 - s)]
  have hω : ‖ω‖ = 1 := by
    have hsq : ‖ω‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [ω, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, neg_sq, Real.sq_sqrt h1s]
      dsimp only [s]; ring
    nlinarith [norm_nonneg ω]
  have hRsq := beltRayRadius_sq_eq (R := 3 / 2) (by norm_num) ω hω
  have hcap_eq : capRayMap u = (2 / 3 : ℝ) • (WithLp.toLp 2 ![0, 0, 47 / 32] + beltRayRadius (3 / 2) (ω 2) • ω) := by
    ext i; fin_cases i <;> simp [capRayMap, ω, s, PiLp.smul_apply, PiLp.add_apply] <;> ring
  change capRayMap u ∈ Metric.sphere (0 : Euc 3) 1
  rw [mem_sphere_zero_iff_norm, hcap_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hnorm : ‖WithLp.toLp 2 ![0, 0, 47 / 32] + beltRayRadius (3 / 2) (ω 2) • ω‖ = 3 / 2 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, 47 / 32] + beltRayRadius (3 / 2) (ω 2) • ω), hRsq]
  rw [hnorm]; norm_num

lemma capRayMap_z_eq_iff {u : Euc 2} (hu : u 0 ^ 2 + u 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2) :
    capRayMap u 2 = (2 / 3 : ℝ) * (47 / 32 - beltRayRadius (3 / 2) (-Real.sqrt (1 - ((64 * u 0) ^ 2 + (64 * u 1) ^ 2))) *
      Real.sqrt (1 - ((64 * u 0) ^ 2 + (64 * u 1) ^ 2))) := by
  dsimp only [capRayMap]; simp; ring

/-- **Explicit Inverse of `capRayMap` on the Southern Cap `{w ∈ S² | w 2 ≤ 0}`**:
Every `w ∈ SphereS2` with `w 2 ≤ 0` has a **UNIQUE** preimage `u ∈ Euc 2` with `u 0 ^ 2 + u 1 ^ 2 < (7 / 512) ^ 2`
under `capRayMap`! (Because `pc + r • ω = (3/2) • w` determines `ω = ((3/2) • w - pc) / ‖(3/2) • w - pc‖`
uniquely, with `ω 2 < -1/2 < -√15/8` whenever `w 2 ≤ 0`!) -/
lemma capRayMap_existsUnique_of_z_le_zero {w : SphereS2} (hw : w.1 2 ≤ 0) :
    ∃! u : Euc 2, u 0 ^ 2 + u 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2 ∧ capRayMap u = w.1 := by
  let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
  let d : Euc 3 := (3 / 2 : ℝ) • w.1 - pc
  have hwsq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h1 := mem_sphere_zero_iff_norm.mp w.2
    have h2 := congrArg (fun t : ℝ => t ^ 2) h1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hd_sq : ‖d‖ ^ 2 = (3 / 2 : ℝ) ^ 2 + (47 / 32) ^ 2 - 2 * (3 / 2) * (47 / 32) * w.1 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [d, pc, PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    nlinarith [hwsq]
  have hd_pos : 0 < ‖d‖ := by
    have : (1 / 32 : ℝ) ^ 2 < ‖d‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg d]
  let ω : Euc 3 := ‖d‖⁻¹ • d
  have hω_norm : ‖ω‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd_pos, inv_mul_cancel₀ hd_pos.ne']
  have hd2_neg : d 2 ≤ -(47 / 32) := by
    change (3 / 2 : ℝ) * w.1 2 - 47 / 32 ≤ -(47 / 32); linarith
  have hω2_neg : ω 2 < 0 := by
    change ‖d‖⁻¹ * d 2 < 0
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hd_pos) (by linarith)
  have hω2_sq_gt : 15 / 64 < (ω 2) ^ 2 := by
    have h1 : (ω 2) ^ 2 = (d 2) ^ 2 / ‖d‖ ^ 2 := by
      change (‖d‖⁻¹ * d 2) ^ 2 = _; field_simp [hd_pos.ne']
    rw [h1, lt_div_iff₀ (by positivity), hd_sq]
    have hd2_eq : d 2 = (3 / 2 : ℝ) * w.1 2 - 47 / 32 := rfl
    have hw_ge : -1 ≤ w.1 2 := by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1), hwsq]
    rw [hd2_eq]; nlinarith
  have hω_xy_lt : ω 0 ^ 2 + ω 1 ^ 2 < (7 / 8 : ℝ) ^ 2 := by
    have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
      have := congrArg (fun t : ℝ => t ^ 2) hω_norm
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    linarith
  let u₀ : Euc 2 := WithLp.toLp 2 ![ω 0 / 64, ω 1 / 64]
  have hu₀_bd : u₀ 0 ^ 2 + u₀ 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2 := by
    change (ω 0 / 64) ^ 2 + (ω 1 / 64) ^ 2 ≤ (7 / 512 : ℝ) ^ 2; nlinarith
  have hR_eq : beltRayRadius (3 / 2) (ω 2) = ‖d‖ := by
    have hsq := beltRayRadius_sq_eq (R := 3 / 2) (by norm_num) ω hω_norm
    have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
      have := congrArg (fun t : ℝ => t ^ 2) hω_norm
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    have h1 : (beltRayRadius (3 / 2) (ω 2)) ^ 2 + 2 * (47 / 32) * (ω 2) * beltRayRadius (3 / 2) (ω 2) +
        (47 / 32) ^ 2 = (3 / 2) ^ 2 := by
      dsimp only at hsq
      have hsq_sq := congrArg (fun t : ℝ => t ^ 2) hsq
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq_sq
      simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
        Real.norm_eq_abs, sq_abs] at hsq_sq
      nlinarith [hωsq, hsq_sq]
    have h2 : ‖d‖ ^ 2 + 2 * (47 / 32) * (ω 2) * ‖d‖ + (47 / 32) ^ 2 = (3 / 2) ^ 2 := by
      have hωd : ω 2 * ‖d‖ = d 2 := by
        change ‖d‖⁻¹ * d 2 * ‖d‖ = d 2; field_simp [hd_pos.ne']
      have hd2_eq : d 2 = (3 / 2 : ℝ) * w.1 2 - 47 / 32 := rfl
      nlinarith [hd_sq, hωd, hd2_eq]
    have hR_pos : 0 < beltRayRadius (3 / 2) (ω 2) := by
      linarith [(beltRayRadius_bounds (R := 3 / 2) (by norm_num) (abs_le.mpr ⟨by nlinarith [hωsq, sq_nonneg (ω 0), sq_nonneg (ω 1)],
        by nlinarith [hωsq, sq_nonneg (ω 0), sq_nonneg (ω 1)]⟩)).1]
    have hsum_pos : 0 < beltRayRadius (3 / 2) (ω 2) + ‖d‖ + 2 * (47 / 32) * ω 2 := by
      have hR_def : beltRayRadius (3 / 2) (ω 2) + (47 / 32) * ω 2 =
          Real.sqrt (((47 / 32) * ω 2) ^ 2 + ((3 / 2) ^ 2 - (47 / 32) ^ 2)) := by
        unfold beltRayRadius; ring
      have hR_gt : 0 < beltRayRadius (3 / 2) (ω 2) + (47 / 32) * ω 2 := by
        rw [hR_def]
        have hpos_c : (0 : ℝ) < (3 / 2) ^ 2 - (47 / 32) ^ 2 := by norm_num
        exact Real.sqrt_pos.mpr (by linarith [sq_nonneg ((47 / 32 : ℝ) * ω 2)])
      have hd_gt : 0 < ‖d‖ + (47 / 32) * ω 2 := by
        have h3 : ‖d‖ ^ 2 > ((47 / 32) * ω 2) ^ 2 := by
          have : (ω 2) ^ 2 ≤ 1 := by nlinarith [hωsq, sq_nonneg (ω 0), sq_nonneg (ω 1)]
          nlinarith [hd_sq]
        nlinarith [hd_pos]
      linarith
    have hdiff : (beltRayRadius (3 / 2) (ω 2) - ‖d‖) * (beltRayRadius (3 / 2) (ω 2) + ‖d‖ + 2 * (47 / 32) * ω 2) = 0 := by
      linarith
    rcases mul_eq_zero.mp hdiff with h | h
    · linarith
    · linarith
  have hsqrt_eq : -Real.sqrt (1 - ((64 * u₀ 0) ^ 2 + (64 * u₀ 1) ^ 2)) = ω 2 := by
    have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
      have := congrArg (fun t : ℝ => t ^ 2) hω_norm
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    have h1 : 1 - ((64 * u₀ 0) ^ 2 + (64 * u₀ 1) ^ 2) = (ω 2) ^ 2 := by
      change 1 - ((64 * (ω 0 / 64)) ^ 2 + (64 * (ω 1 / 64)) ^ 2) = (ω 2) ^ 2
      have h64 : (64 * (ω 0 / 64)) ^ 2 + (64 * (ω 1 / 64)) ^ 2 = ω 0 ^ 2 + ω 1 ^ 2 := by ring
      linarith
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_neg hω2_neg, neg_neg]
  refine ⟨u₀, ⟨hu₀_bd, ?_⟩, fun u ⟨hu_bd, hu_eq⟩ => ?_⟩
  · ext i; fin_cases i
    · dsimp only [capRayMap]
      rw [hsqrt_eq, hR_eq]
      change (2 / 3 : ℝ) * (‖d‖ * (64 * (ω 0 / 64))) = w.1 0
      have h0 : ‖d‖ * ω 0 = d 0 := by change ‖d‖ * (‖d‖⁻¹ * d 0) = d 0; field_simp [hd_pos.ne']
      have hd0 : d 0 = (3 / 2 : ℝ) * w.1 0 := by simp [d, pc]
      linarith [show (2 / 3 : ℝ) * (‖d‖ * (64 * (ω 0 / 64))) = (2 / 3) * (‖d‖ * ω 0) by ring, h0, hd0]
    · dsimp only [capRayMap]
      rw [hsqrt_eq, hR_eq]
      change (2 / 3 : ℝ) * (‖d‖ * (64 * (ω 1 / 64))) = w.1 1
      have h1 : ‖d‖ * ω 1 = d 1 := by change ‖d‖ * (‖d‖⁻¹ * d 1) = d 1; field_simp [hd_pos.ne']
      have hd1 : d 1 = (3 / 2 : ℝ) * w.1 1 := by simp [d, pc]
      linarith [show (2 / 3 : ℝ) * (‖d‖ * (64 * (ω 1 / 64))) = (2 / 3) * (‖d‖ * ω 1) by ring, h1, hd1]
    · dsimp only [capRayMap]
      rw [hsqrt_eq, hR_eq]
      change (2 / 3 : ℝ) * (47 / 32 + ‖d‖ * ω 2) = w.1 2
      have h2 : ‖d‖ * ω 2 = d 2 := by change ‖d‖ * (‖d‖⁻¹ * d 2) = d 2; field_simp [hd_pos.ne']
      have hd2 : d 2 = (3 / 2 : ℝ) * w.1 2 - 47 / 32 := by simp [d, pc]
      linarith
  · -- Uniqueness: `pc + R • ω_u = (3/2) • w`, hence `R • ω_u = d` and `R = ‖d‖`, `ω_u = ω`!
    let s_u : ℝ := (64 * u 0) ^ 2 + (64 * u 1) ^ 2
    have h1su : 0 ≤ 1 - s_u := by dsimp only [s_u]; nlinarith
    let ω_u : Euc 3 := WithLp.toLp 2 ![64 * u 0, 64 * u 1, -Real.sqrt (1 - s_u)]
    have hωu_norm : ‖ω_u‖ = 1 := by
      have hsq : ‖ω_u‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [ω_u, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, neg_sq, Real.sq_sqrt h1su]
        dsimp only [s_u]; ring
      nlinarith [norm_nonneg ω_u]
    let R_u : ℝ := beltRayRadius (3 / 2) (ω_u 2)
    have hRu_pos : 0 < R_u :=
      (beltRayRadius_bounds (R := 3 / 2) (by norm_num) (abs_le.mpr ⟨by
        have := congrArg (fun t : ℝ => t ^ 2) hωu_norm
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
        simp only [Real.norm_eq_abs, sq_abs] at this
        nlinarith [sq_nonneg (ω_u 0), sq_nonneg (ω_u 1)],
        by
        have := congrArg (fun t : ℝ => t ^ 2) hωu_norm
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
        simp only [Real.norm_eq_abs, sq_abs] at this
        nlinarith [sq_nonneg (ω_u 0), sq_nonneg (ω_u 1)]⟩)).1
    have hd_eq_u : R_u • ω_u = d := by
      ext i; fin_cases i
      · have h0 := congrArg (fun z : Euc 3 => z 0) hu_eq
        change (2 / 3 : ℝ) * (R_u * (64 * u 0)) = w.1 0 at h0
        change R_u * (64 * u 0) = (3 / 2 : ℝ) * w.1 0 - 0; linarith
      · have h1 := congrArg (fun z : Euc 3 => z 1) hu_eq
        change (2 / 3 : ℝ) * (R_u * (64 * u 1)) = w.1 1 at h1
        change R_u * (64 * u 1) = (3 / 2 : ℝ) * w.1 1 - 0; linarith
      · have h2 := congrArg (fun z : Euc 3 => z 2) hu_eq
        change (2 / 3 : ℝ) * (47 / 32 + R_u * (-Real.sqrt (1 - s_u))) = w.1 2 at h2
        change R_u * (-Real.sqrt (1 - s_u)) = (3 / 2 : ℝ) * w.1 2 - 47 / 32; linarith
    have hRu_eq : R_u = ‖d‖ := by
      have := congrArg norm hd_eq_u
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hRu_pos, hωu_norm, mul_one] at this
    have hωu_eq : ω_u = ω := by
      dsimp only [ω]; rw [← hd_eq_u, hRu_eq, smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul]
    ext i; fin_cases i
    · have h0 := congrArg (fun z : Euc 3 => z 0) hωu_eq
      change 64 * u 0 = ω 0 at h0
      change u 0 = ω 0 / 64; linarith
    · have h1 := congrArg (fun z : Euc 3 => z 1) hωu_eq
      change 64 * u 1 = ω 1 at h1
      change u 1 = ω 1 / 64; linarith

end Part1SmoothEuclideanDiffeotopies

end Poincare4DModern.Outer
