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
  toAmbient := AmbientIsotopy.refl 4 U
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
    dsimp only [h]; rw [if_neg (by norm_num)]
    have h2 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    simp [h2]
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
          change p.1 ≤ 1 / 2 at hp; dsimp only [h]; rw [if_pos hp]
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
          change p.1 ≤ 1 / 2 at hp; dsimp only [h]; rw [if_pos hp]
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
  rw [if_neg (by norm_num)]
  have h2 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
  simp [h2]

/-- Sequential composition of a list of `SmoothAmbientIsotopy4D U`s. -/
def SmoothAmbientIsotopy4D.compList {U : Set Euc4} :
    List (SmoothAmbientIsotopy4D U) → SmoothAmbientIsotopy4D U
  | [] => SmoothAmbientIsotopy4D.refl U
  | A :: rest => A.comp (SmoothAmbientIsotopy4D.compList rest)

lemma SmoothAmbientIsotopy4D.compList_nil_one {U : Set Euc4} (x : Euc4) :
    (SmoothAmbientIsotopy4D.compList (U := U) []).toAmbient.homeo 1 x = x := rfl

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
      calc ‖v‖ = ‖L v‖ := by rw [h1, norm_neg]
        _ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
        _ ≤ (1 / 2) * ‖v‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg v)
    have h0 : ‖v‖ = 0 := by linarith [norm_nonneg v]
    exact norm_eq_zero.mp h0
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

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
        change x + (clamp t).1 • V x = x
        rw [hV_supp x hx, smul_zero, add_zero]⟩ }
  have h1 : (amb.homeo 1 : Euc4 → Euc4) = fun x => x + V x := by
    funext x
    have hcl1 : (clamp 1).1 = 1 := by simp [clamp]
    change x + (clamp 1).1 • V x = x + V x
    rw [hcl1, one_smul]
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
  change x + max (0 : ℝ) (min 1 1) • V x = x + V x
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
    have hfd0 : fderiv ℝ V x = 0 := by rw [hev.fderiv_eq]; exact fderiv_const 0
    rw [hfd0, norm_zero]; positivity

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
    · simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have ha : (s₁ + s₂) * Real.pi * β x = s₁ * Real.pi * β x + s₂ * Real.pi * β x := by ring
      rw [ha, Real.cos_add, Real.sin_add]; ring
    · simp only [WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
    · simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have ha : (s₁ + s₂) * Real.pi * β x = s₁ * Real.pi * β x + s₂ * Real.pi * β x := by ring
      rw [ha, Real.cos_add, Real.sin_add]; ring
    · simp only [WithLp.ofLp_toLp, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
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
            simpa using ContinuousLinearMap.congr_fun hcomp v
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
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hdir_le : |x dir| ≤ max |a_lo| |a_hi| := by
        rw [abs_le]; constructor
        · exact (neg_le_neg (le_max_left _ _)).trans (neg_abs_le a_lo |>.trans h2)
        · exact h3.trans ((le_abs_self a_hi).trans (le_max_right _ _))
      have hdir_sq : (x dir) ^ 2 ≤ (max |a_lo| |a_hi|) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x dir)]) hdir_le
      nlinarith [norm_nonneg x, sq_nonneg R_tr, sq_nonneg (max |a_lo| |a_hi|), abs_nonneg a_lo]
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
  have hVs_cd : ContDiff ℝ ∞ V_step := contDiff_const.smul hV_cd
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
  unfold dentProfile; dsimp only
  set s := x₀ ^ 2 + x₁ ^ 2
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
  unfold dentProfile; dsimp only
  set s := x₀ ^ 2 + x₁ ^ 2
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
      (contDiff_pi.mpr fun i => by fin_cases i <;> exact (EuclideanSpace.proj (𝕜 := ℝ) _).contDiff)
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
      rw [one_le_div hden, ← sq_abs]; nlinarith [abs_nonneg α, Real.pi_pos]
    rw [Real.smoothTransition.one_of_one_le h1, sub_self]
  let K : Set Euc4 := {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4}
  have hK_comp : IsCompact K := by
    have hcl : IsClosed K :=
      (isClosed_le (((PiLp.continuous_apply 2 _ 0).pow 2).add
          (((PiLp.continuous_apply 2 _ 1).pow 2).add ((PiLp.continuous_apply 2 _ 2).pow 2))) continuous_const).inter
        (isClosed_le (PiLp.continuous_apply 2 _ 3).abs continuous_const)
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
            rw [htoX_eq, smul_add, smul_smul, mul_div_cancel₀ _ hR2_pos.ne', ← add_assoc, ← add_smul]
            simp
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
  have hVs_cd : ContDiff ℝ ∞ V_step := contDiff_const.smul hV_cd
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
      ContinuousLinearEquiv.ofBijective (fderiv ℝ (A.toAmbient.homeo 1) x) hbij.1 hbij.2
    have hfd : HasFDerivAt (A.toAmbient.homeo 1) (L : Euc4 →L[ℝ] Euc4) x :=
      (A.contDiff_one.differentiable (by simp) x).hasFDerivAt
    let hloc := hfd.toOpenPartialHomeomorph (A.toAmbient.homeo 1)
    have hcd_loc : ContDiffAt ℝ ∞ hloc.symm y := by
      have hcd_x : ContDiffAt ℝ ∞ (A.toAmbient.homeo 1) x := A.contDiff_one.contDiffAt
      have hxy : (A.toAmbient.homeo 1) x = y := (A.toAmbient.homeo 1).apply_symm_apply y
      have h := hcd_x.to_localInverse hfd (by simp)
      rwa [hxy] at h
    have hev : (A.toAmbient.homeo 1).symm =ᶠ[𝓝 y] hloc.symm := by
      have hy_tgt : y ∈ hloc.target := by
        have hxy : (A.toAmbient.homeo 1) x = y := (A.toAmbient.homeo 1).apply_symm_apply y
        rw [← hxy]; exact hloc.map_source (hfd.mem_toOpenPartialHomeomorph_source)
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
          rw [← fderiv_comp y hd1 hd2]
          have hid : ((A.toAmbient.homeo 1) ∘ (A.toAmbient.homeo 1).symm) = id :=
            funext fun z => (A.toAmbient.homeo 1).apply_symm_apply z
          rw [hid, fderiv_id]
        have hinj : Function.Injective (fderiv ℝ (A.toAmbient.homeo 1).symm y) :=
          Function.LeftInverse.injective (g := fderiv ℝ (A.toAmbient.homeo 1) x) fun v => by
            simpa using ContinuousLinearMap.congr_fun hcomp v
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
    simp_rw [hterm, Real.norm_eq_abs, sq_abs]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_four]
    all_goals linear_combination ((v _) ^ 2 + (v _) ^ 2) * Real.cos_sq_add_sin_sq θ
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
  split_ifs <;> ring

lemma givensRot4D_linear {i j : Fin 4} (θ : ℝ) (u v : Euc4) (a : ℝ) :
    givensRot4D i j θ (u + a • v) = givensRot4D i j θ u + a • givensRot4D i j θ v := by
  ext k; simp only [givensRot4D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  split_ifs <;> ring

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
        · simp only [hki, ↓reduceIte]
          exact ((Real.contDiff_cos.comp hα).mul (hv i)).sub ((Real.contDiff_sin.comp hα).mul (hv j))
        · by_cases hkj : k = j
          · simp only [hki, hkj, ↓reduceIte]
            exact ((Real.contDiff_sin.comp hα).mul (hv i)).add ((Real.contDiff_cos.comp hα).mul (hv j))
          · simp only [hki, hkj, ↓reduceIte]; exact hv k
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
            simpa using ContinuousLinearMap.congr_fun hcomp v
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
    rw [Fin.sum_univ_four]; simp; ring
  have hBox : {x : Euc4 | (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i) ^ 2) ≤ (1 / 16 : ℝ) ^ 2 ∧
      23 / 16 ≤ x 2 ∧ x 2 ≤ 105 / 64} ⊆ U := by
    intro x hx; rw [htr_eq] at hx; exact hU hx
  have hH_indep : ∀ (x : Euc4) (s : ℝ), H (x + s • EuclideanSpace.single (2 : Fin 4) 1) = H x := fun x s => by
    dsimp only [H]; simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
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
  ext i; fin_cases i <;> simp [x, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]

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
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hd : (x dir) ^ 2 ≤ (r / 2) ^ 2 := by nlinarith [h2, h3]
    nlinarith [norm_nonneg x, hsq, h1, hd]
  let proj01 : Euc4 → Euc 2 := fun x => WithLp.toLp 2 ![x 0, x 1]
  have hproj01_cd : ContDiff ℝ ∞ proj01 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i => by fin_cases i <;> exact (EuclideanSpace.proj (𝕜 := ℝ) _).contDiff)
  -- Push 1 (`dir = 2`): flatten `x 2 = g(x₀, x₁) 0` to `0` (with cutoff in `x 0^2 + x 1^2 + x 3^2`)!
  have hden2 : (0 : ℝ) < (r / 2) ^ 2 - (r / 3) ^ 2 := by nlinarith
  let χ₂ : ℝ → ℝ := fun s =>
    1 - Real.smoothTransition ((s - (r / 3) ^ 2) / ((r / 2) ^ 2 - (r / 3) ^ 2))
  have hχ₂_cd : ContDiff ℝ ∞ χ₂ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hχ₂_one : ∀ s, s ≤ (r / 3) ^ 2 → χ₂ s = 1 := fun s hs => by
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
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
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
    have hsq1 : x₁ 0 ^ 2 + x₁ 1 ^ 2 + x₁ 3 ^ 2 ≤ (r / 3) ^ 2 := by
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
    have hsq2 : x₂ 0 ^ 2 + x₂ 1 ^ 2 + x₂ 2 ^ 2 ≤ (r / 3) ^ 2 := by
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
        (((x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2) - (r / 3) ^ 2) / ((r / 2) ^ 2 - (r / 3) ^ 2))]
    have hχ₂_ge0 : 0 ≤ χ₂ (x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2) := by
      dsimp only [χ₂]; linarith [Real.smoothTransition.le_one
        (((x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2) - (r / 3) ^ 2) / ((r / 2) ^ 2 - (r / 3) ^ 2))]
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
    (isClosed_le ((((PiLp.continuous_apply 2 _ 0).sub continuous_const).pow 2).add
        (((PiLp.continuous_apply 2 _ 1).sub continuous_const).pow 2)) continuous_const).inter
      ((isClosed_le ((PiLp.continuous_apply 2 _ 2).sub continuous_const).abs continuous_const).inter
        (isClosed_le ((PiLp.continuous_apply 2 _ 3).sub continuous_const).abs continuous_const))
  have hK_comp : IsCompact K := by
    refine (isCompact_closedBall c (r_out + 2 * h_z)).of_isClosed_subset hK_cl fun x ⟨h1, h2, h3⟩ => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖x - c‖ ^ 2 = (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 + (x 2 - c 2) ^ 2 + (x 3 - c 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]; ring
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
      · have : h_z ^ 2 ≤ (x 2 - c 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 2 - c 2)]
        rw [hχz_supp _ this, mul_zero, zero_mul]
      · have : h_z ^ 2 ≤ (x 3 - c 3) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 3 - c 3)]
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
    rw [fderiv_const_smul (hV_cd.differentiable (by simp) x), norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    have h1 : s * M ≤ (1 / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right hs_le hM_pos.le
    have h2 : (1 / (2 * (M + 1))) * M ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left (hM_bd x) hs_pos.le) (le_trans h1 h2)
  let Φ_step : SmoothAmbientIsotopy4D U :=
    smoothIsotopyOfHalfContraction4D hK_comp hU (fun y => s • V y)
      (hV_cd.const_smul s) (fun x hx => by rw [hV_supp x hx, smul_zero]) hsM_le
  let Φ : SmoothAmbientIsotopy4D U := SmoothAmbientIsotopy4D.compList (List.replicate N Φ_step)
  have hcomp_fix : ∀ (k : ℕ) (t : ℝ) (x : Euc4), x ∉ K →
      (SmoothAmbientIsotopy4D.compList (List.replicate k Φ_step)).toAmbient.homeo t x = x := by
    intro k
    induction k with
    | zero => intro t x _; rfl
    | succ k ih =>
      intro t x hx
      change (Φ_step.comp (SmoothAmbientIsotopy4D.compList (List.replicate k Φ_step))).toAmbient.homeo t x = x
      unfold SmoothAmbientIsotopy4D.comp; dsimp only; split_ifs
      · change x + _ • (s • V x) = x; rw [hV_supp x hx, smul_zero, smul_zero, add_zero]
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
  have hR1_pos : 0 < beltRayRadius (3 / 2) (ω 2) := (beltRayRadius_bounds (by norm_num) hω2_abs).1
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
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq1
      simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
        Real.norm_eq_abs, sq_abs] at hsq1
      nlinarith [hωsq, hsq1]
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
    ext i; fin_cases i <;> simp [capRayMap, ω, s, PiLp.smul_apply, PiLp.add_apply]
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
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
      simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
        Real.norm_eq_abs, sq_abs] at hsq
      nlinarith [hωsq, hsq]
    have h2 : ‖d‖ ^ 2 + 2 * (47 / 32) * (ω 2) * ‖d‖ + (47 / 32) ^ 2 = (3 / 2) ^ 2 := by
      have hωd : ω 2 * ‖d‖ = d 2 := by
        change ‖d‖⁻¹ * d 2 * ‖d‖ = d 2; field_simp [hd_pos.ne']
      have hd2_eq : d 2 = (3 / 2 : ℝ) * w.1 2 - 47 / 32 := rfl
      nlinarith [hd_sq, hωd, hd2_eq]
    have hR_pos : 0 < beltRayRadius (3 / 2) (ω 2) :=
      (beltRayRadius_bounds (by norm_num) (abs_le.mpr ⟨by nlinarith [hωsq, sq_nonneg (ω 0), sq_nonneg (ω 1)],
        by nlinarith [hωsq, sq_nonneg (ω 0), sq_nonneg (ω 1)]⟩)).1
    have hsum_pos : 0 < beltRayRadius (3 / 2) (ω 2) + ‖d‖ + 2 * (47 / 32) * ω 2 := by
      have hR_def : beltRayRadius (3 / 2) (ω 2) + (47 / 32) * ω 2 =
          Real.sqrt (((47 / 32) * ω 2) ^ 2 + ((3 / 2) ^ 2 - (47 / 32) ^ 2)) := by
        unfold beltRayRadius; ring
      have hR_gt : 0 < beltRayRadius (3 / 2) (ω 2) + (47 / 32) * ω 2 := by
        rw [hR_def]; exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ((47 / 32 : ℝ) * ω 2)])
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
      nlinarith [hωsq]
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
      (beltRayRadius_bounds (by norm_num) (abs_le.mpr ⟨by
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

/-! ## Part 2A — Upper-Half Reparametrization, Smooth Manifold Diffeotopy Lifting, & Extended Belt Chart -/

section Part2AUpperHalfAndExtendedBelt

/-- **Simultaneous Upper-Half Sphere Reparametrization (`reparamUpperHalf_5d`)**:
Precomposes every handle `j : κ`'s attaching tube `H.hiTube j (θ, w)` by `φ j θ` simultaneously
on a `RegularUpper3Half5D`, keeping `H.hi.collarHi`, `H.hi.H3`, `H.hi.C`, `H.hi.botEmb`, and
`H.hi.collarHiHomeo` **100% IDENTICAL**! -/
set_option maxHeartbeats 800000 in
def reparamUpperHalf_5d
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (φ : κ → (unitSphere 3 ≃ₜ unitSphere 3)) :
    RegularUpper3Half5D W_hi M_mid M₁ κ :=
  let eH3 : ∀ j : κ, ModelH3 ≃ₜ ModelH3 := fun j => reparamModelH3 (H.hi_r₀_pos j) (φ j)
  let eAtt3 : ∀ j : κ, ModelAttach3 ≃ₜ ModelAttach3 := fun j => reparamModelAttach3 (H.hi_r₀_pos j) (φ j)
  let eBelt3 : ∀ j : κ, ModelBelt3 ≃ₜ ModelBelt3 := fun j => reparamModelBelt3 (H.hi_r₀_pos j) (φ j)
  let hi' : Upper3HandleCobordism5D W_hi M_mid M₁ κ :=
    { collarHi := H.hi.collarHi
      isClosed_collarHi := H.hi.isClosed_collarHi
      collarHiHomeo := H.hi.collarHiHomeo
      H3 := H.hi.H3
      isClosed_H3 := H.hi.isClosed_H3
      disjoint_H3 := H.hi.disjoint_H3
      locallyFinite_H3 := H.hi.locallyFinite_H3
      h3Chart := fun j => (H.hi.h3Chart j).trans (eH3 j).symm
      cover_hi := H.hi.cover_hi
      C := H.hi.C
      isClosed_C := H.hi.isClosed_C
      disjoint_C := H.hi.disjoint_C
      locallyFinite_C := H.hi.locallyFinite_C
      attach3 := fun j => (eAtt3 j).trans (H.hi.attach3 j)
      botEmb := H.hi.botEmb
      continuous_botEmb := H.hi.continuous_botEmb
      botEmb_attach3 := fun j q => by
        change H.hi.botEmb (H.hi.attach3 j (eAtt3 j q)).1 = ((H.hi.h3Chart j).symm (eH3 j ⟨q.1, q.2.1⟩)).1
        exact H.hi.botEmb_attach3 j (eAtt3 j q) }
  let hiBelt3' : κ → ModelBelt3 → M₁ := fun j q => H.hiBelt3 j (eBelt3 j q)
  have hDomA_eq :
      ((⋃ j, (fun q : ModelAttach3 => (hi'.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) =
      ((⋃ j, (fun q : ModelAttach3 => (H.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) := by
    ext m
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hnot, hEq⟩
      exact ⟨j, eAtt3 j q, fun hB => hnot ((reparamModelH3_mem_ModelBelt3 (H.hi_r₀_pos j) (φ j) ⟨q.1, q.2.1⟩).mp hB), hEq⟩
    · rintro ⟨j, q, hnot, hEq⟩
      refine ⟨j, (eAtt3 j).symm q, fun hB => hnot ?_, ?_⟩
      · have h1 := (reparamModelH3_mem_ModelBelt3 (H.hi_r₀_pos j) (φ j) ⟨((eAtt3 j).symm q).1, ((eAtt3 j).symm q).2.1⟩).mpr hB
        have h2 : (reparamModelH3 (H.hi_r₀_pos j) (φ j) ⟨((eAtt3 j).symm q).1, ((eAtt3 j).symm q).2.1⟩).1 = q.1 := by
          rw [← reparamModelAttach3_apply_val (H.hi_r₀_pos j) (φ j) ((eAtt3 j).symm q)]
          exact congrArg Subtype.val ((eAtt3 j).apply_symm_apply q)
        rwa [h2] at h1
      · change (H.hi.attach3 j (eAtt3 j ((eAtt3 j).symm q))).1 = m
        rw [(eAtt3 j).apply_symm_apply]; exact hEq
  have hDomB_eq :
      ((⋃ j, hiBelt3' j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) =
      ((⋃ j, H.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) := by
    ext m
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hnot, hEq⟩
      exact ⟨j, eBelt3 j q, fun hA => hnot ((reparamModelH3_mem_ModelAttach3 (H.hi_r₀_pos j) (φ j) ⟨q.1, q.2.1⟩).mp hA), hEq⟩
    · rintro ⟨j, q, hnot, hEq⟩
      refine ⟨j, (eBelt3 j).symm q, fun hA => hnot ?_, ?_⟩
      · have h1 := (reparamModelH3_mem_ModelAttach3 (H.hi_r₀_pos j) (φ j) ⟨((eBelt3 j).symm q).1, ((eBelt3 j).symm q).2.1⟩).mpr hA
        have h2 : (reparamModelH3 (H.hi_r₀_pos j) (φ j) ⟨((eBelt3 j).symm q).1, ((eBelt3 j).symm q).2.1⟩).1 = q.1 := by
          rw [← reparamModelBelt3_apply_val (H.hi_r₀_pos j) (φ j) ((eBelt3 j).symm q)]
          exact congrArg Subtype.val ((eBelt3 j).apply_symm_apply q)
        rwa [h2] at h1
      · change H.hiBelt3 j (eBelt3 j ((eBelt3 j).symm q)) = m
        rw [(eBelt3 j).apply_symm_apply]; exact hEq
  let eDomA := Homeomorph.setCongr hDomA_eq
  let eDomB := Homeomorph.setCongr hDomB_eq.symm
  { hi := hi'
    hiBelt3 := hiBelt3'
    continuous_hiBelt3 := fun j => (H.continuous_hiBelt3 j).comp (eBelt3 j).continuous
    injective_hiBelt3 := fun j => (H.injective_hiBelt3 j).comp (eBelt3 j).injective
    disjoint_hiBelt3 := fun j₁ j₂ hne =>
      (H.disjoint_hiBelt3 hne).mono
        (by rintro _ ⟨q, rfl⟩; exact ⟨eBelt3 j₁ q, rfl⟩)
        (by rintro _ ⟨q, rfl⟩; exact ⟨eBelt3 j₂ q, rfl⟩)
    locallyFinite_hiBelt3 := H.locallyFinite_hiBelt3.subset fun j => by
      rintro _ ⟨q, rfl⟩; exact ⟨eBelt3 j q, rfl⟩
    hiBelt3_collar := fun j q => by
      change (H.hi.collarHiHomeo.symm (H.hiBelt3 j (eBelt3 j q), 0)).1 =
        ((H.hi.h3Chart j).symm (eH3 j ⟨q.1, q.2.1⟩)).1
      exact H.hiBelt3_collar j (eBelt3 j q)
    hiFlow := (eDomA.trans H.hiFlow).trans eDomB
    hiFlow_collar := fun m => H.hiFlow_collar (eDomA m)
    hiFlow_corner := fun j q hB hm => by
      have hB' : (eAtt3 j q).1 ∈ ModelBelt3 := by
        rw [reparamModelAttach3_apply_val]
        exact (reparamModelH3_mem_ModelBelt3 (H.hi_r₀_pos j) (φ j) ⟨q.1, q.2.1⟩).mpr hB
      have hm' : (H.hi.attach3 j (eAtt3 j q)).1 ∈ _ := hDomA_eq ▸ hm
      exact H.hiFlow_corner j (eAtt3 j q) hB' hm'
    hi_inter_collar_H3 := fun j m₁ s q hEq => by
      change (H.hi.collarHiHomeo.symm (m₁, s)).1 = ((H.hi.h3Chart j).symm (eH3 j q)).1 at hEq
      obtain ⟨hB, hs, hm₁⟩ := H.hi_inter_collar_H3 j m₁ s (eH3 j q) hEq
      have hB' : q.1 ∈ ModelBelt3 := (reparamModelH3_mem_ModelBelt3 (H.hi_r₀_pos j) (φ j) q).mp hB
      have heqB : (⟨(eH3 j q).1, hB⟩ : ModelBelt3) = eBelt3 j ⟨q.1, hB'⟩ :=
        Subtype.ext (reparamModelBelt3_apply_val (H.hi_r₀_pos j) (φ j) ⟨q.1, hB'⟩).symm
      exact ⟨hB', hs, by rw [hm₁, heqB]⟩
    hi_inter_bot_collar := fun m m₁ s hEq => by
      obtain ⟨hs, hm, hm₁⟩ := H.hi_inter_bot_collar m m₁ s hEq
      exact ⟨hs, hDomA_eq.symm ▸ hm, hm₁⟩
    hi_inter_bot_H3 := fun j m q hEq => by
      change H.hi.botEmb m = ((H.hi.h3Chart j).symm (eH3 j q)).1 at hEq
      obtain ⟨hA, hm⟩ := H.hi_inter_bot_H3 j m (eH3 j q) hEq
      have hA' : q.1 ∈ ModelAttach3 := (reparamModelH3_mem_ModelAttach3 (H.hi_r₀_pos j) (φ j) q).mp hA
      have heqA : (⟨(eH3 j q).1, hA⟩ : ModelAttach3) = eAtt3 j ⟨q.1, hA'⟩ :=
        Subtype.ext (reparamModelAttach3_apply_val (H.hi_r₀_pos j) (φ j) ⟨q.1, hA'⟩).symm
      exact ⟨hA', by rw [hm, heqA]; rfl⟩
    hiTube := fun j p => H.hiTube j (φ j p.1, p.2)
    continuous_hiTube := fun j =>
      (H.continuous_hiTube j).comp (((φ j).continuous.comp continuous_fst).prodMk continuous_snd)
    injective_hiTube := fun j p₁ p₂ h => by
      have h' := H.injective_hiTube j h
      exact Prod.ext ((φ j).injective (congrArg Prod.fst h')) (congrArg Prod.snd h')
    disjoint_hiTube := fun j₁ j₂ hne =>
      (H.disjoint_hiTube hne).mono
        (by rintro _ ⟨⟨θ, w⟩, rfl⟩; exact ⟨(φ j₁ θ, w), rfl⟩)
        (by rintro _ ⟨⟨θ, w⟩, rfl⟩; exact ⟨(φ j₂ θ, w), rfl⟩)
    locallyFinite_hiTube := H.locallyFinite_hiTube.subset fun j => by
      rintro _ ⟨⟨θ, w⟩, rfl⟩; exact ⟨(φ j θ, w), rfl⟩
    hi_r₀ := H.hi_r₀
    hi_r₀_pos := H.hi_r₀_pos
    hiAtt_eq_hiTube := fun j q => by
      change (H.hi.attach3 j (eAtt3 j q)).1 = _
      rw [H.hiAtt_eq_hiTube j (eAtt3 j q)]
      congr 1; apply Prod.ext <;> apply Subtype.ext
      · change (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨(eAtt3 j q).1, (eAtt3 j q).2.1⟩).1.1 =
          (φ j ⟨(modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).1.1, _⟩).1
        have heq : (⟨(eAtt3 j q).1, (eAtt3 j q).2.1⟩ : ModelH3) = eH3 j ⟨q.1, q.2.1⟩ :=
          Subtype.ext (reparamModelAttach3_apply_val (H.hi_r₀_pos j) (φ j) q)
        rw [heq]
        exact reparamModelH3_diskCap_fst_on_attach (H.hi_r₀_pos j) (φ j) ⟨q.1, q.2.1⟩ q.2
      · change (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨(eAtt3 j q).1, (eAtt3 j q).2.1⟩).2.1 =
          (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.1
        have heq : (⟨(eAtt3 j q).1, (eAtt3 j q).2.1⟩ : ModelH3) = eH3 j ⟨q.1, q.2.1⟩ :=
          Subtype.ext (reparamModelAttach3_apply_val (H.hi_r₀_pos j) (φ j) q)
        rw [heq]
        exact reparamModelH3_diskCap_snd (H.hi_r₀_pos j) (φ j) ⟨q.1, q.2.1⟩ }

lemma reparamUpperHalf_5d_botEmb
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (φ : κ → (unitSphere 3 ≃ₜ unitSphere 3)) :
    (reparamUpperHalf_5d H φ).hi.botEmb = H.hi.botEmb := rfl

lemma reparamUpperHalf_5d_collarHiHomeo
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (φ : κ → (unitSphere 3 ≃ₜ unitSphere 3)) :
    (reparamUpperHalf_5d H φ).hi.collarHiHomeo = H.hi.collarHiHomeo := rfl

lemma reparamUpperHalf_5d_hiTube
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (φ : κ → (unitSphere 3 ≃ₜ unitSphere 3)) (j : κ)
    (p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) :
    (reparamUpperHalf_5d H φ).hiTube j p = H.hiTube j (φ j p.1, p.2) := rfl

/-- **Smooth 4-Manifold Ambient Diffeotopy (`ManifoldSmoothIsotopy4D`)**:
A `GlobalIsotopy M` whose time-1 homeomorphism and its inverse are BOTH `C^∞` manifold maps! -/
structure ManifoldSmoothIsotopy4D (M : Type) [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] where
  toGlobal : GlobalIsotopy M
  contMDiff_one : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (toGlobal.homeo 1)
  contMDiff_one_symm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (toGlobal.homeo 1).symm

def ManifoldSmoothIsotopy4D.refl (M : Type) [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] : ManifoldSmoothIsotopy4D M where
  toGlobal :=
    { homeo := fun _ => Homeomorph.refl M
      homeo_zero := rfl
      continuous_fwd := continuous_snd
      continuous_bwd := continuous_snd }
  contMDiff_one := contMDiff_id
  contMDiff_one_symm := contMDiff_id

def ManifoldSmoothIsotopy4D.trans {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F G : ManifoldSmoothIsotopy4D M) : ManifoldSmoothIsotopy4D M where
  toGlobal := F.toGlobal.trans G.toGlobal
  contMDiff_one := G.contMDiff_one.comp F.contMDiff_one
  contMDiff_one_symm := F.contMDiff_one_symm.comp G.contMDiff_one_symm

/-- Lift ANY `SmoothAmbientIsotopy4D U` across ANY maximal-atlas chart `e : OpenPartialHomeomorph M Euc4`
with `U ⊆ e.target` to a `ManifoldSmoothIsotopy4D M` fixing `(e.symm '' U)ᶜ` pointwise! -/
def SmoothAmbientIsotopy4D.liftToManifold
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (e : OpenPartialHomeomorph M Euc4)
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {U : Set Euc4} (hU : U ⊆ e.target)
    (A : SmoothAmbientIsotopy4D U) : ManifoldSmoothIsotopy4D M := by
  let G : GlobalIsotopy M := DiffTop.extendIsotopyOfChart e hU A.toAmbient
  have hK_spec := A.toAmbient.exists_compact_support.choose_spec
  let K : Set Euc4 := A.toAmbient.exists_compact_support.choose
  have hKU : K ⊆ U := hK_spec.1
  have hKT : K ⊆ e.target := hKU.trans hU
  have hKc : IsCompact K := hK_spec.2.1
  have hKfix : ∀ t x, x ∉ K → A.toAmbient.homeo t x = x := hK_spec.2.2
  have hK_img_cl : IsClosed (e.symm '' K) :=
    (hKc.image_of_continuousOn (e.continuousOn_symm.mono hKT)).isClosed
  have hG_fix_out : ∀ y ∈ (e.symm '' K)ᶜ, G.homeo 1 y = y := fun y hy => by
    have hK' : (Subtype.val : e.target → Euc4) ⁻¹' K ⊆ Set.univ := Set.subset_univ _
    by_cases hys : y ∈ e.source
    · rw [DiffTop.extendIsotopyOfChart_apply_source e hU A.toAmbient 1 hys]
      have hnotK : e y ∉ K := fun hK => hy ⟨e y, hK, e.left_inv hys⟩
      rw [hKfix 1 (e y) hnotK, e.left_inv hys]
    · exact DiffTop.extendIsotopyOfChart_apply_outside e hU A.toAmbient 1 fun ⟨x, hxU, hxy⟩ =>
        hys (hxy ▸ e.map_target (hU hxU))
  have hGinv_fix_out : ∀ y ∈ (e.symm '' K)ᶜ, (G.homeo 1).symm y = y := fun y hy => by
    apply (G.homeo 1).injective; rw [(G.homeo 1).apply_symm_apply, hG_fix_out y hy]
  have hA1_symm_cd : ContDiff ℝ ∞ (A.toAmbient.homeo 1).symm := A.inv.contDiff_one
  refine
    { toGlobal := G
      contMDiff_one := fun y => ?_
      contMDiff_one_symm := fun y => ?_ }
  · by_cases hys : y ∈ e.source
    · have hev : (G.homeo 1 : M → M) =ᶠ[𝓝 y] fun z => e.symm (A.toAmbient.homeo 1 (e z)) :=
        Filter.eventually_of_mem (e.open_source.mem_nhds hys) fun z hz =>
          DiffTop.extendIsotopyOfChart_apply_source e hU A.toAmbient 1 hz
      have hmem : A.toAmbient.homeo 1 (e y) ∈ e.target := by
        by_cases hK : e y ∈ K
        · by_contra hnot
          have hnotK : A.toAmbient.homeo 1 (e y) ∉ K := fun h => hnot (hKT h)
          have hfx := hKfix 1 (A.toAmbient.homeo 1 (e y)) hnotK
          have heq := (A.toAmbient.homeo 1).injective hfx
          exact hnotK (heq ▸ hK)
        · rw [hKfix 1 (e y) hK]; exact e.map_source hys
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun z => A.toAmbient.homeo 1 (e z)) y :=
        A.contDiff_one.contDiffAt.contMDiffAt.comp y
          ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hys))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun z => e.symm (A.toAmbient.homeo 1 (e z))) y :=
        ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hmem)).comp y h1
      exact h2.congr_of_eventuallyEq hev
    · have hy_out : y ∈ (e.symm '' K)ᶜ := fun ⟨x, hxK, hxy⟩ => hys (hxy ▸ e.map_target (hKT hxK))
      have hev : (G.homeo 1 : M → M) =ᶠ[𝓝 y] id :=
        Filter.eventually_of_mem (hK_img_cl.isOpen_compl.mem_nhds hy_out) hG_fix_out
      exact contMDiffAt_id.congr_of_eventuallyEq hev
  · by_cases hys : y ∈ e.source
    · have hmem : (A.toAmbient.homeo 1).symm (e y) ∈ e.target := by
        by_cases hK : e y ∈ K
        · by_contra hnot
          have hnotK : (A.toAmbient.homeo 1).symm (e y) ∉ K := fun h => hnot (hKT h)
          have hfx := hKfix 1 ((A.toAmbient.homeo 1).symm (e y)) hnotK
          rw [(A.toAmbient.homeo 1).apply_symm_apply] at hfx
          exact hnotK (hfx.symm ▸ hK)
        · have hfx := hKfix 1 (e y) hK
          have hinv : (A.toAmbient.homeo 1).symm (e y) = e y :=
            (A.toAmbient.homeo 1).injective (by rw [(A.toAmbient.homeo 1).apply_symm_apply, hfx])
          rw [hinv]; exact e.map_source hys
      have hev : ((G.homeo 1).symm : M → M) =ᶠ[𝓝 y] fun z => e.symm ((A.toAmbient.homeo 1).symm (e z)) := by
        filter_upwards [e.open_source.mem_nhds hys] with z hz
        apply (G.homeo 1).injective
        rw [(G.homeo 1).apply_symm_apply]
        have hmem_z : (A.toAmbient.homeo 1).symm (e z) ∈ e.target := by
          by_cases hK : e z ∈ K
          · by_contra hnot
            have hnotK : (A.toAmbient.homeo 1).symm (e z) ∉ K := fun h => hnot (hKT h)
            have hfx := hKfix 1 ((A.toAmbient.homeo 1).symm (e z)) hnotK
            rw [(A.toAmbient.homeo 1).apply_symm_apply] at hfx
            exact hnotK (hfx.symm ▸ hK)
          · have hfx := hKfix 1 (e z) hK
            have hinv : (A.toAmbient.homeo 1).symm (e z) = e z :=
              (A.toAmbient.homeo 1).injective (by rw [(A.toAmbient.homeo 1).apply_symm_apply, hfx])
            rw [hinv]; exact e.map_source hz
        rw [DiffTop.extendIsotopyOfChart_apply_chart e hU A.toAmbient 1 hmem_z,
          (A.toAmbient.homeo 1).apply_symm_apply, e.left_inv hz]
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun z => (A.toAmbient.homeo 1).symm (e z)) y :=
        hA1_symm_cd.contDiffAt.contMDiffAt.comp y
          ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hys))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun z => e.symm ((A.toAmbient.homeo 1).symm (e z))) y :=
        ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hmem)).comp y h1
      exact h2.congr_of_eventuallyEq hev
    · have hy_out : y ∈ (e.symm '' K)ᶜ := fun ⟨x, hxK, hxy⟩ => hys (hxy ▸ e.map_target (hKT hxK))
      have hev : ((G.homeo 1).symm : M → M) =ᶠ[𝓝 y] id :=
        Filter.eventually_of_mem (hK_img_cl.isOpen_compl.mem_nhds hy_out) hGinv_fix_out
      exact contMDiffAt_id.congr_of_eventuallyEq hev

/-- **Extended Belt Chart into `UpperHalfPeeledSlice H S_active` (`extendedBeltChartUpperHalfPeeled`)**:
Given an inactive handle `b ∉ S_active` whose attaching tube `H.hiTube b (θ, w)` equals
`att_b.framing (θ, cT_b • w)` with `4 * cT_b ≤ 1` (and `Set.range att_b.framing` disjoint from all
other inactive `H.hi.C k`, `k ≠ b`), glues `beltChartUpperHalfPeeled` on `‖Y‖ < 1` (at `2 • Y`) with
`botEmbUpperHalfPeeled (att_b.framing (‖Y‖⁻¹ • Y, (2 * cT_b * ‖Y‖) • u))` on `1/2 ≤ ‖Y‖ < 2` into
a single **open embedding** `Metric.ball (0 : Euc 3) 2 × unitSphere 2 → UpperHalfPeeledSlice H S_active`! -/
def extendedBeltChartUpperHalfPeeled
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ)
    {b : κ} (hb : b ∉ S_active)
    (att_b : AnnularCInfFramedSphere M_mid ∅)
    (hatt_inj : Function.Injective att_b.framing)
    {cT_b : ℝ} (hcT_pos : 0 < cT_b) (hcT4 : 4 * cT_b ≤ 1)
    (hTube_b : ∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube b (θ, w) = att_b.framing (θ, ⟨cT_b • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hcT_pos]
        nlinarith [mem_closedBall_zero_iff.mp w.2]⟩))
    (hDisj_C : ∀ k : κ, k ∉ S_active → k ≠ b → Disjoint (Set.range att_b.framing) (H.hi.C k))
    (p : Metric.ball (0 : Euc 3) 2 × unitSphere 2) :
    UpperHalfPeeledSlice H S_active :=
  open Classical in
  if h1 : ‖p.1.1‖ < 1 then
    beltChartUpperHalfPeeled H S_active hb
      (⟨(2 : ℝ) • p.1.1, by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩, p.2)
  else
    have hp_ge1 : 1 ≤ ‖p.1.1‖ := not_lt.mp h1
    have hp_pos : 0 < ‖p.1.1‖ := by linarith
    have hp_lt2 : ‖p.1.1‖ < 2 := mem_ball_zero_iff.mp p.1.2
    let θ : SphereS2 := ⟨‖p.1.1‖⁻¹ • p.1.1, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']⟩
    let v : ClosedD2 := ⟨(2 * cT_b * ‖p.1.1‖) • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
      nlinarith⟩
    botEmbUpperHalfPeeled H S_active ⟨att_b.framing (θ, v), fun hmem => by
      rcases mem_iUnion.mp hmem with ⟨⟨k, hk⟩, hC⟩
      by_cases hkb : k = b
      · subst hkb
        set q := (H.hi.attach3 k).symm ⟨att_b.framing (θ, v), hC⟩
        have hqEq : (H.hi.attach3 k q).1 = att_b.framing (θ, v) :=
          congrArg Subtype.val ((H.hi.attach3 k).apply_symm_apply ⟨att_b.framing (θ, v), hC⟩)
        rw [H.hiAtt_eq_hiTube k q, hTube_b] at hqEq
        have hv_eq := congrArg (fun z : SphereS2 × ClosedD2 => ‖z.2.1‖) (hatt_inj hqEq)
        have hnorm_v : ‖v.1‖ = 2 * cT_b * ‖p.1.1‖ := by
          change ‖(2 * cT_b * ‖p.1.1‖) • p.2.1‖ = _
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
        have hnorm_q : ‖cT_b • (modelH3ToDiskCap (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).2.1‖ ≤ cT_b := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT_pos]
          nlinarith [mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).2.2]
        dsimp only at hv_eq; rw [hnorm_v] at hv_eq
        nlinarith
      · exact Set.disjoint_left.mp (hDisj_C k hk hkb) ⟨(θ, v), rfl⟩ hC⟩

lemma extendedBeltChartUpperHalfPeeled_lt_one
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ)
    {b : κ} (hb : b ∉ S_active)
    (att_b : AnnularCInfFramedSphere M_mid ∅) (hatt_inj : Function.Injective att_b.framing)
    {cT_b : ℝ} (hcT_pos : 0 < cT_b) (hcT4 : 4 * cT_b ≤ 1)
    (hTube_b : ∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube b (θ, w) = att_b.framing (θ, ⟨cT_b • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hcT_pos]
        nlinarith [mem_closedBall_zero_iff.mp w.2]⟩))
    (hDisj_C : ∀ k : κ, k ∉ S_active → k ≠ b → Disjoint (Set.range att_b.framing) (H.hi.C k))
    (p : Metric.ball (0 : Euc 3) 2 × unitSphere 2) (h1 : ‖p.1.1‖ < 1) :
    extendedBeltChartUpperHalfPeeled H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C p =
      beltChartUpperHalfPeeled H S_active hb
        (⟨(2 : ℝ) • p.1.1, by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩, p.2) := by
  classical
  unfold extendedBeltChartUpperHalfPeeled; rw [dif_pos h1]

lemma extendedBeltChartUpperHalfPeeled_gt_half
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ)
    {b : κ} (hb : b ∉ S_active)
    (att_b : AnnularCInfFramedSphere M_mid ∅) (hatt_inj : Function.Injective att_b.framing)
    {cT_b : ℝ} (hcT_pos : 0 < cT_b) (hcT4 : 4 * cT_b ≤ 1)
    (hTube_b : ∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube b (θ, w) = att_b.framing (θ, ⟨cT_b • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hcT_pos]
        nlinarith [mem_closedBall_zero_iff.mp w.2]⟩))
    (hDisj_C : ∀ k : κ, k ∉ S_active → k ≠ b → Disjoint (Set.range att_b.framing) (H.hi.C k))
    (p : Metric.ball (0 : Euc 3) 2 × unitSphere 2) (hhalf : (1 / 2 : ℝ) < ‖p.1.1‖) :
    have hp_pos : 0 < ‖p.1.1‖ := by linarith
    have hp_lt2 : ‖p.1.1‖ < 2 := mem_ball_zero_iff.mp p.1.2
    let θ : SphereS2 := ⟨‖p.1.1‖⁻¹ • p.1.1, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']⟩
    let v : ClosedD2 := ⟨(2 * cT_b * ‖p.1.1‖) • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
      nlinarith⟩
    (extendedBeltChartUpperHalfPeeled H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C p).1 =
      H.hi.botEmb (att_b.framing (θ, v)) := by
  classical
  intro hp_pos hp_lt2 θ v
  unfold extendedBeltChartUpperHalfPeeled; split_ifs with h1
  · let x2 : Metric.ball (0 : Euc 3) 2 := ⟨(2 : ℝ) • p.1.1, by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
    have hx2_norm : ‖x2.1‖ = 2 * ‖p.1.1‖ := by
      change ‖(2 : ℝ) • p.1.1‖ = _; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [beltChartUpperHalfPeeled_on_annulus H S_active hb x2 (by rw [hx2_norm]; linarith) p.2, hTube_b]
    congr 2; apply Prod.ext <;> apply Subtype.ext
    · change ‖x2.1‖⁻¹ • ((2 : ℝ) • p.1.1) = ‖p.1.1‖⁻¹ • p.1.1
      rw [hx2_norm, smul_smul]; congr 1; field_simp [hp_pos.ne']
    · change cT_b • (‖x2.1‖ • p.2.1) = (2 * cT_b * ‖p.1.1‖) • p.2.1
      rw [hx2_norm, smul_smul]; congr 1; ring
  · rfl

/-- Open embedding of the extended belt chart `ball (0 : Euc 3) 2 × unitSphere 2` into
`UpperHalfPeeledSlice H S_active` (glued along the overlap `1/2 < ‖Y‖ < 1`!). -/
set_option maxHeartbeats 800000 in
lemma isOpenEmbedding_extendedBeltChartUpperHalfPeeled
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ)
    {b : κ} (hb : b ∉ S_active)
    (att_b : AnnularCInfFramedSphere M_mid ∅) (hatt_inj : Function.Injective att_b.framing)
    (hatt_reg : att_b.IsRegular)
    {cT_b : ℝ} (hcT_pos : 0 < cT_b) (hcT4 : 4 * cT_b ≤ 1)
    (hTube_b : ∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube b (θ, w) = att_b.framing (θ, ⟨cT_b • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hcT_pos]
        nlinarith [mem_closedBall_zero_iff.mp w.2]⟩))
    (hDisj_C : ∀ k : κ, k ∉ S_active → k ≠ b → Disjoint (Set.range att_b.framing) (H.hi.C k)) :
    Topology.IsOpenEmbedding
      (extendedBeltChartUpperHalfPeeled H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C) := by
  let f := extendedBeltChartUpperHalfPeeled H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C
  -- 1. Open embedding on `U₁ := {p | ‖p.1.1‖ < 1}` via `beltChartUpperHalfPeeled`:
  let U₁ : Set (Metric.ball (0 : Euc 3) 2 × unitSphere 2) := {p | ‖p.1.1‖ < 1}
  have hU₁_open : IsOpen U₁ := isOpen_lt (continuous_subtype_val.comp continuous_fst).norm continuous_const
  let scale2 : U₁ ≃ₜ (Metric.ball (0 : Euc 3) 2 × unitSphere 2) :=
    { toFun := fun p => (⟨(2 : ℝ) • p.1.1.1, by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith [p.2]⟩, p.1.2)
      invFun := fun q => ⟨(⟨(1 / 2 : ℝ) • q.1.1, by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith [mem_ball_zero_iff.mp q.1.2]⟩, q.2), by
        change ‖(1 / 2 : ℝ) • q.1.1‖ < 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith [mem_ball_zero_iff.mp q.1.2]⟩
      left_inv := fun p => Subtype.ext (Prod.ext (Subtype.ext (by
        change (1 / 2 : ℝ) • ((2 : ℝ) • p.1.1.1) = p.1.1.1; rw [smul_smul]; norm_num)) rfl)
      right_inv := fun q => Prod.ext (Subtype.ext (by
        change (2 : ℝ) • ((1 / 2 : ℝ) • q.1.1) = q.1.1; rw [smul_smul]; norm_num)) rfl
      continuous_toFun :=
        ((continuous_const.smul (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)
      continuous_invFun :=
        (((continuous_const.smul (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk continuous_snd).subtype_mk _ }
  have hf_U₁ : Topology.IsOpenEmbedding (f ∘ (Subtype.val : U₁ → _)) := by
    have heq : f ∘ (Subtype.val : U₁ → _) = (beltChartUpperHalfPeeled H S_active hb) ∘ scale2 := by
      funext p; exact extendedBeltChartUpperHalfPeeled_lt_one H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C p.1 p.2
    rw [heq]; exact (isOpenEmbedding_beltChartUpperHalfPeeled H S_active hb).comp scale2.isOpenEmbedding
  -- 2. Open embedding on `U₂ := {p | 1/2 < ‖p.1.1‖}` via `botEmbUpperHalfPeeled` + `att_b.framing`!
  let U₂ : Set (Metric.ball (0 : Euc 3) 2 × unitSphere 2) := {p | (1 / 2 : ℝ) < ‖p.1.1‖}
  have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst).norm
  -- Map `U₂` into `SphereS2 × ClosedD2` onto `SphereS2 × {v | cT_b < ‖v‖ < 4 * cT_b}` (open in `S² × D²(1)`!):
  let polar : U₂ → SphereS2 × ClosedD2 := fun p =>
    have hp_pos : 0 < ‖p.1.1.1‖ := by linarith [p.2]
    have hp_lt2 : ‖p.1.1.1‖ < 2 := mem_ball_zero_iff.mp p.1.1.2
    (⟨‖p.1.1.1‖⁻¹ • p.1.1.1, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']⟩,
     ⟨(2 * cT_b * ‖p.1.1.1‖) • p.1.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        mem_sphere_zero_iff_norm.mp p.1.2.2, mul_one]; nlinarith⟩)
  let AnnD2 : Set (SphereS2 × ClosedD2) := {q | cT_b < ‖q.2.1‖ ∧ ‖q.2.1‖ < 4 * cT_b}
  have hAnn_open : IsOpen AnnD2 :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd).norm).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd).norm continuous_const)
  let ePolar : U₂ ≃ₜ AnnD2 :=
    { toFun := fun p => ⟨polar p, by
        have hp_pos : 0 < ‖p.1.1.1‖ := by linarith [p.2]
        have hp_lt2 : ‖p.1.1.1‖ < 2 := mem_ball_zero_iff.mp p.1.1.2
        have hnv : ‖(polar p).2.1‖ = 2 * cT_b * ‖p.1.1.1‖ := by
          change ‖(2 * cT_b * ‖p.1.1.1‖) • p.1.2.1‖ = _
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mem_sphere_zero_iff_norm.mp p.1.2.2, mul_one]
        change cT_b < ‖(polar p).2.1‖ ∧ ‖(polar p).2.1‖ < 4 * cT_b
        rw [hnv]; constructor <;> nlinarith [p.2]⟩
      invFun := fun q =>
        have hq_pos : 0 < ‖q.1.2.1‖ := by linarith [q.2.1]
        let r : ℝ := ‖q.1.2.1‖ / (2 * cT_b)
        have hr_gt : 1 / 2 < r := by
          dsimp only [r]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith [q.2.1]
        have hr_lt : r < 2 := by
          dsimp only [r]; rw [div_lt_iff₀ (by positivity)]; nlinarith [q.2.2]
        have hr_pos : 0 < r := by linarith
        ⟨(⟨r • q.1.1.1, by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
              mem_sphere_zero_iff_norm.mp q.1.1.2, mul_one]; exact hr_lt⟩,
          ⟨‖q.1.2.1‖⁻¹ • q.1.2.1, by
            change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_of_pos hq_pos, inv_mul_cancel₀ hq_pos.ne']⟩), by
          change (1 / 2 : ℝ) < ‖r • q.1.1.1‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp q.1.1.2, mul_one]
          exact hr_gt⟩
      left_inv := fun p => by
        have hp_pos : 0 < ‖p.1.1.1‖ := by linarith [p.2]
        have hnv : ‖(polar p).2.1‖ = 2 * cT_b * ‖p.1.1.1‖ := by
          change ‖(2 * cT_b * ‖p.1.1.1‖) • p.1.2.1‖ = _
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mem_sphere_zero_iff_norm.mp p.1.2.2, mul_one]
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · change (‖(polar p).2.1‖ / (2 * cT_b)) • (‖p.1.1.1‖⁻¹ • p.1.1.1) = p.1.1.1
          rw [hnv, smul_smul, show 2 * cT_b * ‖p.1.1.1‖ / (2 * cT_b) * ‖p.1.1.1‖⁻¹ = 1 by
            field_simp [hcT_pos.ne', hp_pos.ne'], one_smul]
        · change ‖(polar p).2.1‖⁻¹ • ((2 * cT_b * ‖p.1.1.1‖) • p.1.2.1) = p.1.2.1
          rw [hnv, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      right_inv := fun q => by
        have hq_pos : 0 < ‖q.1.2.1‖ := by linarith [q.2.1]
        let r : ℝ := ‖q.1.2.1‖ / (2 * cT_b)
        have hr_pos : 0 < r := div_pos hq_pos (by positivity)
        have hnr : ‖r • q.1.1.1‖ = r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp q.1.1.2, mul_one]
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · change ‖r • q.1.1.1‖⁻¹ • (r • q.1.1.1) = q.1.1.1
          rw [hnr, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
        · change (2 * cT_b * ‖r • q.1.1.1‖) • (‖q.1.2.1‖⁻¹ • q.1.2.1) = q.1.2.1
          rw [hnr, smul_smul]
          have h1 : 2 * cT_b * r * ‖q.1.2.1‖⁻¹ = 1 := by
            dsimp only [r]; field_simp [hcT_pos.ne', hq_pos.ne']
          rw [h1, one_smul]
      continuous_toFun := by
        have hnorm_ne : ∀ p : U₂, ‖p.1.1.1‖ ≠ 0 := fun p => by linarith [p.2]
        have h1 : Continuous (fun p : U₂ => (‖p.1.1.1‖⁻¹ • p.1.1.1)) :=
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm.inv₀ hnorm_ne).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        have h2 : Continuous (fun p : U₂ => (2 * cT_b * ‖p.1.1.1‖) • p.1.2.1) :=
          (continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
        exact ((h1.subtype_mk _).prodMk (h2.subtype_mk _)).subtype_mk _
      continuous_invFun := by
        have hq_ne : ∀ q : AnnD2, ‖q.1.2.1‖ ≠ 0 := fun q => by linarith [q.2.1]
        have h1 : Continuous (fun q : AnnD2 => (‖q.1.2.1‖ / (2 * cT_b)) • q.1.1.1) :=
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm.div_const _).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        have h2 : Continuous (fun q : AnnD2 => ‖q.1.2.1‖⁻¹ • q.1.2.1) :=
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm.inv₀ hq_ne).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
        exact (((h1.subtype_mk _).prodMk (h2.subtype_mk _)).subtype_mk _) }
  -- `att_b.framing` restricted to `AnnD2` is an open embedding into `M_mid` by 4D Invariance of Domain!
  have hAnn_sub_open : IsOpen (att_b.framing '' AnnD2) := by
    let f_ext : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 → M_mid := fun p =>
      att_b.framing (p.1, ⟨(2 * cT_b) • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    have hf_ext_cont : Continuous f_ext :=
      att_b.framing.continuous.comp (continuous_fst.prodMk
        ((continuous_const.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _))
    have hf_ext_inj : Function.Injective f_ext := fun p₁ p₂ hEq => by
      have h := hatt_inj hEq
      have h1 : p₁.1 = p₂.1 := congrArg Prod.fst h
      have h2 : (2 * cT_b) • p₁.2.1 = (2 * cT_b) • p₂.2.1 := congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h
      exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) (by positivity) h2))
    have hO4 : IsOpen (f_ext '' {q | ‖q.2.1‖ < 2}) := isOpen_hiTube_interior_4d f_ext hf_ext_cont hf_ext_inj
    have hK1_cl : IsClosed (att_b.framing '' {q : SphereS2 × ClosedD2 | ‖q.2.1‖ ≤ cT_b}) := by
      haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
      haveI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
      have hcomp : IsCompact ({q : SphereS2 × ClosedD2 | ‖q.2.1‖ ≤ cT_b} : Set (SphereS2 × ClosedD2)) :=
        (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const).isCompact
      exact (hcomp.image att_b.framing.continuous).isClosed
    have hEq_set : att_b.framing '' AnnD2 = (f_ext '' {q | ‖q.2.1‖ < 2}) \
        (att_b.framing '' {q : SphereS2 × ClosedD2 | ‖q.2.1‖ ≤ cT_b}) := by
      ext m; constructor
      · rintro ⟨⟨θ, v⟩, ⟨hv_gt, hv_lt⟩, rfl⟩
        refine ⟨⟨(θ, ⟨(2 * cT_b)⁻¹ • v.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
            have hpos : (0 : ℝ) < 2 * cT_b := by positivity
            rw [inv_mul_le_iff₀ hpos]; linarith⟩), ?_, ?_⟩, ?_⟩
        · change ‖(2 * cT_b)⁻¹ • v.1‖ < 2
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
          have hpos : (0 : ℝ) < 2 * cT_b := by positivity
          rw [inv_mul_lt_iff₀ hpos]; linarith
        · change att_b.framing (θ, ⟨(2 * cT_b) • ((2 * cT_b)⁻¹ • v.1), _⟩) = att_b.framing (θ, v)
          congr 1; apply Prod.ext rfl; apply Subtype.ext
          change (2 * cT_b) • ((2 * cT_b)⁻¹ • v.1) = v.1
          rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
        · rintro ⟨⟨θ', v'⟩, hv'_le, hEq⟩
          have h := hatt_inj hEq
          have hv_eq : v'.1 = v.1 := congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h
          have hv'_le' : ‖v'.1‖ ≤ cT_b := hv'_le
          rw [hv_eq] at hv'_le'; linarith
      · rintro ⟨⟨⟨θ, w⟩, hw_lt, rfl⟩, hnotK⟩
        let v : ClosedD2 := ⟨(2 * cT_b) • w.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          nlinarith [mem_closedBall_zero_iff.mp w.2]⟩
        refine ⟨(θ, v), ⟨?_, ?_⟩, rfl⟩
        · by_contra hle; push Not at hle
          exact hnotK ⟨(θ, v), hle, rfl⟩
        · change ‖(2 * cT_b) • w.1‖ < 4 * cT_b
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have hw_lt' : ‖w.1‖ < 2 := hw_lt
          nlinarith
    rw [hEq_set]; exact hO4.sdiff hK1_cl
  have hAnn_not_C : ∀ q : AnnD2, att_b.framing q.1 ∈ ((⋃ k : {k : κ // k ∉ S_active}, H.hi.C k.1)ᶜ : Set M_mid) := by
    intro q hmem
    rcases mem_iUnion.mp hmem with ⟨⟨k, hk⟩, hC⟩
    by_cases hkb : k = b
    · subst hkb
      set r := (H.hi.attach3 k).symm ⟨att_b.framing q.1, hC⟩
      have hrEq : (H.hi.attach3 k r).1 = att_b.framing q.1 :=
        congrArg Subtype.val ((H.hi.attach3 k).apply_symm_apply ⟨att_b.framing q.1, hC⟩)
      rw [H.hiAtt_eq_hiTube k r, hTube_b] at hrEq
      have hv_eq := congrArg (fun z : SphereS2 × ClosedD2 => ‖z.2.1‖) (hatt_inj hrEq)
      have hnorm_r : ‖cT_b • (modelH3ToDiskCap (H.hi_r₀_pos k) ⟨r.1, r.2.1⟩).2.1‖ ≤ cT_b := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT_pos]
        nlinarith [mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos k) ⟨r.1, r.2.1⟩).2.2]
      dsimp only at hv_eq; linarith [q.2.1]
    · exact Set.disjoint_left.mp (hDisj_C k hk hkb) ⟨q.1, rfl⟩ hC
  have hatt_emb : Topology.IsEmbedding att_b.framing := by
    haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    haveI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    let eF : (SphereS2 × ClosedD2) ≃ₜ Set.range att_b.framing :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective att_b.framing hatt_inj)
        (att_b.framing.continuous.subtype_mk _)
    exact (Topology.IsEmbedding.subtypeVal (p := (· ∈ Set.range att_b.framing))).comp eF.isEmbedding
  have hAnn_openEmb : Topology.IsOpenEmbedding
      (fun q : AnnD2 => (⟨att_b.framing q.1, hAnn_not_C q⟩ : ((⋃ k : {k : κ // k ∉ S_active}, H.hi.C k.1)ᶜ : Set M_mid))) := by
    have hemb_val : Topology.IsEmbedding (fun q : AnnD2 => att_b.framing q.1) :=
      hatt_emb.comp Topology.IsEmbedding.subtypeVal
    have hemb : Topology.IsEmbedding
        (fun q : AnnD2 => (⟨att_b.framing q.1, hAnn_not_C q⟩ : ((⋃ k : {k : κ // k ∉ S_active}, H.hi.C k.1)ᶜ : Set M_mid))) :=
      (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp hemb_val
    refine ⟨hemb, ?_⟩
    have hrng : Set.range (fun q : AnnD2 => (⟨att_b.framing q.1, hAnn_not_C q⟩ :
        ((⋃ k : {k : κ // k ∉ S_active}, H.hi.C k.1)ᶜ : Set M_mid))) =
        Subtype.val ⁻¹' (att_b.framing '' AnnD2) := by
      ext m; constructor
      · rintro ⟨q, rfl⟩; exact ⟨q.1, q.2, rfl⟩
      · rintro ⟨q, hq, hEq⟩; exact ⟨⟨q, hq⟩, Subtype.ext hEq⟩
    rw [hrng]; exact hAnn_sub_open.preimage continuous_subtype_val
  have hf_U₂ : Topology.IsOpenEmbedding (f ∘ (Subtype.val : U₂ → _)) := by
    have heq : f ∘ (Subtype.val : U₂ → _) =
        (botEmbUpperHalfPeeled H S_active) ∘
          (fun q : AnnD2 => (⟨att_b.framing q.1, hAnn_not_C q⟩ : ((⋃ k : {k : κ // k ∉ S_active}, H.hi.C k.1)ᶜ : Set M_mid))) ∘
          ePolar := by
      funext p
      apply Subtype.ext
      exact extendedBeltChartUpperHalfPeeled_gt_half H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C p.1 p.2
    rw [heq]
    exact (isOpenEmbedding_botEmbUpperHalfPeeled H S_active).comp (hAnn_openEmb.comp ePolar.isOpenEmbedding)
  -- 3. Combine `hf_U₁` and `hf_U₂` into global open embedding of `f`!
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases h1 : ‖p.1.1‖ < 1
    · have hev : f =ᶠ[𝓝 p] fun q => if hq : q ∈ U₁ then (f ∘ (Subtype.val : U₁ → _)) ⟨q, hq⟩ else f p :=
        Filter.eventually_of_mem (hU₁_open.mem_nhds h1) fun q hq => by rw [dif_pos hq]; rfl
      have hcont_at : ContinuousAt (f ∘ (Subtype.val : U₁ → _)) ⟨p, h1⟩ := hf_U₁.continuous.continuousAt
      exact (hf_U₁.continuous.continuousOn_iff_continuous_restrict.mpr hf_U₁.continuous |>.continuousAt
        (hU₁_open.mem_nhds h1))
    · have h2 : (1 / 2 : ℝ) < ‖p.1.1‖ := by linarith [not_lt.mp h1]
      exact (continuousOn_iff_continuous_restrict.mpr hf_U₂.continuous).continuousAt (hU₂_open.mem_nhds h2)
  have hf_open : IsOpenMap f := by
    intro W hW
    have hW_eq : W = (W ∩ U₁) ∪ (W ∩ U₂) := by
      ext p; simp only [mem_union, mem_inter_iff]; constructor
      · intro hp
        by_cases h1 : ‖p.1.1‖ < 1
        · exact Or.inl ⟨hp, h1⟩
        · exact Or.inr ⟨hp, by linarith [not_lt.mp h1]⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    rw [hW_eq, Set.image_union]
    have h1 : IsOpen (f '' (W ∩ U₁)) := by
      have heq : f '' (W ∩ U₁) = (f ∘ (Subtype.val : U₁ → _)) '' (Subtype.val ⁻¹' W) := by
        ext y; simp only [Set.mem_image, Set.mem_inter_iff, Function.comp_apply, mem_preimage, Subtype.exists]
        constructor
        · rintro ⟨p, ⟨hpW, hp1⟩, rfl⟩; exact ⟨p, hp1, hpW, rfl⟩
        · rintro ⟨p, hp1, hpW, rfl⟩; exact ⟨p, ⟨hpW, hp1⟩, rfl⟩
      rw [heq]; exact hf_U₁.isOpenMap _ (hW.preimage continuous_subtype_val)
    have h2 : IsOpen (f '' (W ∩ U₂)) := by
      have heq : f '' (W ∩ U₂) = (f ∘ (Subtype.val : U₂ → _)) '' (Subtype.val ⁻¹' W) := by
        ext y; simp only [Set.mem_image, Set.mem_inter_iff, Function.comp_apply, mem_preimage, Subtype.exists]
        constructor
        · rintro ⟨p, ⟨hpW, hp2⟩, rfl⟩; exact ⟨p, hp2, hpW, rfl⟩
        · rintro ⟨p, hp2, hpW, rfl⟩; exact ⟨p, ⟨hpW, hp2⟩, rfl⟩
      rw [heq]; exact hf_U₂.isOpenMap _ (hW.preimage continuous_subtype_val)
    exact h1.union h2
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ hEq
    by_cases h1 : ‖p₁.1.1‖ < 1
    · by_cases h2 : ‖p₂.1.1‖ < 1
      · exact congrArg Subtype.val (hf_U₁.injective (show (f ∘ Subtype.val) ⟨p₁, h1⟩ = (f ∘ Subtype.val) ⟨p₂, h2⟩ from hEq))
      · by_cases h1' : (1 / 2 : ℝ) < ‖p₁.1.1‖
        · exact congrArg Subtype.val (hf_U₂.injective (show (f ∘ Subtype.val) ⟨p₁, h1'⟩ =
            (f ∘ Subtype.val) ⟨p₂, by linarith [not_lt.mp h2]⟩ from hEq))
        · -- `‖p₁‖ ≤ 1/2` and `‖p₂‖ ≥ 1`: `f p₁` is `collarZero (topSliceUpperHalf H b (2•p₁, u₁))` with `‖2•p₁‖ ≤ 1`,
          -- while `f p₂` is `botEmb (att_b.framing (θ₂, v₂))` with `‖v₂‖ = 2 * cT_b * ‖p₂‖ ≥ 2 * cT_b > cT_b`!
          exfalso
          have hp₁_le : ‖p₁.1.1‖ ≤ 1 / 2 := not_lt.mp h1'
          have hp₂_ge : 1 ≤ ‖p₂.1.1‖ := not_lt.mp h2
          have hEq_val : (f p₁).1 = (f p₂).1 := congrArg Subtype.val hEq
          rw [extendedBeltChartUpperHalfPeeled_lt_one H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C p₁ h1,
            extendedBeltChartUpperHalfPeeled_gt_half H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C p₂ (by linarith)] at hEq_val
          let x1 : Metric.closedBall (0 : Euc 3) 2 := ⟨(2 : ℝ) • p₁.1.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
          have hx1_le : ‖x1.1‖ ≤ 1 := by
            change ‖(2 : ℝ) • p₁.1.1‖ ≤ 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
          change (H.hi.collarHiHomeo.symm (topSliceUpperHalf H b (x1, p₁.2), 0)).1 = _ at hEq_val
          rw [topSliceUpperHalf_le_one H b (x1, p₁.2) hx1_le] at hEq_val
          -- `hiBelt3DiskCap H b` lies in `Set.range (H.hiBelt3 b)`:
          let d2 : unitDisk 2 := ⟨p₁.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p₁.2.2))⟩
          let qH3 := (modelH3ToDiskCap (H.hi_r₀_pos b)).symm (⟨x1.1, mem_closedBall_zero_iff.mpr hx1_le⟩, d2)
          have hB : qH3.1 ∈ ModelBelt3 := by
            rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos b), (modelH3ToDiskCap (H.hi_r₀_pos b)).apply_symm_apply]
            exact p₁.2.2
          have hBelt_eq : hiBelt3DiskCap H b (⟨x1.1, mem_closedBall_zero_iff.mpr hx1_le⟩, p₁.2) =
              H.hiBelt3 b ⟨qH3.1, hB⟩ := rfl
          rw [hBelt_eq, H.hiBelt3_collar b ⟨qH3.1, hB⟩] at hEq_val
          obtain ⟨hA, hmEq⟩ := H.hi_inter_bot_H3 b _ ⟨qH3.1, hB.1⟩ hEq_val.symm
          rw [H.hiAtt_eq_hiTube b ⟨qH3.1, hA⟩, hTube_b] at hmEq
          have hv_eq := congrArg (fun z : SphereS2 × ClosedD2 => ‖z.2.1‖) (hatt_inj hmEq)
          have hnorm_v2 : ‖(2 * cT_b * ‖p₂.1.1‖) • p₂.2.1‖ = 2 * cT_b * ‖p₂.1.1‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mem_sphere_zero_iff_norm.mp p₂.2.2, mul_one]
          have hnorm_q : ‖cT_b • (modelH3ToDiskCap (H.hi_r₀_pos b) ⟨qH3.1, hA.1⟩).2.1‖ ≤ cT_b := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT_pos]
            nlinarith [mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos b) ⟨qH3.1, hA.1⟩).2.2]
          dsimp only at hv_eq; rw [hnorm_v2] at hv_eq; nlinarith
    · by_cases h2 : ‖p₂.1.1‖ < 1
      · by_cases h2' : (1 / 2 : ℝ) < ‖p₂.1.1‖
        · exact congrArg Subtype.val (hf_U₂.injective (show (f ∘ Subtype.val) ⟨p₁, by linarith [not_lt.mp h1]⟩ =
            (f ∘ Subtype.val) ⟨p₂, h2'⟩ from hEq))
        · exfalso
          have hp₂_le : ‖p₂.1.1‖ ≤ 1 / 2 := not_lt.mp h2'
          have hp₁_ge : 1 ≤ ‖p₁.1.1‖ := not_lt.mp h1
          have hEq_val : (f p₂).1 = (f p₁).1 := (congrArg Subtype.val hEq).symm
          rw [extendedBeltChartUpperHalfPeeled_lt_one H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C p₂ h2,
            extendedBeltChartUpperHalfPeeled_gt_half H S_active hb att_b hatt_inj hcT_pos hcT4 hTube_b hDisj_C p₁ (by linarith)] at hEq_val
          let x2 : Metric.closedBall (0 : Euc 3) 2 := ⟨(2 : ℝ) • p₂.1.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
          have hx2_le : ‖x2.1‖ ≤ 1 := by
            change ‖(2 : ℝ) • p₂.1.1‖ ≤ 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
          change (H.hi.collarHiHomeo.symm (topSliceUpperHalf H b (x2, p₂.2), 0)).1 = _ at hEq_val
          rw [topSliceUpperHalf_le_one H b (x2, p₂.2) hx2_le] at hEq_val
          let d2 : unitDisk 2 := ⟨p₂.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p₂.2.2))⟩
          let qH3 := (modelH3ToDiskCap (H.hi_r₀_pos b)).symm (⟨x2.1, mem_closedBall_zero_iff.mpr hx2_le⟩, d2)
          have hB : qH3.1 ∈ ModelBelt3 := by
            rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos b), (modelH3ToDiskCap (H.hi_r₀_pos b)).apply_symm_apply]
            exact p₂.2.2
          have hBelt_eq : hiBelt3DiskCap H b (⟨x2.1, mem_closedBall_zero_iff.mpr hx2_le⟩, p₂.2) =
              H.hiBelt3 b ⟨qH3.1, hB⟩ := rfl
          rw [hBelt_eq, H.hiBelt3_collar b ⟨qH3.1, hB⟩] at hEq_val
          obtain ⟨hA, hmEq⟩ := H.hi_inter_bot_H3 b _ ⟨qH3.1, hB.1⟩ hEq_val.symm
          rw [H.hiAtt_eq_hiTube b ⟨qH3.1, hA⟩, hTube_b] at hmEq
          have hv_eq := congrArg (fun z : SphereS2 × ClosedD2 => ‖z.2.1‖) (hatt_inj hmEq)
          have hnorm_v1 : ‖(2 * cT_b * ‖p₁.1.1‖) • p₁.2.1‖ = 2 * cT_b * ‖p₁.1.1‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mem_sphere_zero_iff_norm.mp p₁.2.2, mul_one]
          have hnorm_q : ‖cT_b • (modelH3ToDiskCap (H.hi_r₀_pos b) ⟨qH3.1, hA.1⟩).2.1‖ ≤ cT_b := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT_pos]
            nlinarith [mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos b) ⟨qH3.1, hA.1⟩).2.2]
          dsimp only at hv_eq; rw [hnorm_v1] at hv_eq; nlinarith
      · exact congrArg Subtype.val (hf_U₂.injective (show (f ∘ Subtype.val) ⟨p₁, by linarith [not_lt.mp h1]⟩ =
          (f ∘ Subtype.val) ⟨p₂, by linarith [not_lt.mp h2]⟩ from hEq))
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf_cont hf_inj hf_open

/-- **Lift Any Compactly Supported `AmbientIsotopy 4 U` on an Open Embedding `φ : V → X` (`extendIsotopyOfOpenEmbEuc4`)**:
Purely topological extension of an `AmbientIsotopy 4 U` (`U ⊆ V`, `IsOpen V`, `Topology.IsOpenEmbedding φ`)
to a `GlobalIsotopy X` fixing `(φ '' (Subtype.val ⁻¹' U))ᶜ` pointwise for all `t ∈ [0, 1]`! -/
def extendIsotopyOfOpenEmbEuc4 {X : Type*} [TopologicalSpace X] [T2Space X]
    {V U : Set Euc4} (hV : IsOpen V) (hUV : U ⊆ V)
    (φ : V → X) (hφ : Topology.IsOpenEmbedding φ)
    (A : AmbientIsotopy 4 U) : GlobalIsotopy X := by
  classical
  let K : Set Euc4 := A.exists_compact_support.choose
  have hKU : K ⊆ U := A.exists_compact_support.choose_spec.1
  have hKV : K ⊆ V := hKU.trans hUV
  have hKc : IsCompact K := A.exists_compact_support.choose_spec.2.1
  have hKfix : ∀ t x, x ∉ K → A.homeo t x = x := A.exists_compact_support.choose_spec.2.2
  have hKfix_symm : ∀ t x, x ∉ K → (A.homeo t).symm x = x := fun t x hx => by
    calc (A.homeo t).symm x = (A.homeo t).symm (A.homeo t x) := by rw [hKfix t x hx]
      _ = x := (A.homeo t).symm_apply_apply x
  let K' : Set V := Subtype.val ⁻¹' K
  have hK'c : IsCompact K' := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have himg : (Subtype.val : V → Euc4) '' K' = K := by
      ext x; constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hx; exact ⟨⟨x, hKV hx⟩, hx, rfl⟩
    rwa [himg]
  have hmaps_V : ∀ (t : ℝ) (z : V), A.homeo t z.1 ∈ V := fun t z => by
    by_cases hz : z.1 ∈ K
    · by_contra hnot
      have hnotK : A.homeo t z.1 ∉ K := fun h => hnot (hKV h)
      have heq := (A.homeo t).injective (hKfix t (A.homeo t z.1) hnotK)
      exact hnotK (heq ▸ hz)
    · rw [hKfix t z.1 hz]; exact z.2
  have hmaps_V_symm : ∀ (t : ℝ) (z : V), (A.homeo t).symm z.1 ∈ V := fun t z => by
    by_cases hz : z.1 ∈ K
    · by_contra hnot
      have hnotK : (A.homeo t).symm z.1 ∉ K := fun h => hnot (hKV h)
      have hfx := hKfix t ((A.homeo t).symm z.1) hnotK
      rw [(A.homeo t).apply_symm_apply] at hfx
      exact hnotK (hfx.symm ▸ hz)
    · rw [hKfix_symm t z.1 hz]; exact z.2
  let g_fwd : unitInterval → (V ≃ₜ V) := fun t =>
    { toFun := fun z => ⟨A.homeo t.1 z.1, hmaps_V t.1 z⟩
      invFun := fun z => ⟨(A.homeo t.1).symm z.1, hmaps_V_symm t.1 z⟩
      left_inv := fun z => Subtype.ext ((A.homeo t.1).symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext ((A.homeo t.1).apply_symm_apply z.1)
      continuous_toFun := ((A.homeo t.1).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((A.homeo t.1).symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hg_fix : ∀ (t : unitInterval) (z : V), z ∉ K' → g_fwd t z = z := fun t z hz =>
    Subtype.ext (hKfix t.1 z.1 hz)
  have hg_fix_symm : ∀ (t : unitInterval) (z : V), z ∉ K' → (g_fwd t).symm z = z := fun t z hz =>
    Subtype.ext (hKfix_symm t.1 z.1 hz)
  let h : unitInterval → (X ≃ₜ X) := fun t =>
    DiffTop.extendHomeoOfOpenEmbedding hφ (g_fwd t) hK'c (hg_fix t)
  have hcont_joint : ∀ (g : unitInterval → (V ≃ₜ V))
      (hg_cont : Continuous (fun p : unitInterval × V => g p.1 p.2))
      (hgf : ∀ t z, z ∉ K' → g t z = z),
      Continuous (fun p : unitInterval × X =>
        DiffTop.extendHomeoOfOpenEmbedding hφ (g p.1) hK'c (hgf p.1) p.2) := by
    intro g hg_cont hgf
    rw [continuous_iff_continuousAt]
    rintro ⟨t, y⟩
    by_cases hy : y ∈ Set.range φ
    · rcases hy with ⟨z, rfl⟩
      let eR : V ≃ₜ Set.range φ := hφ.isEmbedding.toHomeomorph
      have heR_eq : ∀ w : Set.range φ, φ (eR.symm w) = w.1 := fun w => by
        rw [← hφ.isEmbedding.toHomeomorph_apply_coe (eR.symm w)]
        exact congrArg Subtype.val (eR.apply_symm_apply w)
      have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ Set.range φ) :=
        isOpen_univ.prod hφ.isOpen_range
      have hcontOn : ContinuousOn
          (fun p : unitInterval × X => DiffTop.extendHomeoOfOpenEmbedding hφ (g p.1) hK'c (hgf p.1) p.2)
          ((Set.univ : Set unitInterval) ×ˢ Set.range φ) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hcomp : Continuous (fun q : ((Set.univ : Set unitInterval) ×ˢ Set.range φ) =>
            φ (g q.1.1 (eR.symm ⟨q.1.2, q.2.2⟩))) :=
          hφ.continuous.comp (hg_cont.comp ((continuous_fst.comp continuous_subtype_val).prodMk
            (eR.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q => q.2.2))))
        refine hcomp.congr fun q => ?_
        have hq_eq : q.1.2 = φ (eR.symm ⟨q.1.2, q.2.2⟩) := (heR_eq ⟨q.1.2, q.2.2⟩).symm
        exact (DiffTop.extendHomeoOfOpenEmbedding_apply_chart hφ (g q.1.1) hK'c (hgf q.1.1)
          (eR.symm ⟨q.1.2, q.2.2⟩)).symm.trans (congrArg _ hq_eq.symm)
      exact hcontOn.continuousAt (hopen.mem_nhds ⟨trivial, ⟨z, rfl⟩⟩)
    · have hclosed : IsClosed (φ '' K') := (hK'c.image hφ.continuous).isClosed
      have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ (φ '' K')ᶜ) := isOpen_univ.prod hclosed.isOpen_compl
      have hy_compl : y ∈ (φ '' K')ᶜ := fun ⟨z, _, hzy⟩ => hy ⟨z, hzy⟩
      have hev : (fun p : unitInterval × X => DiffTop.extendHomeoOfOpenEmbedding hφ (g p.1) hK'c (hgf p.1) p.2) =ᶠ[𝓝 (t, y)]
          (fun p : unitInterval × X => p.2) :=
        Filter.eventually_of_mem (hopen.mem_nhds ⟨trivial, hy_compl⟩) fun p hp =>
          DiffTop.extendHomeoOfOpenEmbedding_apply_outside hφ (g p.1) hK'c (hgf p.1) hp.2
      exact continuous_snd.continuousAt.congr hev.symm
  refine
    { homeo := h
      homeo_zero := by
        ext y
        change DiffTop.extendHomeoOfOpenEmbedding hφ (g_fwd 0) hK'c (hg_fix 0) y = y
        by_cases hy : y ∈ Set.range φ
        · rcases hy with ⟨z, rfl⟩
          rw [DiffTop.extendHomeoOfOpenEmbedding_apply_chart]
          have h0 : g_fwd 0 z = z := Subtype.ext (by change A.homeo 0 z.1 = z.1; rw [A.homeo_zero]; rfl)
          rw [h0]
        · exact DiffTop.extendHomeoOfOpenEmbedding_apply_outside hφ (g_fwd 0) hK'c (hg_fix 0)
            (fun ⟨z, _, hzy⟩ => hy ⟨z, hzy⟩)
      continuous_fwd := hcont_joint g_fwd
        ((A.continuous_apply.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _) hg_fix
      continuous_bwd := by
        have hsymm_eq : ∀ t : unitInterval, (h t).symm =
            DiffTop.extendHomeoOfOpenEmbedding hφ (g_fwd t).symm hK'c (hg_fix_symm t) := fun t => by
          ext y; apply (h t).injective; rw [(h t).apply_symm_apply]
          by_cases hy : y ∈ Set.range φ
          · rcases hy with ⟨z, rfl⟩
            symm
            change DiffTop.extendHomeoOfOpenEmbedding hφ (g_fwd t) hK'c (hg_fix t)
              (DiffTop.extendHomeoOfOpenEmbedding hφ (g_fwd t).symm hK'c (hg_fix_symm t) (φ z)) = φ z
            rw [DiffTop.extendHomeoOfOpenEmbedding_apply_chart, DiffTop.extendHomeoOfOpenEmbedding_apply_chart,
              (g_fwd t).apply_symm_apply]
          · have hnot : y ∉ φ '' K' := fun ⟨z, _, hzy⟩ => hy ⟨z, hzy⟩
            symm
            change DiffTop.extendHomeoOfOpenEmbedding hφ (g_fwd t) hK'c (hg_fix t)
              (DiffTop.extendHomeoOfOpenEmbedding hφ (g_fwd t).symm hK'c (hg_fix_symm t) y) = y
            rw [DiffTop.extendHomeoOfOpenEmbedding_apply_outside hφ _ hK'c _ hnot,
              DiffTop.extendHomeoOfOpenEmbedding_apply_outside hφ _ hK'c _ hnot]
        have hfun : (fun p : unitInterval × X => (h p.1).symm p.2) =
            (fun p : unitInterval × X =>
              DiffTop.extendHomeoOfOpenEmbedding hφ (g_fwd p.1).symm hK'c (hg_fix_symm p.1) p.2) := by
          funext p; rw [hsymm_eq p.1]
        rw [hfun]
        exact hcont_joint (fun t => (g_fwd t).symm)
          ((A.continuous_symm_apply.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))).subtype_mk _) hg_fix_symm }

lemma extendIsotopyOfOpenEmbEuc4_apply_chart {X : Type*} [TopologicalSpace X] [T2Space X]
    {V U : Set Euc4} (hV : IsOpen V) (hUV : U ⊆ V)
    (φ : V → X) (hφ : Topology.IsOpenEmbedding φ)
    (A : AmbientIsotopy 4 U) (t : unitInterval) (z : V) :
    (extendIsotopyOfOpenEmbEuc4 hV hUV φ hφ A).homeo t (φ z) =
      φ ⟨A.homeo t.1 z.1, by
        by_cases hz : z.1 ∈ A.exists_compact_support.choose
        · by_contra hnot
          have hnotK : A.homeo t.1 z.1 ∉ A.exists_compact_support.choose :=
            fun h => hnot (hUV (A.exists_compact_support.choose_spec.1 h))
          have heq := (A.homeo t.1).injective (A.exists_compact_support.choose_spec.2.2 t.1 _ hnotK)
          exact hnotK (heq ▸ hz)
        · rw [A.exists_compact_support.choose_spec.2.2 t.1 z.1 hz]; exact z.2⟩ := by
  unfold extendIsotopyOfOpenEmbEuc4; dsimp only
  exact DiffTop.extendHomeoOfOpenEmbedding_apply_chart hφ _ _ _ z

lemma extendIsotopyOfOpenEmbEuc4_apply_outside {X : Type*} [TopologicalSpace X] [T2Space X]
    {V U : Set Euc4} (hV : IsOpen V) (hUV : U ⊆ V)
    (φ : V → X) (hφ : Topology.IsOpenEmbedding φ)
    (A : AmbientIsotopy 4 U) (t : unitInterval) {y : X}
    (hy : y ∉ φ '' (Subtype.val ⁻¹' U)) :
    (extendIsotopyOfOpenEmbEuc4 hV hUV φ hφ A).homeo t y = y := by
  unfold extendIsotopyOfOpenEmbEuc4; dsimp only
  refine DiffTop.extendHomeoOfOpenEmbedding_apply_outside hφ _ _ _ ?_
  rintro ⟨z, hzK, rfl⟩
  exact hy ⟨z, A.exists_compact_support.choose_spec.1 hzK, rfl⟩

/-- Euclidean domain `beltEucDom := {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 4 ∧ |x 3| < π / 2}`
and its open embedding into `Metric.ball (0 : Euc 3) 2 × unitSphere 2` via `(Y, α) ↦ (Y, (cos α, sin α))`! -/
def beltEucDom : Set Euc4 :=
  {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < 4 ∧ |x 3| < Real.pi / 2}

lemma isOpen_beltEucDom : IsOpen beltEucDom :=
  (isOpen_lt ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
      ((PiLp.continuous_apply 2 _ 2).pow 2)) continuous_const).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 3).abs continuous_const)

def beltEucToBallSphere (z : beltEucDom) : Metric.ball (0 : Euc 3) 2 × unitSphere 2 :=
  (⟨WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2], by
      rw [mem_ball_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3)‖ ^ 2 = z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3), z.2.1]⟩,
   ⟨WithLp.toLp 2 ![Real.cos (z.1 3), Real.sin (z.1 3)], by
      change _ ∈ Metric.sphere (0 : Euc 2) 1
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![Real.cos (z.1 3), Real.sin (z.1 3)] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (z.1 3), Real.sin (z.1 3)] : Euc 2)]⟩)

lemma isOpenEmbedding_beltEucToBallSphere : Topology.IsOpenEmbedding beltEucToBallSphere := by
  let U_rng : Set (Metric.ball (0 : Euc 3) 2 × unitSphere 2) := {p | 0 < p.2.1 0}
  have hU_open : IsOpen U_rng :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd))
  let e : beltEucDom ≃ₜ U_rng :=
    { toFun := fun z => ⟨beltEucToBallSphere z, by
        change 0 < Real.cos (z.1 3)
        exact Real.cos_pos_of_mem_Ioo (abs_lt.mp z.2.2)⟩
      invFun := fun p => ⟨WithLp.toLp 2 ![p.1.1.1 0, p.1.1.1 1, p.1.1.1 2, Real.arcsin (p.1.2.1 1)], by
        have hsq : p.1.1.1 0 ^ 2 + p.1.1.1 1 ^ 2 + p.1.1.1 2 ^ 2 = ‖p.1.1.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
        have h1 : p.1.1.1 0 ^ 2 + p.1.1.1 1 ^ 2 + p.1.1.1 2 ^ 2 < 4 := by
          rw [hsq]; nlinarith [norm_nonneg p.1.1.1, mem_ball_zero_iff.mp p.1.1.2]
        have hu_sq : p.1.2.1 0 ^ 2 + p.1.2.1 1 ^ 2 = 1 := by
          have := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp p.1.2.2)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        have hpos0 : 0 < p.1.2.1 0 := p.2
        have hlt1 : |p.1.2.1 1| < 1 := by
          have : (p.1.2.1 1) ^ 2 < 1 := by nlinarith
          exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
        have h2 : |Real.arcsin (p.1.2.1 1)| < Real.pi / 2 := by
          rw [abs_lt]
          exact ⟨by
            have h1 := Real.arcsin_strictMono (abs_lt.mp hlt1).1
            rwa [Real.arcsin_neg_one] at h1,
            by
            have h1 := Real.arcsin_strictMono (abs_lt.mp hlt1).2
            rwa [Real.arcsin_one] at h1⟩
        exact ⟨h1, h2⟩⟩
      left_inv := fun z => by
        apply Subtype.ext; ext i; fin_cases i <;> simp [beltEucToBallSphere]
        exact Real.arcsin_sin (abs_lt.mp z.2.2).1.le (abs_lt.mp z.2.2).2.le
      right_inv := fun p => by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext <;> ext i <;> fin_cases i
        · simp [beltEucToBallSphere]
        · simp [beltEucToBallSphere]
        · simp [beltEucToBallSphere]
        · simp only [beltEucToBallSphere, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          rw [Real.cos_arcsin]
          have hu_sq : p.1.2.1 0 ^ 2 + p.1.2.1 1 ^ 2 = 1 := by
            have := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp p.1.2.2)
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
            simpa [Real.norm_eq_abs, sq_abs] using this
          have h1 : 1 - (p.1.2.1 1) ^ 2 = (p.1.2.1 0) ^ 2 := by linarith
          rw [h1, Real.sqrt_sq (le_of_lt p.2)]
        · simp only [beltEucToBallSphere, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          have hu_sq : p.1.2.1 0 ^ 2 + p.1.2.1 1 ^ 2 = 1 := by
            have := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp p.1.2.2)
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
            simpa [Real.norm_eq_abs, sq_abs] using this
          exact Real.sin_arcsin (by nlinarith [sq_nonneg (p.1.2.1 0)]) (by nlinarith [sq_nonneg (p.1.2.1 0)])
      continuous_toFun := by
        have h1 : Continuous (fun z : beltEucDom => (WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3)) :=
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
            (continuous_pi fun i => by fin_cases i <;> exact (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val)
        have h2 : Continuous (fun z : beltEucDom => (WithLp.toLp 2 ![Real.cos (z.1 3), Real.sin (z.1 3)] : Euc 2)) :=
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp
            (continuous_pi fun i => by
              fin_cases i
              · exact Real.continuous_cos.comp ((PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val)
              · exact Real.continuous_sin.comp ((PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val))
        exact ((h1.subtype_mk _).prodMk (h2.subtype_mk _)).subtype_mk _
      continuous_invFun := by
        refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp
          (continuous_pi fun i => ?_)).subtype_mk _
        fin_cases i
        · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        · exact (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        · exact (PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        · exact Real.continuous_arcsin.comp
            ((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) }
  have heq : beltEucToBallSphere = Subtype.val ∘ e := rfl
  rw [heq]
  exact hU_open.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

end Part2AUpperHalfAndExtendedBelt

/-! ## Part 2B — Polar Concentration, Global Pushoff Persistence, & Single Annular Handle Slide -/

section Part2BSingleAnnularHandleSlide

/-- Inverse of an `OrientationPreservingS2Diffeo` (`det > 0` via inverse function derivative `det(A⁻¹) = det(A)⁻¹ > 0`!). -/
def OrientationPreservingS2Diffeo.symm (φ : OrientationPreservingS2Diffeo) :
    OrientationPreservingS2Diffeo where
  toHomeo := φ.toHomeo.symm
  extFun := φ.extInv
  extInv := φ.extFun
  contDiffOn_extFun := φ.contDiffOn_extInv
  contDiffOn_extInv := φ.contDiffOn_extFun
  maps_ne_zero := φ.inv_maps_ne_zero
  inv_maps_ne_zero := φ.maps_ne_zero
  extFun_eq := φ.extInv_eq
  extInv_eq := φ.extFun_eq
  det_pos := fun w => by
    let w₀ : SphereS2 := φ.toHomeo.symm w
    have hw₀ : φ.toHomeo w₀ = w := φ.toHomeo.apply_symm_apply w
    let f : Euc 2 → Euc 2 := fun u => sphereLocalInv4D w (φ.extFun (sphereLocalParam4D w₀ u))
    let g : Euc 2 → Euc 2 := fun u => sphereLocalInv4D w₀ (φ.extInv (sphereLocalParam4D w u))
    have hf_at : f (sphereLocalCoord4D w₀) = sphereLocalCoord4D w := by
      dsimp only [f]; rw [sphereLocalParam4D_apply_coord, φ.extFun_eq, hw₀, sphereLocalInv4D_self]
    have hg_at : g (sphereLocalCoord4D w) = sphereLocalCoord4D w₀ := by
      dsimp only [g]; rw [sphereLocalParam4D_apply_coord, φ.extInv_eq, sphereLocalInv4D_self]
    have hparam_cd : ∀ θ : SphereS2, ContDiff ℝ ∞ (sphereLocalParam4D θ) := fun θ => by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinus.comp reflectX1Euc2_a5d.contDiff
    have hinv_cd : ∀ θ : SphereS2, ContDiffAt ℝ ∞ (sphereLocalInv4D θ) θ.1 := fun θ =>
      contDiffAt_sphereLocalInv4D_of_mem (by split_ifs <;> linarith)
    have hf_cd : ContDiffAt ℝ ∞ f (sphereLocalCoord4D w₀) := by
      have h1 : ContDiffAt ℝ ∞ (fun u => φ.extFun (sphereLocalParam4D w₀ u)) (sphereLocalCoord4D w₀) :=
        (φ.contDiffOn_extFun.contDiffAt (isOpen_ne.mem_nhds (by
          rw [sphereLocalParam4D_apply_coord]; exact (mem_annularSphereDomain_of_sphere w₀ 0).1))).comp
          (sphereLocalCoord4D w₀) (hparam_cd w₀).contDiffAt
      have hval : φ.extFun (sphereLocalParam4D w₀ (sphereLocalCoord4D w₀)) = w.1 := by
        rw [sphereLocalParam4D_apply_coord, φ.extFun_eq, hw₀]
      exact (hval ▸ hinv_cd w).comp (sphereLocalCoord4D w₀) h1
    have hg_cd : ContDiffAt ℝ ∞ g (sphereLocalCoord4D w) := by
      have h1 : ContDiffAt ℝ ∞ (fun u => φ.extInv (sphereLocalParam4D w u)) (sphereLocalCoord4D w) :=
        (φ.contDiffOn_extInv.contDiffAt (isOpen_ne.mem_nhds (by
          rw [sphereLocalParam4D_apply_coord]; exact (mem_annularSphereDomain_of_sphere w 0).1))).comp
          (sphereLocalCoord4D w) (hparam_cd w).contDiffAt
      have hval : φ.extInv (sphereLocalParam4D w (sphereLocalCoord4D w)) = w₀.1 := by
        rw [sphereLocalParam4D_apply_coord, φ.extInv_eq]
      exact (hval ▸ hinv_cd w₀).comp (sphereLocalCoord4D w) h1
    -- Near `sphereLocalCoord4D w`, `f (g u) = u`!
    have hfg_ev : (f ∘ g) =ᶠ[𝓝 (sphereLocalCoord4D w)] id := by
      let H_w₀ : Set (Euc 3) := {x | if 0 ≤ w₀.1 2 then -1 / 2 < x 2 else x 2 < 1 / 2}
      have hHw₀_open : IsOpen H_w₀ := by
        dsimp only [H_w₀]; split_ifs
        · exact isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 2)
        · exact isOpen_Iio.preimage (PiLp.continuous_apply 2 _ 2)
      have hw₀_H : w₀.1 ∈ H_w₀ := by dsimp only [H_w₀]; split_ifs <;> linarith
      have h1_ev : ∀ᶠ u in 𝓝 (sphereLocalCoord4D w),
          φ.extInv (sphereLocalParam4D w u) ∈ H_w₀ := by
        have hcont : ContinuousAt (fun u => φ.extInv (sphereLocalParam4D w u)) (sphereLocalCoord4D w) :=
          ((φ.contDiffOn_extInv.contDiffAt (isOpen_ne.mem_nhds (by
            rw [sphereLocalParam4D_apply_coord]; exact (mem_annularSphereDomain_of_sphere w 0).1))).continuousAt).comp
            (hparam_cd w).continuous.continuousAt
        exact hcont.eventually (by
          dsimp only; rw [sphereLocalParam4D_apply_coord, φ.extInv_eq]
          exact hHw₀_open.mem_nhds hw₀_H)
      filter_upwards [h1_ev] with u hu
      let θ : SphereS2 := ⟨sphereLocalParam4D w u, sphereLocalParam4D_mem_sphere w u⟩
      have hinv_eq : φ.extInv (sphereLocalParam4D w u) = (φ.toHomeo.symm θ).1 := φ.extInv_eq θ
      have hparam_back : sphereLocalParam4D w₀ (g u) = (φ.toHomeo.symm θ).1 := by
        dsimp only [g]; rw [hinv_eq]
        exact sphereLocalParam4D_sphereLocalInv4D w₀ (φ.toHomeo.symm θ).2 (by
          rw [hinv_eq] at hu; dsimp only [H_w₀] at hu; split_ifs at hu ⊢ <;> linarith)
      change sphereLocalInv4D w (φ.extFun (sphereLocalParam4D w₀ (g u))) = u
      rw [hparam_back, φ.extFun_eq, φ.toHomeo.apply_symm_apply]
      -- `sphereLocalInv4D w (sphereLocalParam4D w u) = u` everywhere!
      change sphereLocalInv4D w (sphereLocalParam4D w u) = u
      exact sphereLocalInv4D_sphereLocalParam4D_self w u
    have hcomp_fd : (fderiv ℝ f (sphereLocalCoord4D w₀)).comp (fderiv ℝ g (sphereLocalCoord4D w)) =
        ContinuousLinearMap.id ℝ (Euc 2) := by
      have h1 := fderiv_comp (sphereLocalCoord4D w)
        (by rw [hg_at]; exact hf_cd.differentiableAt (by simp)) (hg_cd.differentiableAt (by simp))
      rw [hg_at] at h1
      rw [← h1, hfg_ev.fderiv_eq, (hasFDerivAt_id _).fderiv]
    have hdet_mul : LinearMap.det (fderiv ℝ f (sphereLocalCoord4D w₀)).toLinearMap *
        LinearMap.det (fderiv ℝ g (sphereLocalCoord4D w)).toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      change LinearMap.det ((fderiv ℝ f (sphereLocalCoord4D w₀)).comp (fderiv ℝ g (sphereLocalCoord4D w))).toLinearMap = 1
      rw [hcomp_fd]; exact LinearMap.det_id
    have hf_pos : 0 < LinearMap.det (fderiv ℝ f (sphereLocalCoord4D w₀)).toLinearMap := by
      have h := φ.det_pos w₀; rwa [hw₀] at h
    nlinarith

/-- **Polar Concentration of Any Finite Set on `S²` (`exists_orientPreservingS2_push_finite_south`)**:
Given ANY finite set `F ⊆ SphereS2` and any point `θ₀ ∉ F`, constructs an `OrientationPreservingS2Diffeo φ`
such that `φ.toHomeo northPoleS2 = θ₀` AND EVERY `w : SphereS2` with `φ.toHomeo w ∈ F` satisfies
**`w.1 2 < -7 / 8`**! -/
theorem exists_orientPreservingS2_push_finite_south {F : Set SphereS2} (hF : F.Finite)
    {θ₀ : SphereS2} (hθ₀ : θ₀ ∉ F) :
    ∃ φ : OrientationPreservingS2Diffeo,
      φ.toHomeo northPoleS2 = θ₀ ∧
      ∀ w : SphereS2, φ.toHomeo w ∈ F → w.1 2 < -(7 / 8 : ℝ) := by
  obtain ⟨φ_rot, hrot⟩ := exists_orientPreservingS2_map_to_northPole θ₀
  let S_img : Finset SphereS2 := (hF.image φ_rot.toHomeo).toFinset
  let M : ℝ := if hne : S_img.Nonempty then S_img.sup' hne (fun q => q.1 2) else 0
  have hM_lt1 : M < 1 := by
    dsimp only [M]; split_ifs with hne
    · rw [Finset.sup'_lt_iff hne]
      intro q hq
      rcases (hF.image φ_rot.toHomeo).mem_toFinset.mp hq with ⟨p, hpF, rfl⟩
      have hneN : φ_rot.toHomeo p ≠ northPoleS2 := fun hEq =>
        hθ₀ ((φ_rot.toHomeo.injective (hEq.trans hrot.symm)) ▸ hpF)
      have hsq : (φ_rot.toHomeo p).1 0 ^ 2 + (φ_rot.toHomeo p).1 1 ^ 2 + (φ_rot.toHomeo p).1 2 ^ 2 = 1 := by
        have h1 := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp (φ_rot.toHomeo p).2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      have hle1 : (φ_rot.toHomeo p).1 2 ≤ 1 := by
        nlinarith [sq_nonneg ((φ_rot.toHomeo p).1 0), sq_nonneg ((φ_rot.toHomeo p).1 1)]
      refine lt_of_le_of_ne hle1 fun hEq1 => hneN ?_
      apply Subtype.ext; ext i; fin_cases i
      · change (φ_rot.toHomeo p).1 0 = 0; nlinarith [sq_nonneg ((φ_rot.toHomeo p).1 0), sq_nonneg ((φ_rot.toHomeo p).1 1)]
      · change (φ_rot.toHomeo p).1 1 = 0; nlinarith [sq_nonneg ((φ_rot.toHomeo p).1 0), sq_nonneg ((φ_rot.toHomeo p).1 1)]
      · exact hEq1
    · exact zero_lt_one
  have hM_ge_neg1 : -1 ≤ M := by
    dsimp only [M]; split_ifs with hne
    · obtain ⟨q, hq⟩ := hne
      have hsq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = 1 := by
        have h1 := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp q.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      have hq_ge : -1 ≤ q.1 2 := by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
      exact le_trans hq_ge (Finset.le_sup' (fun q : SphereS2 => q.1 2) hq)
    · norm_num
  let δ : ℝ := (1 - M) / 32
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_le : δ ≤ 1 / 16 := by dsimp only [δ]; linarith
  let a : ℝ := 1 - δ
  have ha : |a| < 1 := abs_lt.mpr ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
  let φ : OrientationPreservingS2Diffeo := φ_rot.symm.comp (mobiusZS2 a ha)
  refine ⟨φ, ?_, fun w hw => ?_⟩
  · change φ_rot.toHomeo.symm ((mobiusZS2 a ha).toHomeo northPoleS2) = θ₀
    have hmobN : (mobiusZS2 a ha).toHomeo northPoleS2 = northPoleS2 := by
      apply Subtype.ext
      change mobiusZFun a northPoleS2.1 = northPoleS2.1
      rw [mobiusZFun_of_norm_eq_one (mem_sphere_zero_iff_norm.mp northPoleS2.2)]
      ext i; fin_cases i <;> simp [northPoleS2]
      field_simp [show (1 : ℝ) + a ≠ 0 by dsimp only [a]; linarith]
    rw [hmobN, ← hrot, φ_rot.toHomeo.symm_apply_apply]
  · have hmem : (mobiusZS2 a ha).toHomeo w ∈ S_img := by
      rw [(hF.image φ_rot.toHomeo).mem_toFinset]
      exact ⟨φ.toHomeo w, hw, φ_rot.toHomeo.apply_symm_apply _⟩
    have hleM : ((mobiusZS2 a ha).toHomeo w).1 2 ≤ M := by
      dsimp only [M]; rw [dite_eq_left ⟨_, hmem⟩]
      exact Finset.le_sup' (fun q : SphereS2 => q.1 2) hmem
    have hval : ((mobiusZS2 a ha).toHomeo w).1 2 = (w.1 2 + a) / (1 + a * w.1 2) := by
      change (mobiusZFun a w.1) 2 = _
      rw [mobiusZFun_of_norm_eq_one (mem_sphere_zero_iff_norm.mp w.2)]; rfl
    rw [hval] at hleM
    have hw_abs : |w.1 2| ≤ 1 := by
      have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
        have h1 := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)],
        by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]⟩
    have hden_pos : 0 < 1 + a * w.1 2 := by
      have ha1 := abs_lt.mp ha; have hw1 := abs_le.mp hw_abs; nlinarith
    rw [div_le_iff₀ hden_pos] at hleM
    by_contra hge; push Not at hge
    have hM_eq : M = 1 - 32 * δ := by dsimp only [δ]; ring
    have ha_eq : a = 1 - δ := rfl
    have hdiff : (w.1 2 + a) - M * (1 + a * w.1 2) = δ * (31 + 33 * w.1 2 - 32 * δ * w.1 2) := by
      rw [hM_eq, ha_eq]; ring
    have hpos_br : 0 < 31 + 33 * w.1 2 - 32 * δ * w.1 2 := by
      by_cases h0 : 0 ≤ w.1 2 <;> nlinarith
    have hpos : 0 < (w.1 2 + a) - M * (1 + a * w.1 2) := by rw [hdiff]; exact mul_pos hδ_pos hpos_br
    linarith

/-- **Global Parallel-Pushoff Transversality, Algebraic Intersection, & Southern-Cap Persistence
(`exists_global_annular_pushoff_persistence_4d`)**:
Wraps `exists_local_transverse_persistence_6d` + compactness of `S² × S²`: given a regular embedded
`G : AnnularCInfFramedSphere M ∅` meeting finitely many `T : Fin m → AnnularCInfFramedSphere M ∅`
transversely (with all intersections of `G` in `{w | w.1 2 < -7 / 8}`), finds `ρ_tr > 0` such that
for **EVERY** `v : Euc 2` with `‖v‖ < ρ_tr` and `r > 0`, `‖v‖ + r ≤ 1`:
1. `(G.shiftFrame v r).IsRegular`,
2. Every coincidence of `(G.shiftFrame v r).core` with `(T i).core` lies in `{w | w.1 2 < -3 / 4}`,
3. `(T i).core` meets `(G.shiftFrame v r).core` transversely everywhere, and
4. `annularSphereAlgInter orient (T i) (G.shiftFrame v r) = annularSphereAlgInter orient (T i) G`! -/
set_option maxHeartbeats 800000 in
theorem exists_global_annular_pushoff_persistence_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (G : AnnularCInfFramedSphere M ∅)
    (hG_reg : G.IsRegular)
    {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M ∅)
    (hfin : ∀ b : Fin m, {p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2}.Finite)
    (htr : ∀ (b : Fin m) (x y : SphereS2), (T b).core x = G.core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) x) (annularLocalCoreMap4D G y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hsouth : ∀ (b : Fin m) (x y : SphereS2), (T b).core x = G.core y → y.1 2 < -(7 / 8 : ℝ)) :
    ∃ ρ_tr : ℝ, 0 < ρ_tr ∧
      ∀ (v : Euc 2) (_hv : ‖v‖ < ρ_tr) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
        let gV := G.shiftFrame v r hr hb
        gV.IsRegular ∧
        ∀ b : Fin m,
          ∃ (hfinV : {p : SphereS2 × SphereS2 | (T b).core p.1 = gV.core p.2}.Finite),
            (∀ x y : SphereS2, (T b).core x = gV.core y → y.1 2 < -(3 / 4 : ℝ)) ∧
            (∀ x y : SphereS2, (T b).core x = gV.core y →
              manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) x) (annularLocalCoreMap4D gV y)
                (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
            annularSphereAlgInter orient (T b) gV hfinV = annularSphereAlgInter orient (T b) G (hfin b) := by
  classical
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨ρ_reg, hρreg_pos, hρreg_spec⟩ := G.exists_small_shiftFrame_isRegular hG_reg
  have hρT_ex : ∀ b : Fin m, ∃ ρ > 0,
      ∀ (v : Euc 2) (_hv : ‖v‖ < ρ) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
        let gV := G.shiftFrame v r hr hb
        ∃ (hfinV : {p : SphereS2 × SphereS2 | (T b).core p.1 = gV.core p.2}.Finite),
          (∀ x y : SphereS2, (T b).core x = gV.core y → y.1 2 < -(3 / 4 : ℝ)) ∧
          (∀ x y : SphereS2, (T b).core x = gV.core y →
            manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) x) (annularLocalCoreMap4D gV y)
              (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
          annularSphereAlgInter orient (T b) gV hfinV = annularSphereAlgInter orient (T b) G (hfin b) := fun b => by
    let S_pts : Finset (SphereS2 × SphereS2) := (hfin b).toFinset
    let pairs_ne : Finset ((SphereS2 × SphereS2) × (SphereS2 × SphereS2)) :=
      (S_pts ×ˢ S_pts).filter fun p => p.1 ≠ p.2
    let d_sep : ℝ := if h : pairs_ne.Nonempty then pairs_ne.inf' h (fun p => dist p.1 p.2) else 1
    have hd_sep_pos : 0 < d_sep := by
      dsimp only [d_sep]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun p hp => dist_pos.mpr (Finset.mem_filter.mp hp).2
      · exact one_pos
    have hd_sep_le : ∀ q₁ ∈ S_pts, ∀ q₂ ∈ S_pts, q₁ ≠ q₂ → d_sep ≤ dist q₁ q₂ := fun q₁ hq₁ q₂ hq₂ hne => by
      have hmem : (q₁, q₂) ∈ pairs_ne := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq₁, hq₂⟩, hne⟩
      dsimp only [d_sep]; rw [dite_eq_left ⟨(q₁, q₂), hmem⟩]
      exact Finset.inf'_le (fun p : (SphereS2 × SphereS2) × (SphereS2 × SphereS2) => dist p.1 p.2) hmem
    let S_cap : Set SphereS2 := {y : SphereS2 | y.1 2 < -(3 / 4 : ℝ)}
    have hScap_open : IsOpen S_cap :=
      isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
    have hloc : ∀ q : SphereS2 × SphereS2, ∃ (W_x W_y : Set SphereS2) (r_q : ℝ),
        IsOpen W_x ∧ q.1 ∈ W_x ∧ W_x ⊆ Metric.ball q.1 (d_sep / 2) ∧
        IsOpen W_y ∧ q.2 ∈ W_y ∧ W_y ⊆ Metric.ball q.2 (d_sep / 2) ∧ 0 < r_q ∧
        (q ∈ S_pts →
          W_y ⊆ S_cap ∧
          ∀ (v : Euc 2) (_hv : ‖v‖ < r_q) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
            (∃! p : SphereS2 × SphereS2, p.1 ∈ W_x ∧ p.2 ∈ W_y ∧ (T b).core p.1 = (G.shiftFrame v r hr hb).core p.2) ∧
            (∀ p : SphereS2 × SphereS2, p.1 ∈ W_x → p.2 ∈ W_y → (T b).core p.1 = (G.shiftFrame v r hr hb).core p.2 →
              manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) p.1)
                  (annularLocalCoreMap4D (G.shiftFrame v r hr hb) p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) =
                manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) q.1)
                  (annularLocalCoreMap4D G q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2))) := fun q => by
      by_cases hq : q ∈ S_pts
      · have hq_eq : (T b).core q.1 = G.core q.2 := (hfin b).mem_toFinset.mp hq
        have hq_tr := htr b q.1 q.2 hq_eq
        have hq_south : q.2 ∈ S_cap := by change q.2.1 2 < -(3 / 4); linarith [hsouth b q.1 q.2 hq_eq]
        obtain ⟨hHo, hq1_Ho, hHinv_c, hHinv_q1, hHinv_l, hHinv_r⟩ := hemisphereOpen_a5d_props q.1
        have hparam_cd : ContDiff ℝ ∞ (sphereLocalParam4D q.1) := by
          unfold sphereLocalParam4D; split_ifs
          · exact contDiff_sphereS2HemispherePlus
          · exact contDiff_sphereS2HemisphereMinus.comp reflectX1Euc2_a5d.contDiff
        let pS2 : Euc 2 → SphereS2 := fun u => ⟨sphereLocalParam4D q.1 u, sphereLocalParam4D_mem_sphere q.1 u⟩
        have hpS2_cont : Continuous pS2 := Continuous.subtype_mk hparam_cd.continuous (fun u => sphereLocalParam4D_mem_sphere q.1 u)
        let U_loc : Set (Euc 2) := pS2 ⁻¹' (hemisphereOpen_a5d q.1 ∩ Metric.ball q.1 (d_sep / 2))
        have hUloc_o : IsOpen U_loc := (hHo.inter Metric.isOpen_ball).preimage hpS2_cont
        have ha₀_Uloc : sphereLocalCoord4D q.1 ∈ U_loc := by
          have hEq : pS2 (sphereLocalCoord4D q.1) = q.1 := Subtype.ext (sphereLocalParam4D_apply_coord q.1)
          change pS2 (sphereLocalCoord4D q.1) ∈ hemisphereOpen_a5d q.1 ∩ Metric.ball q.1 (d_sep / 2)
          rw [hEq]; exact ⟨hq1_Ho, Metric.mem_ball_self (half_pos hd_sep_pos)⟩
        obtain ⟨W_a, W_y, r_q, hWa_o, _, hWa_sub, hWy_o, hy_m, hWy_sub, hr_q_pos, _, hspec⟩ :=
          exists_local_transverse_persistence_6d orient G hUloc_o
            (contMDiff_annularSphereLocalCoreMap4D (T b) q.1).contMDiffOn ha₀_Uloc
            (Metric.isOpen_ball.inter hScap_open) q.2 ⟨Metric.mem_ball_self (half_pos hd_sep_pos), hq_south⟩
            (by rw [annularSphereLocalCoreMap4D_apply_coord]; exact hq_eq) hq_tr
        let W_x : Set SphereS2 := hemisphereOpen_a5d q.1 ∩ hemisphereInv_a5d q.1 ⁻¹' W_a
        have hWx_o : IsOpen W_x := hHinv_c.isOpen_inter_preimage hHo hWa_o
        have hq1_Wx : q.1 ∈ W_x := ⟨hq1_Ho, by show hemisphereInv_a5d q.1 q.1 ∈ W_a; rwa [hHinv_q1]⟩
        have hWx_sub : W_x ⊆ Metric.ball q.1 (d_sep / 2) := fun x hx => by
          have hmem := (hWa_sub hx.2).2
          have hEq : pS2 (hemisphereInv_a5d q.1 x) = x := Subtype.ext (hHinv_l x hx.1)
          rwa [hEq] at hmem
        refine ⟨W_x, W_y, r_q, hWx_o, hq1_Wx, hWx_sub, hWy_o, hy_m, hWy_sub.trans Set.inter_subset_left, hr_q_pos,
          fun _ => ⟨hWy_sub.trans Set.inter_subset_right, fun v hv r hr hb => ?_⟩⟩
        obtain ⟨⟨⟨a_s, y_s⟩, ⟨ha_s, hy_s, hhit_s⟩, huniq_s⟩, hsgn_s⟩ := hspec v hv r hr hb
        have hcore_T : ∀ x ∈ W_x, annularSphereLocalCoreMap4D (T b) q.1 (hemisphereInv_a5d q.1 x) = (T b).core x := fun x hx => by
          change (T b).extMap (sphereLocalParam4D q.1 (hemisphereInv_a5d q.1 x), 0) = (T b).core x
          rw [hHinv_l x hx.1]; exact (T b).extMap_eq x ⟨0, mem_closedBall_self zero_le_one⟩
        constructor
        · let x_s : SphereS2 := pS2 a_s
          have hx_s_Wx : x_s ∈ W_x := ⟨(hWa_sub ha_s).1, by
            show hemisphereInv_a5d q.1 x_s ∈ W_a; rwa [hHinv_r a_s (hWa_sub ha_s).1]⟩
          have hxs_hit : (T b).core x_s = (G.shiftFrame v r hr hb).core y_s := by
            rw [← hcore_T x_s hx_s_Wx, hHinv_r a_s (hWa_sub ha_s).1]; exact hhit_s
          refine ⟨(x_s, y_s), ⟨hx_s_Wx, hy_s, hxs_hit⟩, ?_⟩
          rintro ⟨x, y⟩ ⟨hx_W, hy_W, hxy⟩
          have heq_ay := huniq_s (hemisphereInv_a5d q.1 x, y) ⟨hx_W.2, hy_W, (hcore_T x hx_W).trans hxy⟩
          have ha_eq : hemisphereInv_a5d q.1 x = a_s := congrArg Prod.fst heq_ay
          have hy_eq : y = y_s := congrArg Prod.snd heq_ay
          exact Prod.ext (Subtype.ext (by rw [← hHinv_l x hx_W.1, ha_eq])) hy_eq
        · rintro ⟨x, y⟩ hx_W hy_W hxy
          have h1 := hsgn_s (hemisphereInv_a5d q.1 x, y) hx_W.2 hy_W ((hcore_T x hx_W).trans hxy)
          have hswap1 : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) q.1)
              (annularSphereLocalCoreMap4D (G.shiftFrame v r hr hb) y) (hemisphereInv_a5d q.1 x) (sphereLocalCoord4D y) =
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.shiftFrame v r hr hb) y)
                (annularSphereLocalCoreMap4D (T b) q.1) (sphereLocalCoord4D y) (hemisphereInv_a5d q.1 x) :=
            manifoldTransverseSign4D_swap_a5d orient (by
              rw [hcore_T x hx_W, annularSphereLocalCoreMap4D_apply_coord]; exact hxy)
          have hswap2 : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.shiftFrame v r hr hb) y)
              (annularSphereLocalCoreMap4D (T b) x) (sphereLocalCoord4D y) (sphereLocalCoord4D x) =
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) x)
                (annularSphereLocalCoreMap4D (G.shiftFrame v r hr hb) y) (sphereLocalCoord4D x) (sphereLocalCoord4D y) :=
            manifoldTransverseSign4D_swap_a5d orient (by
              rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hxy.symm)
          rw [hswap1, manifoldTransverseSign4D_annular_invariant_right orient (T b) (hHinv_l x hx_W.1), hswap2] at h1
          exact h1
      · exact ⟨Metric.ball q.1 (d_sep / 2), Metric.ball q.2 (d_sep / 2), 1,
          Metric.isOpen_ball, Metric.mem_ball_self (half_pos hd_sep_pos), Subset.rfl,
          Metric.isOpen_ball, Metric.mem_ball_self (half_pos hd_sep_pos), Subset.rfl, one_pos,
          fun h => False.elim (hq h)⟩
    choose Wx Wy rq hWx_o hWx_m hWx_sub hWy_o hWy_m hWy_sub hrq_pos hrq_spec using hloc
    let C_out : Set (SphereS2 × SphereS2) := (⋃ q ∈ S_pts, Wx q ×ˢ Wy q)ᶜ
    have hCout_cl : IsClosed C_out := (isOpen_biUnion fun q _ => (hWx_o q).prod (hWy_o q)).isClosed_compl
    have hCout_cpt : IsCompact C_out := hCout_cl.isCompact
    have hρ_out_ex : ∃ ρ_out > 0, ∀ (v : Euc 2), ‖v‖ < ρ_out → ∀ p ∈ C_out,
        ∀ (hv1 : ‖v‖ ≤ 1), (T b).core p.1 ≠ G.framing (p.2, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩) := by
      by_cases hne : C_out.Nonempty
      · have hdist_cont : Continuous (fun p : SphereS2 × SphereS2 => dist ((T b).core p.1) (G.core p.2)) :=
          ((T b).core.continuous.comp continuous_fst).dist (G.core.continuous.comp continuous_snd)
        obtain ⟨p_min, hp_min, hp_le⟩ := hCout_cpt.exists_isMinOn hne hdist_cont.continuousOn
        have hη_pos : 0 < dist ((T b).core p_min.1) (G.core p_min.2) := by
          refine dist_pos.mpr fun hEq => ?_
          exact hp_min (mem_iUnion₂.mpr ⟨p_min, (hfin b).mem_toFinset.mpr hEq, hWx_m p_min, hWy_m p_min⟩)
        set η := dist ((T b).core p_min.1) (G.core p_min.2)
        haveI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
        rcases Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous G.framing.continuous)
          η hη_pos with ⟨δ, hδ_pos, hδ_spec⟩
        refine ⟨min δ 1, lt_min hδ_pos one_pos, fun v hv p hp hv1 hEq => ?_⟩
        have hclose : dist (G.framing (p.2, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩)) (G.core p.2) < η := by
          apply hδ_spec; rw [Prod.dist_eq, dist_self, max_lt_iff]
          exact ⟨hδ_pos, by simpa [Subtype.dist_eq, dist_eq_norm] using lt_of_lt_of_le hv (min_le_left _ _)⟩
        rw [← hEq] at hclose
        linarith [hp_le hp]
      · exact ⟨1, one_pos, fun _ _ p hp _ => False.elim (hne ⟨p, hp⟩)⟩
    obtain ⟨ρ_out, hρout_pos, hρout_spec⟩ := hρ_out_ex
    let ρ_loc : ℝ := if h : S_pts.Nonempty then S_pts.inf' h rq else 1
    have hρloc_pos : 0 < ρ_loc := by
      dsimp only [ρ_loc]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun q _ => hrq_pos q
      · exact one_pos
    refine ⟨min ρ_out (min ρ_loc 1), lt_min hρout_pos (lt_min hρloc_pos one_pos), fun v hv r hr hb => ?_⟩
    let gV := G.shiftFrame v r hr hb
    have hv_out : ‖v‖ < ρ_out := lt_of_lt_of_le hv (min_le_left _ _)
    have hv_loc : ‖v‖ < ρ_loc := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_left _ _))
    have hv_le1 : ‖v‖ ≤ 1 := by linarith
    have hdisj_boxes : ∀ q₁ ∈ S_pts, ∀ q₂ ∈ S_pts, q₁ ≠ q₂ →
        Disjoint (Wx q₁ ×ˢ Wy q₁) (Wx q₂ ×ˢ Wy q₂) := fun q₁ hq₁ q₂ hq₂ hne => by
      rw [Set.disjoint_left]; rintro p ⟨hp1x, hp1y⟩ ⟨hp2x, hp2y⟩
      have h1 : dist p q₁ < d_sep / 2 := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp (hWx_sub q₁ hp1x), Metric.mem_ball.mp (hWy_sub q₁ hp1y)⟩
      have h2 : dist p q₂ < d_sep / 2 := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp (hWx_sub q₂ hp2x), Metric.mem_ball.mp (hWy_sub q₂ hp2y)⟩
      have htr' := dist_triangle q₁ p q₂; rw [dist_comm q₁ p] at htr'
      linarith [hd_sep_le q₁ hq₁ q₂ hq₂ hne]
    have hcover_hit : ∀ p : SphereS2 × SphereS2, (T b).core p.1 = gV.core p.2 →
        ∃ q ∈ S_pts, p ∈ Wx q ×ˢ Wy q := fun p hp => by
      by_contra hnot
      have hpC : p ∈ C_out := fun hm => by rcases mem_iUnion₂.mp hm with ⟨q, hq, hpq⟩; exact hnot ⟨q, hq, hpq⟩
      have hcore_eq : gV.core p.2 = G.framing (p.2, ⟨v, mem_closedBall_zero_iff.mpr hv_le1⟩) := by
        change G.framing (p.2, ⟨v + r • 0, _⟩) = _; congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
      exact hρout_spec v hv_out p hpC hv_le1 (hp.trans hcore_eq)
    have hq_ex : ∀ q : {p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2},
        ∃! p : SphereS2 × SphereS2, p.1 ∈ Wx q.1 ∧ p.2 ∈ Wy q.1 ∧ (T b).core p.1 = gV.core p.2 := fun q => by
      have hqS : q.1 ∈ S_pts := (hfin b).mem_toFinset.mpr q.2
      have hvq : ‖v‖ < rq q.1 := by
        have hle : ρ_loc ≤ rq q.1 := by dsimp only [ρ_loc]; rw [dite_eq_left ⟨q.1, hqS⟩]; exact Finset.inf'_le rq hqS
        linarith
      exact ((hrq_spec q.1 hqS).2 v hvq r hr hb).1
    choose toP htoP_mem htoP_uniq using hq_ex
    let eBij : ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2} ≃
        ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = gV.core p.2} :=
      { toFun := fun q => ⟨toP q, (htoP_mem q).2.2⟩
        invFun := fun p =>
          let q := Classical.choose (hcover_hit p.1 p.2)
          ⟨q, (hfin b).mem_toFinset.mp (Classical.choose_spec (hcover_hit p.1 p.2)).1⟩
        left_inv := fun q => by
          set q' := Classical.choose (hcover_hit (toP q) (htoP_mem q).2.2)
          have hq'S := (Classical.choose_spec (hcover_hit (toP q) (htoP_mem q).2.2)).1
          have hq'mem := (Classical.choose_spec (hcover_hit (toP q) (htoP_mem q).2.2)).2
          apply Subtype.ext; by_contra hne
          exact Set.disjoint_left.mp (hdisj_boxes q' hq'S q.1 ((hfin b).mem_toFinset.mpr q.2) hne)
            hq'mem ⟨(htoP_mem q).1, (htoP_mem q).2.1⟩
        right_inv := fun p => by
          set q := Classical.choose (hcover_hit p.1 p.2)
          have hqS := (Classical.choose_spec (hcover_hit p.1 p.2)).1
          have hqmem := (Classical.choose_spec (hcover_hit p.1 p.2)).2
          apply Subtype.ext
          exact (htoP_uniq ⟨q, (hfin b).mem_toFinset.mp hqS⟩ p.1 ⟨hqmem.1, hqmem.2, p.2⟩).symm }
    haveI : Finite ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2} := (hfin b).to_subtype
    have hfinV : {p : SphereS2 × SphereS2 | (T b).core p.1 = gV.core p.2}.Finite :=
      Set.finite_coe_iff.mp (Finite.of_equiv _ eBij)
    have hsgn_eq : ∀ q : ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2},
        manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) (eBij q).1.1)
            (annularLocalCoreMap4D gV (eBij q).1.2) (sphereLocalCoord4D (eBij q).1.1) (sphereLocalCoord4D (eBij q).1.2) =
          manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) q.1.1)
            (annularLocalCoreMap4D G q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) := fun q => by
      have hqS : q.1 ∈ S_pts := (hfin b).mem_toFinset.mpr q.2
      have hvq : ‖v‖ < rq q.1 := by
        have hle : ρ_loc ≤ rq q.1 := by dsimp only [ρ_loc]; rw [dite_eq_left ⟨q.1, hqS⟩]; exact Finset.inf'_le rq hqS
        linarith
      exact ((hrq_spec q.1 hqS).2 v hvq r hr hb).2 (toP q) (htoP_mem q).1 (htoP_mem q).2.1 (htoP_mem q).2.2
    refine ⟨hfinV, fun x y hxy => ?_, fun x y hxy => ?_, ?_⟩
    · obtain ⟨q, hqS, hmem⟩ := hcover_hit (x, y) hxy
      exact (hrq_spec q hqS).1 hmem.2
    · let p : ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = gV.core p.2} := ⟨(x, y), hxy⟩
      let q := eBij.symm p
      have hqp : eBij q = p := eBij.apply_symm_apply p
      have h1 := hsgn_eq q
      rw [hqp] at h1
      rw [h1]; exact htr b q.1.1 q.1.2 q.2
    · unfold annularSphereAlgInter
      letI : Fintype ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = gV.core p.2} := hfinV.fintype
      letI : Fintype ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2} := (hfin b).fintype
      rw [← Equiv.sum_comp eBij]
      exact Finset.sum_congr rfl fun q _ => hsgn_eq q
  choose ρT hρT_pos hρT_spec using hρT_ex
  let ρ_all : ℝ := if hne : (Finset.univ : Finset (Fin m)).Nonempty then
    min ρ_reg (Finset.univ.inf' hne ρT) else ρ_reg
  have hρall_pos : 0 < ρ_all := by
    dsimp only [ρ_all]; split_ifs with hne
    · exact lt_min hρreg_pos ((Finset.lt_inf'_iff hne).mpr fun b _ => hρT_pos b)
    · exact hρreg_pos
  refine ⟨ρ_all, hρall_pos, fun v hv r hr hb => ⟨hρreg_spec v r hr hb (by
    dsimp only [ρ_all] at hv; split_ifs at hv
    · exact lt_of_lt_of_le hv (min_le_left _ _)
    · exact hv), fun b => ?_⟩⟩
  have hv_b : ‖v‖ < ρT b := by
    dsimp only [ρ_all] at hv; rw [dite_eq_left ⟨b, Finset.mem_univ b⟩] at hv
    exact lt_of_lt_of_le hv ((min_le_right _ _).trans (Finset.inf'_le ρT (Finset.mem_univ b)))
  exact hρT_spec b v hv_b r hr hb

/-- Open annular Euclidean domain `beltAnnDomOf R := {x : Euc4 | 1/4 < x₀²+x₁²+x₂² < R² ∧ |x₃| < π/2}`. -/
def beltAnnDomOf (R : ℝ) : Set Euc4 :=
  {x : Euc4 | (1 / 4 : ℝ) < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2 ∧ |x 3| < Real.pi / 2}

lemma isOpen_beltAnnDomOf (R : ℝ) : IsOpen (beltAnnDomOf R) :=
  (isOpen_lt continuous_const ((((PiLp.continuous_apply 2 _ 0).pow 2).add
      ((PiLp.continuous_apply 2 _ 1).pow 2)).add ((PiLp.continuous_apply 2 _ 2).pow 2))).inter
    ((isOpen_lt ((((PiLp.continuous_apply 2 _ 0).pow 2).add
      ((PiLp.continuous_apply 2 _ 1).pow 2)).add ((PiLp.continuous_apply 2 _ 2).pow 2)) continuous_const).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 3).abs continuous_const))

/-- Open annular Euclidean domain `beltAnnDom := beltAnnDomOf 2 = {1/4 < x₀²+x₁²+x₂² < 4 ∧ |x₃| < π/2}`. -/
def beltAnnDom : Set Euc4 := beltAnnDomOf 2

lemma isOpen_beltAnnDom : IsOpen beltAnnDom := isOpen_beltAnnDomOf 2

/-- **Maximal-Atlas Smooth Extended Belt Chart on `M_mid` (`exists_extendedBeltSmoothChart`)**:
Given a regular embedded `att_b : AnnularCInfFramedSphere M_mid ∅`, `R > 1/2`, and `cT_b > 0` with
`2 * cT_b * R ≤ 1` and `2 * cT_b * R < ρ_reg` (where every `att_b.shiftFrame v r` with `‖v‖ < ρ_reg`
is `IsRegular`), packages `(Y, α) ↦ att_b.extMap (‖Y‖⁻¹ • Y, (2 * cT_b * ‖Y‖) • (cos α, sin α))` on
`beltAnnDomOf R` as a genuine maximal-atlas chart `e : OpenPartialHomeomorph M_mid Euc4` with
`e.target = beltAnnDomOf R`! -/
set_option maxHeartbeats 800000 in
theorem exists_extendedBeltSmoothChart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (att_b : AnnularCInfFramedSphere M ∅) (hatt_inj : Function.Injective att_b.framing)
    {R cT_b ρ_reg : ℝ} (hR : (1 / 2 : ℝ) < R) (hcT_pos : 0 < cT_b)
    (hcT_le1 : 2 * cT_b * R ≤ 1) (hcT_reg : 2 * cT_b * R < ρ_reg)
    (hreg_shift : ∀ (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1),
      ‖v₀‖ < ρ_reg → (att_b.shiftFrame v₀ r₀ hr₀ hball).IsRegular) :
    ∃ e : OpenPartialHomeomorph M Euc4,
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
      e.target = beltAnnDomOf R ∧
      ∀ (x : Euc4) (hx : x ∈ beltAnnDomOf R),
        let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
        have hY_pos : 0 < ‖Y‖ := by
          have hsq : ‖Y‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Y, Real.norm_eq_abs, sq_abs]; ring
          nlinarith [norm_nonneg Y, hx.1]
        have hY_ltR : ‖Y‖ < R := by
          have hsq : ‖Y‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Y, Real.norm_eq_abs, sq_abs]; ring
          nlinarith [norm_nonneg Y, hx.2.1]
        let θ : SphereS2 := ⟨‖Y‖⁻¹ • Y, by
          change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos hY_pos, inv_mul_cancel₀ hY_pos.ne']⟩
        let v : ClosedD2 := ⟨(2 * cT_b * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)], by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have hu1 : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ = 1 := by
            have hsq : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)]
          rw [hu1, mul_one]; nlinarith⟩
        e.symm x = att_b.framing (θ, v) := by
  let toY : Euc4 → Euc 3 := fun x => WithLp.toLp 2 ![x 0, x 1, x 2]
  have htoY_cd : ContDiff ℝ ∞ toY :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i => by fin_cases i <;> exact (EuclideanSpace.proj (𝕜 := ℝ) _).contDiff)
  have htoY_sq : ∀ x : Euc4, ‖toY x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [toY, Real.norm_eq_abs, sq_abs]; ring
  let toU : Euc4 → Euc 2 := fun x => WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]
  have htoU_cd : ContDiff ℝ ∞ toU :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
        · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)
  have htoU_norm : ∀ x : Euc4, ‖toU x‖ = 1 := fun x => by
    have hsq : ‖toU x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [toU, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (toU x)]
  let E : Euc4 → M := fun x => att_b.extMap (‖toY x‖⁻¹ • toY x, (2 * cT_b * ‖toY x‖) • toU x)
  have hY_pos : ∀ {x : Euc4}, x ∈ beltAnnDomOf R → 0 < ‖toY x‖ := fun hx => by
    nlinarith [norm_nonneg (toY _), htoY_sq _, hx.1]
  have hY_gt_half : ∀ {x : Euc4}, x ∈ beltAnnDomOf R → (1 / 2 : ℝ) < ‖toY x‖ := fun hx => by
    nlinarith [norm_nonneg (toY _), htoY_sq _, hx.1]
  have hY_ltR : ∀ {x : Euc4}, x ∈ beltAnnDomOf R → ‖toY x‖ < R := fun hx => by
    nlinarith [norm_nonneg (toY _), htoY_sq _, hx.2.1]
  have hE_eq_framing : ∀ (x : Euc4) (hx : x ∈ beltAnnDomOf R),
      E x = att_b.framing
        (⟨‖toY x‖⁻¹ • toY x, by
          change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos (hY_pos hx), inv_mul_cancel₀ (hY_pos hx).ne']⟩,
         ⟨(2 * cT_b * ‖toY x‖) • toU x, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
            htoU_norm x, mul_one]; nlinarith [hY_ltR hx]⟩) := fun x hx =>
    att_b.extMap_eq _ _
  have hE_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E (beltAnnDomOf R) := by
    intro x hx
    have hYne : toY x ≠ 0 := by intro h0; have := hY_pos hx; rw [h0, norm_zero] at this; linarith
    have hnorm_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => ‖toY y‖) x :=
      (contDiffAt_norm ℝ hYne).comp x htoY_cd.contDiffAt
    have hθ_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => ‖toY y‖⁻¹ • toY y) x :=
      ((contDiffAt_inv (𝕜 := ℝ) (hY_pos hx).ne').comp x hnorm_cd).smul htoY_cd.contDiffAt
    have hv_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => (2 * cT_b * ‖toY y‖) • toU y) x :=
      ((contDiffAt_const.mul hnorm_cd).smul htoU_cd.contDiffAt)
    have hdom_mem : (‖toY x‖⁻¹ • toY x, (2 * cT_b * ‖toY x‖) • toU x) ∈ annularSphereDomain := by
      refine ⟨?_, trivial⟩
      intro h0
      have h1 : ‖‖toY x‖⁻¹ • toY x‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hY_pos hx), inv_mul_cancel₀ (hY_pos hx).ne']
      rw [h0, norm_zero] at h1; exact zero_ne_one h1
    exact ((att_b.contMDiffOn_extMap.contMDiffAt (isOpen_annularSphereDomain.mem_nhds hdom_mem)).comp x
      (hθ_cd.prodMk hv_cd).contMDiffAt).contMDiffWithinAt
  have hE_inj : Set.InjOn E (beltAnnDomOf R) := fun x₁ hx₁ x₂ hx₂ hEq => by
    rw [hE_eq_framing x₁ hx₁, hE_eq_framing x₂ hx₂] at hEq
    have h := hatt_inj hEq
    have hθ_eq : ‖toY x₁‖⁻¹ • toY x₁ = ‖toY x₂‖⁻¹ • toY x₂ := congrArg (fun z : SphereS2 × ClosedD2 => z.1.1) h
    have hv_eq : (2 * cT_b * ‖toY x₁‖) • toU x₁ = (2 * cT_b * ‖toY x₂‖) • toU x₂ :=
      congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h
    have hnorm_eq : ‖toY x₁‖ = ‖toY x₂‖ := by
      have h1 := congrArg norm hv_eq
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
        abs_of_pos (by positivity), htoU_norm x₁, htoU_norm x₂, mul_one, mul_one] at h1
      nlinarith
    have hY_eq : toY x₁ = toY x₂ := by
      rw [hnorm_eq] at hθ_eq
      exact smul_right_injective (Euc 3) (inv_ne_zero (hY_pos hx₂).ne') hθ_eq
    have hU_eq : toU x₁ = toU x₂ := by
      rw [hnorm_eq] at hv_eq
      exact smul_right_injective (Euc 2) (by positivity) hv_eq
    have hsin : Real.sin (x₁ 3) = Real.sin (x₂ 3) := congrArg (fun u : Euc 2 => u 1) hU_eq
    have h3 : x₁ 3 = x₂ 3 := by
      have h1 := Real.arcsin_sin (abs_lt.mp hx₁.2.2).1.le (abs_lt.mp hx₁.2.2).2.le
      have h2 := Real.arcsin_sin (abs_lt.mp hx₂.2.2).1.le (abs_lt.mp hx₂.2.2).2.le
      rw [← h1, hsin, h2]
    ext i; fin_cases i
    · exact congrArg (fun y : Euc 3 => y 0) hY_eq
    · exact congrArg (fun y : Euc 3 => y 1) hY_eq
    · exact congrArg (fun y : Euc 3 => y 2) hY_eq
    · exact h3
  -- Prove bijective `fderiv ℝ (chartAt Euc4 (E x) ∘ E) x` for every `x ∈ beltAnnDomOf R` via `hreg_shift`!
  have hE_imm : ∀ x ∈ beltAnnDomOf R, Function.Bijective (fderiv ℝ (chartAt Euc4 (E x) ∘ E) x) := fun x hx => by
    let θ : SphereS2 := ⟨‖toY x‖⁻¹ • toY x, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos (hY_pos hx), inv_mul_cancel₀ (hY_pos hx).ne']⟩
    let v₀ : Euc 2 := (2 * cT_b * ‖toY x‖) • toU x
    have hv₀_norm : ‖v₀‖ = 2 * cT_b * ‖toY x‖ := by
      dsimp only [v₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), htoU_norm x, mul_one]
    have hv₀_lt : ‖v₀‖ < ρ_reg := by rw [hv₀_norm]; nlinarith [hY_ltR hx]
    have hv₀_lt1 : ‖v₀‖ < 1 := by rw [hv₀_norm]; nlinarith [hY_ltR hx]
    let r₀ : ℝ := (1 - ‖v₀‖) / 2
    have hr₀ : 0 < r₀ := by dsimp only [r₀]; linarith
    have hball : ‖v₀‖ + r₀ ≤ 1 := by dsimp only [r₀]; linarith
    have hbij_shift := hreg_shift v₀ r₀ hr₀ hball hv₀_lt θ
    -- Local polar change of coordinates `Ψ_pol : Euc4 → Euc4` near `x` sending `x ↦ z₀ = (sphereLocalCoord4D θ, 0)`!
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))
    let Ψ_pol : Euc4 → Euc4 := fun y =>
      euc2ProdToEuc4 (sphereLocalInv4D θ (‖toY y‖⁻¹ • toY y), r₀⁻¹ • ((2 * cT_b * ‖toY y‖) • toU y - v₀))
    let Ψ_inv : Euc4 → Euc4 := fun z =>
      let w := sphereLocalParam4D θ (euc4ToEuc2Prod z).1
      let v := v₀ + r₀ • (euc4ToEuc2Prod z).2
      let rY := ‖v‖ / (2 * cT_b)
      WithLp.toLp 2 ![(rY • w) 0, (rY • w) 1, (rY • w) 2, Real.arcsin (v 1 / ‖v‖)]
    have hΨ_pt : Ψ_pol x = z₀ := by
      simp only [Ψ_pol, z₀, v₀, sub_self, smul_zero]
      congr 1; exact Prod.ext (sphereLocalInv4D_self θ) rfl
    have hYne : toY x ≠ 0 := by intro h0; have := hY_pos hx; rw [h0, norm_zero] at this; linarith
    have hnorm_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => ‖toY y‖) x :=
      (contDiffAt_norm ℝ hYne).comp x htoY_cd.contDiffAt
    have hθ_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => ‖toY y‖⁻¹ • toY y) x :=
      ((contDiffAt_inv (𝕜 := ℝ) (hY_pos hx).ne').comp x hnorm_cd).smul htoY_cd.contDiffAt
    have hv_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => (2 * cT_b * ‖toY y‖) • toU y) x :=
      (contDiffAt_const.mul hnorm_cd).smul htoU_cd.contDiffAt
    have hΨ_cd : ContDiffAt ℝ ∞ Ψ_pol x := by
      have h1 : ContDiffAt ℝ ∞ (fun y => sphereLocalInv4D θ (‖toY y‖⁻¹ • toY y)) x :=
        (contDiffAt_sphereLocalInv4D_of_mem (θ := θ) (x := θ.1) (by split_ifs <;> linarith)).comp x hθ_cd
      have h2 : ContDiffAt ℝ ∞ (fun y => r₀⁻¹ • ((2 * cT_b * ‖toY y‖) • toU y - v₀)) x :=
        (hv_cd.sub contDiffAt_const).const_smul r₀⁻¹
      exact euc4ProdCLEStep2.symm.contDiff.contDiffAt.comp x (h1.prodMk h2)
    have hv₀_ne : v₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hv₀_norm; nlinarith [hY_pos hx]
    have hΨinv_cd : ContDiffAt ℝ ∞ Ψ_inv z₀ := by
      have hparam_cd : ContDiff ℝ ∞ (sphereLocalParam4D θ) := by
        unfold sphereLocalParam4D; split_ifs
        · exact contDiff_sphereS2HemispherePlus
        · exact contDiff_sphereS2HemisphereMinus.comp reflectX1Euc2_a5d.contDiff
      have hw_cd : ContDiff ℝ ∞ (fun z : Euc4 => sphereLocalParam4D θ (euc4ToEuc2Prod z).1) :=
        hparam_cd.comp (contDiff_fst.comp euc4ProdCLEStep2.contDiff)
      have hvz_cd : ContDiff ℝ ∞ (fun z : Euc4 => v₀ + r₀ • (euc4ToEuc2Prod z).2) :=
        contDiff_const.add ((contDiff_snd.comp euc4ProdCLEStep2.contDiff).const_smul r₀)
      have hvz_at : v₀ + r₀ • (euc4ToEuc2Prod z₀).2 = v₀ := by
        simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hnv_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => ‖v₀ + r₀ • (euc4ToEuc2Prod z).2‖) z₀ :=
        (contDiffAt_norm ℝ (by rw [hvz_at]; exact hv₀_ne)).comp z₀ hvz_cd.contDiffAt
      have hrY_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => ‖v₀ + r₀ • (euc4ToEuc2Prod z).2‖ / (2 * cT_b)) z₀ :=
        hnv_cd.div_const _
      have hrYw_cd : ContDiffAt ℝ ∞ (fun z : Euc4 =>
          (‖v₀ + r₀ • (euc4ToEuc2Prod z).2‖ / (2 * cT_b)) • sphereLocalParam4D θ (euc4ToEuc2Prod z).1) z₀ :=
        hrY_cd.smul hw_cd.contDiffAt
      have hsin_lt : |v₀ 1 / ‖v₀‖| < 1 := by
        have hv1 : v₀ 1 / ‖v₀‖ = Real.sin (x 3) := by
          change ((2 * cT_b * ‖toY x‖) * Real.sin (x 3)) / ‖v₀‖ = Real.sin (x 3)
          rw [hv₀_norm]; field_simp [show 2 * cT_b * ‖toY x‖ ≠ 0 by positivity]
        rw [hv1]
        have hcos : 0 < Real.cos (x 3) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hx.2.2)
        have hsq : Real.sin (x 3) ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq (x 3)]
        exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
      have harcsin_cd : ContDiffAt ℝ ∞ (fun z : Euc4 =>
          Real.arcsin ((v₀ + r₀ • (euc4ToEuc2Prod z).2) 1 / ‖v₀ + r₀ • (euc4ToEuc2Prod z).2‖)) z₀ := by
        have harg_cd : ContDiffAt ℝ ∞ (fun z : Euc4 =>
            (v₀ + r₀ • (euc4ToEuc2Prod z).2) 1 / ‖v₀ + r₀ • (euc4ToEuc2Prod z).2‖) z₀ :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z₀ hvz_cd.contDiffAt).div
            hnv_cd (by rw [hvz_at]; exact norm_ne_zero_iff.mpr hv₀_ne)
        have harc := Real.contDiffAt_arcsin (x := v₀ 1 / ‖v₀‖)
          (by intro h; rw [h, abs_neg, abs_one] at hsin_lt; linarith)
          (by intro h; rw [h, abs_one] at hsin_lt; linarith)
        exact (by simpa [hvz_at] using harc).comp z₀ harg_cd
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.contDiffAt.comp z₀
        (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp z₀ hrYw_cd
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp z₀ hrYw_cd
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp z₀ hrYw_cd
      · exact harcsin_cd
    -- Near `x`, `Ψ_inv (Ψ_pol y) = y` and `E y = annularLocalFramedMap4D (att_b.shiftFrame v₀ r₀ hr₀ hball) θ (Ψ_pol y)`!
    let H_θ : Set (Euc 3) := {w | if 0 ≤ θ.1 2 then -1 / 2 < w 2 else w 2 < 1 / 2}
    have hHθ_open : IsOpen H_θ := by
      dsimp only [H_θ]; split_ifs
      · exact isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 2)
      · exact isOpen_Iio.preimage (PiLp.continuous_apply 2 _ 2)
    have hθ_H : θ.1 ∈ H_θ := by dsimp only [H_θ]; split_ifs <;> linarith
    have hev_H : ∀ᶠ y in 𝓝 x, ‖toY y‖⁻¹ • toY y ∈ H_θ :=
      hθ_cd.continuousAt.eventually (hHθ_open.mem_nhds hθ_H)
    have hΨ_left : (Ψ_inv ∘ Ψ_pol) =ᶠ[𝓝 x] id := by
      filter_upwards [(isOpen_beltAnnDomOf R).mem_nhds hx, hev_H] with y hy hyH
      have hpy : 0 < ‖toY y‖ := hY_pos hy
      have hθy_sph : ‖toY y‖⁻¹ • toY y ∈ SphereS2 := by
        change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos hpy, inv_mul_cancel₀ hpy.ne']
      have hparam : sphereLocalParam4D θ (sphereLocalInv4D θ (‖toY y‖⁻¹ • toY y)) = ‖toY y‖⁻¹ • toY y :=
        sphereLocalParam4D_sphereLocalInv4D θ hθy_sph (by dsimp only [H_θ] at hyH; split_ifs at hyH ⊢ <;> linarith)
      have hv_back : v₀ + r₀ • (r₀⁻¹ • ((2 * cT_b * ‖toY y‖) • toU y - v₀)) = (2 * cT_b * ‖toY y‖) • toU y := by
        rw [smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul, add_sub_cancel]
      have hnv_back : ‖(2 * cT_b * ‖toY y‖) • toU y‖ = 2 * cT_b * ‖toY y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), htoU_norm y, mul_one]
      have hsc_back : (2 * cT_b * ‖toY y‖ / (2 * cT_b)) • (‖toY y‖⁻¹ • toY y) = toY y := by
        rw [smul_smul, show 2 * cT_b * ‖toY y‖ / (2 * cT_b) * ‖toY y‖⁻¹ = 1 by
          field_simp [hcT_pos.ne', hpy.ne'], one_smul]
      change Ψ_inv (Ψ_pol y) = y
      dsimp only [Ψ_inv, Ψ_pol]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hparam, hv_back, hnv_back, hsc_back]
      ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · change Real.arcsin (((2 * cT_b * ‖toY y‖) * Real.sin (y 3)) / (2 * cT_b * ‖toY y‖)) = y 3
        rw [mul_div_cancel_left₀ _ (by positivity)]
        exact Real.arcsin_sin (abs_lt.mp hy.2.2).1.le (abs_lt.mp hy.2.2).2.le
    have hΨ_bij : Function.Bijective (fderiv ℝ Ψ_pol x) := by
      have hcomp := fderiv_comp x (by rw [hΨ_pt]; exact hΨinv_cd.differentiableAt (by simp))
        (hΨ_cd.differentiableAt (by simp))
      have hid : fderiv ℝ (Ψ_inv ∘ Ψ_pol) x = ContinuousLinearMap.id ℝ Euc4 := by
        rw [hΨ_left.fderiv_eq, (hasFDerivAt_id x).fderiv]
      have hinj : Function.Injective (fderiv ℝ Ψ_pol x) := fun a b hEq => by
        have h1 := congrArg (fderiv ℝ Ψ_inv (Ψ_pol x)) hEq
        change ((fderiv ℝ Ψ_inv (Ψ_pol x)).comp (fderiv ℝ Ψ_pol x)) a =
          ((fderiv ℝ Ψ_inv (Ψ_pol x)).comp (fderiv ℝ Ψ_pol x)) b at h1
        rw [← hcomp, hid] at h1; exact h1
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hE_eq_shift : E =ᶠ[𝓝 x] (annularLocalFramedMap4D (att_b.shiftFrame v₀ r₀ hr₀ hball) θ) ∘ Ψ_pol := by
      filter_upwards [(isOpen_beltAnnDomOf R).mem_nhds hx, hev_H] with y hy hyH
      have hpy : 0 < ‖toY y‖ := hY_pos hy
      have hθy_sph : ‖toY y‖⁻¹ • toY y ∈ SphereS2 := by
        change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos hpy, inv_mul_cancel₀ hpy.ne']
      have hparam : sphereLocalParam4D θ (sphereLocalInv4D θ (‖toY y‖⁻¹ • toY y)) = ‖toY y‖⁻¹ • toY y :=
        sphereLocalParam4D_sphereLocalInv4D θ hθy_sph (by dsimp only [H_θ] at hyH; split_ifs at hyH ⊢ <;> linarith)
      have hv_back : v₀ + r₀ • (r₀⁻¹ • ((2 * cT_b * ‖toY y‖) • toU y - v₀)) = (2 * cT_b * ‖toY y‖) • toU y := by
        rw [smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul, add_sub_cancel]
      change E y = att_b.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod (Ψ_pol y)).1,
        v₀ + r₀ • (euc4ToEuc2Prod (Ψ_pol y)).2)
      dsimp only [Ψ_pol]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hparam, hv_back]
    have hEx_core : E x = (att_b.shiftFrame v₀ r₀ hr₀ hball).core θ := by
      rw [hE_eq_framing x hx, att_b.shiftFrame_core_eq_parallelPushoff]; rfl
    have hfd_eq : fderiv ℝ (chartAt Euc4 (E x) ∘ E) x =
        (fderiv ℝ (chartAt Euc4 ((att_b.shiftFrame v₀ r₀ hr₀ hball).core θ) ∘
          annularLocalFramedMap4D (att_b.shiftFrame v₀ r₀ hr₀ hball) θ) z₀).comp (fderiv ℝ Ψ_pol x) := by
      rw [(hE_eq_shift.fun_comp (chartAt Euc4 (E x))).fderiv_eq]
      have hdiff1 : DifferentiableAt ℝ (chartAt Euc4 (E x) ∘
          annularLocalFramedMap4D (att_b.shiftFrame v₀ r₀ hr₀ hball) θ) (Ψ_pol x) := by
        rw [hΨ_pt, hEx_core]
        exact (contDiffAt_chart_annularLocalFramedMap4D (att_b.shiftFrame v₀ r₀ hr₀ hball) θ).differentiableAt (by simp)
      have hcomp := fderiv_comp x hdiff1 (hΨ_cd.differentiableAt (by simp))
      rw [hΨ_pt, hEx_core] at hcomp; exact hcomp
    rw [hfd_eq]
    exact hbij_shift.comp hΨ_bij
  -- Now construct `e : OpenPartialHomeomorph M Euc4` via IFT at each `x ∈ beltAnnDom` + `mem_maximalAtlas_of_contMDiffOn`!
  have hloc : ∀ z ∈ beltAnnDomOf R, ∃ U_z : Set Euc4, IsOpen U_z ∧ z ∈ U_z ∧ U_z ⊆ beltAnnDomOf R ∧
      IsOpen (E '' U_z) ∧
      (∃ inv_z : M → Euc4, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_z (E '' U_z) ∧
        ∀ w ∈ U_z, inv_z (E w) = w) := by
    intro z hz
    let ch := chartAt Euc4 (E z)
    have hch_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (E z)
    have hz_src : E z ∈ ch.source := mem_chart_source Euc4 (E z)
    let Ω_z : Set Euc4 := beltAnnDomOf R ∩ E ⁻¹' ch.source
    have hΩz_open : IsOpen Ω_z := hE_sm.continuousOn.isOpen_inter_preimage (isOpen_beltAnnDomOf R) ch.open_source
    have hz_Ωz : z ∈ Ω_z := ⟨hz, hz_src⟩
    have hcomp_cd : ContDiffOn ℝ ∞ (ch ∘ E) Ω_z :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas hch_max).comp (hE_sm.mono Set.inter_subset_left) Set.inter_subset_right)
    have hcomp_at : ContDiffAt ℝ ∞ (ch ∘ E) z := hcomp_cd.contDiffAt (hΩz_open.mem_nhds hz_Ωz)
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (ch ∘ E) z).toLinearMap (hE_imm z hz)).toContinuousLinearEquiv
    have hfd : HasFDerivAt (ch ∘ E) (L : Euc4 →L[ℝ] Euc4) z := by
      have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (ch ∘ E) z := ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hcomp_at.differentiableAt (by simp)).hasFDerivAt
    let ph₀ := hcomp_at.toOpenPartialHomeomorph (ch ∘ E) hfd (by simp)
    have hph₀_src : z ∈ ph₀.source := hcomp_at.mem_toOpenPartialHomeomorph_source hfd (by simp)
    let V_euc : Set Euc4 := (ph₀.target ∩ ph₀.symm ⁻¹' Ω_z) ∩ ch.target
    have hVeuc_open : IsOpen V_euc :=
      (ph₀.continuousOn_symm.isOpen_inter_preimage ph₀.open_target hΩz_open).inter ch.open_target
    let U_z : Set Euc4 := ph₀.source ∩ ph₀ ⁻¹' V_euc
    have hUz_open : IsOpen U_z :=
      ph₀.continuousOn.isOpen_inter_preimage ph₀.open_source hVeuc_open
    have hz_Uz : z ∈ U_z := by
      refine ⟨hph₀_src, ⟨ph₀.map_source hph₀_src, ?_⟩, ch.map_source hz_src⟩
      change ph₀.symm (ph₀ z) ∈ Ω_z; rw [ph₀.left_inv hph₀_src]; exact hz_Ωz
    have hUz_sub_Ωz : U_z ⊆ Ω_z := fun w hw => by
      have h := hw.2.1.2; change ph₀.symm (ph₀ w) ∈ Ω_z at h
      rwa [ph₀.left_inv hw.1] at h
    have hdf_cont : ContinuousOn (fderiv ℝ (ch ∘ E)) Ω_z :=
      (hcomp_cd.fderiv_of_isOpen hΩz_open (m := 0) (by simp)).continuousOn
    let U_reg : Set Euc4 := {w ∈ Ω_z | Function.Bijective (fderiv ℝ (ch ∘ E) w)}
    have hUreg_open : IsOpen U_reg := isOpen_bijective_clm_on hΩz_open hdf_cont
    let U_z' : Set Euc4 := U_z ∩ U_reg
    have hUz'_open : IsOpen U_z' := hUz_open.inter hUreg_open
    have hz_Uz' : z ∈ U_z' := ⟨hz_Uz, hz_Ωz, hE_imm z hz⟩
    let ph := ph₀.restrOpen U_z' hUz'_open
    have hph_src : ph.source = U_z' := Set.inter_eq_right.mpr fun _ hw => hw.1.1
    have hE_img_eq : E '' U_z' = ch.source ∩ ch ⁻¹' ph.target := by
      ext p; constructor
      · rintro ⟨w, hw, rfl⟩
        have hw_Ωz : w ∈ Ω_z := hUz_sub_Ωz hw.1
        refine ⟨hw_Ωz.2, ?_⟩
        change ph w ∈ ph.target
        exact ph.map_source (by rwa [hph_src])
      · rintro ⟨hp_src, hp_tgt⟩
        let w := ph.symm (ch p)
        have hw_Uz' : w ∈ U_z' := by rw [← hph_src]; exact ph.map_target hp_tgt
        have hw_Ωz : w ∈ Ω_z := hUz_sub_Ωz hw_Uz'.1
        refine ⟨w, hw_Uz', ?_⟩
        have hch_eq : ch (E w) = ch p := ph.right_inv hp_tgt
        exact ch.injOn hw_Ωz.2 hp_src hch_eq
    have hEUz'_open : IsOpen (E '' U_z') := by
      rw [hE_img_eq]
      exact ch.continuousOn.isOpen_inter_preimage ch.open_source ph.open_target
    have hph_symm_cd : ContDiffOn ℝ ∞ ph.symm ph.target := fun y hy => by
      have hw : ph.symm y ∈ U_z' := by rw [← hph_src]; exact ph.map_target hy
      have hw_cd : ContDiffAt ℝ ∞ ph (ph.symm y) :=
        hcomp_cd.contDiffAt (hΩz_open.mem_nhds hw.2.1)
      let Lw : Euc4 ≃L[ℝ] Euc4 :=
        (LinearEquiv.ofBijective (fderiv ℝ (ch ∘ E) (ph.symm y)).toLinearMap hw.2.2).toContinuousLinearEquiv
      have hLw_fd : HasFDerivAt ph (Lw : Euc4 →L[ℝ] Euc4) (ph.symm y) := by
        have hLeq : (Lw : Euc4 →L[ℝ] Euc4) = fderiv ℝ (ch ∘ E) (ph.symm y) :=
          ContinuousLinearMap.ext fun _ => rfl
        rw [hLeq]; exact (hw_cd.differentiableAt (by simp)).hasFDerivAt
      exact (ph.contDiffAt_symm hy hLw_fd hw_cd).contDiffWithinAt
    refine ⟨U_z', hUz'_open, hz_Uz', fun w hw => (hUz_sub_Ωz hw.1).1, hEUz'_open,
      ph.symm ∘ ch, ?_, fun w hw => ?_⟩
    · have hsub1 : E '' U_z' ⊆ ch.source := by rw [hE_img_eq]; exact Set.inter_subset_left
      have hmaps : MapsTo ch (E '' U_z') ph.target := by rw [hE_img_eq]; exact Set.inter_subset_right
      exact hph_symm_cd.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas hch_max).mono hsub1) hmaps
    · exact ph.left_inv (by rwa [hph_src])
  have hEΩ_open : IsOpen (E '' beltAnnDomOf R) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨U_z, _, hzU, hUΩ, hEU_open, _⟩ := hloc z hz
    exact ⟨E '' U_z, Set.image_mono hUΩ, hEU_open, ⟨z, hzU, rfl⟩⟩
  let invE : M → Euc4 := fun p => if hp : p ∈ E '' beltAnnDomOf R then hp.choose else 0
  have hinvE_left : ∀ z ∈ beltAnnDomOf R, invE (E z) = z := fun z hz => by
    have hp : E z ∈ E '' beltAnnDomOf R := ⟨z, hz, rfl⟩
    dsimp only [invE]; rw [dite_eq_left hp]
    exact hE_inj hp.choose_spec.1 hz hp.choose_spec.2
  have hinvE_right : ∀ p ∈ E '' beltAnnDomOf R, E (invE p) = p := fun p hp => by
    dsimp only [invE]; rw [dite_eq_left hp]; exact hp.choose_spec.2
  have hinvE_maps : ∀ p ∈ E '' beltAnnDomOf R, invE p ∈ beltAnnDomOf R := fun p hp => by
    dsimp only [invE]; rw [dite_eq_left hp]; exact hp.choose_spec.1
  have hinvE_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ invE (E '' beltAnnDomOf R) := by
    intro p hp
    rcases hp with ⟨z, hz, rfl⟩
    obtain ⟨U_z, _, hzU, hUΩ, hEU_open, inv_z, hinvz_sm, hinvz_eq⟩ := hloc z hz
    have hev : invE =ᶠ[𝓝 (E z)] inv_z := by
      filter_upwards [hEU_open.mem_nhds ⟨z, hzU, rfl⟩] with q hq
      rcases hq with ⟨w, hw, rfl⟩
      rw [hinvE_left w (hUΩ hw), hinvz_eq w hw]
    exact ((hinvz_sm.contMDiffAt (hEU_open.mem_nhds ⟨z, hzU, rfl⟩)).congr_of_eventuallyEq hev).contMDiffWithinAt
  let e : OpenPartialHomeomorph M Euc4 :=
    { toFun := invE
      invFun := E
      source := E '' beltAnnDomOf R
      target := beltAnnDomOf R
      map_source' := hinvE_maps
      map_target' := fun z hz => ⟨z, hz, rfl⟩
      left_inv' := hinvE_right
      right_inv' := hinvE_left
      open_source := hEΩ_open
      open_target := isOpen_beltAnnDomOf R
      continuousOn_toFun := hinvE_sm.continuousOn
      continuousOn_invFun := hE_sm.continuousOn }
  have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    e.mem_maximalAtlas_of_contMDiffOn hinvE_sm hE_sm
  exact ⟨e, he_max, rfl, fun x hx => hE_eq_framing x hx⟩

/-- Translate a `SmoothAmbientIsotopy4D U₀` by `+ c : Euc4` (conjugation by `x ↦ x + c`). -/
def SmoothAmbientIsotopy4D.translate {U₀ U : Set Euc4} (Φ : SmoothAmbientIsotopy4D U₀) (c : Euc4)
    (hU : (fun x => x + c) '' U₀ ⊆ U) : SmoothAmbientIsotopy4D U where
  toAmbient :=
    { toFun := fun p => (Φ.toAmbient.toFun (p.1, p.2 - c)) + c
      continuous_toFun :=
        (Φ.toAmbient.continuous_toFun.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add
          continuous_const
      invFun_t := fun p => (Φ.toAmbient.invFun_t (p.1, p.2 - c)) + c
      continuous_invFun :=
        (Φ.toAmbient.continuous_invFun.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add
          continuous_const
      left_inv_t := fun t x => by simp [Φ.toAmbient.left_inv_t]
      right_inv_t := fun t x => by simp [Φ.toAmbient.right_inv_t]
      at_zero := fun x => by simp [Φ.toAmbient.at_zero]
      supp_compact := ⟨(fun x => x + c) '' Φ.toAmbient.supp_compact.choose,
        Φ.toAmbient.supp_compact.choose_spec.1.image (continuous_id.add continuous_const),
        (Set.image_mono Φ.toAmbient.supp_compact.choose_spec.2.1).trans hU,
        fun t x hx => by
          have hx0 : x - c ∉ Φ.toAmbient.supp_compact.choose := fun h =>
            hx ⟨x - c, h, sub_add_cancel x c⟩
          simp [Φ.toAmbient.supp_compact.choose_spec.2.2 t (x - c) hx0]⟩ }
  contDiff_one :=
    (Φ.contDiff_one.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  bijective_fderiv_one := fun x => by
    have h1 : fderiv ℝ (fun y : Euc4 => Φ.toAmbient.homeo 1 (y - c) + c) x =
        fderiv ℝ (Φ.toAmbient.homeo 1) (x - c) := by
      have hfd1 : HasFDerivAt (fun y : Euc4 => y - c) (ContinuousLinearMap.id ℝ Euc4) x :=
        (hasFDerivAt_id x).sub_const c
      have hfd2 : HasFDerivAt (Φ.toAmbient.homeo 1) (fderiv ℝ (Φ.toAmbient.homeo 1) (x - c)) (x - c) :=
        (Φ.contDiff_one.differentiable (by simp) (x - c)).hasFDerivAt
      have hfd3 : HasFDerivAt (fun y : Euc4 => Φ.toAmbient.homeo 1 (y - c) + c)
          ((fderiv ℝ (Φ.toAmbient.homeo 1) (x - c)).comp (ContinuousLinearMap.id ℝ Euc4)) x :=
        (hfd2.comp x hfd1).add_const c
      simpa using hfd3.fderiv
    change Function.Bijective (fderiv ℝ (fun y : Euc4 => Φ.toAmbient.homeo 1 (y - c) + c) x)
    rw [h1]; exact Φ.bijective_fderiv_one (x - c)

/-- **Local `C^∞` 2-Surface Straightening Diffeotopy (`exists_local_surface_straighten_4d`)**:
Given a `C^∞` map `f : Euc 2 → Euc4` near `0` with `f 0 = c` and injective `fderiv ℝ f 0`, inside
`Metric.closedBall c r_max ⊆ U`, constructs a `SmoothAmbientIsotopy4D U` supported in
`Metric.closedBall c r_max` plus `r₀ > 0` and a local `C^∞` reparametrization `h : Euc 2 → Euc 2`
(`h 0 = 0`, bijective `fderiv ℝ h u` on `Metric.closedBall 0 r₀`) straightening `f ∘ h` onto the
flat horizontal 2-disc `c + (u₀, u₁, 0, 0)` on `Metric.closedBall 0 r₀`! -/
set_option maxHeartbeats 800000 in
theorem exists_local_surface_straighten_4d {U : Set Euc4} (c : Euc4) {r_max : ℝ} (hrmax : 0 < r_max)
    (hball : Metric.closedBall c r_max ⊆ U)
    {r_f : ℝ} (hrf : 0 < r_f) (f : Euc 2 → Euc4)
    (hf_cd : ContDiffOn ℝ ∞ f (Metric.ball 0 r_f)) (hf0 : f 0 = c)
    (hf_inj : Function.Injective (fderiv ℝ f 0)) :
    ∃ (Φ : SmoothAmbientIsotopy4D U) (r₀ : ℝ) (h : Euc 2 → Euc 2),
      0 < r₀ ∧ r₀ < r_max / 4 ∧
      (∀ t (x : Euc4), r_max < ‖x - c‖ → Φ.toAmbient.homeo t x = x) ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 (2 * r₀)) ∧
      h 0 = 0 ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) r₀, h u ∈ Metric.ball (0 : Euc 2) r_f) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) r₀, Function.Bijective (fderiv ℝ h u)) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) r₀,
        Φ.toAmbient.homeo 1 (f (h u)) = c + WithLp.toLp 2 ![u 0, u 1, 0, 0]) := by
  let L : Euc 2 →L[ℝ] Euc4 := fderiv ℝ f 0
  let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) 1
  let v0 : Euc4 := L e0
  let v1 : Euc4 := L e1
  have hv0_ne : v0 ≠ 0 := fun h0 => by
    have := hf_inj (h0.trans (map_zero L).symm)
    have h1 : e0 0 = (0 : Euc 2) 0 := congrArg (fun z : Euc 2 => z 0) this
    simp [e0] at h1
  have hv0_pos : 0 < ‖v0‖ := norm_pos_iff.mpr hv0_ne
  let w0 : Euc4 := ‖v0‖⁻¹ • v0
  have hw0 : ‖w0‖ = 1 := by
    dsimp only [w0]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv0_pos, inv_mul_cancel₀ hv0_pos.ne']
  let α : ℝ := ⟪v1, w0⟫_ℝ
  let v1' : Euc4 := v1 - α • w0
  have hv1'_ne : v1' ≠ 0 := fun h0 => by
    have hv1_eq : v1 = (α * ‖v0‖⁻¹) • v0 := by
      have h1 : v1 = α • w0 := sub_eq_zero.mp h0
      rw [h1]; dsimp only [w0]; rw [smul_smul]
    have hL : L e1 = L ((α * ‖v0‖⁻¹) • e0) := by rw [map_smul]; exact hv1_eq
    have heq := hf_inj hL
    have h1 : e1 1 = ((α * ‖v0‖⁻¹) • e0) 1 := congrArg (fun z : Euc 2 => z 1) heq
    simp [e0, e1] at h1
  have hv1'_pos : 0 < ‖v1'‖ := norm_pos_iff.mpr hv1'_ne
  let w1 : Euc4 := ‖v1'‖⁻¹ • v1'
  have hw1 : ‖w1‖ = 1 := by
    dsimp only [w1]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv1'_pos, inv_mul_cancel₀ hv1'_pos.ne']
  have horth : ⟪w0, w1⟫_ℝ = 0 := by
    dsimp only [w1, v1']
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw0, one_pow, mul_one,
      real_inner_comm, sub_self, mul_zero]
  obtain ⟨Φ_rot, Q, hrot_out, hrot_in, hQw0, hQw1⟩ :=
    exists_smoothSO4_align_e0e1 c hrmax hball w0 w1 hw0 hw1 horth
  -- Define `F z := Q (f z - c)` and `π z := (F z 0, F z 1)`!
  let F : Euc 2 → Euc4 := fun z => Q (f z - c)
  let proj01 : Euc4 →L[ℝ] Euc 2 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        EuclideanSpace.proj (𝕜 := ℝ) (if i = 0 then (0 : Fin 4) else (1 : Fin 4)))
  let π : Euc 2 → Euc 2 := fun z => proj01 (F z)
  have hF_cd : ContDiffOn ℝ ∞ F (Metric.ball 0 r_f) :=
    Q.toContinuousLinearEquiv.contDiff.comp_contDiffOn (hf_cd.sub contDiffOn_const)
  have hπ_cd : ContDiffOn ℝ ∞ π (Metric.ball 0 r_f) :=
    proj01.contDiff.comp_contDiffOn hF_cd
  have hπ_at0 : ContDiffAt ℝ ∞ π 0 := hπ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))
  have hπ0 : π 0 = 0 := by simp [π, F, hf0]
  have hπ_fd0 : fderiv ℝ π 0 = proj01.comp (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp L) := by
    have hfd_f : HasFDerivAt f L 0 :=
      ((hf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))).differentiableAt (by simp)).hasFDerivAt
    have hfd_F : HasFDerivAt F (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp L) 0 :=
      Q.toContinuousLinearEquiv.hasFDerivAt.comp 0 (hfd_f.sub_const c)
    exact (proj01.hasFDerivAt.comp 0 hfd_F).fderiv
  have hπ_bij : Function.Bijective (fderiv ℝ π 0) := by
    have hinj : Function.Injective (fderiv ℝ π 0) := by
      rw [LinearMap.coe_injective.eq_iff] at *
      intro a b hEq
      have hdiff : fderiv ℝ π 0 (a - b) = 0 := by rw [map_sub, hEq, sub_self]
      set d := a - b
      have hd_dec : d = d 0 • e0 + d 1 • e1 := by
        ext i; fin_cases i <;> simp [e0, e1, PiLp.add_apply, PiLp.smul_apply]
      have hQv0 : Q v0 = ‖v0‖ • EuclideanSpace.single (0 : Fin 4) 1 := by
        have hv0_w : v0 = ‖v0‖ • w0 := by dsimp only [w0]; rw [smul_smul, mul_inv_cancel₀ hv0_pos.ne', one_smul]
        rw [hv0_w, map_smul, hQw0]
      have hQv1 : Q v1 = α • EuclideanSpace.single (0 : Fin 4) 1 + ‖v1'‖ • EuclideanSpace.single (1 : Fin 4) 1 := by
        have hv1_w : v1 = α • w0 + ‖v1'‖ • w1 := by
          dsimp only [w1, v1']; rw [smul_smul, mul_inv_cancel₀ hv1'_pos.ne', one_smul, add_sub_cancel]
        rw [hv1_w, map_add, map_smul, map_smul, hQw0, hQw1]
      have hLd : Q (L d) = (d 0 * ‖v0‖ + d 1 * α) • EuclideanSpace.single (0 : Fin 4) 1 +
          (d 1 * ‖v1'‖) • EuclideanSpace.single (1 : Fin 4) 1 := by
        conv_lhs => rw [hd_dec]
        rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
        change d 0 • Q v0 + d 1 • Q v1 = _
        rw [hQv0, hQv1, smul_add, smul_smul, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      have h0 : (Q (L d)) 0 = 0 := by
        have := congrArg (fun z : Euc 2 => z 0) hdiff
        rw [hπ_fd0] at this; simpa [proj01] using this
      have h1 : (Q (L d)) 1 = 0 := by
        have := congrArg (fun z : Euc 2 => z 1) hdiff
        rw [hπ_fd0] at this; simpa [proj01] using this
      rw [hLd] at h0 h1
      simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul,
        ↓reduceIte, mul_one, show (0 : Fin 4) ≠ 1 by decide, show (1 : Fin 4) ≠ 0 by decide,
        mul_zero, add_zero, zero_add] at h0 h1
      have hd1 : d 1 = 0 := (mul_eq_zero.mp h1).resolve_right hv1'_pos.ne'
      rw [hd1, zero_mul, add_zero] at h0
      have hd0 : d 0 = 0 := (mul_eq_zero.mp h0).resolve_right hv0_pos.ne'
      have hd_zero : d = 0 := by ext i; fin_cases i <;> [exact hd0; exact hd1]
      exact sub_eq_zero.mp hd_zero
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let Lπ : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective (fderiv ℝ π 0).toLinearMap hπ_bij).toContinuousLinearEquiv
  have hfd_π0 : HasFDerivAt π (Lπ : Euc 2 →L[ℝ] Euc 2) 0 := by
    have hEq : (Lπ : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ π 0 := ContinuousLinearMap.ext fun _ => rfl
    rw [hEq]; exact (hπ_at0.differentiableAt (by simp)).hasFDerivAt
  let ph₀ := hπ_at0.toOpenPartialHomeomorph π hfd_π0 (by simp)
  have h0_src : (0 : Euc 2) ∈ ph₀.source := hπ_at0.mem_toOpenPartialHomeomorph_source hfd_π0 (by simp)
  have hπ_df_cont : ContinuousOn (fderiv ℝ π) (Metric.ball 0 r_f) :=
    (hπ_cd.fderiv_of_isOpen Metric.isOpen_ball (m := 0) (by simp)).continuousOn
  let U_reg : Set (Euc 2) := {z ∈ Metric.ball 0 r_f | Function.Bijective (fderiv ℝ π z)}
  have hUreg_open : IsOpen U_reg := isOpen_bijective_clm_on Metric.isOpen_ball hπ_df_cont
  let V_src : Set (Euc 2) := ph₀.source ∩ U_reg
  have hVsrc_open : IsOpen V_src := ph₀.open_source.inter hUreg_open
  have h0_Vsrc : (0 : Euc 2) ∈ V_src := ⟨h0_src, Metric.mem_ball_self hrf, hπ_bij⟩
  let ph := ph₀.restrOpen V_src hVsrc_open
  have hph_src : ph.source = V_src := Set.inter_eq_right.mpr Set.inter_subset_left
  have h0_tgt : (0 : Euc 2) ∈ ph.target := by
    have : ph 0 = 0 := hπ0
    rw [← this]; exact ph.map_source (by rw [hph_src]; exact h0_Vsrc)
  let h : Euc 2 → Euc 2 := ph.symm
  have hh0 : h 0 = 0 := by
    have : ph 0 = 0 := hπ0
    change ph.symm 0 = 0; rw [← this, ph.left_inv (by rw [hph_src]; exact h0_Vsrc)]
  have hh_cd : ContDiffOn ℝ ∞ h ph.target := fun u hu => by
    have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu
    have hw_cd : ContDiffAt ℝ ∞ ph (h u) := hπ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw.2.1)
    let Lw : Euc 2 ≃L[ℝ] Euc 2 :=
      (LinearEquiv.ofBijective (fderiv ℝ π (h u)).toLinearMap hw.2.2).toContinuousLinearEquiv
    have hLw_fd : HasFDerivAt ph (Lw : Euc 2 →L[ℝ] Euc 2) (h u) := by
      have hEq : (Lw : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ π (h u) := ContinuousLinearMap.ext fun _ => rfl
      rw [hEq]; exact (hw_cd.differentiableAt (by simp)).hasFDerivAt
    exact (ph.contDiffAt_symm hu hLw_fd hw_cd).contDiffWithinAt
  have hh_bij : ∀ u ∈ ph.target, Function.Bijective (fderiv ℝ h u) := fun u hu => by
    have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu
    have hleft : (π ∘ h) =ᶠ[𝓝 u] id := by
      filter_upwards [ph.open_target.mem_nhds hu] with y hy
      exact ph.right_inv hy
    have hcomp := fderiv_comp u
      ((hπ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw.2.1)).differentiableAt (by simp))
      ((hh_cd.contDiffAt (ph.open_target.mem_nhds hu)).differentiableAt (by simp))
    have hid : fderiv ℝ (π ∘ h) u = ContinuousLinearMap.id ℝ (Euc 2) := by
      rw [hleft.fderiv_eq, (hasFDerivAt_id u).fderiv]
    have hinj : Function.Injective (fderiv ℝ h u) := fun a b hEq => by
      have h1 := congrArg (fderiv ℝ π (h u)) hEq
      change ((fderiv ℝ π (h u)).comp (fderiv ℝ h u)) a = ((fderiv ℝ π (h u)).comp (fderiv ℝ h u)) b at h1
      rw [← hcomp, hid] at h1; exact h1
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  -- Define normal graph `g u := (F (h u) 2, F (h u) 3)` near `0`: note `g 0 = 0` and `fderiv ℝ g 0 = 0`!
  let proj23 : Euc4 →L[ℝ] Euc 2 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        EuclideanSpace.proj (𝕜 := ℝ) (if i = 0 then (2 : Fin 4) else (3 : Fin 4)))
  let g_raw : Euc 2 → Euc 2 := fun u => proj23 (F (h u))
  have hg_cd : ContDiffOn ℝ ∞ g_raw ph.target :=
    proj23.contDiff.comp_contDiffOn (hF_cd.comp hh_cd fun u hu => by
      have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu
      exact hw.2.1)
  have hg0 : g_raw 0 = 0 := by simp [g_raw, F, hh0, hf0]
  have hF_fd0 : ∀ z : Euc 2, proj23 (fderiv ℝ F 0 z) = 0 := fun z => by
    have hfd_f : HasFDerivAt f L 0 :=
      ((hf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))).differentiableAt (by simp)).hasFDerivAt
    have hfd_F : HasFDerivAt F (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp L) 0 :=
      Q.toContinuousLinearEquiv.hasFDerivAt.comp 0 (hfd_f.sub_const c)
    rw [hfd_F.fderiv]
    have hz_dec : z = z 0 • e0 + z 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1, PiLp.add_apply, PiLp.smul_apply]
    have hQv0 : Q v0 = ‖v0‖ • EuclideanSpace.single (0 : Fin 4) 1 := by
      have hv0_w : v0 = ‖v0‖ • w0 := by dsimp only [w0]; rw [smul_smul, mul_inv_cancel₀ hv0_pos.ne', one_smul]
      rw [hv0_w, map_smul, hQw0]
    have hQv1 : Q v1 = α • EuclideanSpace.single (0 : Fin 4) 1 + ‖v1'‖ • EuclideanSpace.single (1 : Fin 4) 1 := by
      have hv1_w : v1 = α • w0 + ‖v1'‖ • w1 := by
        dsimp only [w1, v1']; rw [smul_smul, mul_inv_cancel₀ hv1'_pos.ne', one_smul, add_sub_cancel]
      rw [hv1_w, map_add, map_smul, map_smul, hQw0, hQw1]
    have hLz : Q (L z) = (z 0 * ‖v0‖ + z 1 * α) • EuclideanSpace.single (0 : Fin 4) 1 +
        (z 1 * ‖v1'‖) • EuclideanSpace.single (1 : Fin 4) 1 := by
      conv_lhs => rw [hz_dec]
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      change z 0 • Q v0 + z 1 • Q v1 = _
      rw [hQv0, hQv1, smul_add, smul_smul, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    change proj23 (Q (L z)) = 0
    rw [hLz]
    ext i; fin_cases i <;> simp [proj23, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
  have hg_fd0 : fderiv ℝ g_raw 0 = 0 := by
    have h1 := fderiv_comp (0 : Euc 2)
      ((proj23.contDiff.comp_contDiffOn hF_cd).contDiffAt (by rw [hh0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))).differentiableAt
      ((hh_cd.contDiffAt (ph.open_target.mem_nhds h0_tgt)).differentiableAt (by simp))
    have h2 : fderiv ℝ (proj23 ∘ F) 0 = proj23.comp (fderiv ℝ F 0) :=
      (proj23.hasFDerivAt.comp 0
        ((hF_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))).differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ ((proj23 ∘ F) ∘ h) 0 = 0
    rw [h1, hh0, h2]
    ext z; simp [hF_fd0]
  -- Pick `r_fl > 0` small enough so `closedBall 0 r_fl ⊆ ph.target`, `‖f (h u) - c‖ ≤ r_max / 2`, and `‖g_raw u‖ ≤ (1/4) * ‖u‖ ≤ r_fl / 4`!
  obtain ⟨r_t, hrt_pos, hrt_sub⟩ := Metric.isOpen_iff.mp ph.open_target 0 h0_tgt
  have hfh_cont : ContinuousAt (fun u => f (h u)) 0 :=
    ((hf_cd.continuousOn.continuousAt (by rw [hh0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf)))).comp
      (hh_cd.continuousOn.continuousAt (ph.open_target.mem_nhds h0_tgt))
  obtain ⟨r_fh, hrfh_pos, hrfh_sub⟩ := Metric.continuousAt_iff.mp hfh_cont (r_max / 2) (by positivity)
  have hg_o : ∀ᶠ u in 𝓝 (0 : Euc 2), ‖g_raw u‖ ≤ (1 / 4 : ℝ) * ‖u‖ := by
    have hfd := ((hg_cd.contDiffAt (ph.open_target.mem_nhds h0_tgt)).differentiableAt (by simp)).hasFDerivAt
    rw [hg_fd0] at hfd
    have hlo := hfd.isLittleO.bound (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [hlo] with u hu
    simpa [hg0] using hu
  obtain ⟨r_g, hrg_pos, hrg_sub⟩ := Metric.eventually_nhds_iff.mp hg_o
  let r_fl : ℝ := min (r_max / 2) (min (r_t / 2) (min (r_fh / 2) (r_g / 2)))
  have hrfl_pos : 0 < r_fl := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hrfl_le_rmax : r_fl ≤ r_max / 2 := min_le_left _ _
  have hrfl_lt_rt : r_fl < r_t := by
    have : r_fl ≤ r_t / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hrfl_lt_rfh : r_fl < r_fh := by
    have : r_fl ≤ r_fh / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hrfl_lt_rg : r_fl < r_g := by
    have : r_fl ≤ r_g / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  -- Multiply `g_raw` by a smooth bump `χ_g` supported inside `ball 0 r_fl` (`= 1` on `‖u‖ ≤ r_fl / 2`)!
  let χ_g : Euc 2 → ℝ := fun u =>
    1 - bumpSmooth ((‖u‖ ^ 2 - (r_fl / 2) ^ 2) / ((3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2))
  have hdenom_pos : 0 < (3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2 := by nlinarith
  have hχg_cd : ContDiff ℝ ∞ χ_g :=
    contDiff_const.sub ((contDiff_bumpSmooth.comp
      (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)))
  let g_glob : Euc 2 → Euc 2 := fun u => if ‖u‖ < r_fl then χ_g u • g_raw u else 0
  have hg_glob_cd : ContDiff ℝ ∞ g_glob := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases hu : ‖u‖ < 7 * r_fl / 8
    · have hev : g_glob =ᶠ[𝓝 u] fun y => χ_g y • g_raw y := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (show u ∈ Metric.ball 0 r_fl by simpa using lt_of_lt_of_le hu (by linarith))] with y hy
        dsimp only [g_glob]; rw [if_pos (by simpa using hy)]
      have hu_tgt : u ∈ ph.target := hrt_sub (by simpa using lt_trans (lt_of_lt_of_le hu (by linarith)) hrfl_lt_rt)
      exact (hχg_cd.contDiffAt.smul (hg_cd.contDiffAt (ph.open_target.mem_nhds hu_tgt))).congr_of_eventuallyEq hev
    · push Not at hu
      have hev : g_glob =ᶠ[𝓝 u] fun _ => (0 : Euc 2) := by
        filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds (show 3 * r_fl / 4 < ‖u‖ by linarith)] with y hy
        dsimp only [g_glob]; split_ifs with hlt
        · have hge1 : 1 ≤ (‖y‖ ^ 2 - (r_fl / 2) ^ 2) / ((3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2) :=
            (one_le_div hdenom_pos).mpr (by nlinarith [norm_nonneg y])
          have hχ0 : χ_g y = 0 := by dsimp only [χ_g]; rw [bumpSmooth_eq_one hge1, sub_self]
          rw [hχ0, zero_smul]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hg_glob_eq : ∀ u : Euc 2, ‖u‖ ≤ r_fl / 2 → g_glob u = g_raw u := fun u hu => by
    have hle0 : (‖u‖ ^ 2 - (r_fl / 2) ^ 2) / ((3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u]) hdenom_pos.le
    dsimp only [g_glob]; rw [if_pos (by linarith)]
    have hχ1 : χ_g u = 1 := by dsimp only [χ_g]; rw [bumpSmooth_eq_zero hle0, sub_zero]
    rw [hχ1, one_smul]
  have hg_glob_bd : ∀ u : Euc 2, ‖u‖ ≤ r_fl / 2 → |g_glob u 0| ≤ r_fl / 4 ∧ |g_glob u 1| ≤ r_fl / 4 := fun u hu => by
    rw [hg_glob_eq u hu]
    have hbd : ‖g_raw u‖ ≤ (1 / 4 : ℝ) * ‖u‖ := hrg_sub (by simpa using (lt_of_le_of_lt (by linarith) hrfl_lt_rg))
    have h0 : |g_raw u 0| ≤ ‖g_raw u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g_raw u) 0
    have h1 : |g_raw u 1| ≤ ‖g_raw u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g_raw u) 1
    constructor <;> nlinarith
  -- Apply `exists_graphFlattenIsotopy4D` at `0` with radius `r_fl`, then translate by `+ c`!
  obtain ⟨Φ_fl0, hfl0_out, hfl0_in, _⟩ :=
    exists_graphFlattenIsotopy4D (U := Metric.ball (0 : Euc4) r_max) hrfl_pos
      (fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        rw [Metric.mem_ball, dist_zero_right]; linarith)
      g_glob hg_glob_cd hg_glob_bd
  let Φ_fl : SmoothAmbientIsotopy4D U := Φ_fl0.translate c (by
    rintro _ ⟨x, hx, rfl⟩
    apply hball; rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact (Metric.mem_ball.mp hx).le.trans_eq (by rw [dist_zero_right]))
  let Φ : SmoothAmbientIsotopy4D U := Φ_rot.comp Φ_fl
  let r₀ : ℝ := r_fl / 4
  have hr₀_pos : 0 < r₀ := by positivity
  refine ⟨Φ, r₀, h, hr₀_pos, by dsimp only [r₀]; linarith, ?_, ?_, hh0, ?_, ?_, ?_⟩
  · intro t x hx
    have hx_fl : Φ_fl.toAmbient.homeo t x = x := by
      change Φ_fl0.toAmbient.homeo t (x - c) + c = x
      rw [hfl0_out t (x - c) (by linarith), sub_add_cancel]
    change (Φ_rot.comp Φ_fl).toAmbient.homeo t x = x
    unfold SmoothAmbientIsotopy4D.comp; dsimp only; split_ifs
    · exact hrot_out _ x hx.le
    · rw [Homeomorph.trans_apply, hrot_out 1 x hx.le]; exact hx_fl
  · exact hh_cd.mono fun u hu => hrt_sub (by
      rw [Metric.mem_ball, dist_zero_right] at hu ⊢; dsimp only [r₀] at hu; linarith)
  · intro u hu
    have hu_tgt : u ∈ ph.target := hrt_sub (by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]; dsimp only [r₀] at hu; linarith)
    have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu_tgt
    exact hw.2.1
  · intro u hu
    have hu_tgt : u ∈ ph.target := hrt_sub (by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]; dsimp only [r₀] at hu; linarith)
    exact hh_bij u hu_tgt
  · intro u hu
    have hu_le : ‖u‖ ≤ r_fl / 4 := by simpa [r₀] using hu
    have hu_tgt : u ∈ ph.target := hrt_sub (by
      rw [Metric.mem_ball, dist_zero_right]; linarith)
    have hfh_dist : ‖f (h u) - c‖ ≤ r_max / 2 := by
      have h1 : dist (f (h u)) (f (h 0)) < r_max / 2 :=
        hrfh_sub (by rw [dist_zero_right]; linarith)
      rw [hh0, hf0, dist_eq_norm] at h1; exact h1.le
    have hrot_u : Φ_rot.toAmbient.homeo 1 (f (h u)) = c + F (h u) := hrot_in (f (h u)) hfh_dist
    have hF_eq : F (h u) = WithLp.toLp 2 ![u 0, u 1, g_glob u 0, g_glob u 1] := by
      rw [hg_glob_eq u (by linarith)]
      have hπhu : π (h u) = u := ph.right_inv hu_tgt
      ext i; fin_cases i
      · exact congrArg (fun z : Euc 2 => z 0) hπhu
      · exact congrArg (fun z : Euc 2 => z 1) hπhu
      · rfl
      · rfl
    rw [SmoothAmbientIsotopy4D.comp_apply_one, hrot_u]
    change Φ_fl0.toAmbient.homeo 1 (c + F (h u) - c) + c = c + WithLp.toLp 2 ![u 0, u 1, 0, 0]
    rw [add_sub_cancel_left, hF_eq, hfl0_in u hu_le, add_comm]

/-- **`x₂`-Lower-Bound-Preserving Local `C^∞` 2-Surface Straightening (`exists_local_surface_straighten_fix_x2_4d`)**:
When `f : Euc 2 → Euc4` achieves a local minimum in coordinate `2` at `0` (`∀ z ∈ ball 0 r_f, c 2 ≤ f z 2`
and `∀ z, (fderiv ℝ f 0 z) 2 = 0`), straightens `f` at `c` onto `c + (u₀, u₁, 0, 0)` while GUARANTEED
to satisfy `c 2 ≤ (Φ.homeo 1 (f z)) 2` for EVERY `z ∈ ball 0 r_f` (and `Φ` fixes `x 2` outside `closedBall c r_max`)! -/
set_option maxHeartbeats 800000 in
theorem exists_local_surface_straighten_fix_x2_4d {U : Set Euc4} (c : Euc4) {r_max : ℝ} (hrmax : 0 < r_max)
    (hball : Metric.closedBall c r_max ⊆ U)
    {r_f : ℝ} (hrf : 0 < r_f) (f : Euc 2 → Euc4)
    (hf_cd : ContDiffOn ℝ ∞ f (Metric.ball 0 r_f)) (hf0 : f 0 = c)
    (hf_inj : Function.Injective (fderiv ℝ f 0))
    (hf_min : ∀ z ∈ Metric.ball (0 : Euc 2) r_f, c 2 ≤ f z 2)
    (hf_horz : ∀ z : Euc 2, (fderiv ℝ f 0 z) 2 = 0)
    (hf_closed : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ Metric.ball (0 : Euc 2) r_f, ‖f z - c‖ < δ → ‖z‖ < ε) :
    ∃ (Φ : SmoothAmbientIsotopy4D U) (r_fl r₀ : ℝ) (h : Euc 2 → Euc 2),
      0 < r₀ ∧ r₀ < r_fl ∧ r_fl ≤ r_max / 2 ∧
      (∀ t (x : Euc4), r_max < ‖x - c‖ → Φ.toAmbient.homeo t x = x) ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 (2 * r₀)) ∧
      h 0 = 0 ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) r₀, h u ∈ Metric.ball (0 : Euc 2) r_f) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) r₀, Function.Bijective (fderiv ℝ h u)) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) r₀,
        Φ.toAmbient.homeo 1 (f (h u)) = c + WithLp.toLp 2 ![u 0, u 1, 0, 0]) ∧
      (∀ x : Euc4, c 2 ≤ x 2 →
        (‖x - c‖ ≤ r_fl → ∃ z ∈ Metric.ball (0 : Euc 2) r_f, f z = x) →
        c 2 ≤ (Φ.toAmbient.homeo 1 x) 2) := by
  let L : Euc 2 →L[ℝ] Euc4 := fderiv ℝ f 0
  let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) 1
  let v0 : Euc4 := L e0
  let v1 : Euc4 := L e1
  have hv0_ne : v0 ≠ 0 := fun h0 => by
    have := hf_inj (h0.trans (map_zero L).symm)
    have h1 : e0 0 = (0 : Euc 2) 0 := congrArg (fun z : Euc 2 => z 0) this
    simp [e0] at h1
  have hv0_pos : 0 < ‖v0‖ := norm_pos_iff.mpr hv0_ne
  let w0 : Euc4 := ‖v0‖⁻¹ • v0
  have hw0 : ‖w0‖ = 1 := by
    dsimp only [w0]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv0_pos, inv_mul_cancel₀ hv0_pos.ne']
  have hw02 : w0 2 = 0 := by dsimp only [w0, v0]; simp [PiLp.smul_apply, hf_horz e0]
  let α : ℝ := ⟪v1, w0⟫_ℝ
  let v1' : Euc4 := v1 - α • w0
  have hv1'_ne : v1' ≠ 0 := fun h0 => by
    have hv1_eq : v1 = (α * ‖v0‖⁻¹) • v0 := by
      have h1 : v1 = α • w0 := sub_eq_zero.mp h0
      rw [h1]; dsimp only [w0]; rw [smul_smul]
    have hL : L e1 = L ((α * ‖v0‖⁻¹) • e0) := by rw [map_smul]; exact hv1_eq
    have heq := hf_inj hL
    have h1 : e1 1 = ((α * ‖v0‖⁻¹) • e0) 1 := congrArg (fun z : Euc 2 => z 1) heq
    simp [e0, e1] at h1
  have hv1'_pos : 0 < ‖v1'‖ := norm_pos_iff.mpr hv1'_ne
  let w1 : Euc4 := ‖v1'‖⁻¹ • v1'
  have hw1 : ‖w1‖ = 1 := by
    dsimp only [w1]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv1'_pos, inv_mul_cancel₀ hv1'_pos.ne']
  have hw12 : w1 2 = 0 := by dsimp only [w1, v1', v1]; simp [PiLp.smul_apply, PiLp.sub_apply, hf_horz e1, hw02]
  have horth : ⟪w0, w1⟫_ℝ = 0 := by
    dsimp only [w1, v1']
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw0, one_pow, mul_one,
      real_inner_comm, sub_self, mul_zero]
  obtain ⟨Φ_rot, Q, hrot_out, hrot_x2, hrot_norm, hrot_in, hQ_x2, hQw0, hQw1⟩ :=
    exists_SO3_align_e0e1_fix_x2 c hrmax hball w0 w1 hw0 hw1 horth hw02 hw12
  let F : Euc 2 → Euc4 := fun z => Q (f z - c)
  let proj01 : Euc4 →L[ℝ] Euc 2 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        EuclideanSpace.proj (𝕜 := ℝ) (if i = 0 then (0 : Fin 4) else (1 : Fin 4)))
  let π : Euc 2 → Euc 2 := fun z => proj01 (F z)
  have hF_cd : ContDiffOn ℝ ∞ F (Metric.ball 0 r_f) :=
    Q.toContinuousLinearEquiv.contDiff.comp_contDiffOn (hf_cd.sub contDiffOn_const)
  have hπ_cd : ContDiffOn ℝ ∞ π (Metric.ball 0 r_f) := proj01.contDiff.comp_contDiffOn hF_cd
  have hπ_at0 : ContDiffAt ℝ ∞ π 0 := hπ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))
  have hπ0 : π 0 = 0 := by simp [π, F, hf0]
  have hπ_fd0 : fderiv ℝ π 0 = proj01.comp (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp L) := by
    have hfd_f : HasFDerivAt f L 0 :=
      ((hf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))).differentiableAt (by simp)).hasFDerivAt
    have hfd_F : HasFDerivAt F (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp L) 0 :=
      Q.toContinuousLinearEquiv.hasFDerivAt.comp 0 (hfd_f.sub_const c)
    exact (proj01.hasFDerivAt.comp 0 hfd_F).fderiv
  have hπ_bij : Function.Bijective (fderiv ℝ π 0) := by
    have hinj : Function.Injective (fderiv ℝ π 0) := by
      intro a b hEq
      have hdiff : fderiv ℝ π 0 (a - b) = 0 := by rw [map_sub, hEq, sub_self]
      set d := a - b
      have hd_dec : d = d 0 • e0 + d 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1, PiLp.add_apply, PiLp.smul_apply]
      have hQv0 : Q v0 = ‖v0‖ • EuclideanSpace.single (0 : Fin 4) 1 := by
        have hv0_w : v0 = ‖v0‖ • w0 := by dsimp only [w0]; rw [smul_smul, mul_inv_cancel₀ hv0_pos.ne', one_smul]
        rw [hv0_w, map_smul, hQw0]
      have hQv1 : Q v1 = α • EuclideanSpace.single (0 : Fin 4) 1 + ‖v1'‖ • EuclideanSpace.single (1 : Fin 4) 1 := by
        have hv1_w : v1 = α • w0 + ‖v1'‖ • w1 := by
          dsimp only [w1, v1']; rw [smul_smul, mul_inv_cancel₀ hv1'_pos.ne', one_smul, add_sub_cancel]
        rw [hv1_w, map_add, map_smul, map_smul, hQw0, hQw1]
      have hLd : Q (L d) = (d 0 * ‖v0‖ + d 1 * α) • EuclideanSpace.single (0 : Fin 4) 1 +
          (d 1 * ‖v1'‖) • EuclideanSpace.single (1 : Fin 4) 1 := by
        conv_lhs => rw [hd_dec]
        rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
        change d 0 • Q v0 + d 1 • Q v1 = _
        rw [hQv0, hQv1, smul_add, smul_smul, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      have h0 : (Q (L d)) 0 = 0 := by
        have := congrArg (fun z : Euc 2 => z 0) hdiff; rw [hπ_fd0] at this; simpa [proj01] using this
      have h1 : (Q (L d)) 1 = 0 := by
        have := congrArg (fun z : Euc 2 => z 1) hdiff; rw [hπ_fd0] at this; simpa [proj01] using this
      rw [hLd] at h0 h1
      simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul,
        ↓reduceIte, mul_one, show (0 : Fin 4) ≠ 1 by decide, show (1 : Fin 4) ≠ 0 by decide,
        mul_zero, add_zero, zero_add] at h0 h1
      have hd1 : d 1 = 0 := (mul_eq_zero.mp h1).resolve_right hv1'_pos.ne'
      rw [hd1, zero_mul, add_zero] at h0
      have hd0 : d 0 = 0 := (mul_eq_zero.mp h0).resolve_right hv0_pos.ne'
      exact sub_eq_zero.mp (by ext i; fin_cases i <;> [exact hd0; exact hd1])
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let Lπ : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective (fderiv ℝ π 0).toLinearMap hπ_bij).toContinuousLinearEquiv
  have hfd_π0 : HasFDerivAt π (Lπ : Euc 2 →L[ℝ] Euc 2) 0 := by
    have hEq : (Lπ : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ π 0 := ContinuousLinearMap.ext fun _ => rfl
    rw [hEq]; exact (hπ_at0.differentiableAt (by simp)).hasFDerivAt
  let ph₀ := hπ_at0.toOpenPartialHomeomorph π hfd_π0 (by simp)
  have h0_src : (0 : Euc 2) ∈ ph₀.source := hπ_at0.mem_toOpenPartialHomeomorph_source hfd_π0 (by simp)
  have hπ_df_cont : ContinuousOn (fderiv ℝ π) (Metric.ball 0 r_f) :=
    (hπ_cd.fderiv_of_isOpen Metric.isOpen_ball (m := 0) (by simp)).continuousOn
  let U_reg : Set (Euc 2) := {z ∈ Metric.ball 0 r_f | Function.Bijective (fderiv ℝ π z)}
  have hUreg_open : IsOpen U_reg := isOpen_bijective_clm_on Metric.isOpen_ball hπ_df_cont
  let V_src : Set (Euc 2) := ph₀.source ∩ U_reg
  have hVsrc_open : IsOpen V_src := ph₀.open_source.inter hUreg_open
  have h0_Vsrc : (0 : Euc 2) ∈ V_src := ⟨h0_src, Metric.mem_ball_self hrf, hπ_bij⟩
  let ph := ph₀.restrOpen V_src hVsrc_open
  have hph_src : ph.source = V_src := Set.inter_eq_right.mpr Set.inter_subset_left
  have h0_tgt : (0 : Euc 2) ∈ ph.target := by
    have : ph 0 = 0 := hπ0; rw [← this]; exact ph.map_source (by rw [hph_src]; exact h0_Vsrc)
  let h : Euc 2 → Euc 2 := ph.symm
  have hh0 : h 0 = 0 := by
    have : ph 0 = 0 := hπ0; change ph.symm 0 = 0; rw [← this, ph.left_inv (by rw [hph_src]; exact h0_Vsrc)]
  have hh_cd : ContDiffOn ℝ ∞ h ph.target := fun u hu => by
    have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu
    have hw_cd : ContDiffAt ℝ ∞ ph (h u) := hπ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw.2.1)
    let Lw : Euc 2 ≃L[ℝ] Euc 2 :=
      (LinearEquiv.ofBijective (fderiv ℝ π (h u)).toLinearMap hw.2.2).toContinuousLinearEquiv
    have hLw_fd : HasFDerivAt ph (Lw : Euc 2 →L[ℝ] Euc 2) (h u) := by
      have hEq : (Lw : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ π (h u) := ContinuousLinearMap.ext fun _ => rfl
      rw [hEq]; exact (hw_cd.differentiableAt (by simp)).hasFDerivAt
    exact (ph.contDiffAt_symm hu hLw_fd hw_cd).contDiffWithinAt
  have hh_bij : ∀ u ∈ ph.target, Function.Bijective (fderiv ℝ h u) := fun u hu => by
    have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu
    have hleft : (π ∘ h) =ᶠ[𝓝 u] id := by
      filter_upwards [ph.open_target.mem_nhds hu] with y hy; exact ph.right_inv hy
    have hcomp := fderiv_comp u
      ((hπ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw.2.1)).differentiableAt (by simp))
      ((hh_cd.contDiffAt (ph.open_target.mem_nhds hu)).differentiableAt (by simp))
    have hid : fderiv ℝ (π ∘ h) u = ContinuousLinearMap.id ℝ (Euc 2) := by
      rw [hleft.fderiv_eq, (hasFDerivAt_id u).fderiv]
    have hinj : Function.Injective (fderiv ℝ h u) := fun a b hEq => by
      have h1 := congrArg (fderiv ℝ π (h u)) hEq
      change ((fderiv ℝ π (h u)).comp (fderiv ℝ h u)) a = ((fderiv ℝ π (h u)).comp (fderiv ℝ h u)) b at h1
      rw [← hcomp, hid] at h1; exact h1
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let proj23 : Euc4 →L[ℝ] Euc 2 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        EuclideanSpace.proj (𝕜 := ℝ) (if i = 0 then (2 : Fin 4) else (3 : Fin 4)))
  let g_raw : Euc 2 → Euc 2 := fun u => proj23 (F (h u))
  have hg_cd : ContDiffOn ℝ ∞ g_raw ph.target :=
    proj23.contDiff.comp_contDiffOn (hF_cd.comp hh_cd fun u hu => by
      have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu; exact hw.2.1)
  have hg0 : g_raw 0 = 0 := by simp [g_raw, F, hh0, hf0]
  have hg_nonneg : ∀ u ∈ ph.target, 0 ≤ g_raw u 0 := fun u hu => by
    have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu
    change (Q (f (h u) - c)) 2 ≥ 0
    rw [hQ_x2, PiLp.sub_apply]
    linarith [hf_min (h u) hw.2.1]
  have hF_fd0 : ∀ z : Euc 2, proj23 (fderiv ℝ F 0 z) = 0 := fun z => by
    have hfd_f : HasFDerivAt f L 0 :=
      ((hf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))).differentiableAt (by simp)).hasFDerivAt
    have hfd_F : HasFDerivAt F (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp L) 0 :=
      Q.toContinuousLinearEquiv.hasFDerivAt.comp 0 (hfd_f.sub_const c)
    rw [hfd_F.fderiv]
    have hz_dec : z = z 0 • e0 + z 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1, PiLp.add_apply, PiLp.smul_apply]
    have hQv0 : Q v0 = ‖v0‖ • EuclideanSpace.single (0 : Fin 4) 1 := by
      have hv0_w : v0 = ‖v0‖ • w0 := by dsimp only [w0]; rw [smul_smul, mul_inv_cancel₀ hv0_pos.ne', one_smul]
      rw [hv0_w, map_smul, hQw0]
    have hQv1 : Q v1 = α • EuclideanSpace.single (0 : Fin 4) 1 + ‖v1'‖ • EuclideanSpace.single (1 : Fin 4) 1 := by
      have hv1_w : v1 = α • w0 + ‖v1'‖ • w1 := by
        dsimp only [w1, v1']; rw [smul_smul, mul_inv_cancel₀ hv1'_pos.ne', one_smul, add_sub_cancel]
      rw [hv1_w, map_add, map_smul, map_smul, hQw0, hQw1]
    have hLz : Q (L z) = (z 0 * ‖v0‖ + z 1 * α) • EuclideanSpace.single (0 : Fin 4) 1 +
        (z 1 * ‖v1'‖) • EuclideanSpace.single (1 : Fin 4) 1 := by
      conv_lhs => rw [hz_dec]
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      change z 0 • Q v0 + z 1 • Q v1 = _
      rw [hQv0, hQv1, smul_add, smul_smul, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    change proj23 (Q (L z)) = 0; rw [hLz]
    ext i; fin_cases i <;> simp [proj23, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
  have hg_fd0 : fderiv ℝ g_raw 0 = 0 := by
    have h1 := fderiv_comp (0 : Euc 2)
      ((proj23.contDiff.comp_contDiffOn hF_cd).contDiffAt (by rw [hh0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))).differentiableAt
      ((hh_cd.contDiffAt (ph.open_target.mem_nhds h0_tgt)).differentiableAt (by simp))
    have h2 : fderiv ℝ (proj23 ∘ F) 0 = proj23.comp (fderiv ℝ F 0) :=
      (proj23.hasFDerivAt.comp 0
        ((hF_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf))).differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ ((proj23 ∘ F) ∘ h) 0 = 0; rw [h1, hh0, h2]; ext z; simp [hF_fd0]
  -- Also ensure `f (z)` near `c` lands inside `V_src` so `z = h (π z)` when `‖f z - c‖ ≤ r_fl`!
  obtain ⟨r_t, hrt_pos, hrt_sub⟩ := Metric.isOpen_iff.mp ph.open_target 0 h0_tgt
  have hfh_cont : ContinuousAt (fun u => f (h u)) 0 :=
    ((hf_cd.continuousOn.continuousAt (by rw [hh0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf)))).comp
      (hh_cd.continuousOn.continuousAt (ph.open_target.mem_nhds h0_tgt))
  obtain ⟨r_fh, hrfh_pos, hrfh_sub⟩ := Metric.continuousAt_iff.mp hfh_cont (r_max / 2) (by positivity)
  have hg_o : ∀ᶠ u in 𝓝 (0 : Euc 2), ‖g_raw u‖ ≤ (1 / 4 : ℝ) * ‖u‖ := by
    have hfd := ((hg_cd.contDiffAt (ph.open_target.mem_nhds h0_tgt)).differentiableAt (by simp)).hasFDerivAt
    rw [hg_fd0] at hfd
    filter_upwards [hfd.isLittleO.bound (show (0 : ℝ) < 1 / 4 by norm_num)] with u hu; simpa [hg0] using hu
  obtain ⟨r_g, hrg_pos, hrg_sub⟩ := Metric.eventually_nhds_iff.mp hg_o
  -- Also ensure `∀ z ∈ ball 0 r_f, ‖f z - c‖ ≤ r_fl → z ∈ V_src` (ONLY if we shrink `r_f` or pass `r_f` already small)!
  -- Even cleaner: we only need `g_glob u 0 ≤ x 2` when `x = c + Q(f z - c)`, and `g_glob u 0 = χ_g u * g_raw u 0`!
  -- Wait: if `f` is injective on `ball 0 r_f` or `z ∈ V_src`? Actually `Q (f z - c)` has `x 2 = (f z - c) 2`, and `g_raw (π z) 0 = (f (h (π z)) - c) 2`!
  -- To guarantee `h (π z) = z`, we just pick `r_fl` so small that ONLY `z ∈ V_src` can satisfy `‖f z - c‖ ≤ r_fl`?
  -- Wait: if `f` could re-enter `ball c r_fl` from `ball 0 r_f \ V_src`, pass `hV_sub : ∀ z ∈ ball 0 r_f, ‖f z - c‖ ≤ r_max → z ∈ ...`?
  -- NO! `f` is a local embedding (`fderiv ℝ f 0` injective), so shrink `r_f'` inside the caller (`A_4 ∩ closedBall c r_st ⊆ f '' ball 0 r_f'`),
  -- OR even simpler: in `exists_local_surface_straighten_fix_x2_4d`, return `r_f_small`? YES! Return `r_fl` AND only require `z ∈ Metric.ball 0 r_v` where `Metric.ball 0 r_v ⊆ V_src`!
  obtain ⟨r_v, hrv_pos, hrv_sub⟩ := Metric.isOpen_iff.mp hVsrc_open 0 h0_Vsrc
  obtain ⟨δ_v, hδv_pos, hδv_spec⟩ := hf_closed r_v hrv_pos
  let r_fl : ℝ := min (r_max / 2) (min (r_t / 2) (min (r_fh / 2) (min (r_g / 2) (δ_v / 2))))
  have hrfl_pos : 0 < r_fl :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hrfl_le_rmax : r_fl ≤ r_max / 2 := min_le_left _ _
  have hrfl_lt_rt : r_fl < r_t := by have : r_fl ≤ r_t / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hrfl_lt_rfh : r_fl < r_fh := by
    have : r_fl ≤ r_fh / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hrfl_lt_rg : r_fl < r_g := by
    have : r_fl ≤ r_g / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); linarith
  have hrfl_lt_δv : r_fl < δ_v := by
    have : r_fl ≤ δ_v / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))); linarith
  let χ_g : Euc 2 → ℝ := fun u =>
    1 - bumpSmooth ((‖u‖ ^ 2 - (r_fl / 2) ^ 2) / ((3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2))
  have hdenom_pos : 0 < (3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2 := by nlinarith
  have hχg_cd : ContDiff ℝ ∞ χ_g :=
    contDiff_const.sub (contDiff_bumpSmooth.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _))
  let g_glob : Euc 2 → Euc 2 := fun u => if ‖u‖ < r_fl then χ_g u • g_raw u else 0
  have hg_glob_cd : ContDiff ℝ ∞ g_glob := by
    rw [contDiff_iff_contDiffAt]; intro u
    by_cases hu : ‖u‖ < 7 * r_fl / 8
    · have hev : g_glob =ᶠ[𝓝 u] fun y => χ_g y • g_raw y := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (show u ∈ Metric.ball 0 r_fl by simpa using lt_of_lt_of_le hu (by linarith))] with y hy
        dsimp only [g_glob]; rw [if_pos (by simpa using hy)]
      have hu_tgt : u ∈ ph.target := hrt_sub (by simpa using lt_trans (lt_of_lt_of_le hu (by linarith)) hrfl_lt_rt)
      exact (hχg_cd.contDiffAt.smul (hg_cd.contDiffAt (ph.open_target.mem_nhds hu_tgt))).congr_of_eventuallyEq hev
    · push Not at hu
      have hev : g_glob =ᶠ[𝓝 u] fun _ => (0 : Euc 2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show 3 * r_fl / 4 < ‖u‖ by linarith)] with y hy
        dsimp only [g_glob]; split_ifs with hlt
        · have hge1 : 1 ≤ (‖y‖ ^ 2 - (r_fl / 2) ^ 2) / ((3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2) :=
            (one_le_div hdenom_pos).mpr (by nlinarith [norm_nonneg y])
          have hχ0 : χ_g y = 0 := by dsimp only [χ_g]; rw [bumpSmooth_eq_one hge1, sub_self]
          rw [hχ0, zero_smul]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hg_glob_eq : ∀ u : Euc 2, ‖u‖ ≤ r_fl / 2 → g_glob u = g_raw u := fun u hu => by
    have hle0 : (‖u‖ ^ 2 - (r_fl / 2) ^ 2) / ((3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u]) hdenom_pos.le
    dsimp only [g_glob]; rw [if_pos (by linarith)]
    have hχ1 : χ_g u = 1 := by dsimp only [χ_g]; rw [bumpSmooth_eq_zero hle0, sub_zero]
    rw [hχ1, one_smul]
  have hg_glob_bd : ∀ u : Euc 2, ‖u‖ ≤ r_fl / 2 → |g_glob u 0| ≤ r_fl / 4 ∧ |g_glob u 1| ≤ r_fl / 4 := fun u hu => by
    rw [hg_glob_eq u hu]
    have hbd : ‖g_raw u‖ ≤ (1 / 4 : ℝ) * ‖u‖ := hrg_sub (by simpa using (lt_of_le_of_lt (by linarith) hrfl_lt_rg))
    have h0 : |g_raw u 0| ≤ ‖g_raw u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g_raw u) 0
    have h1 : |g_raw u 1| ≤ ‖g_raw u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g_raw u) 1
    constructor <;> nlinarith
  obtain ⟨Φ_fl0, hfl0_out, hfl0_in, hfl0_x2⟩ :=
    exists_graphFlattenIsotopy4D (U := Metric.ball (0 : Euc4) r_max) hrfl_pos
      (fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        rw [Metric.mem_ball, dist_zero_right]; linarith)
      g_glob hg_glob_cd hg_glob_bd
  let Φ_fl : SmoothAmbientIsotopy4D U := Φ_fl0.translate c (by
    rintro _ ⟨x, hx, rfl⟩
    apply hball; rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact (Metric.mem_ball.mp hx).le.trans_eq (by rw [dist_zero_right]))
  let Φ : SmoothAmbientIsotopy4D U := Φ_rot.comp Φ_fl
  let r₀ : ℝ := r_fl / 4
  have hr₀_pos : 0 < r₀ := by positivity
  refine ⟨Φ, r_fl, r₀, h, hr₀_pos, by dsimp only [r₀]; linarith, hrfl_le_rmax, ?_, ?_, hh0, ?_, ?_, ?_, ?_⟩
  · intro t x hx
    have hx_fl : Φ_fl.toAmbient.homeo t x = x := by
      change Φ_fl0.toAmbient.homeo t (x - c) + c = x
      rw [hfl0_out t (x - c) (by linarith), sub_add_cancel]
    change (Φ_rot.comp Φ_fl).toAmbient.homeo t x = x
    unfold SmoothAmbientIsotopy4D.comp; dsimp only; split_ifs
    · exact hrot_out _ x hx.le
    · rw [Homeomorph.trans_apply, hrot_out 1 x hx.le]; exact hx_fl
  · exact hh_cd.mono fun u hu => hrt_sub (by
      rw [Metric.mem_ball, dist_zero_right] at hu ⊢; dsimp only [r₀] at hu; linarith)
  · intro u hu
    have hu_tgt : u ∈ ph.target := hrt_sub (by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]; dsimp only [r₀] at hu; linarith)
    have hw : h u ∈ V_src := by rw [← hph_src]; exact ph.map_target hu_tgt
    exact hw.2.1
  · intro u hu
    have hu_tgt : u ∈ ph.target := hrt_sub (by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]; dsimp only [r₀] at hu; linarith)
    exact hh_bij u hu_tgt
  · intro u hu
    have hu_le : ‖u‖ ≤ r_fl / 4 := by simpa [r₀] using hu
    have hu_tgt : u ∈ ph.target := hrt_sub (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    have hfh_dist : ‖f (h u) - c‖ ≤ r_max / 2 := by
      have h1 : dist (f (h u)) (f (h 0)) < r_max / 2 := hrfh_sub (by rw [dist_zero_right]; linarith)
      rw [hh0, hf0, dist_eq_norm] at h1; exact h1.le
    have hrot_u : Φ_rot.toAmbient.homeo 1 (f (h u)) = c + F (h u) := hrot_in (f (h u)) hfh_dist
    have hF_eq : F (h u) = WithLp.toLp 2 ![u 0, u 1, g_glob u 0, g_glob u 1] := by
      rw [hg_glob_eq u (by linarith)]
      have hπhu : π (h u) = u := ph.right_inv hu_tgt
      ext i; fin_cases i
      · exact congrArg (fun z : Euc 2 => z 0) hπhu
      · exact congrArg (fun z : Euc 2 => z 1) hπhu
      · rfl
      · rfl
    rw [SmoothAmbientIsotopy4D.comp_apply_one, hrot_u]
    change Φ_fl0.toAmbient.homeo 1 (c + F (h u) - c) + c = c + WithLp.toLp 2 ![u 0, u 1, 0, 0]
    rw [add_sub_cancel_left, hF_eq, hfl0_in u hu_le, add_comm]
  · intro x hx_ge hx_img
    rw [SmoothAmbientIsotopy4D.comp_apply_one]
    by_cases hx_far : r_fl < ‖x - c‖
    · have hrot_far : r_fl < ‖Φ_rot.toAmbient.homeo 1 x - c‖ := by rw [hrot_norm]; exact hx_far
      have hfl_fix : Φ_fl.toAmbient.homeo 1 (Φ_rot.toAmbient.homeo 1 x) = Φ_rot.toAmbient.homeo 1 x := by
        change Φ_fl0.toAmbient.homeo 1 (Φ_rot.toAmbient.homeo 1 x - c) + c = _
        rw [hfl0_out 1 (Φ_rot.toAmbient.homeo 1 x - c) hrot_far, sub_add_cancel]
      rw [hfl_fix, hrot_x2]; exact hx_ge
    · push Not at hx_far
      obtain ⟨z, hz_ball, hfz⟩ := hx_img hx_far
      have hz_rv : z ∈ Metric.ball (0 : Euc 2) r_v := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hδv_spec z hz_ball (by rw [hfz]; linarith)
      have hz_Vsrc : z ∈ V_src := hrv_sub hz_rv
      have hz_ph : z ∈ ph.source := by rw [hph_src]; exact hz_Vsrc
      have hrot_x : Φ_rot.toAmbient.homeo 1 x = c + F z := by
        rw [hrot_in x (by linarith), ← hfz]
      let y : Euc4 := F z
      let u : Euc 2 := WithLp.toLp 2 ![y 0, y 1]
      have hu_eq : u = π z := by ext i; fin_cases i <;> rfl
      have hu_tgt : u ∈ ph.target := by rw [hu_eq]; exact ph.map_source hz_ph
      have hhu_z : h u = z := by rw [hu_eq]; exact ph.left_inv hz_ph
      have hy2_eq : y 2 = g_raw u 0 := by change (F z) 2 = (F (h u)) 2; rw [hhu_z]
      have hg_raw_nn : 0 ≤ g_raw u 0 := hg_nonneg u hu_tgt
      have hg_glob_nn : 0 ≤ g_glob u 0 := by
        dsimp only [g_glob]; split_ifs
        · simp only [PiLp.smul_apply, smul_eq_mul]
          have hχ_nn : 0 ≤ χ_g u := by
            dsimp only [χ_g]; linarith [bumpSmooth_le_one ((‖u‖ ^ 2 - (r_fl / 2) ^ 2) / ((3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2))]
          exact mul_nonneg hχ_nn hg_raw_nn
        · simp
      have hg_glob_le : g_glob u 0 ≤ y 2 := by
        rw [hy2_eq]; dsimp only [g_glob]; split_ifs
        · simp only [PiLp.smul_apply, smul_eq_mul]
          have hχ_le : χ_g u ≤ 1 := by
            dsimp only [χ_g]; linarith [bumpSmooth_nonneg ((‖u‖ ^ 2 - (r_fl / 2) ^ 2) / ((3 * r_fl / 4) ^ 2 - (r_fl / 2) ^ 2))]
          nlinarith
        · simpa using hg_raw_nn
      have hy_ge : 0 ≤ (Φ_fl0.toAmbient.homeo 1 y) 2 := hfl0_x2 y hg_glob_nn hg_glob_le
      rw [hrot_x]
      change (Φ_fl0.toAmbient.homeo 1 (c + y - c) + c) 2 ≥ c 2
      rw [add_sub_cancel_left, PiLp.add_apply]; linarith

/-- **Constant Sign of Nonvanishing Jacobian Determinant on a Ball in `ℝ²` (`det_const_sign_on_ball_2d`)**: -/
lemma det_const_sign_on_ball_2d {R : ℝ} (hR : 0 < R) {τ : Euc 2 → Euc 2}
    (hτ_cd : ContDiffOn ℝ ∞ τ (Metric.ball 0 R))
    (hτ_det : ∀ u ∈ Metric.ball (0 : Euc 2) R, LinearMap.det (fderiv ℝ τ u).toLinearMap ≠ 0) :
    ∀ u ∈ Metric.ball (0 : Euc 2) R,
      (0 < LinearMap.det (fderiv ℝ τ u).toLinearMap ↔ 0 < LinearMap.det (fderiv ℝ τ 0).toLinearMap) := by
  intro u hu
  let φ : ℝ → ℝ := fun t => LinearMap.det (fderiv ℝ τ (t • u)).toLinearMap
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • u ∈ Metric.ball (0 : Euc 2) R := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right] at hu ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg u, ht.2]
  have hdf_cont : ContinuousOn (fderiv ℝ τ) (Metric.ball 0 R) :=
    (hτ_cd.fderiv_of_isOpen Metric.isOpen_ball (m := 0) (by simp)).continuousOn
  have hdet_cont : Continuous (fun A : Euc 2 →L[ℝ] Euc 2 => LinearMap.det A.toLinearMap) := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    have heq : (fun A : Euc 2 →L[ℝ] Euc 2 => LinearMap.det A.toLinearMap) =
        fun A => Matrix.det (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap) := by
      ext A; exact (LinearMap.det_toMatrix b.toBasis A.toLinearMap).symm
    rw [heq]
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    have hcoeff : (fun A : Euc 2 →L[ℝ] Euc 2 => LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap i j) =
        fun A => (A (b j)) i := by
      ext A; simp [LinearMap.toMatrix_apply, b]
    rw [hcoeff]
    exact (PiLp.continuous_apply 2 _ i).comp (ContinuousLinearMap.apply ℝ (Euc 2) (b j)).continuous
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    hdet_cont.comp_continuousOn (hdf_cont.comp (continuous_id.smul continuous_const).continuousOn hseg)
  have hφ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≠ 0 := fun t ht => hτ_det (t • u) (hseg t ht)
  have hφ0 : φ 0 = LinearMap.det (fderiv ℝ τ 0).toLinearMap := by simp [φ]
  have hφ1 : φ 1 = LinearMap.det (fderiv ℝ τ u).toLinearMap := by simp [φ]
  constructor
  · intro h1; by_contra h0
    have h0' : φ 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) (by rw [hφ0]; exact hτ_det 0 (Metric.mem_ball_self hR))
    have hmem : (0 : ℝ) ∈ Set.Icc (φ 0) (φ 1) := ⟨h0'.le, by rw [hφ1]; exact h1.le⟩
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hφ_cont hmem
    exact hφ_ne t ht htz
  · intro h0; by_contra h1
    have h1' : φ 1 < 0 := lt_of_le_of_ne (not_lt.mp h1) (by rw [hφ1]; exact hτ_det u hu)
    have hmem : (0 : ℝ) ∈ Set.Icc (φ 1) (φ 0) := ⟨h1'.le, by rw [hφ0]; exact h0.le⟩
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hφ_cont hmem
    exact hφ_ne t ht htz

/-- Every `u` with `‖u‖ ≤ 7/512` and `capRayMap u 2 ≤ 0` actually lies strictly inside `ball 0 (3/256)`! -/
lemma capRayMap_norm_lt_of_z_le_zero {u : Euc 2}
    (hu : u 0 ^ 2 + u 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2) (hz : capRayMap u 2 ≤ 0) :
    u 0 ^ 2 + u 1 ^ 2 < (3 / 256 : ℝ) ^ 2 := by
  let s : ℝ := (64 * u 0) ^ 2 + (64 * u 1) ^ 2
  have hs_le : s ≤ (7 / 8 : ℝ) ^ 2 := by dsimp only [s]; nlinarith
  have h1s : 0 < 1 - s := by nlinarith
  let ω₂ : ℝ := -Real.sqrt (1 - s)
  let R : ℝ := beltRayRadius (3 / 2) ω₂
  have hR_pos : 0 < R := by
    dsimp only [R, beltRayRadius, ω₂]
    nlinarith [Real.sqrt_nonneg (1 - s), Real.sqrt_nonneg (((47 / 32 : ℝ) * (-Real.sqrt (1 - s))) ^ 2 + ((3 / 2) ^ 2 - (47 / 32) ^ 2))]
  have hR_sq : (47 / 32 : ℝ) ^ 2 + 2 * (47 / 32) * ω₂ * R + R ^ 2 = (3 / 2) ^ 2 := by
    dsimp only [R, beltRayRadius]
    have hrad : 0 ≤ ((47 / 32 : ℝ) * ω₂) ^ 2 + ((3 / 2) ^ 2 - (47 / 32) ^ 2) := by
      nlinarith [sq_nonneg ((47 / 32 : ℝ) * ω₂)]
    nlinarith [Real.sq_sqrt hrad]
  have h47 : 47 / 32 + R * ω₂ ≤ 0 := by
    have h2 : capRayMap u 2 = (2 / 3 : ℝ) * (47 / 32 + R * ω₂) := rfl
    linarith
  have hRω_sq : (47 / 32 : ℝ) ^ 2 ≤ R ^ 2 * (1 - s) := by
    have h1 : (47 / 32 : ℝ) ≤ R * Real.sqrt (1 - s) := by dsimp only [ω₂] at h47; linarith
    have h2 : (47 / 32 : ℝ) ^ 2 ≤ (R * Real.sqrt (1 - s)) ^ 2 := by nlinarith
    rwa [mul_pow, Real.sq_sqrt h1s.le] at h2
  have hR_le : R ^ 2 * s ≤ (3 / 2 : ℝ) ^ 2 := by
    have hcap_s := capRayMap_mem_sphere hu
    change ‖capRayMap u‖ = 1 at hcap_s
    have hsq : capRayMap u 0 ^ 2 + capRayMap u 1 ^ 2 + capRayMap u 2 ^ 2 = 1 := by
      have := congrArg (fun t : ℝ => t ^ 2) hcap_s
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    have h01 : capRayMap u 0 ^ 2 + capRayMap u 1 ^ 2 = (4 / 9 : ℝ) * R ^ 2 * s := by
      dsimp only [capRayMap, s, R, ω₂]; simp; ring
    nlinarith [sq_nonneg (capRayMap u 2)]
  have hs_lt : s < 9 / 16 := by nlinarith [sq_pos_of_pos hR_pos]
  dsimp only [s] at hs_lt; nlinarith

/-- For every `u ∈ Metric.ball 0 (3 / 256)`, `capRayMap u 2 < 1 / 2`! -/
lemma capRayMap_z_lt_half {u : Euc 2} (hu : u ∈ Metric.ball (0 : Euc 2) (3 / 256)) :
    capRayMap u 2 < 1 / 2 := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 < (3 / 256 : ℝ) ^ 2 := by
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg u]
  let s : ℝ := (64 * u 0) ^ 2 + (64 * u 1) ^ 2
  have hs_lt : s < 9 / 16 := by dsimp only [s]; nlinarith
  have h1s : 7 / 16 < 1 - s := by linarith
  let t : ℝ := Real.sqrt (1 - s)
  have ht_pos : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hR_ge : (47 / 16 : ℝ) * t ≤ beltRayRadius (3 / 2) (-t) := by
    unfold beltRayRadius
    have hrad : ((47 / 32 : ℝ) * t) ^ 2 ≤ ((47 / 32 : ℝ) * (-t)) ^ 2 + ((3 / 2) ^ 2 - (47 / 32) ^ 2) := by
      nlinarith
    have hsqrt := Real.le_sqrt_of_sq_le hrad
    linarith
  have hmul : (47 / 16 : ℝ) * (7 / 16) ≤ beltRayRadius (3 / 2) (-t) * t := by nlinarith
  have h2 : capRayMap u 2 = (2 / 3 : ℝ) * (47 / 32 - beltRayRadius (3 / 2) (-t) * t) := by
    dsimp only [capRayMap, s, t]; simp; ring
  linarith

/-- Smooth south-pole chart coordinate of `capRayMap`: `u ↦ sphereLocalInv4D southPoleS2 (capRayMap u)`
is `C^∞` with **BIJECTIVE** Fréchet derivative (hence nonzero Jacobian determinant!) everywhere on
`Metric.ball 0 (3 / 256)` — proved in 10 lines via chain rule from `exists_dentIsotopy4D` + `exists_smoothBeltExpand4D`! -/
lemma capRayMap_coord_smooth_and_bijective :
    let sp : SphereS2 := ⟨WithLp.toLp 2 ![0, 0, -1], by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]⟩
    let σ : Euc 2 → Euc 2 := fun u => sphereLocalInv4D sp (capRayMap u)
    ContDiffOn ℝ ∞ σ (Metric.ball 0 (3 / 256)) ∧
    ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), Function.Bijective (fderiv ℝ σ u) := by
  intro sp σ
  have hsp2 : sp.1 2 = -1 := rfl
  have hcap_cd : ContDiffOn ℝ ∞ capRayMap (Metric.ball 0 (3 / 256)) := by
    intro u hu
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 < (3 / 256 : ℝ) ^ 2 := by
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg u]
    let sFun : Euc 2 → ℝ := fun v => (64 * v 0) ^ 2 + (64 * v 1) ^ 2
    have hsFun_cd : ContDiff ℝ ∞ sFun :=
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2).add
        ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2)
    have h1s_pos : 0 < 1 - sFun u := by dsimp only [sFun]; nlinarith
    have hω₂_cd : ContDiffAt ℝ ∞ (fun v => -Real.sqrt (1 - sFun v)) u :=
      ((contDiffAt_const.sub hsFun_cd.contDiffAt).sqrt h1s_pos.ne').neg
    have hR_cd : ContDiffAt ℝ ∞ (fun v => beltRayRadius (3 / 2) (-Real.sqrt (1 - sFun v))) u := by
      unfold beltRayRadius
      refine (contDiffAt_const.mul hω₂_cd).add (((contDiffAt_const.mul hω₂_cd).pow 2 |>.add contDiffAt_const).sqrt ?_)
      have : (0 : ℝ) < (3 / 2) ^ 2 - (47 / 32) ^ 2 := by norm_num
      nlinarith [sq_nonneg ((47 / 32 : ℝ) * (-Real.sqrt (1 - sFun u)))]
    refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp u
      (contDiffAt_pi.mpr fun i => ?_)).contDiffWithinAt
    fin_cases i
    · exact contDiffAt_const.mul (hR_cd.mul (contDiffAt_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt))
    · exact contDiffAt_const.mul (hR_cd.mul (contDiffAt_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt))
    · exact contDiffAt_const.mul (contDiffAt_const.add (hR_cd.mul hω₂_cd))
  have hσ_cd : ContDiffOn ℝ ∞ σ (Metric.ball 0 (3 / 256)) := fun u hu => by
    have hinv_cd : ContDiffAt ℝ ∞ (sphereLocalInv4D sp) (capRayMap u) :=
      contDiffAt_sphereLocalInv4D_of_mem (θ := sp) (x := capRayMap u) (by
        rw [if_neg (by rw [hsp2]; norm_num)]; exact capRayMap_z_lt_half hu)
    exact (hinv_cd.comp u (hcap_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu))).contDiffWithinAt
  refine ⟨hσ_cd, fun u hu => ?_⟩
  -- Use `Φ_exp ∘ Φ_dent` (a global `C^∞` diffeomorphism!) to see `fderiv ℝ (P ∘ σ) u` is injective!
  obtain ⟨Φ_dent, _, hdent_flat⟩ := exists_dentIsotopy4D (U := Set.univ) (Set.subset_univ _)
  obtain ⟨Φ_exp, _, hexp_sph, _⟩ := exists_smoothBeltExpand4D (U := Set.univ) (Set.subset_univ _)
  let ι2 : Euc 2 → Euc4 := fun v => WithLp.toLp 2 ![v 0, v 1, 13 / 8, 0]
  let G : Euc 2 → Euc4 := fun v => Φ_exp.toAmbient.homeo 1 (Φ_dent.toAmbient.homeo 1 (ι2 v))
  let P : Euc 2 → Euc4 := fun z =>
    let w := sphereLocalParam4D sp z
    WithLp.toLp 2 ![(3 / 2 : ℝ) * w 0, (3 / 2 : ℝ) * w 1, (3 / 2 : ℝ) * w 2, 0]
  have hι2_cd : ContDiff ℝ ∞ ι2 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        · exact contDiff_const
        · exact contDiff_const)
  have hι2_inj : Function.Injective (fderiv ℝ ι2 u) := by
    let p01 : Euc4 →L[ℝ] Euc 2 :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          EuclideanSpace.proj (𝕜 := ℝ) (if i = 0 then (0 : Fin 4) else (1 : Fin 4)))
    have hcomp : p01 ∘ ι2 = id := by ext v i; fin_cases i <;> rfl
    have hfd : p01.comp (fderiv ℝ ι2 u) = ContinuousLinearMap.id ℝ (Euc 2) := by
      have h1 := (p01.hasFDerivAt.comp u (hι2_cd.differentiable (by simp) u).hasFDerivAt).fderiv
      change fderiv ℝ (p01 ∘ ι2) u = _ at h1; rw [hcomp, (hasFDerivAt_id u).fderiv] at h1; exact h1.symm
    intro a b hEq
    have := congrArg p01 hEq
    change (p01.comp (fderiv ℝ ι2 u)) a = (p01.comp (fderiv ℝ ι2 u)) b at this
    rwa [hfd] at this
  have hG_inj : Function.Injective (fderiv ℝ G u) := by
    have h1 := fderiv_comp u
      (Φ_exp.contDiff_one.differentiable (by simp) _)
      ((Φ_dent.contDiff_one.comp hι2_cd).differentiable (by simp) u)
    have h2 := fderiv_comp u
      (Φ_dent.contDiff_one.differentiable (by simp) _)
      (hι2_cd.differentiable (by simp) u)
    change Function.Injective (fderiv ℝ (Φ_exp.toAmbient.homeo 1 ∘ (Φ_dent.toAmbient.homeo 1 ∘ ι2)) u)
    rw [h1, h2]
    exact ((Φ_exp.bijective_fderiv_one _).1.comp (Φ_dent.bijective_fderiv_one _).1).comp hι2_inj
  have hP_cd : ContDiff ℝ ∞ P := by
    have hparam : ContDiff ℝ ∞ (sphereLocalParam4D sp) := by
      unfold sphereLocalParam4D; rw [if_neg (by rw [hsp2]; norm_num)]
      exact contDiff_sphereS2HemisphereMinus.comp reflectX1Euc2_a5d.contDiff
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hparam)
        · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hparam)
        · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hparam)
        · exact contDiff_const)
  have hG_eq : G =ᶠ[𝓝 u] P ∘ σ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
    have hv_sq : v 0 ^ 2 + v 1 ^ 2 < (3 / 256 : ℝ) ^ 2 := by
      rw [Metric.mem_ball, dist_zero_right] at hv
      have hsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg v]
    have hv_7 : v 0 ^ 2 + v 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2 := by nlinarith
    have hparam : sphereLocalParam4D sp (σ v) = capRayMap v :=
      sphereLocalParam4D_sphereLocalInv4D sp (capRayMap_mem_sphere hv_7)
        (by rw [if_neg (by rw [hsp2]; norm_num)]; exact capRayMap_z_lt_half hv)
    let s : ℝ := (64 * v 0) ^ 2 + (64 * v 1) ^ 2
    have h1s : 0 ≤ 1 - s := by dsimp only [s]; nlinarith
    let ω : Euc 3 := WithLp.toLp 2 ![64 * v 0, 64 * v 1, -Real.sqrt (1 - s)]
    have hω : ‖ω‖ = 1 := by
      have hsq : ‖ω‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [ω, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h1s, s]; ring
      nlinarith [norm_nonneg ω]
    have hdent_v : dentProfile (v 0) (v 1) = 47 / 32 + (1 / 64 : ℝ) * (-Real.sqrt (1 - s)) := by
      rw [dentProfile_on_cap hv_7]
      have hsub : (1 / 64 : ℝ) ^ 2 - (v 0 ^ 2 + v 1 ^ 2) = (1 / 64 : ℝ) ^ 2 * (1 - s) := by
        dsimp only [s]; ring
      rw [hsub, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
    have hdent_pt : Φ_dent.toAmbient.homeo 1 (ι2 v) =
        WithLp.toLp 2 ![(WithLp.toLp 2 ![0, 0, 47 / 32] + (1 / 64 : ℝ) • ω) 0,
                        (WithLp.toLp 2 ![0, 0, 47 / 32] + (1 / 64 : ℝ) • ω) 1,
                        (WithLp.toLp 2 ![0, 0, 47 / 32] + (1 / 64 : ℝ) • ω) 2, 0] := by
      change Φ_dent.toAmbient.homeo 1 (WithLp.toLp 2 ![v 0, v 1, 13 / 8, 0]) = _
      rw [hdent_flat (v 0) (v 1), hdent_v]
      ext i; fin_cases i <;> simp [ω, PiLp.add_apply, PiLp.smul_apply] <;> ring
    change Φ_exp.toAmbient.homeo 1 (Φ_dent.toAmbient.homeo 1 (ι2 v)) = P (σ v)
    rw [hdent_pt, hexp_sph ω hω 0 (by simp; positivity)]
    dsimp only [P]; rw [hparam]
    ext i; fin_cases i <;> simp [capRayMap, ω, s, PiLp.add_apply, PiLp.smul_apply] <;> ring
  have hcomp_fd : fderiv ℝ G u = (fderiv ℝ P (σ u)).comp (fderiv ℝ σ u) := by
    rw [hG_eq.fderiv_eq]
    exact fderiv_comp u (hP_cd.differentiable (by simp) (σ u))
      ((hσ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).differentiableAt (by simp))
  have hinj : Function.Injective (fderiv ℝ σ u) := fun a b hEq => by
    apply hG_inj
    rw [hcomp_fd]; change fderiv ℝ P (σ u) (fderiv ℝ σ u a) = fderiv ℝ P (σ u) (fderiv ℝ σ u b)
    rw [hEq]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Lift Any Compactly Supported `GlobalIsotopy M_mid` (Disjoint from Inactive Handles `H.hi.C k`)
to `GlobalIsotopy (UpperHalfPeeledSlice H S_active)` (`liftIsotopyToPeeledSlice`)**: -/
def liftIsotopyToPeeledSlice
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ)
    (G : GlobalIsotopy M_mid) (K_G : Set M_mid) (hKG_cpt : IsCompact K_G)
    (hKG_fix : ∀ t (m : M_mid), m ∉ K_G → G.homeo t m = m)
    (hKG_disj : Disjoint K_G (⋃ k ∈ S_activeᶜ, H.hi.C k)) :
    GlobalIsotopy (UpperHalfPeeledSlice H S_active) := by
  classical
  let X := UpperHalfPeeledSlice H S_active
  let U_bot : Set M_mid := (⋃ k ∈ S_activeᶜ, H.hi.C k)ᶜ
  have hUbot_open : IsOpen U_bot := by
    have hlf : LocallyFinite (fun k : κ => if k ∉ S_active then H.hi.C k else ∅) :=
      H.hi.locallyFinite_C.subset fun k => by split_ifs <;> [exact Subset.rfl; exact empty_subset _]
    have hcl : IsClosed (⋃ k ∈ S_activeᶜ, H.hi.C k) := by
      have heq : (⋃ k ∈ S_activeᶜ, H.hi.C k) = ⋃ k, if k ∉ S_active then H.hi.C k else ∅ := by
        ext m; simp
      rw [heq]
      exact hlf.isClosed_iUnion fun k => by split_ifs <;> [exact H.hi.isClosed_C k; exact isClosed_empty]
    exact hcl.isOpen_compl
  let V_X : Set X := {x : X | x.1 ∉ ⋃ k ∈ S_activeᶜ, H.hi.H3 k}
  have hVX_open : IsOpen V_X := by
    have hlf : LocallyFinite (fun k : κ => if k ∉ S_active then H.hi.H3 k else ∅) :=
      H.hi.locallyFinite_H3.subset fun k => by split_ifs <;> [exact Subset.rfl; exact empty_subset _]
    have hcl : IsClosed (⋃ k ∈ S_activeᶜ, H.hi.H3 k) := by
      have heq : (⋃ k ∈ S_activeᶜ, H.hi.H3 k) = ⋃ k, if k ∉ S_active then H.hi.H3 k else ∅ := by
        ext w; simp
      rw [heq]
      exact hlf.isClosed_iUnion fun k => by split_ifs <;> [exact H.hi.isClosed_H3 k; exact isClosed_empty]
    exact (hcl.preimage continuous_subtype_val).isOpen_compl
  have hKG_sub : K_G ⊆ U_bot := Set.disjoint_left.mp hKG_disj
  have hG_pres : ∀ t (m : M_mid), m ∈ U_bot → G.homeo t m ∈ U_bot := fun t m hm hbad => by
    have hnotK : G.homeo t m ∉ K_G := fun hk => hKG_sub hk hbad
    have hfix := hKG_fix t (G.homeo t m) hnotK
    exact hm (((G.homeo t).injective hfix.symm) ▸ hbad)
  have hGinv_pres : ∀ t (m : M_mid), m ∈ U_bot → (G.homeo t).symm m ∈ U_bot := fun t m hm hbad => by
    have hnotK : (G.homeo t).symm m ∉ K_G := fun hk => hKG_sub hk hbad
    have hfix := hKG_fix t ((G.homeo t).symm m) hnotK
    rw [(G.homeo t).apply_symm_apply] at hfix
    exact hm (hfix.symm ▸ hbad)
  have hbot_mem_X : ∀ m ∈ U_bot, H.hi.botEmb m ∈ UpperHalfPeeledSlice H S_active := fun m hm =>
    botEmb_mem_peeledSlice_of_not_inactive_C H S_active fun hmem => by
      rcases mem_iUnion.mp hmem with ⟨⟨k, hk⟩, q, _, hqEq⟩
      exact hm (mem_iUnion₂.mpr ⟨k, hk, hqEq ▸ (H.hi.attach3 k q).2⟩)
  have hbot_mem_VX : ∀ (m : M_mid) (hm : m ∈ U_bot), (⟨H.hi.botEmb m, hbot_mem_X m hm⟩ : X) ∈ V_X :=
    fun m hm hmem => by
      rcases mem_iUnion₂.mp hmem with ⟨k, hk, hH3⟩
      have hEq : H.hi.botEmb m = ((H.hi.h3Chart k).symm (H.hi.h3Chart k ⟨H.hi.botEmb m, hH3⟩)).1 :=
        (congrArg Subtype.val ((H.hi.h3Chart k).symm_apply_apply ⟨H.hi.botEmb m, hH3⟩)).symm
      obtain ⟨hA, hmEq⟩ := H.hi_inter_bot_H3 k m _ hEq
      exact hm (mem_iUnion₂.mpr ⟨k, hk, hmEq ▸ (H.hi.attach3 k _).2⟩)
  -- Build explicit homeomorphism `eUV : U_bot ≃ₜ V_X` via `botEmbPeeledDomHomeo H S_active`!
  let eBot := botEmbPeeledDomHomeo H S_active
  have hVX_dom : ∀ (x : X), x ∈ V_X →
      x ∈ (Subtype.val ⁻¹' ((fun m₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) ''
        ⋃ b : S_activeᶜ, H.hiBelt3 b.1 '' {q | q.1 ∉ ModelAttach3}))ᶜ := fun x hx hmem => by
    rcases hmem with ⟨m₁, hU, hmEq⟩
    rcases mem_iUnion.mp hU with ⟨⟨k, hk⟩, q, _, rfl⟩
    exact hx (mem_iUnion₂.mpr ⟨k, hk, hmEq ▸ (H.hiBelt3_collar k q ▸ ((H.hi.h3Chart k).symm ⟨q.1, q.2.1⟩).2)⟩)
  have hUbot_dom : ∀ m ∈ U_bot,
      m ∈ (⋃ b : S_activeᶜ, (fun q => (H.hi.attach3 b.1 q).1) '' {q | q.1 ∉ ModelBelt3})ᶜ :=
    fun m hm hmem => by
      rcases mem_iUnion.mp hmem with ⟨⟨k, hk⟩, q, _, hqEq⟩
      exact hm (mem_iUnion₂.mpr ⟨k, hk, hqEq ▸ (H.hi.attach3 k q).2⟩)
  have heBot_inv_Ubot : ∀ (x : X) (hx : x ∈ V_X), (eBot.symm ⟨x, hVX_dom x hx⟩).1 ∈ U_bot :=
    fun x hx hbad => by
      rcases mem_iUnion₂.mp hbad with ⟨k, hk, hCk⟩
      set m := (eBot.symm ⟨x, hVX_dom x hx⟩).1
      have hbm : H.hi.botEmb m = x.1 := by
        have h1 := eBot.apply_symm_apply ⟨x, hVX_dom x hx⟩
        exact congrArg (fun z => z.1.1) h1
      have hq := (H.hi.attach3 k).apply_symm_apply ⟨m, hCk⟩
      have hH3 : H.hi.botEmb m ∈ H.hi.H3 k := by
        have hEq : m = (H.hi.attach3 k ((H.hi.attach3 k).symm ⟨m, hCk⟩)).1 := (congrArg Subtype.val hq).symm
        rw [hEq, H.hi.botEmb_attach3]; exact ((H.hi.h3Chart k).symm _).2
      exact hx (mem_iUnion₂.mpr ⟨k, hk, hbm ▸ hH3⟩)
  let eUV : U_bot ≃ₜ V_X :=
    { toFun := fun m => ⟨⟨H.hi.botEmb m.1, hbot_mem_X m.1 m.2⟩, hbot_mem_VX m.1 m.2⟩
      invFun := fun x => ⟨(eBot.symm ⟨x.1, hVX_dom x.1 x.2⟩).1, heBot_inv_Ubot x.1 x.2⟩
      left_inv := fun m => by
        apply Subtype.ext
        have h1 : (⟨⟨H.hi.botEmb m.1, hbot_mem_X m.1 m.2⟩, hVX_dom _ (hbot_mem_VX m.1 m.2)⟩ :
            ((Subtype.val ⁻¹' ((fun m₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) ''
              ⋃ b : S_activeᶜ, H.hiBelt3 b.1 '' {q | q.1 ∉ ModelAttach3}))ᶜ : Set X)) =
            eBot ⟨m.1, hUbot_dom m.1 m.2⟩ := Subtype.ext (Subtype.ext rfl)
        rw [h1, eBot.symm_apply_apply]
      right_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext
        exact congrArg (fun z => z.1.1) (eBot.apply_symm_apply ⟨x.1, hVX_dom x.1 x.2⟩)
      continuous_toFun := ((H.hi.continuous_botEmb.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp (eBot.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  let K_X : Set X := {x : X | x.1 ∈ H.hi.botEmb '' K_G}
  have hKX_cl : IsClosed K_X :=
    (hKG_cpt.image H.hi.continuous_botEmb).isClosed.preimage continuous_subtype_val
  let fwd : unitInterval × X → X := fun p =>
    if hx : p.2 ∈ V_X then (eUV ⟨G.homeo p.1 (eUV.symm ⟨p.2, hx⟩).1, hG_pres p.1 _ (eUV.symm ⟨p.2, hx⟩).2⟩).1
    else p.2
  let bwd : unitInterval × X → X := fun p =>
    if hx : p.2 ∈ V_X then (eUV ⟨(G.homeo p.1).symm (eUV.symm ⟨p.2, hx⟩).1, hGinv_pres p.1 _ (eUV.symm ⟨p.2, hx⟩).2⟩).1
    else p.2
  have hfwd_out : ∀ t (x : X), x ∉ K_X → fwd (t, x) = x := fun t x hxK => by
    dsimp only [fwd]; split_ifs with hxV
    · have hm_notK : (eUV.symm ⟨x, hxV⟩).1 ∉ K_G := fun hmK => by
        have h1 : H.hi.botEmb (eUV.symm ⟨x, hxV⟩).1 = x.1 :=
          congrArg (fun z : V_X => z.1.1) (eUV.apply_symm_apply ⟨x, hxV⟩)
        exact hxK ⟨_, hmK, h1⟩
      have hfix := hKG_fix t _ hm_notK
      have heq : (⟨G.homeo t (eUV.symm ⟨x, hxV⟩).1, hG_pres t _ (eUV.symm ⟨x, hxV⟩).2⟩ : U_bot) =
          eUV.symm ⟨x, hxV⟩ := Subtype.ext hfix
      rw [heq, eUV.apply_symm_apply]
    · rfl
  have hbwd_out : ∀ t (x : X), x ∉ K_X → bwd (t, x) = x := fun t x hxK => by
    dsimp only [bwd]; split_ifs with hxV
    · have hm_notK : (eUV.symm ⟨x, hxV⟩).1 ∉ K_G := fun hmK => by
        have h1 : H.hi.botEmb (eUV.symm ⟨x, hxV⟩).1 = x.1 :=
          congrArg (fun z : V_X => z.1.1) (eUV.apply_symm_apply ⟨x, hxV⟩)
        exact hxK ⟨_, hmK, h1⟩
      have hfix : (G.homeo t).symm (eUV.symm ⟨x, hxV⟩).1 = (eUV.symm ⟨x, hxV⟩).1 := by
        apply (G.homeo t).injective; rw [(G.homeo t).apply_symm_apply]
        exact (hKG_fix t _ hm_notK).symm
      have heq : (⟨(G.homeo t).symm (eUV.symm ⟨x, hxV⟩).1, hGinv_pres t _ (eUV.symm ⟨x, hxV⟩).2⟩ : U_bot) =
          eUV.symm ⟨x, hxV⟩ := Subtype.ext hfix
      rw [heq, eUV.apply_symm_apply]
    · rfl
  have hfwd_cont : Continuous fwd := by
    rw [continuous_iff_continuousAt]; rintro ⟨t, x⟩
    by_cases hxV : x ∈ V_X
    · have hev : fwd =ᶠ[𝓝 (t, x)] fun p : unitInterval × X =>
          if hx : p.2 ∈ V_X then (eUV ⟨G.homeo p.1 (eUV.symm ⟨p.2, hx⟩).1, hG_pres p.1 _ (eUV.symm ⟨p.2, hx⟩).2⟩).1 else p.2 :=
        EventuallyEq.rfl
      -- Continuous on the open neighborhood `Set.univ ×ˢ V_X`!
      let fV : unitInterval × V_X → X := fun q =>
        (eUV ⟨G.homeo q.1 (eUV.symm q.2).1, hG_pres q.1 _ (eUV.symm q.2).2⟩).1
      have hfV_cont : Continuous fV :=
        continuous_subtype_val.comp (eUV.continuous.comp
          ((G.continuous_fwd.comp (continuous_fst.prodMk (continuous_subtype_val.comp
            (eUV.symm.continuous.comp continuous_snd)))).subtype_mk _))
      have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ V_X) := isOpen_univ.prod hVX_open
      have hca : ContinuousOn fwd ((Set.univ : Set unitInterval) ×ˢ V_X) := by
        rw [continuousOn_iff_continuous_restrict]
        have heq : ((Set.univ : Set unitInterval) ×ˢ V_X).restrict fwd =
            fV ∘ fun p : ↥((Set.univ : Set unitInterval) ×ˢ V_X) => (p.1.1, ⟨p.1.2, p.2.2⟩) := by
          ext ⟨⟨t', x'⟩, _, hx'⟩; dsimp only [Function.comp, Set.restrict_apply, fwd, fV]; rw [dite_eq_left hx']
        rw [heq]
        exact hfV_cont.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
      exact hca.continuousAt (hopen.mem_nhds ⟨trivial, hxV⟩)
    · have hxK : x ∉ K_X := fun ⟨m, hmK, hmEq⟩ =>
        hxV (by have : x = ⟨H.hi.botEmb m, hbot_mem_X m (hKG_sub hmK)⟩ := Subtype.ext hmEq.symm
                rw [this]; exact hbot_mem_VX m (hKG_sub hmK))
      have hev : fwd =ᶠ[𝓝 (t, x)] Prod.snd := by
        filter_upwards [(isOpen_univ.prod hKX_cl.isOpen_compl).mem_nhds ⟨trivial, hxK⟩] with p hp
        exact hfwd_out p.1 p.2 hp.2
      exact continuous_snd.continuousAt.congr_of_eventuallyEq hev
  have hbwd_cont : Continuous bwd := by
    rw [continuous_iff_continuousAt]; rintro ⟨t, x⟩
    by_cases hxV : x ∈ V_X
    · let fV : unitInterval × V_X → X := fun q =>
        (eUV ⟨(G.homeo q.1).symm (eUV.symm q.2).1, hGinv_pres q.1 _ (eUV.symm q.2).2⟩).1
      have hfV_cont : Continuous fV :=
        continuous_subtype_val.comp (eUV.continuous.comp
          ((G.continuous_bwd.comp (continuous_fst.prodMk (continuous_subtype_val.comp
            (eUV.symm.continuous.comp continuous_snd)))).subtype_mk _))
      have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ V_X) := isOpen_univ.prod hVX_open
      have hca : ContinuousOn bwd ((Set.univ : Set unitInterval) ×ˢ V_X) := by
        rw [continuousOn_iff_continuous_restrict]
        have heq : ((Set.univ : Set unitInterval) ×ˢ V_X).restrict bwd =
            fV ∘ fun p : ↥((Set.univ : Set unitInterval) ×ˢ V_X) => (p.1.1, ⟨p.1.2, p.2.2⟩) := by
          ext ⟨⟨t', x'⟩, _, hx'⟩; dsimp only [Function.comp, Set.restrict_apply, bwd, fV]; rw [dite_eq_left hx']
        rw [heq]
        exact hfV_cont.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
      exact hca.continuousAt (hopen.mem_nhds ⟨trivial, hxV⟩)
    · have hxK : x ∉ K_X := fun ⟨m, hmK, hmEq⟩ =>
        hxV (by have : x = ⟨H.hi.botEmb m, hbot_mem_X m (hKG_sub hmK)⟩ := Subtype.ext hmEq.symm
                rw [this]; exact hbot_mem_VX m (hKG_sub hmK))
      have hev : bwd =ᶠ[𝓝 (t, x)] Prod.snd := by
        filter_upwards [(isOpen_univ.prod hKX_cl.isOpen_compl).mem_nhds ⟨trivial, hxK⟩] with p hp
        exact hbwd_out p.1 p.2 hp.2
      exact continuous_snd.continuousAt.congr_of_eventuallyEq hev
  exact
    { fwd := fwd
      bwd := bwd
      continuous_fwd := hfwd_cont
      continuous_bwd := hbwd_cont
      left_inv := fun t x => by
        dsimp only [fwd, bwd]; split_ifs with hxV h1
        · have heq : (⟨(eUV ⟨G.homeo t (eUV.symm ⟨x, hxV⟩).1, _⟩).1, h1⟩ : V_X) =
              eUV ⟨G.homeo t (eUV.symm ⟨x, hxV⟩).1, hG_pres t _ (eUV.symm ⟨x, hxV⟩).2⟩ := Subtype.ext rfl
          rw [heq, eUV.symm_apply_apply]
          have h2 : (⟨(G.homeo t).symm (G.homeo t (eUV.symm ⟨x, hxV⟩).1),
              hGinv_pres t _ (hG_pres t _ (eUV.symm ⟨x, hxV⟩).2)⟩ : U_bot) = eUV.symm ⟨x, hxV⟩ :=
            Subtype.ext ((G.homeo t).symm_apply_apply _)
          rw [h2, eUV.apply_symm_apply]
        · exact False.elim (h1 (eUV ⟨G.homeo t (eUV.symm ⟨x, hxV⟩).1, hG_pres t _ (eUV.symm ⟨x, hxV⟩).2⟩).2)
        · exact False.elim (hxV h1)
        · rfl
      right_inv := fun t x => by
        dsimp only [fwd, bwd]; split_ifs with hxV h1
        · have heq : (⟨(eUV ⟨(G.homeo t).symm (eUV.symm ⟨x, hxV⟩).1, _⟩).1, h1⟩ : V_X) =
              eUV ⟨(G.homeo t).symm (eUV.symm ⟨x, hxV⟩).1, hGinv_pres t _ (eUV.symm ⟨x, hxV⟩).2⟩ := Subtype.ext rfl
          rw [heq, eUV.symm_apply_apply]
          have h2 : (⟨G.homeo t ((G.homeo t).symm (eUV.symm ⟨x, hxV⟩).1),
              hG_pres t _ (hGinv_pres t _ (eUV.symm ⟨x, hxV⟩).2)⟩ : U_bot) = eUV.symm ⟨x, hxV⟩ :=
            Subtype.ext ((G.homeo t).apply_symm_apply _)
          rw [h2, eUV.apply_symm_apply]
        · exact False.elim (h1 (eUV ⟨(G.homeo t).symm (eUV.symm ⟨x, hxV⟩).1, hGinv_pres t _ (eUV.symm ⟨x, hxV⟩).2⟩).2)
        · exact False.elim (hxV h1)
        · rfl
      at_zero := fun x => by
        dsimp only [fwd]; split_ifs with hxV
        · have h0 : (⟨G.homeo 0 (eUV.symm ⟨x, hxV⟩).1, hG_pres 0 _ (eUV.symm ⟨x, hxV⟩).2⟩ : U_bot) =
              eUV.symm ⟨x, hxV⟩ := Subtype.ext (G.at_zero _)
          rw [h0, eUV.apply_symm_apply]
        · rfl }

lemma liftIsotopyToPeeledSlice_apply_bot
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ)
    (G : GlobalIsotopy M_mid) (K_G : Set M_mid) (hKG_cpt : IsCompact K_G)
    (hKG_fix : ∀ t (m : M_mid), m ∉ K_G → G.homeo t m = m)
    (hKG_disj : Disjoint K_G (⋃ k ∈ S_activeᶜ, H.hi.C k))
    (t : unitInterval) (m : M_mid) (hmU : m ∉ ⋃ k ∈ S_activeᶜ, H.hi.C k)
    (hmX : H.hi.botEmb m ∈ UpperHalfPeeledSlice H S_active) :
    ((liftIsotopyToPeeledSlice H S_active G K_G hKG_cpt hKG_fix hKG_disj).homeo t ⟨H.hi.botEmb m, hmX⟩).1 =
      H.hi.botEmb (G.homeo t m) := by
  classical
  have hnotH3 : H.hi.botEmb m ∉ ⋃ k ∈ S_activeᶜ, H.hi.H3 k := fun hmem => by
    rcases mem_iUnion₂.mp hmem with ⟨k, hk, hH3⟩
    have hEq : H.hi.botEmb m = ((H.hi.h3Chart k).symm (H.hi.h3Chart k ⟨H.hi.botEmb m, hH3⟩)).1 :=
      (congrArg Subtype.val ((H.hi.h3Chart k).symm_apply_apply ⟨H.hi.botEmb m, hH3⟩)).symm
    obtain ⟨_, hmEq⟩ := H.hi_inter_bot_H3 k m _ hEq
    exact hmU (mem_iUnion₂.mpr ⟨k, hk, hmEq ▸ (H.hi.attach3 k _).2⟩)
  unfold liftIsotopyToPeeledSlice GlobalIsotopy.homeo
  dsimp only
  rw [dite_eq_left hnotH3]
  have hsym : ((botEmbPeeledDomHomeo H S_active).symm ⟨⟨H.hi.botEmb m, hmX⟩, by
      intro hmem; rcases hmem with ⟨m₁, hU, hmEq⟩
      rcases mem_iUnion.mp hU with ⟨⟨k, hk⟩, q, _, rfl⟩
      exact hnotH3 (mem_iUnion₂.mpr ⟨k, hk, hmEq ▸ (H.hiBelt3_collar k q ▸ ((H.hi.h3Chart k).symm ⟨q.1, q.2.1⟩).2)⟩)⟩).1 = m := by
    have h1 : (⟨⟨H.hi.botEmb m, hmX⟩, _⟩ :
        ((Subtype.val ⁻¹' ((fun m₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) ''
          ⋃ b : S_activeᶜ, H.hiBelt3 b.1 '' {q | q.1 ∉ ModelAttach3}))ᶜ : Set (UpperHalfPeeledSlice H S_active))) =
        botEmbPeeledDomHomeo H S_active ⟨m, fun hmem => by
          rcases mem_iUnion.mp hmem with ⟨⟨k, hk⟩, q, _, hqEq⟩
          exact hmU (mem_iUnion₂.mpr ⟨k, hk, hqEq ▸ (H.hi.attach3 k q).2⟩)⟩ := Subtype.ext (Subtype.ext rfl)
    rw [h1, (botEmbPeeledDomHomeo H S_active).symm_apply_apply]
  change H.hi.botEmb (G.homeo t _) = H.hi.botEmb (G.homeo t m)
  rw [hsym]

lemma liftIsotopyToPeeledSlice_apply_outside
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ)
    (G : GlobalIsotopy M_mid) (K_G : Set M_mid) (hKG_cpt : IsCompact K_G)
    (hKG_fix : ∀ t (m : M_mid), m ∉ K_G → G.homeo t m = m)
    (hKG_disj : Disjoint K_G (⋃ k ∈ S_activeᶜ, H.hi.C k))
    (t : unitInterval) (x : UpperHalfPeeledSlice H S_active) (hx : x.1 ∉ H.hi.botEmb '' K_G) :
    (liftIsotopyToPeeledSlice H S_active G K_G hKG_cpt hKG_fix hKG_disj).homeo t x = x := by
  classical
  unfold liftIsotopyToPeeledSlice GlobalIsotopy.homeo
  dsimp only; split_ifs with hV
  · set m := ((botEmbPeeledDomHomeo H S_active).symm ⟨x, _⟩).1
    have hbm : H.hi.botEmb m = x.1 :=
      congrArg (fun z => z.1.1) ((botEmbPeeledDomHomeo H S_active).apply_symm_apply ⟨x, _⟩)
    have hm_notK : m ∉ K_G := fun hmK => hx ⟨m, hmK, hbm⟩
    apply Subtype.ext; change H.hi.botEmb (G.homeo t m) = x.1
    rw [hKG_fix t m hm_notK, hbm]
  · rfl

/-- **Pushforward of a Regular `AnnularCInfFramedSphere` by a Local `C^∞` Diffeomorphism `F` on Open `W`**:
Given `A` with `A.framing '' (S² × closedBall 0 (2 * ρ)) ⊆ W` (`0 < ρ ≤ 1/2`) and `F : M → M` that is
`ContMDiffOn ∞`, injective, and a local diffeomorphism on open `W`, builds a new regular
`AnnularCInfFramedSphere M ∅` whose framing is `(θ, v) ↦ F (A.framing (θ, ρ • v))`! -/
def pushForwardAnnularSphere4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (A : AnnularCInfFramedSphere M ∅) (hA_inj : Function.Injective A.framing)
    (hA_reg : A.IsRegular)
    {W : Set M} (hW_open : IsOpen W) (F : M → M)
    (hF_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hF_inj : Set.InjOn F W)
    (hF_imm : ∀ p ∈ W,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F p) ∘ F ∘ (chartAt Euc4 p).symm) (chartAt Euc4 p p)))
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : 2 * ρ ≤ 1)
    (hA_W : ∀ (θ : SphereS2) (v : Euc 2), ‖v‖ ≤ 2 * ρ →
      A.framing (θ, ⟨v, mem_closedBall_zero_iff.mpr (by linarith)⟩) ∈ W) :
    { A' : AnnularCInfFramedSphere M ∅ //
      (∀ (θ : SphereS2) (v : ClosedD2),
        A'.framing (θ, v) = F (A.framing (θ, ⟨ρ • v.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
          nlinarith [mem_closedBall_zero_iff.mp v.2])⟩))) ∧
      Function.Injective A'.framing ∧
      A'.IsRegular } := by
  -- Smooth radial clamp `clampV v := (ρ * (1 - bumpSmooth ((‖v‖² - 1) / 3))) • v`:
  -- equals `ρ • v` on `‖v‖ ≤ 1` and ALWAYS has `‖clampV v‖ ≤ 2 * ρ`!
  let χV : Euc 2 → ℝ := fun v => 1 - bumpSmooth ((‖v‖ ^ 2 - 1) / 3)
  have hχV_cd : ContDiff ℝ ∞ χV :=
    contDiff_const.sub (contDiff_bumpSmooth.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const 3))
  let clampV : Euc 2 → Euc 2 := fun v => (ρ * χV v) • v
  have hclampV_cd : ContDiff ℝ ∞ clampV :=
    (contDiff_const.mul hχV_cd).smul contDiff_id
  have hclampV_le : ∀ v : Euc 2, ‖clampV v‖ ≤ 2 * ρ := fun v => by
    dsimp only [clampV, χV]
    by_cases hv : ‖v‖ ≤ 2
    · have h0 := bumpSmooth_nonneg ((‖v‖ ^ 2 - 1) / 3)
      have h1 := bumpSmooth_le_one ((‖v‖ ^ 2 - 1) / 3)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ_pos.le (by linarith))]
      nlinarith [norm_nonneg v]
    · push Not at hv
      have hge1 : 1 ≤ (‖v‖ ^ 2 - 1) / 3 := by nlinarith
      rw [bumpSmooth_eq_one hge1, sub_self, mul_zero, zero_smul, norm_zero]; positivity
  have hclampV_eq : ∀ v : Euc 2, ‖v‖ ≤ 1 → clampV v = ρ • v := fun v hv => by
    dsimp only [clampV, χV]
    have hle0 : (‖v‖ ^ 2 - 1) / 3 ≤ 0 := by nlinarith [norm_nonneg v]
    rw [bumpSmooth_eq_zero hle0, sub_zero, mul_one]
  let extM : Euc 3 × Euc 2 → M := fun p => F (A.extMap (‖p.1‖⁻¹ • p.1, clampV p.2))
  have hext_in_W : ∀ p ∈ annularSphereDomain, A.extMap (‖p.1‖⁻¹ • p.1, clampV p.2) ∈ W := fun p hp => by
    have hp1 : 0 < ‖p.1‖ := norm_pos_iff.mpr hp.1
    let θ : SphereS2 := ⟨‖p.1‖⁻¹ • p.1, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hp1, inv_mul_cancel₀ hp1.ne']⟩
    let v : ClosedD2 := ⟨clampV p.2, mem_closedBall_zero_iff.mpr (by linarith [hclampV_le p.2])⟩
    have h1 : A.extMap (‖p.1‖⁻¹ • p.1, clampV p.2) = A.framing (θ, v) := A.extMap_eq θ v
    rw [h1]; exact hA_W θ (clampV p.2) (hclampV_le p.2)
  have hext_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM annularSphereDomain := by
    intro p hp
    have hp1 : 0 < ‖p.1‖ := norm_pos_iff.mpr hp.1
    have hθ_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => ‖q.1‖⁻¹ • q.1) p :=
      ((contDiffAt_inv (𝕜 := ℝ) hp1.ne').comp p ((contDiffAt_norm ℝ hp.1).comp p contDiffAt_fst)).smul contDiffAt_fst
    have hv_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => clampV q.2) p :=
      hclampV_cd.contDiffAt.comp p contDiffAt_snd
    have hdom : (‖p.1‖⁻¹ • p.1, clampV p.2) ∈ annularSphereDomain := by
      refine ⟨?_, trivial⟩
      intro h0
      have h1 : ‖‖p.1‖⁻¹ • p.1‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp1, inv_mul_cancel₀ hp1.ne']
      rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have hA_at : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
        (fun q : Euc 3 × Euc 2 => A.extMap (‖q.1‖⁻¹ • q.1, clampV q.2)) p :=
      (A.contMDiffOn_extMap.contMDiffAt (isOpen_annularSphereDomain.mem_nhds hdom)).comp p
        (hθ_cd.prodMk hv_cd).contMDiffAt
    exact ((hF_sm.contMDiffAt (hW_open.mem_nhds (hext_in_W p hp))).comp p hA_at).contMDiffWithinAt
  let frFun : SphereS2 × ClosedD2 → M := fun p =>
    F (A.framing (p.1, ⟨ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩))
  have hfr_cont : Continuous frFun := by
    refine hF_sm.continuousOn.comp_continuous ?_ fun p => ?_
    · exact A.framing.continuous.comp (continuous_fst.prodMk
        ((continuous_const.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _))
    · exact hA_W p.1 (ρ • p.2.1) (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2])
  have hfr_inj : Function.Injective frFun := fun p₁ p₂ hEq => by
    have h1 := hF_inj
      (hA_W p₁.1 (ρ • p₁.2.1) (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]; nlinarith [mem_closedBall_zero_iff.mp p₁.2.2]))
      (hA_W p₂.1 (ρ • p₂.2.1) (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]; nlinarith [mem_closedBall_zero_iff.mp p₂.2.2]))
      hEq
    have h2 := hA_inj h1
    have hv : ρ • p₁.2.1 = ρ • p₂.2.1 := congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h2
    exact Prod.ext (congrArg Prod.fst h2) (Subtype.ext (smul_right_injective (Euc 2) hρ_pos.ne' hv))
  let A' : AnnularCInfFramedSphere M ∅ :=
    { framing := ⟨frFun, hfr_cont⟩
      disjoint_K := Set.disjoint_empty _
      extMap := extM
      contMDiffOn_extMap := hext_sm
      extMap_eq := fun θ v => by
        dsimp only [extM, frFun]
        have hθ1 : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
        rw [hθ1, inv_one, one_smul, hclampV_eq v.1 (mem_closedBall_zero_iff.mp v.2)]
        exact congrArg F (A.extMap_eq θ _) }
  have hA'_reg : A'.IsRegular := fun θ => by
    let p₀ : M := A.core θ
    have hp₀_W : p₀ ∈ W := hA_W θ 0 (by rw [norm_zero]; positivity)
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))
    let sc : Euc4 →L[ℝ] Euc4 :=
      euc4ProdCLEStep2.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).prod
          (ρ • ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))) |>.comp euc4ProdCLEStep2.toContinuousLinearMap
    have hsc_bij : Function.Bijective sc := by
      have hinj : Function.Injective sc := fun a b hEq => by
        have h1 := euc4ProdCLEStep2.symm.injective hEq
        have hfst : (euc4ToEuc2Prod a).1 = (euc4ToEuc2Prod b).1 := congrArg Prod.fst h1
        have hsnd : ρ • (euc4ToEuc2Prod a).2 = ρ • (euc4ToEuc2Prod b).2 := congrArg Prod.snd h1
        exact euc4ProdCLEStep2.injective (Prod.ext hfst (smul_right_injective (Euc 2) hρ_pos.ne' hsnd))
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let Φ_A : Euc4 → M := annularLocalFramedMap4D A θ
    let Φ_A' : Euc4 → M := annularLocalFramedMap4D A' θ
    have hΦA_pt : Φ_A z₀ = p₀ := by
      change A.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod z₀).1, (euc4ToEuc2Prod z₀).2) = A.core θ
      simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_coord, A.extMap_eq]
    have hΦA'_eq : (chartAt Euc4 (A'.core θ) ∘ Φ_A') =ᶠ[𝓝 z₀]
        (chartAt Euc4 (F p₀) ∘ F ∘ (chartAt Euc4 p₀).symm) ∘ (chartAt Euc4 p₀ ∘ Φ_A) ∘ sc := by
      have hsc_z0 : sc z₀ = z₀ := by
        dsimp only [sc, z₀]; simp [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ProdCLEStep2]
      have hsrc : ∀ᶠ z in 𝓝 z₀, Φ_A (sc z) ∈ (chartAt Euc4 p₀).source :=
        (((contMDiffAt_annularLocalFramedMap4D A θ).continuousAt.comp sc.continuous.continuousAt).eventually
          (by rw [hsc_z0, hΦA_pt]; exact (chartAt Euc4 p₀).open_source.mem_nhds (mem_chart_source Euc4 p₀)))
      have hsmall : ∀ᶠ z in 𝓝 z₀, ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
        have hcont : Continuous (fun z : Euc4 => ‖(euc4ToEuc2Prod z).2‖) :=
          (continuous_snd.comp euc4ProdCLEStep2.continuous).norm
        filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds (by
          change ‖(euc4ToEuc2Prod z₀).2‖ < 1; simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4])] with z hz
        exact hz.le
      filter_upwards [hsrc, hsmall] with z hz_src hz_sm
      have hcore_eq : A'.core θ = F p₀ := by
        change F (A.framing (θ, ⟨ρ • 0, _⟩)) = F (A.framing (θ, 0))
        congr 2; exact Prod.ext rfl (Subtype.ext (by simp))
      have hnorm_p : ‖sphereLocalParam4D θ (euc4ToEuc2Prod z).1‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere θ _)
      have hsc_eq : sc z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2) := rfl
      change chartAt Euc4 (A'.core θ) (F (A.extMap (‖sphereLocalParam4D θ (euc4ToEuc2Prod z).1‖⁻¹ •
        sphereLocalParam4D θ (euc4ToEuc2Prod z).1, clampV (euc4ToEuc2Prod z).2))) = _
      rw [hcore_eq, hnorm_p, inv_one, one_smul, hclampV_eq _ hz_sm]
      change chartAt Euc4 (F p₀) (F (Φ_A (sc z))) =
        chartAt Euc4 (F p₀) (F ((chartAt Euc4 p₀).symm (chartAt Euc4 p₀ (Φ_A (sc z)))))
      rw [(chartAt Euc4 p₀).left_inv hz_src]
    have hsc_z0 : sc z₀ = z₀ := by
      dsimp only [sc, z₀]; simp [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ProdCLEStep2]
    have hFch_diff : DifferentiableAt ℝ (chartAt Euc4 (F p₀) ∘ F ∘ (chartAt Euc4 p₀).symm) (chartAt Euc4 p₀ p₀) := by
      have hch1 := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p₀
      have hch2 := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F p₀)
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 p₀).symm (chartAt Euc4 p₀ p₀) :=
        (contMDiffOn_symm_of_mem_maximalAtlas hch1).contMDiffAt
          ((chartAt Euc4 p₀).open_target.mem_nhds ((chartAt Euc4 p₀).map_source (mem_chart_source Euc4 p₀)))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F p₀ :=
        hF_sm.contMDiffAt (hW_open.mem_nhds hp₀_W)
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F p₀)) (F p₀) :=
        (contMDiffOn_of_mem_maximalAtlas hch2).contMDiffAt
          ((chartAt Euc4 (F p₀)).open_source.mem_nhds (mem_chart_source Euc4 (F p₀)))
      have hcomp := h3.comp (chartAt Euc4 p₀ p₀) ((by rwa [(chartAt Euc4 p₀).left_inv (mem_chart_source Euc4 p₀)] :
        ContMDiffAt _ _ ∞ F ((chartAt Euc4 p₀).symm (chartAt Euc4 p₀ p₀))).comp _ h1)
      exact (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt (by simp)
    have hΦA_diff : DifferentiableAt ℝ (chartAt Euc4 p₀ ∘ Φ_A) z₀ :=
      (contDiffAt_chart_annularLocalFramedMap4D A θ).differentiableAt (by simp)
    have hfd : fderiv ℝ (chartAt Euc4 (A'.core θ) ∘ Φ_A') z₀ =
        (fderiv ℝ (chartAt Euc4 (F p₀) ∘ F ∘ (chartAt Euc4 p₀).symm) (chartAt Euc4 p₀ p₀)).comp
          ((fderiv ℝ (chartAt Euc4 p₀ ∘ Φ_A) z₀).comp sc) := by
      rw [hΦA'_eq.fderiv_eq]
      have h1 := fderiv_comp z₀ (by rw [hsc_z0, hΦA_pt]; exact hFch_diff)
        (by rw [hsc_z0]; exact hΦA_diff.comp z₀ sc.differentiableAt)
      have h2 := fderiv_comp z₀ (by rw [hsc_z0]; exact hΦA_diff) sc.differentiableAt
      rw [hsc_z0, hΦA_pt, sc.fderiv] at h1 h2
      rw [h1, h2]
    rw [hfd]
    exact (hF_imm p₀ hp₀_W).comp ((hA_reg θ).comp hsc_bij)
  exact ⟨A', fun _ _ => rfl, hfr_inj, hA'_reg⟩

/-- `SphereS2` is infinite, so any finite subset `F ⊆ SphereS2` misses some point `θ ∈ SphereS2`. -/
lemma exists_sphereS2_not_mem_finite {F : Set SphereS2} (hF : F.Finite) :
    ∃ θ : SphereS2, θ ∉ F := by
  let g : ℝ → SphereS2 := fun t => ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t, 0], by
    change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![Real.cos t, Real.sin t, 0] : Euc 3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos t, Real.sin t, 0] : Euc 3)]⟩
  have hinj : Set.InjOn g (Set.Icc 0 1) := fun t₁ ht₁ t₂ ht₂ hEq => by
    have hcos : Real.cos t₁ = Real.cos t₂ := congrArg (fun z : SphereS2 => z.1 0) hEq
    exact Real.injOn_cos ⟨ht₁.1, ht₁.2.trans (by linarith [Real.two_le_pi])⟩
      ⟨ht₂.1, ht₂.2.trans (by linarith [Real.two_le_pi])⟩ hcos
  have hinf : (g '' Set.Icc (0 : ℝ) 1).Infinite :=
    (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)).image hinj
  obtain ⟨θ, _, hθF⟩ := hinf.exists_notMem_finite hF
  exact ⟨θ, hθF⟩

/-- Smooth image of an `AnnularCInfFramedSphere.core` under a `ManifoldSmoothIsotopy4D` has `IsSmooth2DTrace`. -/
lemma isSmooth2DTrace_manifoldIsotopy_annularCore
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (Ψ : ManifoldSmoothIsotopy4D M) (G : AnnularCInfFramedSphere M ∅) :
    IsSmooth2DTrace (Ψ.toGlobal.homeo 1 '' Set.range G.core) := by
  let Fp : Euc 2 → M := fun u => Ψ.toGlobal.homeo 1 (G.extMap (sphereS2HemispherePlus u, 0))
  let Fm : Euc 2 → M := fun u => Ψ.toGlobal.homeo 1 (G.extMap (sphereS2HemisphereMinus u, 0))
  have hFp : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ Fp :=
    Ψ.contMDiff_one.comp (G.contMDiffOn_extMap.comp_contMDiff
      (contDiff_sphereS2HemispherePlus.prodMk contDiff_const).contMDiff fun u =>
        mem_annularSphereDomain_of_sphere ⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩ 0)
  have hFm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ Fm :=
    Ψ.contMDiff_one.comp (G.contMDiffOn_extMap.comp_contMDiff
      (contDiff_sphereS2HemisphereMinus.prodMk contDiff_const).contMDiff fun u =>
        mem_annularSphereDomain_of_sphere ⟨sphereS2HemisphereMinus u, sphereS2HemisphereMinus_mem_sphere u⟩ 0)
  have hsub : Ψ.toGlobal.homeo 1 '' Set.range G.core ⊆
      Fp '' Metric.closedBall (0 : Euc 2) 1 ∪ Fm '' Metric.closedBall (0 : Euc 2) 1 := by
    rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩
    rcases sphereS2_subset_hemisphere_cover θ with ⟨u, hu, hux⟩ | ⟨u, hu, hux⟩
    · left; refine ⟨u, hu, ?_⟩
      change Ψ.toGlobal.homeo 1 (G.extMap (sphereS2HemispherePlus u, 0)) = Ψ.toGlobal.homeo 1 (G.framing (θ, 0))
      rw [hux, G.extMap_eq θ 0]
    · right; refine ⟨u, hu, ?_⟩
      change Ψ.toGlobal.homeo 1 (G.extMap (sphereS2HemisphereMinus u, 0)) = Ψ.toGlobal.homeo 1 (G.framing (θ, 0))
      rw [hux, G.extMap_eq θ 0]
  exact isSmooth2DTrace_mono hsub
    ((isSmooth2DTrace_of_contMDiff_euc2 hFp _).union (isSmooth2DTrace_of_contMDiff_euc2 hFm _))

/-- Helper: simple 1-coordinate smooth push of `c` to `c + d • e_dir` supported inside a compact box
`{(∑_{i≠dir} (x i - c i)²) ≤ R_tr², a_lo ≤ x dir ≤ a_hi}` inside `U`! -/
lemma exists_smoothBoxPush4D {U : Set Euc4} (c : Euc4) (dir : Fin 4)
    {d a_lo a_min a_max a_hi R_tr : ℝ}
    (hlo : a_lo < a_min) (hmid : a_min ≤ a_max) (hhi : a_max < a_hi) (hR : 0 < R_tr)
    (hc_lo : a_min ≤ c dir) (hc_hi : c dir ≤ a_max)
    (hd_lo : a_min ≤ c dir + d) (hd_hi : c dir + d ≤ a_max)
    (hBox : {x : Euc4 | (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ≤ R_tr ^ 2 ∧
      a_lo ≤ x dir ∧ x dir ≤ a_hi} ⊆ U) :
    ∃ Φ : SmoothAmbientIsotopy4D U,
      (∀ t (x : Euc4),
        (R_tr ^ 2 < (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ∨
          x dir < a_lo ∨ a_hi < x dir) → Φ.toAmbient.homeo t x = x) ∧
      (∀ (x : Euc4),
        (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ≤ (R_tr / 4) ^ 2 →
        x dir = c dir →
        Φ.toAmbient.homeo 1 x = x + d • EuclideanSpace.single dir 1) ∧
      (∀ (x : Euc4), x dir = c dir →
        min (c dir) (c dir + d) ≤ (Φ.toAmbient.homeo 1 x) dir ∧
        (Φ.toAmbient.homeo 1 x) dir ≤ max (c dir) (c dir + d) ∧
        ∀ i : Fin 4, i ≠ dir → (Φ.toAmbient.homeo 1 x) i = x i) := by
  let c₀ : Euc4 := WithLp.toLp 2 (fun i : Fin 4 => if i = dir then 0 else c i)
  let U₀ : Set Euc4 := (fun y => y + c₀) ⁻¹' U
  let H₀ : Euc4 → ℝ := fun y =>
    let r2 := ∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2
    d * (1 - bumpSmooth ((r2 - (R_tr / 4) ^ 2) / ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2)))
  have hden : 0 < (R_tr / 2) ^ 2 - (R_tr / 4) ^ 2 := by nlinarith
  have hH₀_cd : ContDiff ℝ ∞ H₀ := by
    have hr2 : ContDiff ℝ ∞ (fun y : Euc4 => ∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) :=
      contDiff_finset_sum fun i _ => by split_ifs; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2
    exact contDiff_const.mul (contDiff_const.sub (contDiff_bumpSmooth.comp ((hr2.sub contDiff_const).div_const _)))
  have hH₀_indep : ∀ (y : Euc4) (s : ℝ), H₀ (y + s • EuclideanSpace.single dir 1) = H₀ y := fun y s => by
    dsimp only [H₀]; congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, hi]
  have hH₀_supp : ∀ y : Euc4, R_tr ^ 2 ≤ (∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) → H₀ y = 0 := fun y hy => by
    dsimp only [H₀]
    have hge1 : 1 ≤ ((∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) - (R_tr / 4) ^ 2) /
        ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2) := (one_le_div hden).mpr (by nlinarith)
    rw [bumpSmooth_eq_one hge1, sub_self, mul_zero]
  have hBox₀ : {y : Euc4 | (∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) ≤ R_tr ^ 2 ∧
      a_lo ≤ y dir ∧ y dir ≤ a_hi} ⊆ U₀ := fun y hy => by
    apply hBox
    refine ⟨?_, ?_, ?_⟩
    · have heq : (∑ i : Fin 4, if i = dir then (0 : ℝ) else ((y + c₀) i - c i) ^ 2) =
          ∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by
          split_ifs with hi
          · rfl
          · simp [c₀, hi, PiLp.add_apply]
      rw [heq]; exact hy.1
    · have : (y + c₀) dir = y dir := by simp [c₀, PiLp.add_apply]
      rw [this]; exact hy.2.1
    · have : (y + c₀) dir = y dir := by simp [c₀, PiLp.add_apply]
      rw [this]; exact hy.2.2
  obtain ⟨Φ₀, hΦ₀_push, hΦ₀_fix, hΦ₀_other, hΦ₀_bd⟩ := smoothCoordPush4D dir a_lo a_min a_max a_hi hlo hmid hhi R_tr hR
    hBox₀ H₀ hH₀_cd hH₀_indep hH₀_supp
  let Φ : SmoothAmbientIsotopy4D U := Φ₀.translate c₀ (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  have hsub_tr : ∀ x : Euc4, (∑ i : Fin 4, if i = dir then (0 : ℝ) else ((x - c₀) i) ^ 2) =
      ∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2 := fun x =>
    Finset.sum_congr rfl fun i _ => by split_ifs with hi; rfl; simp [c₀, hi, PiLp.sub_apply]
  have hsub_dir : ∀ x : Euc4, (x - c₀) dir = x dir := fun x => by simp [c₀, PiLp.sub_apply]
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro t x hx
    change Φ₀.toAmbient.homeo t (x - c₀) + c₀ = x
    rw [hΦ₀_fix t (x - c₀) (by rw [hsub_tr, hsub_dir]; exact hx), sub_add_cancel]
  · intro x htr hxdir
    have hH : H₀ (x - c₀) = d := by
      dsimp only [H₀]; rw [hsub_tr]
      have hle0 : ((∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) - (R_tr / 4) ^ 2) /
          ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
      rw [bumpSmooth_eq_zero hle0, sub_zero, mul_one]
    have h1 := hΦ₀_push (x - c₀) (fun s hs => by
      rw [hsub_dir, hxdir, hH]
      constructor <;> nlinarith [hs.1, hs.2, hc_lo, hc_hi, hd_lo, hd_hi])
    change Φ₀.toAmbient.homeo 1 (x - c₀) + c₀ = x + d • EuclideanSpace.single dir 1
    rw [h1, hH]; abel
  · intro x hxdir
    have hH_bd : min 0 d ≤ H₀ (x - c₀) ∧ H₀ (x - c₀) ≤ max 0 d := by
      dsimp only [H₀]
      have h0 := bumpSmooth_nonneg (((∑ i : Fin 4, if i = dir then (0 : ℝ) else ((x - c₀) i) ^ 2) - (R_tr / 4) ^ 2) /
        ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2))
      have h1 := bumpSmooth_le_one (((∑ i : Fin 4, if i = dir then (0 : ℝ) else ((x - c₀) i) ^ 2) - (R_tr / 4) ^ 2) /
        ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2))
      by_cases hd0 : 0 ≤ d
      · rw [min_eq_left hd0, max_eq_right hd0]; constructor <;> nlinarith
      · push Not at hd0; rw [min_eq_right hd0.le, max_eq_left hd0.le]; constructor <;> nlinarith
    have h1 := hΦ₀_push (x - c₀) (fun s hs => by
      rw [hsub_dir, hxdir]
      constructor
      · have hle : min (c dir) (c dir + d) ≤ c dir + s * H₀ (x - c₀) := by
          by_cases hd0 : 0 ≤ d
          · rw [min_eq_left (by linarith)]; rw [min_eq_left hd0] at hH_bd; nlinarith [hs.1, hH_bd.1]
          · push Not at hd0; rw [min_eq_right (by linarith)]; rw [min_eq_right hd0.le, max_eq_left hd0.le] at hH_bd
            nlinarith [hs.1, hs.2, hH_bd.1, hH_bd.2]
        exact (le_min hc_lo hd_lo).trans hle
      · have hge : c dir + s * H₀ (x - c₀) ≤ max (c dir) (c dir + d) := by
          by_cases hd0 : 0 ≤ d
          · rw [max_eq_right (by linarith)]; rw [min_eq_left hd0, max_eq_right hd0] at hH_bd
            nlinarith [hs.1, hs.2, hH_bd.1, hH_bd.2]
          · push Not at hd0; rw [max_eq_left (by linarith)]; rw [max_eq_left hd0.le] at hH_bd; nlinarith [hs.1, hH_bd.2]
        exact hge.trans (max_le hc_hi hd_hi))
    have hΦ1 : Φ.toAmbient.homeo 1 x = x + H₀ (x - c₀) • EuclideanSpace.single dir 1 := by
      change Φ₀.toAmbient.homeo 1 (x - c₀) + c₀ = _; rw [h1]; abel
    rw [hΦ1]
    refine ⟨?_, ?_, fun i hi => by simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, hi]⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, ↓reduceIte, smul_eq_mul, mul_one, hxdir]
      by_cases hd0 : 0 ≤ d
      · rw [min_eq_left (by linarith)]; rw [min_eq_left hd0] at hH_bd; linarith
      · push Not at hd0; rw [min_eq_right (by linarith)]; rw [min_eq_right hd0.le] at hH_bd; linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, ↓reduceIte, smul_eq_mul, mul_one, hxdir]
      by_cases hd0 : 0 ≤ d
      · rw [max_eq_right (by linarith)]; rw [max_eq_right hd0] at hH_bd; linarith
      · push Not at hd0; rw [max_eq_left (by linarith)]; rw [max_eq_left hd0.le] at hH_bd; linarith

/-- Helper: 1-coordinate smooth slab push translating EVERY `x` with transverse distance `≤ R_tr / 4`
and `x dir, x dir + d ∈ [a_min, a_max]` by `d • e_dir`, while giving global coordinate bounds for ALL `x`! -/
lemma exists_smoothSlabPush4D {U : Set Euc4} (c : Euc4) (dir : Fin 4)
    {d a_lo a_min a_max a_hi R_tr : ℝ}
    (hlo : a_lo < a_min) (hmid : a_min ≤ a_max) (hhi : a_max < a_hi) (hR : 0 < R_tr)
    (hBox : {x : Euc4 | (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ≤ R_tr ^ 2 ∧
      a_lo ≤ x dir ∧ x dir ≤ a_hi} ⊆ U) :
    ∃ Φ : SmoothAmbientIsotopy4D U,
      (∀ t (x : Euc4),
        (R_tr ^ 2 < (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ∨
          x dir < a_lo ∨ a_hi < x dir) → Φ.toAmbient.homeo t x = x) ∧
      (∀ (x : Euc4),
        (∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) ≤ (R_tr / 4) ^ 2 →
        a_min ≤ x dir → x dir ≤ a_max → a_min ≤ x dir + d → x dir + d ≤ a_max →
        Φ.toAmbient.homeo 1 x = x + d • EuclideanSpace.single dir 1) ∧
      (∀ (x : Euc4),
        x dir + min 0 d ≤ (Φ.toAmbient.homeo 1 x) dir ∧
        (Φ.toAmbient.homeo 1 x) dir ≤ x dir + max 0 d ∧
        ∀ i : Fin 4, i ≠ dir → (Φ.toAmbient.homeo 1 x) i = x i) := by
  let c₀ : Euc4 := WithLp.toLp 2 (fun i : Fin 4 => if i = dir then 0 else c i)
  let U₀ : Set Euc4 := (fun y => y + c₀) ⁻¹' U
  let H₀ : Euc4 → ℝ := fun y =>
    let r2 := ∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2
    d * (1 - bumpSmooth ((r2 - (R_tr / 4) ^ 2) / ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2)))
  have hden : 0 < (R_tr / 2) ^ 2 - (R_tr / 4) ^ 2 := by nlinarith
  have hH₀_cd : ContDiff ℝ ∞ H₀ := by
    have hr2 : ContDiff ℝ ∞ (fun y : Euc4 => ∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) :=
      contDiff_finset_sum fun i _ => by split_ifs; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2
    exact contDiff_const.mul (contDiff_const.sub (contDiff_bumpSmooth.comp ((hr2.sub contDiff_const).div_const _)))
  have hH₀_indep : ∀ (y : Euc4) (s : ℝ), H₀ (y + s • EuclideanSpace.single dir 1) = H₀ y := fun y s => by
    dsimp only [H₀]; congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi; rfl; simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, hi]
  have hH₀_supp : ∀ y : Euc4, R_tr ^ 2 ≤ (∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) → H₀ y = 0 := fun y hy => by
    dsimp only [H₀]
    have hge1 : 1 ≤ ((∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) - (R_tr / 4) ^ 2) /
        ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2) := (one_le_div hden).mpr (by nlinarith)
    rw [bumpSmooth_eq_one hge1, sub_self, mul_zero]
  have hBox₀ : {y : Euc4 | (∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2) ≤ R_tr ^ 2 ∧
      a_lo ≤ y dir ∧ y dir ≤ a_hi} ⊆ U₀ := fun y hy => by
    apply hBox
    refine ⟨?_, by simp [c₀, PiLp.add_apply]; exact hy.2.1, by simp [c₀, PiLp.add_apply]; exact hy.2.2⟩
    have heq : (∑ i : Fin 4, if i = dir then (0 : ℝ) else ((y + c₀) i - c i) ^ 2) =
        ∑ i : Fin 4, if i = dir then (0 : ℝ) else (y i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by split_ifs with hi; rfl; simp [c₀, hi, PiLp.add_apply]
    rw [heq]; exact hy.1
  obtain ⟨Φ₀, hΦ₀_push, hΦ₀_fix, hΦ₀_other, hΦ₀_bd⟩ := smoothCoordPush4D dir a_lo a_min a_max a_hi hlo hmid hhi R_tr hR
    hBox₀ H₀ hH₀_cd hH₀_indep hH₀_supp
  let Φ : SmoothAmbientIsotopy4D U := Φ₀.translate c₀ (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  have hsub_tr : ∀ x : Euc4, (∑ i : Fin 4, if i = dir then (0 : ℝ) else ((x - c₀) i) ^ 2) =
      ∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2 := fun x =>
    Finset.sum_congr rfl fun i _ => by split_ifs with hi; rfl; simp [c₀, hi, PiLp.sub_apply]
  have hsub_dir : ∀ x : Euc4, (x - c₀) dir = x dir := fun x => by simp [c₀, PiLp.sub_apply]
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro t x hx
    change Φ₀.toAmbient.homeo t (x - c₀) + c₀ = x
    rw [hΦ₀_fix t (x - c₀) (by rw [hsub_tr, hsub_dir]; exact hx), sub_add_cancel]
  · intro x htr hx1 hx2 hxd1 hxd2
    have hH : H₀ (x - c₀) = d := by
      dsimp only [H₀]; rw [hsub_tr]
      have hle0 : ((∑ i : Fin 4, if i = dir then (0 : ℝ) else (x i - c i) ^ 2) - (R_tr / 4) ^ 2) /
          ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
      rw [bumpSmooth_eq_zero hle0, sub_zero, mul_one]
    have h1 := hΦ₀_push (x - c₀) (fun s hs => by
      rw [hsub_dir, hH]; constructor <;> nlinarith [hs.1, hs.2])
    change Φ₀.toAmbient.homeo 1 (x - c₀) + c₀ = x + d • EuclideanSpace.single dir 1
    rw [h1, hH]; abel
  · intro x
    have hH_bd : min 0 d ≤ H₀ (x - c₀) ∧ H₀ (x - c₀) ≤ max 0 d := by
      dsimp only [H₀]
      have h0 := bumpSmooth_nonneg (((∑ i : Fin 4, if i = dir then (0 : ℝ) else ((x - c₀) i) ^ 2) - (R_tr / 4) ^ 2) /
        ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2))
      have h1 := bumpSmooth_le_one (((∑ i : Fin 4, if i = dir then (0 : ℝ) else ((x - c₀) i) ^ 2) - (R_tr / 4) ^ 2) /
        ((R_tr / 2) ^ 2 - (R_tr / 4) ^ 2))
      by_cases hd0 : 0 ≤ d
      · rw [min_eq_left hd0, max_eq_right hd0]; constructor <;> nlinarith
      · push Not at hd0; rw [min_eq_right hd0.le, max_eq_left hd0.le]; constructor <;> nlinarith
    have hbd := hΦ₀_bd (x - c₀)
    have hdir_eq : (Φ.toAmbient.homeo 1 x) dir = (Φ₀.toAmbient.homeo 1 (x - c₀)) dir := by
      change (Φ₀.toAmbient.homeo 1 (x - c₀) + c₀) dir = _; simp [c₀, PiLp.add_apply]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · rw [hdir_eq]; have := hbd.1; rw [hsub_dir] at this
      have hmin : min 0 d ≤ min 0 (H₀ (x - c₀)) := le_min (min_le_left 0 d) hH_bd.1
      linarith
    · rw [hdir_eq]; have := hbd.2; rw [hsub_dir] at this
      have hmax : max 0 (H₀ (x - c₀)) ≤ max 0 d := max_le (le_max_left 0 d) hH_bd.2
      linarith
    · change (Φ₀.toAmbient.homeo 1 (x - c₀) + c₀) i = x i
      rw [PiLp.add_apply, hΦ₀_other (x - c₀) i hi, PiLp.sub_apply, sub_add_cancel]

/-- **Theorem A (`exists_push_to_north_ray_4d`)**:
Pushes `att_a.core` along a smooth guiding arc inside `U \ (Z_extra ∪ Set.range att_b.core)` onto the
north-pole radial ray `t ↦ att_b.framing (northPoleS2, (t, 0))` at its **exact first hit `t_min ∈ (0, r_q]`**,
keeping `Ψ_1(att_a.core)` disjoint from `att_b.framing (S² × closedBall 0 r_clear)` for some `r_clear ∈ (0, t_min)`! -/
set_option maxHeartbeats 1200000 in
theorem exists_push_to_north_ray_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (att_a att_b : AnnularCInfFramedSphere M ∅)
    (ha_inj : Function.Injective att_a.framing) (ha_reg : att_a.IsRegular)
    (hb_inj : Function.Injective att_b.framing)
    (hdisj_ab : Disjoint (Set.range att_a.core) (Set.range att_b.core))
    {U Z_extra : Set M} (hU_open : IsOpen U) (hU_path : IsPathConnected U)
    (hZ_cl : IsClosed Z_extra) (hZ_tr : IsSmooth2DTrace Z_extra)
    (ha_U : Set.range att_a.core ⊆ U)
    {F_bad_a : Set SphereS2} (hF_fin : F_bad_a.Finite)
    (hF_cov : ∀ θ : SphereS2, att_a.core θ ∈ Z_extra → θ ∈ F_bad_a)
    {r_q : ℝ} (hrq_pos : 0 < r_q) (hrq_le : r_q ≤ 1 / 2)
    (hq_good : let q₀ := att_b.framing (northPoleS2, ⟨WithLp.toLp 2 ![r_q, 0], by
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [abs_of_pos hrq_pos]; linarith⟩)
      q₀ ∈ U ∧ q₀ ∉ Z_extra ∧ q₀ ∉ Set.range att_a.core ∧ q₀ ∉ Set.range att_b.core) :
    ∃ (Ψ_1 : ManifoldSmoothIsotopy4D M) (K_1 : Set M) (t_min r_clear : ℝ),
      IsCompact K_1 ∧ K_1 ⊆ U ∧
      Disjoint K_1 Z_extra ∧ Disjoint K_1 (Set.range att_b.core) ∧
      (∀ t p, p ∉ K_1 → Ψ_1.toGlobal.homeo t p = p) ∧
      0 < r_clear ∧ r_clear < t_min ∧ t_min ≤ r_q ∧
      (att_b.framing (northPoleS2, ⟨WithLp.toLp 2 ![t_min, 0], by
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [abs_of_pos (by linarith : 0 < t_min)]; linarith⟩) ∈
          Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core) ∧
      (∀ (t : ℝ) (ht0 : 0 ≤ t) (ht_lt : t < t_min),
        att_b.framing (northPoleS2, ⟨WithLp.toLp 2 ![t, 0], by
          rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp [abs_of_nonneg ht0]; linarith⟩) ∉
            Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core) ∧
      Disjoint (Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
        (att_b.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ r_clear})) := by
  let q₀ : M := att_b.framing (northPoleS2, ⟨WithLp.toLp 2 ![r_q, 0], by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [abs_of_pos hrq_pos]; linarith⟩)
  obtain ⟨hq_U, hq_Z, hq_a, hq_b⟩ := hq_good
  -- Step 1: Pick `θ_a ∈ SphereS2 \ F_bad_a` so `p₀ := att_a.core θ_a ∈ U \ (Z_extra ∪ range att_b.core ∪ {q₀})`!
  obtain ⟨θ_a, hθa_notF⟩ := exists_sphereS2_not_mem_finite hF_fin
  let p₀ : M := att_a.core θ_a
  have hp₀_U : p₀ ∈ U := ha_U ⟨θ_a, rfl⟩
  have hp₀_Z : p₀ ∉ Z_extra := fun h => hθa_notF (hF_cov θ_a h)
  have hp₀_b : p₀ ∉ Set.range att_b.core := Set.disjoint_left.mp hdisj_ab ⟨θ_a, rfl⟩
  have hp₀_q : p₀ ≠ q₀ := fun h => hq_a ⟨θ_a, h⟩
  -- Step 2: Chart `e_a := chartAt Euc4 p₀` and ball `Metric.closedBall c_a r_a` avoiding `Z_extra ∪ range att_b.core ∪ {q₀}`!
  let e_a := chartAt Euc4 p₀
  have hea_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p₀
  let c_a : Euc4 := e_a p₀
  have hca_tgt : c_a ∈ e_a.target := e_a.map_source (mem_chart_source Euc4 p₀)
  have hBad_cl : IsClosed (Z_extra ∪ Set.range att_b.core ∪ {q₀}) :=
    (hZ_cl.union (isCompact_range att_b.core.continuous).isClosed).union isClosed_singleton
  have hp₀_good : p₀ ∈ U \ (Z_extra ∪ Set.range att_b.core ∪ {q₀}) :=
    ⟨hp₀_U, fun h => by rcases h with (h | h) | h; exact hp₀_Z h; exact hp₀_b h; exact hp₀_q h⟩
  let W_a : Set Euc4 := e_a.target ∩ e_a.symm ⁻¹' (U \ (Z_extra ∪ Set.range att_b.core ∪ {q₀}))
  have hWa_open : IsOpen W_a :=
    e_a.continuousOn_symm.isOpen_inter_preimage e_a.open_target (hU_open.sdiff hBad_cl)
  have hca_Wa : c_a ∈ W_a := ⟨hca_tgt, by change e_a.symm (e_a p₀) ∈ _; rwa [e_a.left_inv (mem_chart_source Euc4 p₀)]⟩
  obtain ⟨r_a', hra'_pos, hra'_sub⟩ := Metric.isOpen_iff.mp hWa_open c_a hca_Wa
  let r_a : ℝ := r_a' / 2
  have hra_pos : 0 < r_a := by positivity
  have hra_sub : Metric.closedBall c_a r_a ⊆ W_a := fun x hx =>
    hra'_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by dsimp only [r_a]; linarith)))
  -- Step 3: Straighten `att_a.core` at `p₀` inside `Metric.closedBall c_a r_a`!
  let f_a : Euc 2 → Euc4 := fun u => e_a (annularLocalCoreMap4D att_a θ_a (sphereLocalCoord4D θ_a + u))
  have hfa_0 : f_a 0 = c_a := by
    change e_a (att_a.extMap (sphereLocalParam4D θ_a (sphereLocalCoord4D θ_a + 0), 0)) = e_a p₀
    rw [add_zero, sphereLocalParam4D_coord, att_a.extMap_eq]; rfl
  have hfa_cd0 : ContDiffAt ℝ ∞ f_a 0 := by
    have h1 : ContDiffAt ℝ ∞ (e_a ∘ annularLocalFramedMap4D att_a θ_a) (euc2ProdToEuc4 (sphereLocalCoord4D θ_a, 0)) :=
      contDiffAt_chart_annularLocalFramedMap4D att_a θ_a
    have h2 : ContDiff ℝ ∞ (fun u : Euc 2 => euc2ProdToEuc4 (sphereLocalCoord4D θ_a + u, 0)) :=
      euc4ProdCLEStep2.symm.contDiff.comp ((contDiff_const.add contDiff_id).prodMk contDiff_const)
    have heq : f_a = (e_a ∘ annularLocalFramedMap4D att_a θ_a) ∘ (fun u => euc2ProdToEuc4 (sphereLocalCoord4D θ_a + u, 0)) := by
      ext u; change e_a (att_a.extMap (sphereLocalParam4D θ_a (sphereLocalCoord4D θ_a + u), 0)) = _
      simp [annularLocalFramedMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [heq]; exact (by simpa using h1).comp 0 h2.contDiffAt
  obtain ⟨r_fa, hrfa_pos, hfa_cd⟩ := by
    have h1 := hfa_cd0.contDiffOn (m := ∞) (by simp)
    rcases h1 with ⟨U_f, hUf_nhds, hUf_cd⟩
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hUf_nhds
    exact ⟨r, hr, hUf_cd.mono hrsub⟩
  have hfa_inj : Function.Injective (fderiv ℝ f_a 0) := by
    let emb2 : Euc 2 →L[ℝ] Euc4 :=
      euc4ProdCLEStep2.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
    have hemb2_inj : Function.Injective emb2 := fun a b hEq => by
      have h1 := congrArg Prod.fst (euc4ProdCLEStep2.symm.injective hEq)
      exact h1
    have hfd_eq : fderiv ℝ f_a 0 =
        (fderiv ℝ (e_a ∘ annularLocalFramedMap4D att_a θ_a) (euc2ProdToEuc4 (sphereLocalCoord4D θ_a, 0))).comp emb2 := by
      let g : Euc 2 → Euc4 := fun u => euc2ProdToEuc4 (sphereLocalCoord4D θ_a + u, 0)
      have hg_fd : HasFDerivAt g emb2 0 := by
        have hsum : g = fun u => euc2ProdToEuc4 (sphereLocalCoord4D θ_a, 0) + emb2 u := by
          ext u; dsimp only [g, emb2]
          rw [← map_add]; congr 1; ext <;> simp
        rw [hsum]; exact (hasFDerivAt_const _ 0).add emb2.hasFDerivAt |>.congr_fderiv (by simp)
      have hf_eq : f_a = (e_a ∘ annularLocalFramedMap4D att_a θ_a) ∘ g := by
        ext u; change e_a (att_a.extMap (sphereLocalParam4D θ_a (sphereLocalCoord4D θ_a + u), 0)) = _
        simp [annularLocalFramedMap4D, g, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf_eq]
      have hg0 : g 0 = euc2ProdToEuc4 (sphereLocalCoord4D θ_a, 0) := by simp [g]
      have hcomp := fderiv_comp 0
        (by rw [hg0]; exact (contDiffAt_chart_annularLocalFramedMap4D att_a θ_a).differentiableAt (by simp))
        hg_fd.differentiableAt
      rw [hg0, hg_fd.fderiv] at hcomp; exact hcomp
    rw [hfd_eq]; exact (ha_reg θ_a).1.comp hemb2_inj
  obtain ⟨Φ_1a, r₀, h_a, hr₀_pos, hr₀_lt, h1a_out, hha_cd, hha0, hha_in, hha_bij, h1a_flat⟩ :=
    exists_local_surface_straighten_4d (U := e_a.target) c_a hra_pos
      (fun x hx => (hra_sub hx).1) hrfa_pos f_a hfa_cd hfa_0 hfa_inj
  let Ψ_1a : ManifoldSmoothIsotopy4D M := Φ_1a.liftToManifold e_a hea_max Subset.rfl
  -- Step 4: Find `r₀' ∈ (0, r₀/2]` so `p₁ := e_a.symm (c_a + (0, 0, r₀'/2, 0))` avoids `A_1 := Ψ_1a(att_a.core)`!
  have h1a_fix_out : ∀ t p, p ∉ e_a.symm '' Metric.closedBall c_a r_a → Ψ_1a.toGlobal.homeo t p = p := fun t p hp => by
    by_cases hps : p ∈ e_a.source
    · change (DiffTop.extendIsotopyOfChart e_a Subset.rfl Φ_1a.toAmbient).homeo t p = p
      rw [DiffTop.extendIsotopyOfChart_apply_source e_a Subset.rfl Φ_1a.toAmbient t hps]
      have hgt : r_a < ‖e_a p - c_a‖ := by
        by_contra hle; push Not at hle
        exact hp ⟨e_a p, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]), e_a.left_inv hps⟩
      rw [h1a_out t (e_a p) hgt, e_a.left_inv hps]
    · exact DiffTop.extendIsotopyOfChart_apply_outside e_a Subset.rfl Φ_1a.toAmbient t
        fun ⟨x, hxt, hxp⟩ => hps (hxp ▸ e_a.map_target hxt)
  -- Local surjectivity of `u ↦ sphereLocalParam4D θ_a (sphereLocalCoord4D θ_a + h_a u)` near `0`:
  have hha_inv : ∃ δ_far > 0, ∀ θ : SphereS2, dist θ θ_a < δ_far →
      ∃ u ∈ Metric.closedBall (0 : Euc 2) r₀,
        sphereLocalParam4D θ_a (sphereLocalCoord4D θ_a + h_a u) = θ.1 ∧
        annularLocalCoreMap4D att_a θ_a (sphereLocalCoord4D θ_a + h_a u) ∈ e_a.source := by
    have hha_at0 : ContDiffAt ℝ ∞ h_a 0 := hha_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
    let Lh : Euc 2 ≃L[ℝ] Euc 2 :=
      (LinearEquiv.ofBijective (fderiv ℝ h_a 0).toLinearMap (hha_bij 0 (Metric.mem_closedBall_self hr₀_pos.le))).toContinuousLinearEquiv
    have hfd_h : HasFDerivAt h_a (Lh : Euc 2 →L[ℝ] Euc 2) 0 := by
      have hEq : (Lh : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ h_a 0 := ContinuousLinearMap.ext fun _ => rfl
      rw [hEq]; exact (hha_at0.differentiableAt (by simp)).hasFDerivAt
    let ph := hha_at0.toOpenPartialHomeomorph h_a hfd_h (by simp)
    have h0_src : (0 : Euc 2) ∈ ph.source := hha_at0.mem_toOpenPartialHomeomorph_source hfd_h (by simp)
    have h0_tgt : (0 : Euc 2) ∈ ph.target := by
      have : ph 0 = 0 := hha0
      rw [← this]; exact ph.map_source h0_src
    let V_u : Set (Euc 2) := Metric.ball 0 r₀ ∩
      (fun u => annularLocalCoreMap4D att_a θ_a (sphereLocalCoord4D θ_a + h_a u)) ⁻¹' e_a.source
    have hVu_open : IsOpen V_u := by
      have hcont : ContinuousOn (fun u => annularLocalCoreMap4D att_a θ_a (sphereLocalCoord4D θ_a + h_a u))
          (Metric.ball 0 (2 * r₀)) := by
        have h1 : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (annularLocalCoreMap4D att_a θ_a) := by
          unfold annularLocalCoreMap4D
          exact att_a.contMDiffOn_extMap.comp_contMDiff
            ((contDiff_sphereLocalParam4D_ann θ_a).prodMk contDiff_const).contMDiff fun u =>
              mem_annularSphereDomain_of_sphere ⟨sphereLocalParam4D θ_a u, sphereLocalParam4D_mem_sphere θ_a u⟩ 0
        exact h1.continuous.comp_continuousOn (continuousOn_const.add hha_cd.continuousOn)
      exact (hcont.mono (Metric.ball_subset_ball (by linarith))).isOpen_inter_preimage Metric.isOpen_ball e_a.open_source
    have h0_Vu : (0 : Euc 2) ∈ V_u := ⟨Metric.mem_ball_self hr₀_pos, by
      change att_a.extMap (sphereLocalParam4D θ_a (sphereLocalCoord4D θ_a + h_a 0), 0) ∈ e_a.source
      rw [hha0, add_zero, sphereLocalParam4D_coord, att_a.extMap_eq]; exact mem_chart_source Euc4 p₀⟩
    let W_v : Set (Euc 2) := ph.target ∩ ph.symm ⁻¹' V_u
    have hWv_open : IsOpen W_v := ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hVu_open
    have h0_Wv : (0 : Euc 2) ∈ W_v := ⟨h0_tgt, by
      change ph.symm 0 ∈ V_u; have : ph 0 = 0 := hha0; rw [← this, ph.left_inv h0_src]; exact h0_Vu⟩
    let H_θ : Set SphereS2 := {θ : SphereS2 | (if 0 ≤ θ_a.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2) ∧
      sphereLocalInv4D θ_a θ.1 - sphereLocalCoord4D θ_a ∈ W_v}
    have hHθ_open : IsOpen H_θ := by
      have h1 : IsOpen {θ : SphereS2 | if 0 ≤ θ_a.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2} := by
        split_ifs
        · exact isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
        · exact isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
      have hcont : ContinuousOn (fun θ : SphereS2 => sphereLocalInv4D θ_a θ.1 - sphereLocalCoord4D θ_a)
          {θ : SphereS2 | if 0 ≤ θ_a.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2} := fun θ hθ =>
        (((contDiffAt_sphereLocalInv4D_of_mem (θ := θ_a) (x := θ.1) hθ).continuousAt.comp
          continuous_subtype_val.continuousAt).sub continuousAt_const).continuousWithinAt
      exact hcont.isOpen_inter_preimage h1 hWv_open
    have hθa_H : θ_a ∈ H_θ := ⟨by split_ifs <;> linarith, by rw [sphereLocalInv4D_self, sub_self]; exact h0_Wv⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hHθ_open θ_a hθa_H
    refine ⟨δ, hδ_pos, fun θ hθ => ?_⟩
    have hH := hδ_sub hθ
    let v := sphereLocalInv4D θ_a θ.1 - sphereLocalCoord4D θ_a
    let u := ph.symm v
    have hu_Vu : u ∈ V_u := hH.2.2
    have hhu : h_a u = v := ph.right_inv hH.2.1
    refine ⟨u, Metric.ball_subset_closedBall hu_Vu.1, ?_, hu_Vu.2⟩
    rw [hhu, add_sub_cancel]
    exact sphereLocalParam4D_sphereLocalInv4D θ_a θ.2 hH.1
  obtain ⟨δ_far, hδfar_pos, hδfar_spec⟩ := hha_inv
  let K_far : Set SphereS2 := {θ : SphereS2 | δ_far ≤ dist θ θ_a}
  have hKfar_cpt : IsCompact K_far :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  let A_1 : Set M := Ψ_1a.toGlobal.homeo 1 '' Set.range att_a.core
  have hp₀_eq_Ψ : Ψ_1a.toGlobal.homeo 1 p₀ = p₀ := by
    have h1 := h1a_flat 0 (Metric.mem_closedBall_self hr₀_pos.le)
    rw [hha0, hfa_0] at h1
    have h0 : c_a + WithLp.toLp 2 ![(0 : ℝ), 0, 0, 0] = c_a := by ext i; fin_cases i <;> simp
    rw [h0] at h1
    change (DiffTop.extendIsotopyOfChart e_a Subset.rfl Φ_1a.toAmbient).homeo 1 p₀ = p₀
    rw [DiffTop.extendIsotopyOfChart_apply_source e_a Subset.rfl Φ_1a.toAmbient 1 (mem_chart_source Euc4 p₀)]
    change e_a.symm (Φ_1a.toAmbient.homeo 1 c_a) = p₀
    rw [h1]; exact e_a.left_inv (mem_chart_source Euc4 p₀)
  have hKfar_not_p₀ : p₀ ∉ (Ψ_1a.toGlobal.homeo 1 ∘ att_a.core) '' K_far := by
    rintro ⟨θ, hθ, hEq⟩
    have hθ_eq : θ = θ_a := by
      have h1 : att_a.core θ = att_a.core θ_a := (Ψ_1a.toGlobal.homeo 1).injective (hEq.trans hp₀_eq_Ψ.symm)
      exact congrArg Prod.fst (ha_inj h1)
    rw [hθ_eq, dist_self] at hθ; linarith
  have hKfar_img_cl : IsClosed ((Ψ_1a.toGlobal.homeo 1 ∘ att_a.core) '' K_far) :=
    (hKfar_cpt.image ((Ψ_1a.toGlobal.homeo 1).continuous.comp att_a.core.continuous)).isClosed
  obtain ⟨r_far, hrfar_pos, hrfar_sub⟩ := Metric.isOpen_iff.mp
    (e_a.continuousOn_symm.isOpen_inter_preimage e_a.open_target hKfar_img_cl.isOpen_compl) c_a
    ⟨hca_tgt, by change e_a.symm (e_a p₀) ∉ _; rwa [e_a.left_inv (mem_chart_source Euc4 p₀)]⟩
  let r₀' : ℝ := min (r₀ / 2) (r_far / 2)
  have hr₀'_pos : 0 < r₀' := lt_min (by positivity) (by positivity)
  have hr₀'_le_ra : r₀' ≤ r_a := by
    have : r₀' ≤ r₀ / 2 := min_le_left _ _; linarith
  let p₁ : M := e_a.symm (c_a + WithLp.toLp 2 ![0, 0, r₀' / 2, 0])
  have hp₁_ball : c_a + WithLp.toLp 2 ![0, 0, r₀' / 2, 0] ∈ Metric.closedBall c_a r_a := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have hnorm : ‖(WithLp.toLp 2 ![0, 0, r₀' / 2, 0] : Euc4)‖ = r₀' / 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]; simp [abs_of_pos hr₀'_pos]
    rw [hnorm]; linarith
  have hp₁_notA1 : p₁ ∉ A_1 := by
    rintro ⟨_, ⟨θ, rfl⟩, hEq⟩
    by_cases hfar : δ_far ≤ dist θ θ_a
    · have hmem := (hrfar_sub (Metric.mem_ball.mpr (by
        rw [dist_eq_norm, add_sub_cancel_left]
        have hnorm : ‖(WithLp.toLp 2 ![0, 0, r₀' / 2, 0] : Euc4)‖ = r₀' / 2 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]; simp [abs_of_pos hr₀'_pos]
        rw [hnorm]; have : r₀' ≤ r_far / 2 := min_le_right _ _; linarith))).2
      exact hmem ⟨θ, hfar, hEq⟩
    · push Not at hfar
      obtain ⟨u, hu_cb, hparam, hsrc⟩ := hδfar_spec θ hfar
      have hcore_eq : att_a.core θ = annularLocalCoreMap4D att_a θ_a (sphereLocalCoord4D θ_a + h_a u) := by
        change att_a.framing (θ, 0) = att_a.extMap (sphereLocalParam4D θ_a (sphereLocalCoord4D θ_a + h_a u), 0)
        rw [hparam, att_a.extMap_eq]
      have hΨ_eq : Ψ_1a.toGlobal.homeo 1 (att_a.core θ) = e_a.symm (c_a + WithLp.toLp 2 ![u 0, u 1, 0, 0]) := by
        rw [hcore_eq]
        change (DiffTop.extendIsotopyOfChart e_a Subset.rfl Φ_1a.toAmbient).homeo 1 _ = _
        rw [DiffTop.extendIsotopyOfChart_apply_source e_a Subset.rfl Φ_1a.toAmbient 1 hsrc]
        change e_a.symm (Φ_1a.toAmbient.homeo 1 (f_a (h_a u))) = _
        rw [h1a_flat u hu_cb]
      rw [hΨ_eq] at hEq
      have hc_u_tgt : c_a + WithLp.toLp 2 ![u 0, u 1, 0, 0] ∈ e_a.target := by
        apply (hra_sub ?_).1
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        have hnu : ‖(WithLp.toLp 2 ![u 0, u 1, 0, 0] : Euc4)‖ = ‖u‖ := by
          have hsq : ‖(WithLp.toLp 2 ![u 0, u 1, 0, 0] : Euc4)‖ ^ 2 = ‖u‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![u 0, u 1, 0, 0] : Euc4), norm_nonneg u]
        rw [hnu]; have : ‖u‖ ≤ r₀ := by simpa using hu_cb; linarith
      have hv_eq := e_a.symm.injOn hc_u_tgt (hra_sub hp₁_ball).1 hEq
      have h2 := congrArg (fun z : Euc4 => z 2) hv_eq
      simp [PiLp.add_apply] at h2; linarith
  -- Step 5: Build guiding-arc chart `C_arc` from `p₁` to `q₀` avoiding `Z := A_1 ∪ Z_extra ∪ Set.range att_b.core`!
  let Z : Set M := (A_1 ∪ Z_extra) ∪ Set.range att_b.core
  have hZ_closed : IsClosed Z :=
    (((isCompact_range att_a.core.continuous).image (Ψ_1a.toGlobal.homeo 1).continuous).isClosed.union hZ_cl).union
      (isCompact_range att_b.core.continuous).isClosed
  have hZ_trace : IsSmooth2DTrace Z :=
    ((isSmooth2DTrace_manifoldIsotopy_annularCore Ψ_1a att_a).union hZ_tr).union
      (att_b.isSmooth2DTrace_parallelPushoff 0)
  have hp₁_Wa := hra_sub hp₁_ball
  have hp₁_U : p₁ ∈ U := hp₁_Wa.2.1
  have hp₁_notZ : p₁ ∉ Z := fun h => by
    rcases h with (h | h) | h
    · exact hp₁_notA1 h
    · exact hp₁_Wa.2.2 (Or.inl (Or.inl h))
    · exact hp₁_Wa.2.2 (Or.inl (Or.inr h))
  have hq₀_notA1 : q₀ ∉ A_1 := by
    rintro ⟨x, hx, hEq⟩
    have hq_out : q₀ ∉ e_a.symm '' Metric.closedBall c_a r_a := fun ⟨y, hy, hyEq⟩ =>
      (hra_sub hy).2.2 (Or.inr hyEq)
    have hfix := h1a_fix_out 1 q₀ hq_out
    have hx_eq : x = q₀ := (Ψ_1a.toGlobal.homeo 1).injective (hEq.trans hfix.symm)
    exact hq_a (hx_eq ▸ hx)
  have hq₀_notZ : q₀ ∉ Z := fun h => by
    rcases h with (h | h) | h; exact hq₀_notA1 h; exact hq_Z h; exact hq_b h
  have hp₁_ne_q₀ : p₁ ≠ q₀ := fun h => hp₁_Wa.2.2 (Or.inr h)
  obtain ⟨α, hα_U⟩ := hU_path.joinedIn p₁ hp₁_U q₀ hq_U
  obtain ⟨C_arc, γ, hC_UZ, hγ0, hγ1, hC_arc⟩ :=
    exists_smoothChart4D_joining_points_avoiding_2d_trace_4d (K := (∅ : Set M))
      hU_open hZ_closed hZ_trace (Set.disjoint_empty _) hp₁_ne_q₀ hp₁_notZ hq₀_notZ α hα_U
  -- Step 6: Push `p₀ ↦ p₁` in `e_a` (inside `Metric.closedBall c_a r₀'`) and `p₁ ↦ q₀` in `C_arc.e`!
  obtain ⟨Φ_1ab, h1ab_out, h1ab_push, _⟩ :=
    exists_smoothBoxPush4D (U := e_a.target) c_a (2 : Fin 4)
      (c_a 2 - r₀' / 4) (c_a 2 - r₀' / 8) (c_a 2 + r₀' / 2) (c_a 2 + 3 * r₀' / 4)
      (by linarith) (by linarith) (by linarith) (r₀' / 4) (by positivity)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (fun x hx => (hra_sub (by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsq : ‖x - c_a‖ ^ 2 = (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i - c_a i) ^ 2) +
            (x 2 - c_a 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
          simp [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]; ring
        have h2 : (x 2 - c_a 2) ^ 2 ≤ (3 * r₀' / 4) ^ 2 := by nlinarith [hx.2.1, hx.2.2]
        nlinarith [norm_nonneg (x - c_a), hx.1, hr₀'_le_ra])).1)
  let Ψ_1ab : ManifoldSmoothIsotopy4D M := Φ_1ab.liftToManifold e_a hea_max Subset.rfl
  -- Find a small closed box `B_arc` around `[0, 1] × {0,0,0}` inside `W_C := C_arc.e.target ∩ C_arc.e.symm ⁻¹' (U \ Z)`!
  let W_C : Set Euc4 := C_arc.e.target ∩ C_arc.e.symm ⁻¹' (U \ Z)
  have hWC_open : IsOpen W_C :=
    C_arc.e.continuousOn_symm.isOpen_inter_preimage C_arc.e.open_target (hU_open.sdiff hZ_closed)
  let seg01 : Set Euc4 := (fun t : ℝ => WithLp.toLp 2 ![t, (0 : ℝ), 0, 0]) '' Set.Icc 0 1
  have hseg_cpt : IsCompact seg01 :=
    isCompact_Icc.image ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun i => by fin_cases i <;> [exact continuous_id; exact continuous_const; exact continuous_const; exact continuous_const]))
  have hseg_sub : seg01 ⊆ W_C := by
    rintro _ ⟨t, ht, rfl⟩
    have hb := (hC_arc t ht).1
    exact ⟨C_arc.closedBall_subset_target hb, hC_UZ ⟨_, hb, rfl⟩⟩
  have hδC_ex : ∃ δ_C > 0, ∀ x : Euc4,
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ δ_C ^ 2 ∧ -δ_C ≤ x 0 ∧ x 0 ≤ 1 + δ_C) → x ∈ W_C := by
    have hball_ex : ∀ x ∈ seg01, ∃ rx > 0, Metric.ball x rx ⊆ W_C := fun x hx => Metric.isOpen_iff.mp hWC_open x (hseg_sub hx)
    have hcov : seg01 ⊆ ⋃ x ∈ seg01, Metric.ball x (Classical.choose (hball_ex x ‹_›) / 2) := fun x hx =>
      mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (half_pos (Classical.choose_spec (hball_ex x hx)).1)⟩
    obtain ⟨S_fin, hS_sub, hS_cov⟩ := hseg_cpt.elim_finite_subcover_image
      (fun x _ => Metric.isOpen_ball) hcov
    let ρ : ℝ := if hne : S_fin.Nonempty then S_fin.inf' hne (fun x =>
      if hx : x ∈ seg01 then Classical.choose (hball_ex x hx) / 2 else 1) else 1
    have hρ_pos : 0 < ρ := by
      dsimp only [ρ]; split_ifs with hne
      · refine (Finset.lt_inf'_iff hne).mpr fun x hx => ?_
        rw [dite_eq_left (hS_sub hx)]; exact half_pos (Classical.choose_spec (hball_ex x (hS_sub hx))).1
      · exact one_pos
    refine ⟨ρ / 2, by positivity, fun x hx => ?_⟩
    let t₀ : ℝ := max 0 (min 1 (x 0))
    have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    let y : Euc4 := WithLp.toLp 2 ![t₀, 0, 0, 0]
    have hy_seg : y ∈ seg01 := ⟨t₀, ht₀, rfl⟩
    rcases mem_iUnion₂.mp (hS_cov hy_seg) with ⟨z, hzS, hyz⟩
    have hz_seg : z ∈ seg01 := hS_sub hzS
    have hρ_le : ρ ≤ Classical.choose (hball_ex z hz_seg) / 2 := by
      dsimp only [ρ]; rw [dite_eq_left ⟨z, hzS⟩]
      exact (Finset.inf'_le _ hzS).trans_eq (dite_eq_left hz_seg)
    have hxy : dist x y < ρ := by
      rw [dist_eq_norm]
      have h0 : |x 0 - t₀| ≤ ρ / 2 := by
        dsimp only [t₀]
        by_cases h1 : x 0 < 0
        · rw [min_eq_right (by linarith), max_eq_left h1.le, sub_zero, abs_of_neg h1]; linarith [hx.2.1]
        · push Not at h1
          by_cases h2 : 1 < x 0
          · rw [min_eq_left h2.le, max_eq_right zero_le_one, abs_of_pos (by linarith)]; linarith [hx.2.2]
          · push Not at h2
            rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; positivity
      have hsq : ‖x - y‖ ^ 2 = (x 0 - t₀) ^ 2 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [y, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
      have h0sq : (x 0 - t₀) ^ 2 ≤ (ρ / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 0 - t₀)]
      nlinarith [norm_nonneg (x - y), hx.1]
    exact (Classical.choose_spec (hball_ex z hz_seg)).2
      (Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle x y z) (by linarith [Metric.mem_ball.mp hyz])))
  obtain ⟨δ_C, hδC_pos, hδC_sub⟩ := hδC_ex
  let B_arc : Set Euc4 := {x : Euc4 | x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ δ_C ^ 2 ∧ -δ_C ≤ x 0 ∧ x 0 ≤ 1 + δ_C}
  have hBarc_cpt : IsCompact B_arc := by
    have hcl : IsClosed B_arc :=
      (isClosed_le ((((PiLp.continuous_apply 2 _ 1).pow 2).add ((PiLp.continuous_apply 2 _ 2).pow 2)).add
        ((PiLp.continuous_apply 2 _ 3).pow 2)) continuous_const).inter
        ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
          (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const))
    have hbd : B_arc ⊆ Metric.closedBall (0 : Euc4) (1 + 2 * δ_C) := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]; ring
      have hx0 : x 0 ^ 2 ≤ (1 + δ_C) ^ 2 := by nlinarith [hx.2.1, hx.2.2]
      nlinarith [norm_nonneg x, hx.1]
    exact (isCompact_closedBall (0 : Euc4) (1 + 2 * δ_C)).of_isClosed_subset hcl hbd
  obtain ⟨Φ_1b, h1b_out, h1b_push, _⟩ :=
    exists_smoothBoxPush4D (U := W_C) (0 : Euc4) (0 : Fin 4)
      (-δ_C) (-(δ_C / 2)) (1 + δ_C / 2) (1 + δ_C)
      (by linarith) (by linarith) (by linarith) δ_C hδC_pos
      (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (fun x hx => hδC_sub x (by
        have heq : (∑ i : Fin 4, if i = (0 : Fin 4) then (0 : ℝ) else (x i - (0 : Euc4) i) ^ 2) =
            x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by rw [Fin.sum_univ_four]; simp; ring
        rw [heq] at hx; exact hx))
  let Ψ_1b : ManifoldSmoothIsotopy4D M := Φ_1b.liftToManifold C_arc.e C_arc.e_mem_atlas Set.inter_subset_left
  let Ψ_1 : ManifoldSmoothIsotopy4D M := Ψ_1a.trans (Ψ_1ab.trans Ψ_1b)
  let K_1 : Set M := (e_a.symm '' Metric.closedBall c_a r_a) ∪ (C_arc.e.symm '' B_arc)
  have hK1_cpt : IsCompact K_1 :=
    ((isCompact_closedBall c_a r_a).image_of_continuousOn (e_a.continuousOn_symm.mono fun x hx => (hra_sub hx).1)).union
      (hBarc_cpt.image_of_continuousOn (C_arc.e.continuousOn_symm.mono fun x hx => (hδC_sub x hx).1))
  have hK1_U : K_1 ⊆ U := by
    rintro p (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact (hra_sub hx).2.1
    · exact (hδC_sub x hx).2.1
  have hK1_Z : Disjoint K_1 Z_extra := by
    rw [Set.disjoint_left]; rintro p (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) hpZ
    · exact (hra_sub hx).2.2 (Or.inl (Or.inl hpZ))
    · exact (hδC_sub x hx).2.2 (Or.inl (Or.inr hpZ))
  have hK1_b : Disjoint K_1 (Set.range att_b.core) := by
    rw [Set.disjoint_left]; rintro p (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) hpb
    · exact (hra_sub hx).2.2 (Or.inl (Or.inr hpb))
    · exact (hδC_sub x hx).2.2 (Or.inr hpb)
  have h1ab_fix_out : ∀ t p, p ∉ e_a.symm '' Metric.closedBall c_a r_a → Ψ_1ab.toGlobal.homeo t p = p := fun t p hp => by
    by_cases hps : p ∈ e_a.source
    · change (DiffTop.extendIsotopyOfChart e_a Subset.rfl Φ_1ab.toAmbient).homeo t p = p
      rw [DiffTop.extendIsotopyOfChart_apply_source e_a Subset.rfl Φ_1ab.toAmbient t hps]
      have hgt : r_a < ‖e_a p - c_a‖ := by
        by_contra hle; push Not at hle
        exact hp ⟨e_a p, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]), e_a.left_inv hps⟩
      have hout : (r₀' / 4) ^ 2 < (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (e_a p i - c_a i) ^ 2) ∨
          e_a p 2 < c_a 2 - r₀' / 4 ∨ c_a 2 + 3 * r₀' / 4 < e_a p 2 := by
        by_contra hall; push Not at hall
        have hsq : ‖e_a p - c_a‖ ^ 2 = (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (e_a p i - c_a i) ^ 2) +
            (e_a p 2 - c_a 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
          simp [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]; ring
        have h2 : (e_a p 2 - c_a 2) ^ 2 ≤ (3 * r₀' / 4) ^ 2 := by nlinarith [hall.2.1, hall.2.2]
        nlinarith [norm_nonneg (e_a p - c_a), hall.1, hr₀'_le_ra]
      rw [h1ab_out t (e_a p) hout, e_a.left_inv hps]
    · exact DiffTop.extendIsotopyOfChart_apply_outside e_a Subset.rfl Φ_1ab.toAmbient t
        fun ⟨x, hxt, hxp⟩ => hps (hxp ▸ e_a.map_target hxt)
  have h1b_fix_out : ∀ t p, p ∉ C_arc.e.symm '' B_arc → Ψ_1b.toGlobal.homeo t p = p := fun t p hp => by
    by_cases hps : p ∈ C_arc.e.source
    · change (DiffTop.extendIsotopyOfChart C_arc.e Set.inter_subset_left Φ_1b.toAmbient).homeo t p = p
      rw [DiffTop.extendIsotopyOfChart_apply_source C_arc.e Set.inter_subset_left Φ_1b.toAmbient t hps]
      have hout : δ_C ^ 2 < (∑ i : Fin 4, if i = (0 : Fin 4) then (0 : ℝ) else (C_arc.e p i - (0 : Euc4) i) ^ 2) ∨
          C_arc.e p 0 < -δ_C ∨ 1 + δ_C < C_arc.e p 0 := by
        by_contra hall; push Not at hall
        have heq : (∑ i : Fin 4, if i = (0 : Fin 4) then (0 : ℝ) else (C_arc.e p i - (0 : Euc4) i) ^ 2) =
            C_arc.e p 1 ^ 2 + C_arc.e p 2 ^ 2 + C_arc.e p 3 ^ 2 := by rw [Fin.sum_univ_four]; simp; ring
        rw [heq] at hall
        exact hp ⟨C_arc.e p, ⟨hall.1, hall.2.1, hall.2.2⟩, C_arc.e.left_inv hps⟩
      rw [h1b_out t (C_arc.e p) hout, C_arc.e.left_inv hps]
    · exact DiffTop.extendIsotopyOfChart_apply_outside C_arc.e Set.inter_subset_left Φ_1b.toAmbient t
        fun ⟨x, hxW, hxp⟩ => hps (hxp ▸ C_arc.e.map_target hxW.1)
  have hΨ1_fix : ∀ t p, p ∉ K_1 → Ψ_1.toGlobal.homeo t p = p := fun t p hp => by
    have hp1 : p ∉ e_a.symm '' Metric.closedBall c_a r_a := fun h => hp (Or.inl h)
    have hp2 : p ∉ C_arc.e.symm '' B_arc := fun h => hp (Or.inr h)
    -- `trans` on `GlobalIsotopy` applies each factor sequentially on subintervals; if every factor fixes `p`, `trans` fixes `p`!
    have htrans_fix : ∀ (G₁ G₂ : GlobalIsotopy M) (q : M),
        (∀ s, G₁.homeo s q = q) → (∀ s, G₂.homeo s q = q) → ∀ s, (G₁.trans G₂).homeo s q = q := fun G₁ G₂ q h1 h2 s => by
      unfold GlobalIsotopy.trans GlobalIsotopy.homeo; dsimp only; split_ifs with hs
      · exact h1 _
      · rw [h1 1]; exact h2 _
    exact htrans_fix Ψ_1a.toGlobal (Ψ_1ab.toGlobal.trans Ψ_1b.toGlobal) p
      (fun s => h1a_fix_out s p hp1)
      (htrans_fix Ψ_1ab.toGlobal Ψ_1b.toGlobal p (fun s => h1ab_fix_out s p hp1) (fun s => h1b_fix_out s p hp2)) t
  -- Step 7: Show `Ψ_1.toGlobal.homeo 1 p₀ = q₀`, then take the exact first hit `t_min` along the north-pole ray!
  have hΨ1_p0 : Ψ_1.toGlobal.homeo 1 p₀ = q₀ := by
    have htrans_one : ∀ (G₁ G₂ : GlobalIsotopy M) (q : M), (G₁.trans G₂).homeo 1 q = G₂.homeo 1 (G₁.homeo 1 q) :=
      fun G₁ G₂ q => by
        unfold GlobalIsotopy.trans GlobalIsotopy.homeo; dsimp only
        rw [if_neg (by change ¬((1 : ℝ) ≤ 1 / 2); norm_num)]
        have h1 : (⟨2 * (1 : ℝ) - 1, by norm_num, by norm_num⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
        rw [h1]
    change (Ψ_1a.toGlobal.trans (Ψ_1ab.toGlobal.trans Ψ_1b.toGlobal)).homeo 1 p₀ = q₀
    rw [htrans_one, htrans_one, hp₀_eq_Ψ]
    have hp0_p1 : Ψ_1ab.toGlobal.homeo 1 p₀ = p₁ := by
      change (DiffTop.extendIsotopyOfChart e_a Subset.rfl Φ_1ab.toAmbient).homeo 1 p₀ = p₁
      rw [DiffTop.extendIsotopyOfChart_apply_source e_a Subset.rfl Φ_1ab.toAmbient 1 (mem_chart_source Euc4 p₀)]
      change e_a.symm (Φ_1ab.toAmbient.homeo 1 c_a) = p₁
      rw [h1ab_push c_a (by simp; positivity) rfl]
      congr 1; ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
    rw [hp0_p1]
    have hp1_arc : C_arc.e.symm (0 : Euc4) = p₁ := by
      have h0 := (hC_arc 0 ⟨le_rfl, zero_le_one⟩).2
      rw [hγ0] at h0
      have hz : (0 : Euc4) = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 0] := by ext i; fin_cases i <;> rfl
      rw [hz]; exact h0
    have h0_tgt : (0 : Euc4) ∈ C_arc.e.target := by
      have hz : (0 : Euc4) = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 0] := by ext i; fin_cases i <;> rfl
      rw [hz]; exact C_arc.closedBall_subset_target (hC_arc 0 ⟨le_rfl, zero_le_one⟩).1
    rw [← hp1_arc]
    change (DiffTop.extendIsotopyOfChart C_arc.e Set.inter_subset_left Φ_1b.toAmbient).homeo 1 (C_arc.e.symm 0) = q₀
    rw [DiffTop.extendIsotopyOfChart_apply_chart C_arc.e Set.inter_subset_left Φ_1b.toAmbient 1 h0_tgt]
    rw [h1b_push 0 (by simp; positivity) rfl]
    have h1_eq : (0 : Euc4) + (1 : ℝ) • EuclideanSpace.single (0 : Fin 4) 1 = WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single_apply]
    rw [h1_eq, (hC_arc 1 ⟨zero_le_one, le_rfl⟩).2, hγ1]
  -- Now minimize `t ∈ [0, r_q]` with `att_b.framing (northPoleS2, (t, 0)) ∈ A_hit := Ψ_1(att_a.core)`!
  let A_hit : Set M := Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core
  have hAhit_cpt : IsCompact A_hit :=
    (isCompact_range att_a.core.continuous).image (Ψ_1.toGlobal.homeo 1).continuous
  have hAhit_disj_b : Disjoint A_hit (Set.range att_b.core) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨θ, rfl⟩, rfl⟩ ⟨φ, hφ⟩
    have hfix := hΨ1_fix 1 (att_b.core φ) (fun h => Set.disjoint_left.mp hK1_b h ⟨φ, rfl⟩)
    have heq := (Ψ_1.toGlobal.homeo 1).injective (hφ.symm.trans hfix.symm)
    exact Set.disjoint_left.mp hdisj_ab ⟨θ, rfl⟩ ⟨φ, heq.symm⟩
  let ray : ℝ → M := fun t => att_b.extMap (northPoleS2.1, WithLp.toLp 2 ![t, 0])
  have hray_eq : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      ray t = att_b.framing (northPoleS2, ⟨WithLp.toLp 2 ![t, 0], by
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [abs_of_nonneg ht0]; exact ht1⟩) :=
    fun t ht0 ht1 => att_b.extMap_eq northPoleS2 _
  have hray_cont : Continuous ray :=
    (att_b.contMDiffOn_extMap.continuousOn).comp_continuous
      (continuous_const.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
        (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const)))
      fun t => mem_annularSphereDomain_of_sphere northPoleS2 _
  let S_t : Set ℝ := Set.Icc 0 r_q ∩ ray ⁻¹' A_hit
  have hSt_cpt : IsCompact S_t := isCompact_Icc.inter_right (hAhit_cpt.isClosed.preimage hray_cont)
  have hSt_ne : S_t.Nonempty := ⟨r_q, ⟨hrq_pos.le, le_rfl⟩, by
    rw [Set.mem_preimage, hray_eq r_q hrq_pos.le (by linarith)]
    exact ⟨p₀, ⟨θ_a, rfl⟩, hΨ1_p0⟩⟩
  obtain ⟨t_min, htmin_mem, htmin_le⟩ := hSt_cpt.exists_isMinOn hSt_ne continuousOn_id
  have htmin_pos : 0 < t_min := lt_of_le_of_ne htmin_mem.1.1 fun h0 => by
    have hhit : ray 0 ∈ A_hit := h0 ▸ htmin_mem.2
    rw [hray_eq 0 le_rfl zero_le_one] at hhit
    have hzero : (⟨WithLp.toLp 2 ![(0 : ℝ), 0], by simp⟩ : ClosedD2) = 0 := by ext i; fin_cases i <;> rfl
    exact Set.disjoint_left.mp hAhit_disj_b hhit ⟨northPoleS2, by simp [AnnularCInfFramedSphere.core, hzero]⟩
  -- Find `r_clear ∈ (0, t_min)` so `A_hit` is disjoint from `att_b.framing (S² × closedBall 0 r_clear)`!
  have hrclear_ex : ∃ r_clear > 0, r_clear < t_min ∧
      Disjoint A_hit (att_b.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ r_clear})) := by
    let O_b : Set (SphereS2 × ClosedD2) := att_b.framing ⁻¹' A_hitᶜ
    have hOb_open : IsOpen O_b := hAhit_cpt.isClosed.isOpen_compl.preimage att_b.framing.continuous
    have hcore_sub : ∀ θ : SphereS2, (θ, (0 : ClosedD2)) ∈ O_b := fun θ =>
      fun h => Set.disjoint_left.mp hAhit_disj_b h ⟨θ, rfl⟩
    have htube_ex : ∀ θ : SphereS2, ∃ r > 0, Metric.ball θ r ×ˢ Metric.ball (0 : ClosedD2) r ⊆ O_b := fun θ => by
      obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hOb_open (θ, 0) (hcore_sub θ)
      exact ⟨r, hr, fun p hp => hrsub (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hp.1, Metric.mem_ball.mp hp.2⟩)⟩
    haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    obtain ⟨S_fin, hS_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun θ : SphereS2 => Metric.ball θ (Classical.choose (htube_ex θ)))
      (fun _ => Metric.isOpen_ball)
      (fun θ _ => mem_iUnion.mpr ⟨θ, Metric.mem_ball_self (Classical.choose_spec (htube_ex θ)).1⟩)
    let r_c : ℝ := min (t_min / 2) (if hne : S_fin.Nonempty then
      (S_fin.inf' hne fun θ => Classical.choose (htube_ex θ)) / 2 else 1 / 2)
    have hrc_pos : 0 < r_c := by
      refine lt_min (by positivity) ?_
      split_ifs with hne
      · exact half_pos ((Finset.lt_inf'_iff hne).mpr fun θ _ => (Classical.choose_spec (htube_ex θ)).1)
      · norm_num
    refine ⟨r_c, hrc_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
    rw [Set.disjoint_left]; rintro _ hA ⟨⟨θ, v⟩, ⟨_, hv⟩, rfl⟩
    rcases mem_iUnion₂.mp (hS_cov (Set.mem_univ θ)) with ⟨θ₀, hθ₀S, hθ_ball⟩
    have hv_ball : v ∈ Metric.ball (0 : ClosedD2) (Classical.choose (htube_ex θ₀)) := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
      have hle : r_c ≤ Classical.choose (htube_ex θ₀) / 2 := by
        refine (min_le_right _ _).trans ?_
        rw [dite_eq_left ⟨θ₀, hθ₀S⟩]
        exact div_le_div_of_nonneg_right (Finset.inf'_le _ hθ₀S) (by norm_num)
      have hpos := (Classical.choose_spec (htube_ex θ₀)).1
      linarith
    exact (Classical.choose_spec (htube_ex θ₀)).2 ⟨hθ_ball, hv_ball⟩ hA
  obtain ⟨r_clear, hrc_pos, hrc_lt, hrc_disj⟩ := hrclear_ex
  refine ⟨Ψ_1, K_1, t_min, r_clear, hK1_cpt, hK1_U, hK1_Z, hK1_b, hΨ1_fix,
    hrc_pos, hrc_lt, htmin_mem.1.2, ?_, ?_, hrc_disj⟩
  · rw [← hray_eq t_min htmin_pos.le (by linarith [htmin_mem.1.2])]; exact htmin_mem.2
  · intro t ht0 ht_lt hhit
    have ht_St : t ∈ S_t := ⟨⟨ht0, by linarith [htmin_mem.1.2]⟩, by
      rw [Set.mem_preimage, hray_eq t ht0 (by linarith [htmin_mem.1.2])]; exact hhit⟩
    have hle := htmin_le ht_St
    linarith

/-- **Helper for Theorem B (`exists_push2_drop1_min_4d`)**:
Drops `q_min = (0, 0, y_min, 0)` along `dir = 2` to `(0, 0, 7/4, 0)` via `Φ_drop1`, then extracts the
global `x₂`-minimum `x_min` of `A_4 = Ψ_drop1(Ψ_1(att_a.core))` inside `{x₀² + x₁² + x₂² ≤ 4}`,
together with the local smooth chart `f_4`, `r_f`, `r_st ≤ 1/32`, and all hypotheses of
`exists_local_surface_straighten_fix_x2_4d`! -/
set_option maxHeartbeats 1200000 in
lemma exists_push2_drop1_min_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (att_a : AnnularCInfFramedSphere M ∅)
    (ha_inj : Function.Injective att_a.framing) (ha_reg : att_a.IsRegular)
    (Ψ_1 : ManifoldSmoothIsotopy4D M)
    (e_big : OpenPartialHomeomorph M Euc4)
    (he_big : e_big ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {R_big y_min : ℝ} (hy_gt2 : 2 < y_min) (hR_gt : y_min < R_big)
    (he_tgt : e_big.target = beltAnnDomOf R_big)
    (hq_hit : e_big.symm (WithLp.toLp 2 ![0, 0, y_min, 0]) ∈ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
    (hA3_out2 : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 →
      e_big.symm x ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
    (hA3_ray : ∀ y : ℝ, 2 ≤ y → y < y_min →
      e_big.symm (WithLp.toLp 2 ![0, 0, y, 0]) ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core) :
    ∃ (Φ_drop1 : SmoothAmbientIsotopy4D (beltAnnDomOf R_big)) (K_drop1 : Set Euc4)
      (x_min : Euc4) (θ_min : SphereS2) (r_f r_st : ℝ),
      let Ψ_drop1 : ManifoldSmoothIsotopy4D M := Φ_drop1.liftToManifold e_big he_big (by rw [he_tgt])
      let A_4 : Set M := Ψ_drop1.toGlobal.homeo 1 '' (Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
      let f_4 : Euc 2 → Euc4 := fun z =>
        e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
          (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z))))
      IsCompact K_drop1 ∧ K_drop1 ⊆ beltAnnDomOf R_big ∧
      (∀ x ∈ K_drop1, (5 / 4 : ℝ) ≤ x 2 ∧ |x 3| ≤ 1 / 4) ∧
      (∀ t x, x ∉ K_drop1 → Φ_drop1.toAmbient.homeo t x = x) ∧
      x_min 0 ^ 2 + x_min 1 ^ 2 + x_min 3 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 ∧
      (111 / 64 : ℝ) < x_min 2 ∧ x_min 2 ≤ 7 / 4 ∧
      Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core θ_min)) = e_big.symm x_min ∧
      (∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 → e_big.symm x ∈ A_4 → x_min 2 ≤ x 2) ∧
      0 < r_f ∧ 0 < r_st ∧ r_st ≤ 1 / 32 ∧
      ContDiffOn ℝ ∞ f_4 (Metric.ball 0 r_f) ∧
      f_4 0 = x_min ∧
      Function.Injective (fderiv ℝ f_4 0) ∧
      (∀ z ∈ Metric.ball (0 : Euc 2) r_f, x_min 2 ≤ f_4 z 2) ∧
      (∀ z : Euc 2, (fderiv ℝ f_4 0 z) 2 = 0) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ z ∈ Metric.ball (0 : Euc 2) r_f, ‖f_4 z - x_min‖ < δ → ‖z‖ < ε) ∧
      (∀ z ∈ Metric.ball (0 : Euc 2) r_f,
        Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
          (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z))) ∈ e_big.source ∧
        (if 0 ≤ θ_min.1 2 then -1 / 2 < sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2
         else sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2 < 1 / 2)) ∧
      (∀ x ∈ beltAnnDomOf R_big, ‖x - x_min‖ ≤ r_st → e_big.symm x ∈ A_4 →
        ∃ z ∈ Metric.ball (0 : Euc 2) r_f, f_4 z = x) := by
  let A_3 : Set M := Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core
  have hA3_cpt : IsCompact A_3 :=
    (isCompact_range att_a.core.continuous).image (Ψ_1.toGlobal.homeo 1).continuous
  let r_eps : ℝ := min ((y_min - 2) / 4) (min ((R_big - y_min) / 4) (1 / 256))
  have hreps_pos : 0 < r_eps := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hreps_le1 : r_eps ≤ (y_min - 2) / 4 := min_le_left _ _
  have hreps_le2 : r_eps ≤ (R_big - y_min) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hreps_le3 : r_eps ≤ 1 / 256 := (min_le_right _ _).trans (min_le_right _ _)
  -- Step 1: Compact vertical segment `seg := {(0, 0, y, 0) | y ∈ [27/16, y_min - r_eps]}` avoids `A_3`!
  let seg : Set Euc4 := (fun y : ℝ => WithLp.toLp 2 ![0, 0, y, 0]) '' Set.Icc (27 / 16) (y_min - r_eps)
  have hseg_cpt : IsCompact seg :=
    isCompact_Icc.image ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_const; exact continuous_id; exact continuous_const]))
  have hO3_open : IsOpen (e_big.target ∩ e_big.symm ⁻¹' A_3ᶜ) :=
    e_big.continuousOn_symm.isOpen_inter_preimage e_big.open_target hA3_cpt.isClosed.isOpen_compl
  have hseg_sub : seg ⊆ e_big.target ∩ e_big.symm ⁻¹' A_3ᶜ := by
    rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
    have hy_dom : WithLp.toLp 2 ![(0 : ℝ), 0, y, 0] ∈ beltAnnDomOf R_big :=
      ⟨by change (1 / 4 : ℝ) < 0 ^ 2 + 0 ^ 2 + y ^ 2; nlinarith,
       by change (0 : ℝ) ^ 2 + 0 ^ 2 + y ^ 2 < R_big ^ 2; nlinarith,
       by change |(0 : ℝ)| < Real.pi / 2; rw [abs_zero]; positivity⟩
    refine ⟨by rwa [he_tgt], ?_⟩
    by_cases hy2' : y ≤ 2
    · exact hA3_out2 _ hy_dom (by change (0 : ℝ) ^ 2 + 0 ^ 2 + y ^ 2 ≤ 4; nlinarith)
    · push Not at hy2'
      exact hA3_ray y hy2'.le (by linarith)
  have hseg_tube : ∃ δ > 0, ∀ p ∈ seg, Metric.ball p δ ⊆ e_big.target ∩ e_big.symm ⁻¹' A_3ᶜ := by
    have hcov : ∀ p ∈ seg, ∃ r > 0, Metric.ball p (2 * r) ⊆ e_big.target ∩ e_big.symm ⁻¹' A_3ᶜ := fun p hp => by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO3_open p (hseg_sub hp)
      exact ⟨r / 2, half_pos hr, by rwa [show 2 * (r / 2) = r by ring]⟩
    obtain ⟨S_fin, hS_sub, hS_cov⟩ := hseg_cpt.elim_finite_subcover_image
      (fun p hp => Metric.isOpen_ball (x := p) (ε := Classical.choose (hcov p hp)))
      (fun p hp => mem_biUnion hp (Metric.mem_ball_self (Classical.choose_spec (hcov p hp)).1))
    have hne : S_fin.Nonempty := by
      have h27 : WithLp.toLp 2 ![(0 : ℝ), 0, 27 / 16, 0] ∈ seg := ⟨27 / 16, ⟨le_rfl, by linarith⟩, rfl⟩
      rcases mem_iUnion₂.mp (hS_cov h27) with ⟨p₀, hp₀, _⟩; exact ⟨p₀, hp₀⟩
    let δ : ℝ := S_fin.inf' hne fun p => if hp : p ∈ seg then Classical.choose (hcov p hp) else 1
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun p hp => by
      rw [dite_eq_left (hS_sub hp)]; exact (Classical.choose_spec (hcov p (hS_sub hp))).1
    refine ⟨δ, hδ_pos, fun p hp x hx => ?_⟩
    rcases mem_iUnion₂.mp (hS_cov hp) with ⟨q, hqS, hpq⟩
    have hq_seg : q ∈ seg := hS_sub hqS
    have hδ_le : δ ≤ Classical.choose (hcov q hq_seg) := by
      have h1 := Finset.inf'_le (f := fun p => if hp : p ∈ seg then Classical.choose (hcov p hp) else 1) hqS
      rwa [dite_eq_left hq_seg] at h1
    apply (Classical.choose_spec (hcov q hq_seg)).2
    rw [Metric.mem_ball] at hx hpq ⊢
    calc dist x q ≤ dist x p + dist p q := dist_triangle x p q
      _ < δ + Classical.choose (hcov q hq_seg) := add_lt_add hx hpq
      _ ≤ 2 * Classical.choose (hcov q hq_seg) := by linarith
  obtain ⟨δ_seg, hδseg_pos, hδseg_sub⟩ := hseg_tube
  let r_cyl : ℝ := min (δ_seg / 2) r_eps
  have hrcyl_pos : 0 < r_cyl := lt_min (by positivity) hreps_pos
  have hrcyl_lt_δ : r_cyl < δ_seg := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrcyl_le_eps : r_cyl ≤ r_eps := min_le_right _ _
  have hcyl_avoid : ∀ x : Euc4, x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ≤ r_cyl ^ 2 →
      27 / 16 ≤ x 2 → x 2 ≤ y_min - r_eps → e_big.symm x ∉ A_3 := fun x htr hlo hhi => by
    let p : Euc4 := WithLp.toLp 2 ![0, 0, x 2, 0]
    have hp_seg : p ∈ seg := ⟨x 2, ⟨hlo, hhi⟩, rfl⟩
    have hdist : dist x p < δ_seg := by
      rw [dist_eq_norm]
      have hsq : ‖x - p‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [p, Real.norm_eq_abs, sq_abs]; ring
      have hle : ‖x - p‖ ≤ r_cyl := by nlinarith [norm_nonneg (x - p)]
      linarith
    exact (hδseg_sub p hp_seg hdist).2
  -- Construct `Φ_drop1` pushing `c_min = (0, 0, y_min, 0)` to `(0, 0, 7/4, 0)`!
  let c_min : Euc4 := WithLp.toLp 2 ![0, 0, y_min, 0]
  let K_drop1 : Set Euc4 := {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ≤ r_cyl ^ 2 ∧
    27 / 16 ≤ x 2 ∧ x 2 ≤ y_min + r_cyl}
  have hKdrop1_sub : K_drop1 ⊆ beltAnnDomOf R_big := fun x ⟨h1, h2, h3⟩ => by
    have hx3s : x 3 ^ 2 ≤ r_cyl ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx3_abs : |x 3| ≤ r_cyl := by rw [← sq_abs] at hx3s; nlinarith [abs_nonneg (x 3)]
    refine ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)], ?_, by linarith [Real.two_le_pi]⟩
    have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ r_cyl ^ 2 := by nlinarith [sq_nonneg (x 3)]
    have hr1 : r_cyl ≤ (R_big - y_min) / 4 := hrcyl_le_eps.trans hreps_le2
    nlinarith
  have hKdrop1_cpt : IsCompact K_drop1 := by
    have hcl : IsClosed K_drop1 :=
      (isClosed_le ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
        ((PiLp.continuous_apply 2 _ 3).pow 2)) continuous_const).inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ 2) continuous_const))
    refine (isCompact_closedBall (0 : Euc4) (y_min + 2)).of_isClosed_subset hcl fun x ⟨h1, h2, h3⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 = (x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2) + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg x]
  have hKdrop1_geom : ∀ x ∈ K_drop1, (5 / 4 : ℝ) ≤ x 2 ∧ |x 3| ≤ 1 / 4 := fun x ⟨h1, h2, _⟩ => by
    have hx3s : x 3 ^ 2 ≤ r_cyl ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx3_abs : |x 3| ≤ r_cyl := by rw [← sq_abs] at hx3s; nlinarith [abs_nonneg (x 3)]
    exact ⟨by linarith, by linarith⟩
  have htr2_eq : ∀ x : Euc4, (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i - c_min i) ^ 2) =
      x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 := fun x => by rw [Fin.sum_univ_four]; simp [c_min]; ring
  obtain ⟨Φ_drop1, hdrop1_out, hdrop1_push, hdrop1_bd⟩ :=
    exists_smoothSlabPush4D (U := beltAnnDomOf R_big) c_min (2 : Fin 4)
      (d := 7 / 4 - y_min) (a_lo := 27 / 16) (a_min := 7 / 4) (a_max := y_min) (a_hi := y_min + r_cyl)
      (R_tr := r_cyl) (by norm_num) (by linarith) (by linarith) hrcyl_pos
      (fun x ⟨h1, h2, h3⟩ => hKdrop1_sub ⟨by rwa [← htr2_eq x], h2, h3⟩)
  have hdrop1_fix : ∀ t x, x ∉ K_drop1 → Φ_drop1.toAmbient.homeo t x = x := fun t x hx => by
    apply hdrop1_out t x; rw [htr2_eq x]
    by_contra hall; push Not at hall; exact hx ⟨hall.1, hall.2.1, hall.2.2⟩
  let Ψ_drop1 : ManifoldSmoothIsotopy4D M := Φ_drop1.liftToManifold e_big he_big (by rw [he_tgt])
  let A_4 : Set M := Ψ_drop1.toGlobal.homeo 1 '' A_3
  have hA4_cpt : IsCompact A_4 := hA3_cpt.image (Ψ_drop1.toGlobal.homeo 1).continuous
  have hΨdrop1_fix : ∀ p, p ∉ e_big.symm '' K_drop1 → Ψ_drop1.toGlobal.homeo 1 p = p := fun p hp => by
    by_cases hps : p ∈ e_big.source
    · change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_drop1.toAmbient).homeo 1 p = p
      rw [DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_drop1.toAmbient 1 hps]
      rw [hdrop1_fix 1 (e_big p) (fun h => hp ⟨e_big p, h, e_big.left_inv hps⟩), e_big.left_inv hps]
    · exact DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_drop1.toAmbient 1
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
  have h74_mem : e_big.symm (WithLp.toLp 2 ![0, 0, 7 / 4, 0]) ∈ A_4 := by
    have hc_tgt : c_min ∈ e_big.target := by rw [he_tgt]; exact hKdrop1_sub ⟨by simp [c_min]; positivity, by simp [c_min]; linarith, by simp [c_min]; linarith⟩
    refine ⟨e_big.symm c_min, hq_hit, ?_⟩
    change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_drop1.toAmbient).homeo 1 (e_big.symm c_min) = _
    rw [DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) Φ_drop1.toAmbient 1 hc_tgt]
    have hpush := hdrop1_push c_min (by rw [htr2_eq]; simp [c_min]; positivity)
      (by simp [c_min]; linarith) (by simp [c_min]) (by simp [c_min]) (by simp [c_min]; linarith)
    rw [hpush]; congr 1; ext i; fin_cases i <;> simp [c_min, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
  -- Key property of `A_4`: every `x ∈ beltAnnDomOf R_big` with `x₀²+x₁²+x₂² ≤ 4` and `e_big.symm x ∈ A_4`
  -- came from `K_drop1` with `y_min - r_eps < x_pre 2`, hence `111/64 < x 2` and `x₀²+x₁²+x₃² ≤ r_cyl²`!
  have hA4_in4 : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 → e_big.symm x ∈ A_4 →
      x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ≤ r_cyl ^ 2 ∧ (111 / 64 : ℝ) < x 2 := fun x hx hx4 ⟨p, hp3, hpEq⟩ => by
    have hp_in : p ∈ e_big.symm '' K_drop1 := by
      by_contra hnot
      have hfix := hΨdrop1_fix p hnot
      have hp_eq : p = e_big.symm x := hfix.symm.trans hpEq
      exact hA3_out2 x hx hx4 (hp_eq ▸ hp3)
    rcases hp_in with ⟨x_pre, hxpre_K, rfl⟩
    have hxpre_tgt : x_pre ∈ e_big.target := by rw [he_tgt]; exact hKdrop1_sub hxpre_K
    have hx_eq_img : Φ_drop1.toAmbient.homeo 1 x_pre = x := by
      have h1 : (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_drop1.toAmbient).homeo 1 (e_big.symm x_pre) =
          e_big.symm (Φ_drop1.toAmbient.homeo 1 x_pre) :=
        DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) Φ_drop1.toAmbient 1 hxpre_tgt
      have h2 : e_big.symm (Φ_drop1.toAmbient.homeo 1 x_pre) = e_big.symm x := h1.symm.trans hpEq
      have hdom_img : Φ_drop1.toAmbient.homeo 1 x_pre ∈ beltAnnDomOf R_big := by
        by_contra hnot
        have hnotK : Φ_drop1.toAmbient.homeo 1 x_pre ∉ K_drop1 := fun h => hnot (hKdrop1_sub h)
        -- Actually `Φ_drop1.toAmbient.homeo 1` maps `beltAnnDomOf R_big` into itself (fixes complement)!
        have hfix_inv := hdrop1_fix 1 (Φ_drop1.toAmbient.homeo 1 x_pre) hnotK
        have h3 := (Φ_drop1.toAmbient.homeo 1).injective hfix_inv
        exact hnotK (h3.symm ▸ hxpre_K)
      exact e_big.symm.injOn (by rwa [he_tgt]) (by rwa [he_tgt]) h2
    have hgt : y_min - r_eps < x_pre 2 := by
      by_contra hle; push Not at hle
      exact hcyl_avoid x_pre hxpre_K.1 hxpre_K.2.1 hle hp3
    have hbd := hdrop1_bd x_pre
    rw [hx_eq_img] at hbd
    have h0 : x 0 = x_pre 0 := hbd.2.2 0 (by decide)
    have h1 : x 1 = x_pre 1 := hbd.2.2 1 (by decide)
    have h3 : x 3 = x_pre 3 := hbd.2.2 3 (by decide)
    have hmin : min (0 : ℝ) (7 / 4 - y_min) = 7 / 4 - y_min := min_eq_right (by linarith)
    rw [hmin] at hbd
    refine ⟨by rw [h0, h1, h3]; exact hxpre_K.1, ?_⟩
    linarith
  -- Step 2: Global minimum `x_min` of `x ↦ x 2` on `S_low`!
  let B_low : Set Euc4 := {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ≤ r_cyl ^ 2 ∧
    111 / 64 ≤ x 2 ∧ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4}
  have hBlow_sub : B_low ⊆ beltAnnDomOf R_big := fun x ⟨h1, h2, h3⟩ => by
    have hx3s : x 3 ^ 2 ≤ r_cyl ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx3_abs : |x 3| ≤ r_cyl := by rw [← sq_abs] at hx3s; nlinarith [abs_nonneg (x 3)]
    exact ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)], by nlinarith, by linarith [Real.two_le_pi]⟩
  have hBlow_cpt : IsCompact B_low := by
    have hcl : IsClosed B_low :=
      (isClosed_le ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
        ((PiLp.continuous_apply 2 _ 3).pow 2)) continuous_const).inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)).inter
        (isClosed_le ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
          ((PiLp.continuous_apply 2 _ 2).pow 2)) continuous_const))
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun x ⟨h1, _, h3⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + x 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]; ring
    have hx3s : x 3 ^ 2 ≤ r_cyl ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    nlinarith [norm_nonneg x]
  let S_low : Set Euc4 := B_low ∩ e_big.symm ⁻¹' A_4
  have hSlow_cpt : IsCompact S_low := by
    have hcl : IsClosed (e_big.target ∩ e_big.symm ⁻¹' A_4) → IsCompact S_low := fun _ => by
      -- Since `B_low ⊆ e_big.target` and `e_big.symm` is continuous on `B_low`:
      have hcont : ContinuousOn e_big.symm B_low := e_big.continuousOn_symm.mono (by rw [he_tgt]; exact hBlow_sub)
      exact hBlow_cpt.of_isClosed_subset (hBlow_cpt.isClosed.inter (by
        --Wait: `S_low = B_low ∩ e_big.symm ⁻¹' A_4` is closed in `B_low`, hence closed in `Euc4`!
        have hsub : B_low ⊆ e_big.target := by rw [he_tgt]; exact hBlow_sub
        have hcl_B : IsClosed {x : B_low | e_big.symm x.1 ∈ A_4} :=
          hA4_cpt.isClosed.preimage (e_big.continuousOn_symm.comp_continuous continuous_subtype_val fun x => hsub x.2)
        have himg : S_low = Subtype.val '' {x : B_low | e_big.symm x.1 ∈ A_4} := by
          ext x; constructor
          · intro ⟨hxB, hxA⟩; exact ⟨⟨x, hxB⟩, hxA, rfl⟩
          · rintro ⟨⟨x, hxB⟩, hxA, rfl⟩; exact ⟨hxB, hxA⟩
        rw [himg]
        exact (hBlow_cpt.isClosed.isClosedMap_subtype_val _ hcl_B))) Set.inter_subset_left
    -- Direct 4-line proof without the unused implication:
    have hsub : B_low ⊆ e_big.target := by rw [he_tgt]; exact hBlow_sub
    have hcl_B : IsClosed {x : B_low | e_big.symm x.1 ∈ A_4} :=
      hA4_cpt.isClosed.preimage (e_big.continuousOn_symm.comp_continuous continuous_subtype_val fun x => hsub x.2)
    have himg : S_low = Subtype.val '' {x : B_low | e_big.symm x.1 ∈ A_4} := by
      ext x; constructor
      · intro ⟨hxB, hxA⟩; exact ⟨⟨x, hxB⟩, hxA, rfl⟩
      · rintro ⟨⟨x, hxB⟩, hxA, rfl⟩; exact ⟨hxB, hxA⟩
    have hS_cl : IsClosed S_low := by rw [himg]; exact hBlow_cpt.isClosed.isClosedMap_subtype_val _ hcl_B
    exact hBlow_cpt.of_isClosed_subset hS_cl Set.inter_subset_left
  have hSlow_ne : S_low.Nonempty := ⟨WithLp.toLp 2 ![0, 0, 7 / 4, 0],
    ⟨⟨by simp; positivity, by simp; norm_num, by simp; norm_num⟩, h74_mem⟩⟩
  obtain ⟨x_min, hxmin_mem, hxmin_le⟩ :=
    hSlow_cpt.exists_isMinOn hSlow_ne (PiLp.continuous_apply 2 _ 2).continuousOn
  have hxmin_dom : x_min ∈ beltAnnDomOf R_big := hBlow_sub hxmin_mem.1
  have hxmin_tgt : x_min ∈ e_big.target := by rwa [he_tgt]
  have hxmin_in4 := hA4_in4 x_min hxmin_dom hxmin_mem.1.2.2 hxmin_mem.2
  have hxmin_tr : x_min 0 ^ 2 + x_min 1 ^ 2 + x_min 3 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by
    nlinarith [hxmin_in4.1, hrcyl_pos, hrcyl_le_eps, hreps_le3]
  have hxmin_lo : (111 / 64 : ℝ) < x_min 2 := hxmin_in4.2
  have hxmin_hi : x_min 2 ≤ 7 / 4 := by
    have h1 := hxmin_le (show WithLp.toLp 2 ![(0 : ℝ), 0, 7 / 4, 0] ∈ S_low from
      ⟨⟨by simp; positivity, by simp; norm_num, by simp; norm_num⟩, h74_mem⟩)
    simpa using h1
  have hA4_min : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 → e_big.symm x ∈ A_4 →
      x_min 2 ≤ x 2 := fun x hx hx4 hxA => by
    have hin := hA4_in4 x hx hx4 hxA
    exact hxmin_le ⟨⟨hin.1, hin.2.le, hx4⟩, hxA⟩
  rcases hxmin_mem.2 with ⟨_, ⟨_, ⟨θ_min, rfl⟩, rfl⟩, hθmin_eq⟩
  -- Define `f_4 : Euc 2 → Euc4` and find `r_f`, `r_st`!
  let Ψ_14 : ManifoldSmoothIsotopy4D M := Ψ_1.trans Ψ_drop1
  have hΨ14_one : ∀ p : M, Ψ_14.toGlobal.homeo 1 p = Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 p) := fun p => by
    unfold Ψ_14 ManifoldSmoothIsotopy4D.trans GlobalIsotopy.trans GlobalIsotopy.homeo; dsimp only
    rw [if_neg (by change ¬((1 : ℝ) ≤ 1 / 2); norm_num)]
    have h1 : (⟨2 * (1 : ℝ) - 1, by norm_num, by norm_num⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
    rw [h1]
  let f_4 : Euc 2 → Euc4 := fun z =>
    e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
      (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z))))
  have hf4_0 : f_4 0 = x_min := by
    change e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
      (att_a.extMap (sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + 0), 0)))) = x_min
    rw [add_zero, sphereLocalParam4D_coord, att_a.extMap_eq]
    change e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core θ_min))) = x_min
    rw [hθmin_eq, e_big.right_inv hxmin_tgt]
  have hloc_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (fun z : Euc 2 => Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
        (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z)))) := by
    refine Ψ_drop1.contMDiff_one.comp (Ψ_1.contMDiff_one.comp ?_)
    unfold annularLocalCoreMap4D
    exact att_a.contMDiffOn_extMap.comp_contMDiff
      (((contDiff_sphereLocalParam4D_ann θ_min).comp (contDiff_const.add contDiff_id)).prodMk contDiff_const).contMDiff
      fun z => mem_annularSphereDomain_of_sphere ⟨_, sphereLocalParam4D_mem_sphere θ_min _⟩ 0
  have h0_src : Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
      (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + 0))) ∈ e_big.source := by
    change Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
      (att_a.extMap (sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + 0), 0))) ∈ e_big.source
    rw [add_zero, sphereLocalParam4D_coord, att_a.extMap_eq]
    change Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core θ_min)) ∈ e_big.source
    rw [hθmin_eq]; exact e_big.map_target hxmin_tgt
  have hf4_cd0 : ContDiffAt ℝ ∞ f_4 0 :=
    contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas he_big).contMDiffAt
      (e_big.open_source.mem_nhds h0_src)).comp 0 hloc_sm.contMDiffAt)
  let U_good : Set (Euc 2) :=
    ((fun z : Euc 2 => Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
        (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z)))) ⁻¹' e_big.source) ∩
    {z : Euc 2 | (if 0 ≤ θ_min.1 2 then -1 / 2 < sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2
                  else sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2 < 1 / 2)}
  have hUgood_open : IsOpen U_good := by
    refine (e_big.open_source.preimage hloc_sm.continuous).inter ?_
    have hcont_p : Continuous (fun z : Euc 2 => sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2) :=
      (PiLp.continuous_apply 2 _ 2).comp ((contDiff_sphereLocalParam4D_ann θ_min).continuous.comp (continuous_const.add continuous_id))
    split_ifs
    · exact isOpen_Ioi.preimage hcont_p
    · exact isOpen_Iio.preimage hcont_p
  have h0_Ugood : (0 : Euc 2) ∈ U_good := ⟨h0_src, by rw [add_zero, sphereLocalParam4D_coord]; split_ifs <;> linarith⟩
  obtain ⟨U_cd, hUcd_nhds, hUcd_cd⟩ := hf4_cd0.contDiffOn (m := ∞) (by simp)
  have hball4_nhds : {z : Euc 2 | f_4 z 0 ^ 2 + f_4 z 1 ^ 2 + f_4 z 2 ^ 2 < 4} ∈ 𝓝 (0 : Euc 2) := by
    have hcont : ContinuousAt (fun z : Euc 2 => f_4 z 0 ^ 2 + f_4 z 1 ^ 2 + f_4 z 2 ^ 2) 0 :=
      ((((PiLp.continuous_apply 2 _ 0).continuousAt.comp hf4_cd0.continuousAt).pow 2).add
        (((PiLp.continuous_apply 2 _ 1).continuousAt.comp hf4_cd0.continuousAt).pow 2)).add
        (((PiLp.continuous_apply 2 _ 2).continuousAt.comp hf4_cd0.continuousAt).pow 2)
    refine hcont.eventually (isOpen_Iio.mem_nhds ?_)
    change f_4 0 0 ^ 2 + f_4 0 1 ^ 2 + f_4 0 2 ^ 2 < 4
    rw [hf4_0]; nlinarith [sq_nonneg (x_min 3)]
  obtain ⟨r_f_big, hrfbig_pos, hrfbig_sub⟩ := Metric.mem_nhds_iff.mp
    ((hUgood_open.mem_nhds h0_Ugood).inter (hUcd_nhds.inter hball4_nhds))
  let r_f : ℝ := r_f_big / 2
  have hrf_pos : 0 < r_f := half_pos hrfbig_pos
  have hrf_cl_sub : Metric.closedBall (0 : Euc 2) r_f ⊆ Metric.ball (0 : Euc 2) r_f_big :=
    Metric.closedBall_subset_ball (by dsimp only [r_f]; linarith)
  have hf4_cd : ContDiffOn ℝ ∞ f_4 (Metric.ball 0 r_f) :=
    hUcd_cd.mono fun z hz => (hrfbig_sub (hrf_cl_sub (Metric.ball_subset_closedBall hz))).2.1
  have hf4_good : ∀ z ∈ Metric.closedBall (0 : Euc 2) r_f,
      Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
        (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z))) ∈ e_big.source ∧
      (if 0 ≤ θ_min.1 2 then -1 / 2 < sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2
       else sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) 2 < 1 / 2) ∧
      f_4 z 0 ^ 2 + f_4 z 1 ^ 2 + f_4 z 2 ^ 2 < 4 := fun z hz => by
    have h := hrfbig_sub (hrf_cl_sub hz)
    exact ⟨h.1.1, h.1.2, h.2.2⟩
  have hf4_min : ∀ z ∈ Metric.ball (0 : Euc 2) r_f, x_min 2 ≤ f_4 z 2 := fun z hz => by
    have hg := hf4_good z (Metric.ball_subset_closedBall hz)
    have hdom : f_4 z ∈ beltAnnDomOf R_big := by rw [← he_tgt]; exact e_big.map_source hg.1
    have hmem : e_big.symm (f_4 z) ∈ A_4 := by
      rw [e_big.left_inv hg.1]
      exact ⟨Ψ_1.toGlobal.homeo 1 (att_a.core ⟨sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z),
        sphereLocalParam4D_mem_sphere θ_min _⟩), ⟨_, ⟨_, rfl⟩, rfl⟩, by
        congr 2; exact att_a.extMap_eq _ 0⟩
    exact hA4_min (f_4 z) hdom hg.2.2.le hmem
  have hf4_horz : ∀ z : Euc 2, (fderiv ℝ f_4 0 z) 2 = 0 := by
    have hmin_loc : IsLocalMin (fun z : Euc 2 => f_4 z 2) 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrf_pos)] with z hz
      rw [hf4_0]; exact hf4_min z hz
    have hfd : HasFDerivAt (fun z : Euc 2 => f_4 z 2)
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).comp (fderiv ℝ f_4 0)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp 0
        (hf4_cd0.differentiableAt (by simp)).hasFDerivAt
    have h0 := hmin_loc.hasFDerivAt_eq_zero hfd
    intro z
    have := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L z) h0
    simpa using this
  have hf4_inj_cl : Set.InjOn f_4 (Metric.closedBall (0 : Euc 2) r_f) := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := (hf4_good z₁ hz₁).1
    have h2 := (hf4_good z₂ hz₂).1
    have hM := e_big.injOn h1 h2 hEq
    have hcore := (Ψ_1.toGlobal.homeo 1).injective ((Ψ_drop1.toGlobal.homeo 1).injective hM)
    have hcore1 : annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z₁) =
        att_a.core ⟨sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z₁), sphereLocalParam4D_mem_sphere θ_min _⟩ :=
      att_a.extMap_eq _ 0
    have hcore2 : annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z₂) =
        att_a.core ⟨sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z₂), sphereLocalParam4D_mem_sphere θ_min _⟩ :=
      att_a.extMap_eq _ 0
    rw [hcore1, hcore2] at hcore
    have hθ := congrArg (fun p : SphereS2 × ClosedD2 => p.1.1) (ha_inj hcore)
    have hcoord := congrArg (sphereLocalInv4D θ_min) hθ
    rw [sphereLocalInv4D_sphereLocalParam4D_self, sphereLocalInv4D_sphereLocalParam4D_self] at hcoord
    exact add_left_cancel hcoord
  have hf4_closed : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ Metric.ball (0 : Euc 2) r_f, ‖f_4 z - x_min‖ < δ → ‖z‖ < ε := fun ε hε => by
    let K_ε : Set (Euc 2) := Metric.closedBall (0 : Euc 2) r_f \ Metric.ball (0 : Euc 2) ε
    have hKε_cpt : IsCompact K_ε := (isCompact_closedBall 0 r_f).diff Metric.isOpen_ball
    by_cases hne : K_ε.Nonempty
    · have hcont : ContinuousOn (fun z : Euc 2 => ‖f_4 z - x_min‖) K_ε := by
        have hf4_cont_cl : ContinuousOn f_4 (Metric.closedBall 0 r_f) :=
          (hUcd_cd.mono fun z hz => (hrfbig_sub (hrf_cl_sub hz)).2.1).continuousOn
        exact (hf4_cont_cl.mono Set.diff_subset |>.sub continuousOn_const).norm
      obtain ⟨z₀, hz₀_mem, hz₀_le⟩ := hKε_cpt.exists_isMinOn hne hcont
      have hpos : 0 < ‖f_4 z₀ - x_min‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro hEq
        have hz₀_0 := hf4_inj_cl hz₀_mem.1 (Metric.mem_closedBall_self hrf_pos.le) (hEq.trans hf4_0.symm)
        exact hz₀_mem.2 (hz₀_0 ▸ Metric.mem_ball_self hε)
      refine ⟨‖f_4 z₀ - x_min‖, hpos, fun z hz hlt => ?_⟩
      by_contra hge; push Not at hge
      have hz_K : z ∈ K_ε := ⟨Metric.ball_subset_closedBall hz, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
      linarith [hz₀_le hz_K]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun z hz _ => ?_⟩
      by_contra hge; push Not at hge
      have hz_K : z ∈ K_ε := ⟨Metric.ball_subset_closedBall hz, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
      rw [hne] at hz_K; exact hz_K
  have hf4_inj : Function.Injective (fderiv ℝ f_4 0) := by
    let p₀ := att_a.core θ_min
    let ch₀ := chartAt Euc4 p₀
    have hch₀ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p₀
    let G_ch : Euc4 → Euc4 := e_big ∘ (Ψ_14.toGlobal.homeo 1) ∘ ch₀.symm
    let G_inv : Euc4 → Euc4 := ch₀ ∘ (Ψ_14.toGlobal.homeo 1).symm ∘ e_big.symm
    have hpm_src : Ψ_14.toGlobal.homeo 1 p₀ ∈ e_big.source := by
      rw [hΨ14_one, hθmin_eq]; exact e_big.map_target hxmin_tgt
    have hG_cd : ContDiffAt ℝ ∞ G_ch (ch₀ p₀) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch₀.symm (ch₀ p₀) :=
        (contMDiffOn_symm_of_mem_maximalAtlas hch₀).contMDiffAt
          (ch₀.open_target.mem_nhds (ch₀.map_source (mem_chart_source Euc4 p₀)))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ_14.toGlobal.homeo 1) (ch₀.symm (ch₀ p₀)) :=
        Ψ_14.contMDiff_one.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_big (Ψ_14.toGlobal.homeo 1 (ch₀.symm (ch₀ p₀))) :=
        (contMDiffOn_of_mem_maximalAtlas he_big).contMDiffAt
          (e_big.open_source.mem_nhds (by rwa [ch₀.left_inv (mem_chart_source Euc4 p₀)]))
      exact contMDiffAt_iff_contDiffAt.mp (h3.comp (ch₀ p₀) (h2.comp (ch₀ p₀) h1))
    have hGinv_cd : ContDiffAt ℝ ∞ G_inv (G_ch (ch₀ p₀)) := by
      have hGpt : G_ch (ch₀ p₀) = x_min := by
        change e_big (Ψ_14.toGlobal.homeo 1 (ch₀.symm (ch₀ p₀))) = x_min
        rw [ch₀.left_inv (mem_chart_source Euc4 p₀), hΨ14_one, hθmin_eq, e_big.right_inv hxmin_tgt]
      rw [hGpt]
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_big.symm x_min :=
        (contMDiffOn_symm_of_mem_maximalAtlas he_big).contMDiffAt (e_big.open_target.mem_nhds hxmin_tgt)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ_14.toGlobal.homeo 1).symm (e_big.symm x_min) :=
        Ψ_14.contMDiff_one_symm.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch₀ ((Ψ_14.toGlobal.homeo 1).symm (e_big.symm x_min)) :=
        (contMDiffOn_of_mem_maximalAtlas hch₀).contMDiffAt (ch₀.open_source.mem_nhds (by
          rw [← hθmin_eq, ← hΨ14_one, (Ψ_14.toGlobal.homeo 1).symm_apply_apply]; exact mem_chart_source Euc4 p₀))
      exact contMDiffAt_iff_contDiffAt.mp (h3.comp x_min (h2.comp x_min h1))
    have hG_left : (G_inv ∘ G_ch) =ᶠ[𝓝 (ch₀ p₀)] id := by
      have h1 : ∀ᶠ z in 𝓝 (ch₀ p₀), z ∈ ch₀.target := ch₀.open_target.mem_nhds (ch₀.map_source (mem_chart_source Euc4 p₀))
      have h2 : ∀ᶠ z in 𝓝 (ch₀ p₀), Ψ_14.toGlobal.homeo 1 (ch₀.symm z) ∈ e_big.source :=
        ((Ψ_14.toGlobal.homeo 1).continuous.continuousAt.comp
          (ch₀.continuousOn_symm.continuousAt (ch₀.open_target.mem_nhds (ch₀.map_source (mem_chart_source Euc4 p₀))))).eventually
          (by rw [ch₀.left_inv (mem_chart_source Euc4 p₀)]; exact e_big.open_source.mem_nhds hpm_src)
      filter_upwards [h1, h2] with z hz1 hz2
      change ch₀ ((Ψ_14.toGlobal.homeo 1).symm (e_big.symm (e_big (Ψ_14.toGlobal.homeo 1 (ch₀.symm z))))) = z
      rw [e_big.left_inv hz2, (Ψ_14.toGlobal.homeo 1).symm_apply_apply, ch₀.right_inv hz1]
    have hG_inj : Function.Injective (fderiv ℝ G_ch (ch₀ p₀)) := by
      have hcomp := fderiv_comp (ch₀ p₀) (hGinv_cd.differentiableAt (by simp)) (hG_cd.differentiableAt (by simp))
      have hid : fderiv ℝ (G_inv ∘ G_ch) (ch₀ p₀) = ContinuousLinearMap.id ℝ Euc4 := by
        rw [hG_left.fderiv_eq, (hasFDerivAt_id (ch₀ p₀)).fderiv]
      intro a b hEq
      have h1 := congrArg (fderiv ℝ G_inv (G_ch (ch₀ p₀))) hEq
      change ((fderiv ℝ G_inv (G_ch (ch₀ p₀))).comp (fderiv ℝ G_ch (ch₀ p₀))) a =
        ((fderiv ℝ G_inv (G_ch (ch₀ p₀))).comp (fderiv ℝ G_ch (ch₀ p₀))) b at h1
      rw [← hcomp, hid] at h1; exact h1
    let emb2 : Euc 2 →L[ℝ] Euc4 :=
      euc4ProdCLEStep2.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
    have hemb2_inj : Function.Injective emb2 := fun a b hEq => congrArg Prod.fst (euc4ProdCLEStep2.symm.injective hEq)
    let g : Euc 2 → Euc4 := fun u => euc2ProdToEuc4 (sphereLocalCoord4D θ_min + u, 0)
    have hf4_ev : f_4 =ᶠ[𝓝 (0 : Euc 2)] G_ch ∘ ((ch₀ ∘ annularLocalFramedMap4D att_a θ_min) ∘ g) := by
      have hcont : ContinuousAt (fun u : Euc 2 => annularLocalFramedMap4D att_a θ_min (g u)) 0 :=
        (contMDiffAt_annularLocalFramedMap4D att_a θ_min).continuousAt.comp
          (by change ContinuousAt g 0; exact (euc4ProdCLEStep2.symm.continuous.comp
            ((continuous_const.add continuous_id).prodMk continuous_const)).continuousAt)
      filter_upwards [hcont.eventually (by
        have h0 : annularLocalFramedMap4D att_a θ_min (g 0) = p₀ := by
          change att_a.extMap (sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + 0), 0) = p₀
          rw [add_zero, sphereLocalParam4D_coord, att_a.extMap_eq]; rfl
        rw [h0]; exact ch₀.open_source.mem_nhds (mem_chart_source Euc4 p₀))] with u hu
      change e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (annularLocalFramedMap4D att_a θ_min (g u)))) =
        e_big (Ψ_14.toGlobal.homeo 1 (ch₀.symm (ch₀ (annularLocalFramedMap4D att_a θ_min (g u)))))
      rw [ch₀.left_inv hu, hΨ14_one]
    have hg_fd : HasFDerivAt g emb2 0 := by
      have hsum : g = fun u => euc2ProdToEuc4 (sphereLocalCoord4D θ_min, 0) + emb2 u := by
        ext u; dsimp only [g, emb2]; rw [← map_add]; congr 1; ext <;> simp
      rw [hsum]; exact (hasFDerivAt_const _ 0).add emb2.hasFDerivAt |>.congr_fderiv (by simp)
    have hg0 : g 0 = euc2ProdToEuc4 (sphereLocalCoord4D θ_min, 0) := by simp [g]
    have h0_pt : (ch₀ ∘ annularLocalFramedMap4D att_a θ_min) (g 0) = ch₀ p₀ := by
      change ch₀ (att_a.extMap (sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + 0), 0)) = ch₀ p₀
      rw [add_zero, sphereLocalParam4D_coord, att_a.extMap_eq]; rfl
    have hfd_inner : fderiv ℝ ((ch₀ ∘ annularLocalFramedMap4D att_a θ_min) ∘ g) 0 =
        (fderiv ℝ (ch₀ ∘ annularLocalFramedMap4D att_a θ_min) (g 0)).comp emb2 := by
      have h1 := fderiv_comp 0
        (by rw [hg0]; exact (contDiffAt_chart_annularLocalFramedMap4D att_a θ_min).differentiableAt (by simp))
        hg_fd.differentiableAt
      rw [hg_fd.fderiv] at h1; exact h1
    have hfd_tot : fderiv ℝ f_4 0 = (fderiv ℝ G_ch (ch₀ p₀)).comp
        ((fderiv ℝ (ch₀ ∘ annularLocalFramedMap4D att_a θ_min) (g 0)).comp emb2) := by
      rw [hf4_ev.fderiv_eq, fderiv_comp 0 (by rw [h0_pt]; exact hG_cd.differentiableAt (by simp))
        (((by rw [hg0]; exact (contDiffAt_chart_annularLocalFramedMap4D att_a θ_min).differentiableAt (by simp)) :
          DifferentiableAt ℝ _ (g 0)).comp 0 hg_fd.differentiableAt), h0_pt, hfd_inner]
    rw [hfd_tot]
    exact hG_inj.comp ((by rw [hg0]; exact (ha_reg θ_min).1).comp hemb2_inj)
  -- Find `r_st ≤ 1/32` so `e_big.symm '' closedBall x_min r_st` meets `A_4` ONLY inside `f_4 '' ball 0 r_f`!
  let V_θ : Set SphereS2 := {θ : SphereS2 |
    (if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2) ∧
    sphereLocalInv4D θ_min θ.1 - sphereLocalCoord4D θ_min ∈ Metric.ball (0 : Euc 2) r_f}
  have hVθ_open : IsOpen V_θ := by
    have h1 : IsOpen {θ : SphereS2 | if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2} := by
      split_ifs
      · exact isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
      · exact isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
    have hcont : ContinuousOn (fun θ : SphereS2 => sphereLocalInv4D θ_min θ.1 - sphereLocalCoord4D θ_min)
        {θ : SphereS2 | if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2} := fun θ hθ =>
      (((contDiffAt_sphereLocalInv4D_of_mem (θ := θ_min) (x := θ.1) hθ).continuousAt.comp
        continuous_subtype_val.continuousAt).sub continuousAt_const).continuousWithinAt
    exact hcont.isOpen_inter_preimage h1 Metric.isOpen_ball
  have hθm_Vθ : θ_min ∈ V_θ := ⟨by split_ifs <;> linarith, by rw [sphereLocalInv4D_self, sub_self]; exact Metric.mem_ball_self hrf_pos⟩
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hKfar_cl : IsClosed ((Ψ_drop1.toGlobal.homeo 1 ∘ Ψ_1.toGlobal.homeo 1 ∘ att_a.core) '' V_θᶜ) :=
    (hVθ_open.isClosed_compl.isCompact.image
      ((Ψ_drop1.toGlobal.homeo 1).continuous.comp ((Ψ_1.toGlobal.homeo 1).continuous.comp att_a.core.continuous))).isClosed
  have hxmin_notKfar : e_big.symm x_min ∉ (Ψ_drop1.toGlobal.homeo 1 ∘ Ψ_1.toGlobal.homeo 1 ∘ att_a.core) '' V_θᶜ := by
    rintro ⟨θ, hθ, hEq⟩
    have hθ_eq : θ = θ_min := congrArg Prod.fst (ha_inj ((Ψ_1.toGlobal.homeo 1).injective
      ((Ψ_drop1.toGlobal.homeo 1).injective (hEq.trans hθmin_eq.symm))))
    exact hθ (hθ_eq ▸ hθm_Vθ)
  obtain ⟨r_far4, hrfar4_pos, hrfar4_sub⟩ := Metric.isOpen_iff.mp
    (e_big.continuousOn_symm.isOpen_inter_preimage e_big.open_target hKfar_cl.isOpen_compl) x_min
    ⟨hxmin_tgt, hxmin_notKfar⟩
  let r_st : ℝ := min (1 / 32) (r_far4 / 2)
  have hrst_pos : 0 < r_st := lt_min (by norm_num) (by positivity)
  refine ⟨Φ_drop1, K_drop1, x_min, θ_min, r_f, r_st, hKdrop1_cpt, hKdrop1_sub, hKdrop1_geom, hdrop1_fix,
    hxmin_tr, hxmin_lo, hxmin_hi, hθmin_eq, hA4_min, hrf_pos, hrst_pos, min_le_left _ _,
    hf4_cd, hf4_0, hf4_inj, hf4_min, hf4_horz, hf4_closed,
    fun z hz => ⟨(hf4_good z (Metric.ball_subset_closedBall hz)).1, (hf4_good z (Metric.ball_subset_closedBall hz)).2.1⟩,
    fun x hx hx_dist hxA => ?_⟩
  rcases hxA with ⟨_, ⟨_, ⟨θ, rfl⟩, rfl⟩, hθEq⟩
  have hθ_V : θ ∈ V_θ := by
    by_contra hnot
    have hball_mem : x ∈ Metric.ball x_min r_far4 := by
      rw [Metric.mem_ball, dist_eq_norm]; have : r_st ≤ r_far4 / 2 := min_le_right _ _; linarith
    exact (hrfar4_sub hball_mem).2 ⟨θ, hnot, hθEq⟩
  let z : Euc 2 := sphereLocalInv4D θ_min θ.1 - sphereLocalCoord4D θ_min
  refine ⟨z, hθ_V.2, ?_⟩
  have hparam : sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z) = θ.1 := by
    dsimp only [z]; rw [add_sub_cancel]; exact sphereLocalParam4D_sphereLocalInv4D θ_min θ.2 hθ_V.1
  have hcore_eq : annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z) = att_a.core θ := by
    change att_a.extMap (sphereLocalParam4D θ_min (sphereLocalCoord4D θ_min + z), 0) = att_a.core θ
    rw [hparam]; exact att_a.extMap_eq θ 0
  change e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z)))) = x
  rw [hcore_eq, hθEq, e_big.right_inv (by rwa [he_tgt])]

/-- **Theorem B (`exists_push2_in_extendedBelt_4d`)**:
Inside the single extended belt chart `e_big` (`target = beltAnnDomOf R_big`, `2 < y_min < R_big`),
drops `q_min = (0, 0, y_min, 0)` to `(0, 0, 7/4, 0)`, takes the global `x₂`-minimum `x_min`, straightens
while preserving `x_min 2 ≤ x 2`, adjusts orientation via optional `smoothGivensRot4D 0 3 π` (fixing `x 2`),
horizontally centers `(x_min 0, x_min 1, x_min 2, x_min 3) ↦ (0, 0, x_min 2, 0)` (fixing `x 2`),
expands the isolated flat disc radially to `3/32`, and drops `x₀² + x₁² ≤ (1/16)²` down to `x₂ = 13/8` —
supported strictly inside `{x ∈ beltAnnDomOf R_big | x 2 ≥ 5 / 4 ∧ |x 3| ≤ 1 / 4}`! -/
set_option maxHeartbeats 1600000 in
theorem exists_push2_in_extendedBelt_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (att_a : AnnularCInfFramedSphere M ∅)
    (ha_inj : Function.Injective att_a.framing) (ha_reg : att_a.IsRegular)
    (Ψ_1 : ManifoldSmoothIsotopy4D M) (pos : Bool)
    (e_big : OpenPartialHomeomorph M Euc4)
    (he_big : e_big ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {R_big y_min : ℝ} (hy_gt2 : 2 < y_min) (hR_gt : y_min < R_big)
    (he_tgt : e_big.target = beltAnnDomOf R_big)
    (hq_hit : e_big.symm (WithLp.toLp 2 ![0, 0, y_min, 0]) ∈ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
    (hA3_out2 : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 →
      e_big.symm x ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core)
    (hA3_ray : ∀ y : ℝ, 2 ≤ y → y < y_min →
      e_big.symm (WithLp.toLp 2 ![0, 0, y, 0]) ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core) :
    let sp : SphereS2 := ⟨WithLp.toLp 2 ![0, 0, -1], by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]⟩
    ∃ (Φ_2 : SmoothAmbientIsotopy4D (beltAnnDomOf R_big)) (K_2_euc : Set Euc4)
      (θ_min : SphereS2) (h_cap : Euc 2 → Euc 2),
      IsCompact K_2_euc ∧ K_2_euc ⊆ beltAnnDomOf R_big ∧
      (∀ x ∈ K_2_euc, (5 / 4 : ℝ) ≤ x 2 ∧ |x 3| ≤ 1 / 4) ∧
      (∀ t x, x ∉ K_2_euc → Φ_2.toAmbient.homeo t x = x) ∧
      ContDiffOn ℝ ∞ h_cap (Metric.ball 0 (3 / 32)) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) (1 / 16),
        let p_u := Ψ_1.toGlobal.homeo 1 (att_a.core ⟨sphereLocalParam4D θ_min (h_cap u),
          sphereLocalParam4D_mem_sphere θ_min (h_cap u)⟩)
        (Φ_2.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 p_u =
          e_big.symm (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0])) ∧
      (∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), Function.Bijective (fderiv ℝ h_cap u)) ∧
      (∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
        (if 0 ≤ θ_min.1 2 then -1 / 2 < sphereLocalParam4D θ_min (h_cap u) 2
         else sphereLocalParam4D θ_min (h_cap u) 2 < 1 / 2) ∧
        sphereLocalInv4D θ_min (sphereLocalParam4D θ_min (h_cap u)) = h_cap u) ∧
      (0 < LinearMap.det (fderiv ℝ (fun v => sphereLocalInv4D sp (capRayMap v)) 0).toLinearMap *
           LinearMap.det (fderiv ℝ h_cap 0).toLinearMap ↔ pos = true) ∧
      (∀ (θ : SphereS2) (x : Euc4), x ∈ beltAnnDomOf R_big →
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 → |x 3| ≤ Real.pi / 4 →
        (Φ_2.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1
          (Ψ_1.toGlobal.homeo 1 (att_a.core θ)) = e_big.symm x →
        (∃ u ∈ Metric.closedBall (0 : Euc 2) (1 / 16),
          θ.1 = sphereLocalParam4D θ_min (h_cap u) ∧ x = WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) ∨
        ((13 / 8 : ℝ) ≤ x 2 ∧ ((1 / 16 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ∨ 105 / 64 < x 2))) := by
  intro sp
  obtain ⟨Φ_drop1, K_drop1, x_min, θ_min, r_f, r_st,
    hKdrop1_cpt, hKdrop1_sub, hKdrop1_geom, hdrop1_fix,
    hxmin_tr, hxmin_lo, hxmin_hi, hθmin_eq, hA4_min,
    hrf_pos, hrst_pos, hrst_le, hf4_cd, hf4_0, hf4_inj, hf4_min, hf4_horz, hf4_closed,
    hf4_good, hA4_near⟩ :=
    exists_push2_drop1_min_4d att_a ha_inj ha_reg Ψ_1 e_big he_big hy_gt2 hR_gt he_tgt hq_hit hA3_out2 hA3_ray
  let Ψ_drop1 : ManifoldSmoothIsotopy4D M := Φ_drop1.liftToManifold e_big he_big (by rw [he_tgt])
  let A_3 : Set M := Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core
  let A_4 : Set M := Ψ_drop1.toGlobal.homeo 1 '' A_3
  let f_4 : Euc 2 → Euc4 := fun z =>
    e_big (Ψ_drop1.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1
      (annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + z))))
  have hxmin_abs0 : |x_min 0| ≤ 1 / 256 := by
    have : x_min 0 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x_min 1), sq_nonneg (x_min 3)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (x_min 0)]
  have hxmin_abs1 : |x_min 1| ≤ 1 / 256 := by
    have : x_min 1 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x_min 0), sq_nonneg (x_min 3)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (x_min 1)]
  have hxmin_abs3 : |x_min 3| ≤ 1 / 256 := by
    have : x_min 3 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x_min 0), sq_nonneg (x_min 1)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (x_min 3)]
  -- Shared compact support box `K_inner` containing Steps 3–7:
  let K_inner : Set Euc4 := {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 ∧ 5 / 4 ≤ x 2 ∧ |x 3| ≤ 1 / 4}
  have hKinner_sub : K_inner ⊆ beltAnnDomOf R_big := fun x ⟨h1, h2, h3⟩ =>
    ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)], by nlinarith, by linarith [Real.two_le_pi]⟩
  have hKinner_cpt : IsCompact K_inner := by
    have hcl : IsClosed K_inner :=
      (isClosed_le ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
        ((PiLp.continuous_apply 2 _ 2).pow 2)) continuous_const).inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ 3).abs continuous_const))
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun x ⟨h1, _, h3⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + x 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]; ring
    have h3s : x 3 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 3)]
    nlinarith [norm_nonneg x]
  have hball_st_K : Metric.closedBall x_min r_st ⊆ K_inner := fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have h0 : |x 0 - x_min 0| ≤ r_st := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - x_min) 0).trans hx
    have h1 : |x 1 - x_min 1| ≤ r_st := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - x_min) 1).trans hx
    have h2 : |x 2 - x_min 2| ≤ r_st := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - x_min) 2).trans hx
    have h3 : |x 3 - x_min 3| ≤ r_st := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (x - x_min) 3).trans hx
    have hx0 : |x 0| ≤ 9 / 256 := by linarith [(abs_le.mp h0).1, (abs_le.mp h0).2, (abs_le.mp hxmin_abs0).1, (abs_le.mp hxmin_abs0).2, abs_le.mpr ⟨by linarith [(abs_le.mp h0).1, (abs_le.mp hxmin_abs0).1], by linarith [(abs_le.mp h0).2, (abs_le.mp hxmin_abs0).2]⟩]
    have hx1 : |x 1| ≤ 9 / 256 := abs_le.mpr ⟨by linarith [(abs_le.mp h1).1, (abs_le.mp hxmin_abs1).1], by linarith [(abs_le.mp h1).2, (abs_le.mp hxmin_abs1).2]⟩
    have hx3 : |x 3| ≤ 9 / 256 := abs_le.mpr ⟨by linarith [(abs_le.mp h3).1, (abs_le.mp hxmin_abs3).1], by linarith [(abs_le.mp h3).2, (abs_le.mp hxmin_abs3).2]⟩
    have hx2_lo : 5 / 4 ≤ x 2 := by linarith [(abs_le.mp h2).1]
    have hx2_hi : x 2 ≤ 57 / 32 := by linarith [(abs_le.mp h2).2]
    have hx0s : x 0 ^ 2 ≤ (9 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 0)]
    have hx1s : x 1 ^ 2 ≤ (9 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
    exact ⟨by nlinarith, hx2_lo, by linarith⟩
  -- Step 3: `x₂`-lower-bound-preserving straightening `Φ_st` at `x_min`!
  obtain ⟨Φ_st, r_fl, r₀, h_st, hr₀_pos, hr₀_lt_fl, hrfl_le_st, hst_out, hhst_cd, hhst0,
    hhst_in, hhst_bij, hst_flat, hst_min⟩ :=
    exists_local_surface_straighten_fix_x2_4d (U := beltAnnDomOf R_big) x_min hrst_pos
      (hball_st_K.trans hKinner_sub) hrf_pos f_4 hf4_cd hf4_0 hf4_inj hf4_min hf4_horz hf4_closed
  have hst_fixK : ∀ t x, x ∉ K_inner → Φ_st.toAmbient.homeo t x = x := fun t x hx =>
    hst_out t x (by by_contra hle; push Not at hle; exact hx (hball_st_K (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))))
  -- Step 4: Optional `smoothGivensRot4D (0 : Fin 4) 3 Real.pi` at `x_min` (radius `r₀ / 2`), FIXING `x 2`!
  let σ : Euc 2 → Euc 2 := fun v => sphereLocalInv4D sp (capRayMap v)
  have hσ_det0_ne : LinearMap.det (fderiv ℝ σ 0).toLinearMap ≠ 0 :=
    LinearMap.det_ne_zero_of_bijective (capRayMap_coord_smooth_and_bijective.2 0 (Metric.mem_ball_self (by norm_num)))
  have hhst_det0_ne : LinearMap.det (fderiv ℝ h_st 0).toLinearMap ≠ 0 :=
    LinearMap.det_ne_zero_of_bijective (hhst_bij 0 (Metric.mem_closedBall_self hr₀_pos.le))
  let useFlip : Bool := decide ((0 < LinearMap.det (fderiv ℝ σ 0).toLinearMap *
    LinearMap.det (fderiv ℝ h_st 0).toLinearMap) ≠ (pos = true))
  have hball_fl_sub : Metric.closedBall x_min (r₀ / 2) ⊆ beltAnnDomOf R_big := fun x hx =>
    hKinner_sub (hball_st_K (Metric.mem_closedBall.mpr (le_trans (Metric.mem_closedBall.mp hx) (by linarith))))
  let Φ_flip : SmoothAmbientIsotopy4D (beltAnnDomOf R_big) :=
    if useFlip then smoothGivensRot4D (by decide : (0 : Fin 4) ≠ 3) Real.pi x_min (r := r₀ / 2) (by positivity) hball_fl_sub
    else SmoothAmbientIsotopy4D.refl (beltAnnDomOf R_big)
  have hflip_fixK : ∀ t x, x ∉ K_inner → Φ_flip.toAmbient.homeo t x = x := fun t x hx => by
    dsimp only [Φ_flip]; split_ifs
    · exact smoothGivensRot4D_apply_outer (by decide) Real.pi x_min (by positivity) hball_fl_sub t x (by
        by_contra hlt; push Not at hlt
        exact hx (hball_st_K (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith))))
    · rfl
  have hflip_x2 : ∀ x, (Φ_flip.toAmbient.homeo 1 x) 2 = x 2 := fun x => by
    dsimp only [Φ_flip]; split_ifs
    · exact smoothGivensRot4D_apply_other (by decide) Real.pi x_min (by positivity) hball_fl_sub 1 x (by decide) (by decide)
    · rfl
  let flip2 : Euc 2 →L[ℝ] Euc 2 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        if i = 0 then -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) else EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hflip2_det : LinearMap.det flip2.toLinearMap = -1 := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, flip2, b]
  have hflip2_norm : ∀ u : Euc 2, ‖flip2 u‖ = ‖u‖ := fun u => by
    have hsq : ‖flip2 u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [flip2, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (flip2 u), norm_nonneg u]
  let h_raw : Euc 2 → Euc 2 := fun u => h_st (if useFlip then flip2 u else u)
  let h_1 : Euc 2 → Euc 2 := fun u => sphereLocalCoord4D θ_min + h_raw u
  have hstf_flat : ∀ u ∈ Metric.closedBall (0 : Euc 2) (r₀ / 4),
      (Φ_st.comp Φ_flip).toAmbient.homeo 1 (f_4 (h_raw u)) = x_min + WithLp.toLp 2 ![u 0, u 1, 0, 0] := fun u hu => by
    rw [SmoothAmbientIsotopy4D.comp_apply_one]
    have hnu : ‖u‖ ≤ r₀ / 4 := by simpa using hu
    have hfu_le : ‖(if useFlip then flip2 u else u)‖ ≤ r₀ := by split_ifs; rw [hflip2_norm]; linarith; linarith
    rw [hst_flat _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hfu_le)]
    dsimp only [Φ_flip]; split_ifs with hfl
    · have hnorm_in : ‖(x_min + WithLp.toLp 2 ![(flip2 u) 0, (flip2 u) 1, 0, 0]) - x_min‖ ≤ (r₀ / 2) / 2 := by
        rw [add_sub_cancel_left]
        have hsq : ‖(WithLp.toLp 2 ![(flip2 u) 0, (flip2 u) 1, 0, 0] : Euc4)‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [flip2, Real.norm_eq_abs, sq_abs]
        have hEq : ‖(WithLp.toLp 2 ![(flip2 u) 0, (flip2 u) 1, 0, 0] : Euc4)‖ = ‖u‖ := by
          nlinarith [norm_nonneg (WithLp.toLp 2 ![(flip2 u) 0, (flip2 u) 1, 0, 0] : Euc4), norm_nonneg u]
        linarith
      rw [smoothGivensRot4D_apply_inner (by decide) Real.pi x_min (by positivity) hball_fl_sub hnorm_in, add_sub_cancel_left]
      congr 1; ext i; fin_cases i <;> simp [givensRot4D, flip2, Real.cos_pi, Real.sin_pi]
    · rfl
  -- Step 5: 3 horizontal shifts (`dir = 0, 1, 3`) moving `x_min ↦ (0, 0, x_min 2, 0)` while FIXING `x 2`!
  let c_sh0 : Euc4 := WithLp.toLp 2 ![0, x_min 1, x_min 2, x_min 3]
  let c_sh1 : Euc4 := WithLp.toLp 2 ![0, 0, x_min 2, x_min 3]
  let c_sh3 : Euc4 := WithLp.toLp 2 ![0, 0, x_min 2, 0]
  have hsh0_K : {x : Euc4 | (∑ i : Fin 4, if i = (0 : Fin 4) then (0 : ℝ) else (x i - c_sh0 i) ^ 2) ≤ (1 / 16 : ℝ) ^ 2 ∧
      -(1 / 16 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 16} ⊆ K_inner := fun x ⟨htr, hlo, hhi⟩ => by
    rw [Fin.sum_univ_four] at htr; simp [c_sh0] at htr
    have hx1 : |x 1 - x_min 1| ≤ 1 / 16 := by
      have : (x 1 - x_min 1) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 2 - x_min 2), sq_nonneg (x 3 - x_min 3)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 1 - x_min 1)]
    have hx2 : |x 2 - x_min 2| ≤ 1 / 16 := by
      have : (x 2 - x_min 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 1 - x_min 1), sq_nonneg (x 3 - x_min 3)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 2 - x_min 2)]
    have hx3 : |x 3 - x_min 3| ≤ 1 / 16 := by
      have : (x 3 - x_min 3) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 1 - x_min 1), sq_nonneg (x 2 - x_min 2)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 3 - x_min 3)]
    have hx1a : |x 1| ≤ 17 / 256 := abs_le.mpr ⟨by linarith [(abs_le.mp hx1).1, (abs_le.mp hxmin_abs1).1], by linarith [(abs_le.mp hx1).2, (abs_le.mp hxmin_abs1).2]⟩
    have hx3a : |x 3| ≤ 17 / 256 := abs_le.mpr ⟨by linarith [(abs_le.mp hx3).1, (abs_le.mp hxmin_abs3).1], by linarith [(abs_le.mp hx3).2, (abs_le.mp hxmin_abs3).2]⟩
    have hx0s : x 0 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
    have hx1s : x 1 ^ 2 ≤ (17 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
    exact ⟨by nlinarith [(abs_le.mp hx2).1, (abs_le.mp hx2).2], by linarith [(abs_le.mp hx2).1], by linarith⟩
  have hsh1_K : {x : Euc4 | (∑ i : Fin 4, if i = (1 : Fin 4) then (0 : ℝ) else (x i - c_sh1 i) ^ 2) ≤ (1 / 16 : ℝ) ^ 2 ∧
      -(1 / 16 : ℝ) ≤ x 1 ∧ x 1 ≤ 1 / 16} ⊆ K_inner := fun x ⟨htr, hlo, hhi⟩ => by
    rw [Fin.sum_univ_four] at htr; simp [c_sh1] at htr
    have hx2 : |x 2 - x_min 2| ≤ 1 / 16 := by
      have : (x 2 - x_min 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 3 - x_min 3)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 2 - x_min 2)]
    have hx3 : |x 3 - x_min 3| ≤ 1 / 16 := by
      have : (x 3 - x_min 3) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2 - x_min 2)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 3 - x_min 3)]
    have hx3a : |x 3| ≤ 17 / 256 := abs_le.mpr ⟨by linarith [(abs_le.mp hx3).1, (abs_le.mp hxmin_abs3).1], by linarith [(abs_le.mp hx3).2, (abs_le.mp hxmin_abs3).2]⟩
    have hx0s : x 0 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 2 - x_min 2), sq_nonneg (x 3 - x_min 3)]
    have hx1s : x 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
    exact ⟨by nlinarith [(abs_le.mp hx2).1, (abs_le.mp hx2).2], by linarith [(abs_le.mp hx2).1], by linarith⟩
  have hsh3_K : {x : Euc4 | (∑ i : Fin 4, if i = (3 : Fin 4) then (0 : ℝ) else (x i - c_sh3 i) ^ 2) ≤ (1 / 16 : ℝ) ^ 2 ∧
      -(1 / 16 : ℝ) ≤ x 3 ∧ x 3 ≤ 1 / 16} ⊆ K_inner := fun x ⟨htr, hlo, hhi⟩ => by
    rw [Fin.sum_univ_four] at htr; simp [c_sh3] at htr
    have hx2 : |x 2 - x_min 2| ≤ 1 / 16 := by
      have : (x 2 - x_min 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 2 - x_min 2)]
    have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 2 - x_min 2)]
    exact ⟨by nlinarith [(abs_le.mp hx2).1, (abs_le.mp hx2).2], by linarith [(abs_le.mp hx2).1],
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨Φ_sh0, hsh0_out, hsh0_push, hsh0_bd⟩ :=
    exists_smoothSlabPush4D (U := beltAnnDomOf R_big) c_sh0 (0 : Fin 4)
      (d := -x_min 0) (a_lo := -(1 / 16)) (a_min := -(1 / 32)) (a_max := 1 / 32) (a_hi := 1 / 16) (R_tr := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hsh0_K.trans hKinner_sub)
  obtain ⟨Φ_sh1, hsh1_out, hsh1_push, hsh1_bd⟩ :=
    exists_smoothSlabPush4D (U := beltAnnDomOf R_big) c_sh1 (1 : Fin 4)
      (d := -x_min 1) (a_lo := -(1 / 16)) (a_min := -(1 / 32)) (a_max := 1 / 32) (a_hi := 1 / 16) (R_tr := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hsh1_K.trans hKinner_sub)
  obtain ⟨Φ_sh3, hsh3_out, hsh3_push, hsh3_bd⟩ :=
    exists_smoothSlabPush4D (U := beltAnnDomOf R_big) c_sh3 (3 : Fin 4)
      (d := -x_min 3) (a_lo := -(1 / 16)) (a_min := -(1 / 32)) (a_max := 1 / 32) (a_hi := 1 / 16) (R_tr := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hsh3_K.trans hKinner_sub)
  have hsh0_fixK : ∀ t x, x ∉ K_inner → Φ_sh0.toAmbient.homeo t x = x := fun t x hx =>
    hsh0_out t x (by by_contra h; push Not at h; exact hx (hsh0_K ⟨h.1, h.2.1, h.2.2⟩))
  have hsh1_fixK : ∀ t x, x ∉ K_inner → Φ_sh1.toAmbient.homeo t x = x := fun t x hx =>
    hsh1_out t x (by by_contra h; push Not at h; exact hx (hsh1_K ⟨h.1, h.2.1, h.2.2⟩))
  have hsh3_fixK : ∀ t x, x ∉ K_inner → Φ_sh3.toAmbient.homeo t x = x := fun t x hx =>
    hsh3_out t x (by by_contra h; push Not at h; exact hx (hsh3_K ⟨h.1, h.2.1, h.2.2⟩))
  -- Combine Steps 3–5 into `Φ_mid` (supported in `K_inner`) and `Φ_16 = Φ_drop1.comp Φ_mid`:
  let Φ_mid : SmoothAmbientIsotopy4D (beltAnnDomOf R_big) :=
    (Φ_st.comp Φ_flip).comp (Φ_sh0.comp (Φ_sh1.comp Φ_sh3))
  let Φ_16 : SmoothAmbientIsotopy4D (beltAnnDomOf R_big) := Φ_drop1.comp Φ_mid
  have hcomp_fix : ∀ (S : Set Euc4) (A B : SmoothAmbientIsotopy4D (beltAnnDomOf R_big)),
      (∀ t x, x ∉ S → A.toAmbient.homeo t x = x) →
      (∀ t x, x ∉ S → B.toAmbient.homeo t x = x) →
      ∀ t x, x ∉ S → (A.comp B).toAmbient.homeo t x = x := fun S A B hA hB t x hx => by
    unfold SmoothAmbientIsotopy4D.comp; dsimp only; split_ifs
    · exact hA _ x hx
    · rw [Homeomorph.trans_apply, hA 1 x hx, hB _ x hx]
  have hmid_fixK : ∀ t x, x ∉ K_inner → Φ_mid.toAmbient.homeo t x = x :=
    hcomp_fix K_inner _ _ (hcomp_fix K_inner _ _ hst_fixK hflip_fixK)
      (hcomp_fix K_inner _ _ hsh0_fixK (hcomp_fix K_inner _ _ hsh1_fixK hsh3_fixK))
  let r_disc : ℝ := min (r₀ / 4) (1 / 256)
  have hrdisc_pos : 0 < r_disc := lt_min (by positivity) (by norm_num)
  have hmid_flat : ∀ u ∈ Metric.closedBall (0 : Euc 2) r_disc,
      Φ_mid.toAmbient.homeo 1 (f_4 (h_raw u)) = WithLp.toLp 2 ![u 0, u 1, x_min 2, 0] := fun u hu => by
    have hnu : ‖u‖ ≤ r_disc := by simpa using hu
    have hu0 : |u 0| ≤ 1 / 256 := by
      have : |u 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
      linarith [min_le_right (r₀ / 4) (1 / 256 : ℝ)]
    have hu1 : |u 1| ≤ 1 / 256 := by
      have : |u 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 1
      linarith [min_le_right (r₀ / 4) (1 / 256 : ℝ)]
    have hu0s : u 0 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 0)]
    have hu1s : u 1 ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (u 1)]
    rw [SmoothAmbientIsotopy4D.comp_apply_one, SmoothAmbientIsotopy4D.comp_apply_one, SmoothAmbientIsotopy4D.comp_apply_one]
    rw [hstf_flat u (Metric.closedBall_subset_closedBall (min_le_left _ _) hu)]
    let p0 : Euc4 := x_min + WithLp.toLp 2 ![u 0, u 1, 0, 0]
    let p1 : Euc4 := WithLp.toLp 2 ![u 0, x_min 1 + u 1, x_min 2, x_min 3]
    let p2 : Euc4 := WithLp.toLp 2 ![u 0, u 1, x_min 2, x_min 3]
    have hsh0_eq : Φ_sh0.toAmbient.homeo 1 p0 = p1 := by
      have h1 := hsh0_push p0 (by rw [Fin.sum_univ_four]; simp [p0, c_sh0, PiLp.add_apply]; nlinarith)
        (by simp [p0, PiLp.add_apply]; linarith [(abs_le.mp hxmin_abs0).1, (abs_le.mp hu0).1])
        (by simp [p0, PiLp.add_apply]; linarith [(abs_le.mp hxmin_abs0).2, (abs_le.mp hu0).2])
        (by simp [p0, PiLp.add_apply]; linarith [(abs_le.mp hu0).1])
        (by simp [p0, PiLp.add_apply]; linarith [(abs_le.mp hu0).2])
      rw [h1]; ext i; fin_cases i <;> simp [p0, p1, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
    have hsh1_eq : Φ_sh1.toAmbient.homeo 1 p1 = p2 := by
      have h1 := hsh1_push p1 (by rw [Fin.sum_univ_four]; simp [p1, c_sh1]; nlinarith)
        (by simp [p1]; linarith [(abs_le.mp hxmin_abs1).1, (abs_le.mp hu1).1])
        (by simp [p1]; linarith [(abs_le.mp hxmin_abs1).2, (abs_le.mp hu1).2])
        (by simp [p1]; linarith [(abs_le.mp hu1).1])
        (by simp [p1]; linarith [(abs_le.mp hu1).2])
      rw [h1]; ext i; fin_cases i <;> simp [p1, p2, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
    have hsh3_eq : Φ_sh3.toAmbient.homeo 1 p2 = WithLp.toLp 2 ![u 0, u 1, x_min 2, 0] := by
      have h1 := hsh3_push p2 (by rw [Fin.sum_univ_four]; simp [p2, c_sh3]; nlinarith)
        (by simp [p2]; linarith [(abs_le.mp hxmin_abs3).1])
        (by simp [p2]; linarith [(abs_le.mp hxmin_abs3).2])
        (by simp [p2]; norm_num) (by simp [p2]; norm_num)
      rw [h1]; ext i; fin_cases i <;> simp [p2, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
    change Φ_sh3.toAmbient.homeo 1 (Φ_sh1.toAmbient.homeo 1 (Φ_sh0.toAmbient.homeo 1 p0)) = _
    rw [hsh0_eq, hsh1_eq, hsh3_eq]
  -- Helper: `Φ_mid` lifts to `M` and preserves `x_min 2 ≤ x 2` on `A_6 ∩ {x₀²+x₁²+x₂² ≤ 4}`!
  let Ψ_16 : ManifoldSmoothIsotopy4D M := Φ_16.liftToManifold e_big he_big (by rw [he_tgt])
  let A_6 : Set M := Ψ_16.toGlobal.homeo 1 '' A_3
  have hΨ16_eq_mid : ∀ p : M, Ψ_16.toGlobal.homeo 1 p =
      (Φ_mid.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 (Ψ_drop1.toGlobal.homeo 1 p) := fun p => by
    by_cases hps : p ∈ e_big.source
    · have hx_tgt : e_big p ∈ e_big.target := e_big.map_source hps
      have hdrop_tgt : Φ_drop1.toAmbient.homeo 1 (e_big p) ∈ e_big.target := by
        by_contra hnot
        have hnotK : Φ_drop1.toAmbient.homeo 1 (e_big p) ∉ K_drop1 := fun h => hnot (by rw [he_tgt]; exact hKdrop1_sub h)
        have hfix := hdrop1_fix 1 (Φ_drop1.toAmbient.homeo 1 (e_big p)) hnotK
        have hEq := (Φ_drop1.toAmbient.homeo 1).injective hfix
        exact hnot (hEq ▸ hx_tgt)
      change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_16.toAmbient).homeo 1 p =
        (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_mid.toAmbient).homeo 1
          ((DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_drop1.toAmbient).homeo 1 p)
      rw [DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_16.toAmbient 1 hps,
          DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_drop1.toAmbient 1 hps,
          DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) Φ_mid.toAmbient 1 hdrop_tgt,
          SmoothAmbientIsotopy4D.comp_apply_one]
    · have h1 := DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_16.toAmbient 1
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
      have h2 := DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_drop1.toAmbient 1
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
      have h3 := DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_mid.toAmbient 1
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
      change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_16.toAmbient).homeo 1 p =
        (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_mid.toAmbient).homeo 1
          ((DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_drop1.toAmbient).homeo 1 p)
      rw [h1, h2, h3]
  have hA6_min : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 → e_big.symm x ∈ A_6 →
      x_min 2 ≤ x 2 := fun x hx hx4 ⟨p, hp3, hpEq⟩ => by
    rw [hΨ16_eq_mid] at hpEq
    set q := Ψ_drop1.toGlobal.homeo 1 p
    have hq4 : q ∈ A_4 := ⟨p, hp3, rfl⟩
    by_cases hxK : x ∈ K_inner
    · have hpre_in : q ∈ e_big.symm '' K_inner := by
        by_contra hnot
        have hfix : (Φ_mid.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 q = q := by
          by_cases hqs : q ∈ e_big.source
          · change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_mid.toAmbient).homeo 1 q = q
            rw [DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_mid.toAmbient 1 hqs,
                hmid_fixK 1 (e_big q) (fun h => hnot ⟨e_big q, h, e_big.left_inv hqs⟩), e_big.left_inv hqs]
          · exact DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_mid.toAmbient 1
              fun ⟨y, hy, hyq⟩ => hqs (hyq ▸ e_big.map_target (by rwa [he_tgt]))
        exact hnot ⟨x, hxK, (hfix.symm.trans hpEq).symm⟩
      rcases hpre_in with ⟨x_4, hx4_K, hq_eq⟩
      have hx4_dom : x_4 ∈ beltAnnDomOf R_big := hKinner_sub hx4_K
      have hx4_tgt : x_4 ∈ e_big.target := by rwa [he_tgt]
      have hx_img : Φ_mid.toAmbient.homeo 1 x_4 = x := by
        have h1 : (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_mid.toAmbient).homeo 1 (e_big.symm x_4) =
            e_big.symm (Φ_mid.toAmbient.homeo 1 x_4) :=
          DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) Φ_mid.toAmbient 1 hx4_tgt
        have h2 : e_big.symm (Φ_mid.toAmbient.homeo 1 x_4) = e_big.symm x := h1.symm.trans (hq_eq ▸ hpEq)
        have hdom_img : Φ_mid.toAmbient.homeo 1 x_4 ∈ beltAnnDomOf R_big := by
          by_contra hnot
          have hnotK : Φ_mid.toAmbient.homeo 1 x_4 ∉ K_inner := fun h => hnot (hKinner_sub h)
          have hEq := (Φ_mid.toAmbient.homeo 1).injective (hmid_fixK 1 _ hnotK)
          exact hnotK (hEq.symm ▸ hx4_K)
        exact e_big.symm.injOn (by rwa [he_tgt]) (by rwa [he_tgt]) h2
      have hx4_A4 : e_big.symm x_4 ∈ A_4 := hq_eq ▸ hq4
      have hx4_ge : x_min 2 ≤ x_4 2 := hA4_min x_4 hx4_dom hx4_K.1 hx4_A4
      have hst_ge : x_min 2 ≤ (Φ_st.toAmbient.homeo 1 x_4) 2 :=
        hst_min x_4 hx4_ge fun hfl => hA4_near x_4 hx4_dom (by linarith) hx4_A4
      rw [← hx_img]
      change (Φ_sh3.toAmbient.homeo 1 (Φ_sh1.toAmbient.homeo 1 (Φ_sh0.toAmbient.homeo 1
        (Φ_flip.toAmbient.homeo 1 (Φ_st.toAmbient.homeo 1 x_4))))) 2 ≥ x_min 2
      rw [(hsh3_bd _).2.2 2 (by decide), (hsh1_bd _).2.2 2 (by decide), (hsh0_bd _).2.2 2 (by decide), hflip_x2]
      exact hst_ge
    · have hfix_x : (Φ_mid.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 (e_big.symm x) = e_big.symm x := by
        change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_mid.toAmbient).homeo 1 (e_big.symm x) = e_big.symm x
        rw [DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) Φ_mid.toAmbient 1 (by rwa [he_tgt]),
            hmid_fixK 1 x hxK]
      have hq_eq : q = e_big.symm x :=
        ((Φ_mid.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1).injective (hpEq.trans hfix_x.symm)
      exact hA4_min x hx hx4 (hq_eq ▸ hq4)
  -- Step 6: Isolate the flat disc at `c_sh3 = (0, 0, x_min 2, 0)` and expand from `r_disc'` to `3/32`!
  have hh1_inv : ∃ δ_m > 0, ∀ θ : SphereS2, dist θ θ_min < δ_m →
      ∃ u ∈ Metric.closedBall (0 : Euc 2) r_disc, sphereLocalParam4D θ_min (h_1 u) = θ.1 := by
    have hhraw_cd : ContDiffAt ℝ ∞ h_raw 0 := by
      have h0 : (if useFlip then flip2 0 else (0 : Euc 2)) = 0 := by split_ifs <;> simp
      have hinner : ContDiff ℝ ∞ (fun u : Euc 2 => if useFlip then flip2 u else u) := by
        split_ifs; exact flip2.contDiff; exact contDiff_id
      exact (hhst_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rw [h0]; exact Metric.mem_ball_self (by positivity)))).comp
        0 hinner.contDiffAt
    have hhraw_bij : Function.Bijective (fderiv ℝ h_raw 0) := by
      have h0 : (if useFlip then flip2 0 else (0 : Euc 2)) = 0 := by split_ifs <;> simp
      have hinner_d : DifferentiableAt ℝ (fun u : Euc 2 => if useFlip then flip2 u else u) 0 := by
        split_ifs; exact flip2.differentiableAt; exact differentiableAt_id
      have hcomp := fderiv_comp (0 : Euc 2)
        ((hhst_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rw [h0]; exact Metric.mem_ball_self (by positivity)))).differentiableAt (by simp))
        hinner_d
      change Function.Bijective (fderiv ℝ (h_st ∘ fun u => if useFlip then flip2 u else u) 0)
      rw [hcomp, h0]
      have hfbij : Function.Bijective (fderiv ℝ (fun u : Euc 2 => if useFlip then flip2 u else u) 0) := by
        split_ifs
        · rw [flip2.fderiv]
          have hinj : Function.Injective flip2 := fun a b hEq => by
            ext i; fin_cases i
            · have := congrArg (fun z : Euc 2 => z 0) hEq; simp [flip2] at this; exact this
            · have := congrArg (fun z : Euc 2 => z 1) hEq; simp [flip2] at this; exact this
          exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
        · rw [fderiv_id]; exact Function.bijective_id
      exact (hhst_bij 0 (Metric.mem_closedBall_self hr₀_pos.le)).comp hfbij
    let Lr : Euc 2 ≃L[ℝ] Euc 2 :=
      (LinearEquiv.ofBijective (fderiv ℝ h_raw 0).toLinearMap hhraw_bij).toContinuousLinearEquiv
    have hfd_r : HasFDerivAt h_raw (Lr : Euc 2 →L[ℝ] Euc 2) 0 := by
      have hEq : (Lr : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ h_raw 0 := ContinuousLinearMap.ext fun _ => rfl
      rw [hEq]; exact (hhraw_cd.differentiableAt (by simp)).hasFDerivAt
    let ph := hhraw_cd.toOpenPartialHomeomorph h_raw hfd_r (by simp)
    have hhraw0 : h_raw 0 = 0 := by dsimp only [h_raw]; split_ifs <;> simp [hhst0]
    have h0_src : (0 : Euc 2) ∈ ph.source := hhraw_cd.mem_toOpenPartialHomeomorph_source hfd_r (by simp)
    have h0_tgt : (0 : Euc 2) ∈ ph.target := by
      have : ph 0 = 0 := hhraw0; rw [← this]; exact ph.map_source h0_src
    let W_v : Set (Euc 2) := ph.target ∩ ph.symm ⁻¹' Metric.ball 0 r_disc
    have hWv_open : IsOpen W_v := ph.continuousOn_symm.isOpen_inter_preimage ph.open_target Metric.isOpen_ball
    have h0_Wv : (0 : Euc 2) ∈ W_v := ⟨h0_tgt, by
      change ph.symm 0 ∈ Metric.ball 0 r_disc
      have : ph 0 = 0 := hhraw0; rw [← this, ph.left_inv h0_src]; exact Metric.mem_ball_self hrdisc_pos⟩
    let H_θ : Set SphereS2 := {θ : SphereS2 | (if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2) ∧
      sphereLocalInv4D θ_min θ.1 - sphereLocalCoord4D θ_min ∈ W_v}
    have hHθ_open : IsOpen H_θ := by
      have h1 : IsOpen {θ : SphereS2 | if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2} := by
        split_ifs
        · exact isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
        · exact isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
      have hcont : ContinuousOn (fun θ : SphereS2 => sphereLocalInv4D θ_min θ.1 - sphereLocalCoord4D θ_min)
          {θ : SphereS2 | if 0 ≤ θ_min.1 2 then -1 / 2 < θ.1 2 else θ.1 2 < 1 / 2} := fun θ hθ =>
        (((contDiffAt_sphereLocalInv4D_of_mem (θ := θ_min) (x := θ.1) hθ).continuousAt.comp
          continuous_subtype_val.continuousAt).sub continuousAt_const).continuousWithinAt
      exact hcont.isOpen_inter_preimage h1 hWv_open
    have hθm_H : θ_min ∈ H_θ := ⟨by split_ifs <;> linarith, by rw [sphereLocalInv4D_self, sub_self]; exact h0_Wv⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hHθ_open θ_min hθm_H
    refine ⟨δ, hδ_pos, fun θ hθ => ?_⟩
    have hH := hδ_sub hθ
    let v := sphereLocalInv4D θ_min θ.1 - sphereLocalCoord4D θ_min
    let u := ph.symm v
    refine ⟨u, Metric.ball_subset_closedBall hH.2.2, ?_⟩
    have hhu : h_raw u = v := ph.right_inv hH.2.1
    have hh1u : h_1 u = sphereLocalInv4D θ_min θ.1 := by dsimp only [h_1]; rw [hhu, add_sub_cancel]
    rw [hh1u]; exact sphereLocalParam4D_sphereLocalInv4D θ_min θ.2 hH.1
  obtain ⟨δ_m, hδm_pos, hδm_spec⟩ := hh1_inv
  have hΨ16_disc : ∀ u ∈ Metric.closedBall (0 : Euc 2) r_disc,
      Ψ_16.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core
        ⟨sphereLocalParam4D θ_min (h_1 u), sphereLocalParam4D_mem_sphere θ_min (h_1 u)⟩)) =
        e_big.symm (WithLp.toLp 2 ![u 0, u 1, x_min 2, 0]) := fun u hu => by
    rw [hΨ16_eq_mid]
    have hfu_le : ‖(if useFlip then flip2 u else u)‖ ≤ r₀ := by
      have hnu : ‖u‖ ≤ r₀ / 4 := (by simpa using hu : ‖u‖ ≤ r_disc).trans (min_le_left _ _)
      split_ifs; rw [hflip2_norm]; linarith; linarith
    have hz_ball : h_raw u ∈ Metric.ball (0 : Euc 2) r_f :=
      hhst_in _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hfu_le)
    have hcore_eq : att_a.core ⟨sphereLocalParam4D θ_min (h_1 u), sphereLocalParam4D_mem_sphere θ_min (h_1 u)⟩ =
        annularLocalCoreMap4D att_a θ_min (sphereLocalCoord4D θ_min + h_raw u) := (att_a.extMap_eq _ 0).symm
    rw [hcore_eq]
    have hsrc := (hf4_good (h_raw u) hz_ball).1
    change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_mid.toAmbient).homeo 1 _ = _
    rw [DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_mid.toAmbient 1 hsrc]
    change e_big.symm (Φ_mid.toAmbient.homeo 1 (f_4 (h_raw u))) = _
    rw [hmid_flat u hu]
  have hcsh3_dom : c_sh3 ∈ beltAnnDomOf R_big :=
    hKinner_sub ⟨by simp [c_sh3]; nlinarith, by simp [c_sh3]; linarith, by simp [c_sh3]; norm_num⟩
  have hcsh3_tgt : c_sh3 ∈ e_big.target := by rwa [he_tgt]
  have hcsh3_eq : Ψ_16.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core θ_min)) = e_big.symm c_sh3 := by
    have h0 := hΨ16_disc 0 (Metric.mem_closedBall_self hrdisc_pos.le)
    have hh10 : h_1 0 = sphereLocalCoord4D θ_min := by
      dsimp only [h_1, h_raw]; split_ifs <;> simp [hhst0]
    have hθ0 : (⟨sphereLocalParam4D θ_min (h_1 0), sphereLocalParam4D_mem_sphere θ_min (h_1 0)⟩ : SphereS2) = θ_min :=
      Subtype.ext (by rw [hh10, sphereLocalParam4D_coord])
    rw [hθ0] at h0; exact h0
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let K_far6 : Set SphereS2 := {θ : SphereS2 | δ_m ≤ dist θ θ_min}
  have hKfar6_cl : IsClosed ((Ψ_16.toGlobal.homeo 1 ∘ Ψ_1.toGlobal.homeo 1 ∘ att_a.core) '' K_far6) :=
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact.image
      ((Ψ_16.toGlobal.homeo 1).continuous.comp ((Ψ_1.toGlobal.homeo 1).continuous.comp att_a.core.continuous))).isClosed
  have hcsh3_notKfar : e_big.symm c_sh3 ∉ (Ψ_16.toGlobal.homeo 1 ∘ Ψ_1.toGlobal.homeo 1 ∘ att_a.core) '' K_far6 := by
    rintro ⟨θ, hθ, hEq⟩
    have hθ_eq : θ = θ_min := congrArg Prod.fst (ha_inj ((Ψ_1.toGlobal.homeo 1).injective
      ((Ψ_16.toGlobal.homeo 1).injective (hEq.trans hcsh3_eq.symm))))
    rw [hθ_eq, dist_self] at hθ; linarith
  obtain ⟨r_far6, hrfar6_pos, hrfar6_sub⟩ := Metric.isOpen_iff.mp
    (e_big.continuousOn_symm.isOpen_inter_preimage e_big.open_target hKfar6_cl.isOpen_compl) c_sh3
    ⟨hcsh3_tgt, hcsh3_notKfar⟩
  let r_disc' : ℝ := min r_disc (r_far6 / 4)
  have hrdisc'_pos : 0 < r_disc' := lt_min hrdisc_pos (by positivity)
  have hrdisc'_le_disc : r_disc' ≤ r_disc := min_le_left _ _
  have hrdisc'_le_256 : r_disc' ≤ 1 / 256 := hrdisc'_le_disc.trans (min_le_right _ _)
  have hrdisc'_le_far : r_disc' ≤ r_far6 / 4 := min_le_right _ _
  have hexp_K : {x : Euc4 | (x 0 - c_sh3 0) ^ 2 + (x 1 - c_sh3 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 ∧
      |x 2 - c_sh3 2| ≤ r_disc' / 2 ∧ |x 3 - c_sh3 3| ≤ r_disc' / 2} ⊆ K_inner := fun x ⟨h01, h2, h3⟩ => by
    simp only [c_sh3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero] at h01 h2 h3
    exact ⟨by nlinarith [(abs_le.mp h2).1, (abs_le.mp h2).2], by linarith [(abs_le.mp h2).1], by linarith⟩
  obtain ⟨Φ_exp, hexp_out, hexp_in, hexp_23⟩ :=
    exists_smoothPlanarExpand4D (U := beltAnnDomOf R_big) c_sh3
      (r₀ := r_disc') (r₁ := 3 / 32) (r_out := 1 / 8) (h_z := r_disc' / 2)
      hrdisc'_pos (by linarith) (by norm_num) (by positivity) (hexp_K.trans hKinner_sub)
  have hexp_fixK : ∀ t x, x ∉ K_inner → Φ_exp.toAmbient.homeo t x = x := fun t x hx =>
    hexp_out t x (by by_contra h; push Not at h; exact hx (hexp_K ⟨h.1, h.2.1, h.2.2⟩))
  -- Step 7: Drop `x₂` from `x_min 2` down to `13/8` on `{x₀² + x₁² ≤ (1/16)², |x₃| ≤ r_disc'/8}` via `Φ_drop2`!
  let d₂ : ℝ := 13 / 8 - x_min 2
  have hd₂_neg : d₂ < 0 := by dsimp only [d₂]; linarith
  have hden3 : 0 < (r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2 := by nlinarith
  have hden01 : (0 : ℝ) < (3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2 := by norm_num
  let χ₃ : ℝ → ℝ := fun s => 1 - bumpSmooth ((s - (r_disc' / 8) ^ 2) / ((r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2))
  let χ₀₁ : ℝ → ℝ := fun s => 1 - bumpSmooth ((s - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2))
  have hχ₃_cd : ContDiff ℝ ∞ χ₃ :=
    contDiff_const.sub (contDiff_bumpSmooth.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hχ₀₁_cd : ContDiff ℝ ∞ χ₀₁ :=
    contDiff_const.sub (contDiff_bumpSmooth.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hχ₃_mem : ∀ s, 0 ≤ χ₃ s ∧ χ₃ s ≤ 1 := fun s =>
    ⟨by dsimp only [χ₃]; linarith [bumpSmooth_le_one ((s - (r_disc' / 8) ^ 2) / ((r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2))],
     by dsimp only [χ₃]; linarith [bumpSmooth_nonneg ((s - (r_disc' / 8) ^ 2) / ((r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2))]⟩
  have hχ₀₁_mem : ∀ s, 0 ≤ χ₀₁ s ∧ χ₀₁ s ≤ 1 := fun s =>
    ⟨by dsimp only [χ₀₁]; linarith [bumpSmooth_le_one ((s - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2))],
     by dsimp only [χ₀₁]; linarith [bumpSmooth_nonneg ((s - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2))]⟩
  let H₂ : Euc4 → ℝ := fun x => d₂ * χ₃ (x 3 ^ 2) * χ₀₁ (x 0 ^ 2 + x 1 ^ 2)
  have hH₂_cd : ContDiff ℝ ∞ H₂ :=
    (contDiff_const.mul (hχ₃_cd.comp ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.pow 2))).mul
      (hχ₀₁_cd.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2)))
  have hH₂_indep : ∀ (x : Euc4) (s : ℝ), H₂ (x + s • EuclideanSpace.single (2 : Fin 4) 1) = H₂ x := fun x s => by
    dsimp only [H₂]; simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
  have hH₂_zero_01 : ∀ x : Euc4, (3 / 32 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 → H₂ x = 0 := fun x hx => by
    dsimp only [H₂, χ₀₁]
    rw [bumpSmooth_eq_one ((one_le_div hden01).mpr (by linarith)), sub_self, mul_zero]
  have hH₂_zero_3 : ∀ x : Euc4, (r_disc' / 4) ^ 2 ≤ x 3 ^ 2 → H₂ x = 0 := fun x hx => by
    dsimp only [H₂, χ₃]
    rw [bumpSmooth_eq_one ((one_le_div hden3).mpr (by linarith)), sub_self, mul_zero, zero_mul]
  have hH₂_supp : ∀ x : Euc4, (1 / 8 : ℝ) ^ 2 ≤ (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i) ^ 2) →
      H₂ x = 0 := fun x hx => by
    rw [Fin.sum_univ_four] at hx; simp at hx
    by_cases h3 : (r_disc' / 4) ^ 2 ≤ x 3 ^ 2
    · exact hH₂_zero_3 x h3
    · push Not at h3; apply hH₂_zero_01 x; nlinarith
  have hdrop2_K : {x : Euc4 | (∑ i : Fin 4, if i = (2 : Fin 4) then (0 : ℝ) else (x i) ^ 2) ≤ (1 / 8 : ℝ) ^ 2 ∧
      103 / 64 ≤ x 2 ∧ x 2 ≤ x_min 2 + r_disc' / 4} ⊆ K_inner := fun x ⟨htr, hlo, hhi⟩ => by
    rw [Fin.sum_univ_four] at htr; simp at htr
    have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 3)]
    have h3s : x 3 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h3a : |x 3| ≤ 1 / 8 := by rw [← sq_abs] at h3s; nlinarith [abs_nonneg (x 3)]
    exact ⟨by nlinarith, by linarith, by linarith⟩
  obtain ⟨Φ_drop2, hdrop2_push, hdrop2_out, hdrop2_other, hdrop2_bd⟩ :=
    smoothCoordPush4D (U := beltAnnDomOf R_big) (2 : Fin 4)
      (103 / 64) (13 / 8) (x_min 2) (x_min 2 + r_disc' / 4)
      (by norm_num) (by linarith) (by linarith) (1 / 8) (by norm_num)
      (hdrop2_K.trans hKinner_sub) H₂ hH₂_cd hH₂_indep hH₂_supp
  have hdrop2_fixK : ∀ t x, x ∉ K_inner → Φ_drop2.toAmbient.homeo t x = x := fun t x hx =>
    hdrop2_out t x (by by_contra h; push Not at h; exact hx (hdrop2_K ⟨h.1, h.2.1, h.2.2⟩))
  -- Assemble `Φ_2`, `K_2_euc`, and `h_cap`!
  let Φ_2 : SmoothAmbientIsotopy4D (beltAnnDomOf R_big) := Φ_16.comp (Φ_exp.comp Φ_drop2)
  let K_2_euc : Set Euc4 := K_drop1 ∪ K_inner
  let λ_sc : ℝ := r_disc' / (3 / 32)
  have hλ_pos : 0 < λ_sc := by positivity
  let h_cap : Euc 2 → Euc 2 := fun v => h_1 (λ_sc • v)
  have hK2_cpt : IsCompact K_2_euc := hKdrop1_cpt.union hKinner_cpt
  have hK2_sub : K_2_euc ⊆ beltAnnDomOf R_big := Set.union_subset hKdrop1_sub hKinner_sub
  have hK2_geom : ∀ x ∈ K_2_euc, (5 / 4 : ℝ) ≤ x 2 ∧ |x 3| ≤ 1 / 4 := fun x hx =>
    hx.elim (hKdrop1_geom x) (fun h => ⟨h.2.1, h.2.2⟩)
  have hΦ2_fix : ∀ t x, x ∉ K_2_euc → Φ_2.toAmbient.homeo t x = x :=
    hcomp_fix K_2_euc _ _
      (hcomp_fix K_2_euc _ _ (fun t x hx => hdrop1_fix t x fun h => hx (Or.inl h))
        (fun t x hx => hmid_fixK t x fun h => hx (Or.inr h)))
      (hcomp_fix K_2_euc _ _ (fun t x hx => hexp_fixK t x fun h => hx (Or.inr h))
        (fun t x hx => hdrop2_fixK t x fun h => hx (Or.inr h)))
  have hΨ2_eq_comp : ∀ p : M, (Φ_2.liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 p =
      ((Φ_exp.comp Φ_drop2).liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1
        (Ψ_16.toGlobal.homeo 1 p) := fun p => by
    by_cases hps : p ∈ e_big.source
    · have hx_tgt : e_big p ∈ e_big.target := e_big.map_source hps
      have h16_tgt : Φ_16.toAmbient.homeo 1 (e_big p) ∈ e_big.target := by
        by_contra hnot
        have hnotK : Φ_16.toAmbient.homeo 1 (e_big p) ∉ K_2_euc := fun h => hnot (by rw [he_tgt]; exact hK2_sub h)
        have hfix := hcomp_fix K_2_euc _ _ (fun t x hx => hdrop1_fix t x fun h => hx (Or.inl h))
          (fun t x hx => hmid_fixK t x fun h => hx (Or.inr h)) 1 _ hnotK
        exact hnot (((Φ_16.toAmbient.homeo 1).injective hfix) ▸ hx_tgt)
      change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_2.toAmbient).homeo 1 p =
        (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient).homeo 1
          ((DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_16.toAmbient).homeo 1 p)
      rw [DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_2.toAmbient 1 hps,
          DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_16.toAmbient 1 hps,
          DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient 1 h16_tgt,
          SmoothAmbientIsotopy4D.comp_apply_one]
    · have h1 := DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_2.toAmbient 1
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
      have h2 := DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_16.toAmbient 1
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
      have h3 := DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient 1
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
      change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_2.toAmbient).homeo 1 p =
        (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient).homeo 1
          ((DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_16.toAmbient).homeo 1 p)
      rw [h1, h2, h3]
  have hlin_cd : ContDiff ℝ ∞ (fun v : Euc 2 => if useFlip then flip2 (λ_sc • v) else λ_sc • v) := by
    split_ifs
    · exact flip2.contDiff.comp (contDiff_const.smul contDiff_id)
    · exact contDiff_const.smul contDiff_id
  have hhcap_cd : ContDiffOn ℝ ∞ h_cap (Metric.ball 0 (3 / 32)) := by
    refine contDiffOn_const.add (hhst_cd.comp hlin_cd.contDiffOn fun v hv => ?_)
    rw [Metric.mem_ball, dist_zero_right] at hv ⊢
    have hsc : ‖λ_sc • v‖ < r_disc' := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hλ_pos]
      dsimp only [λ_sc]; calc (r_disc' / (3 / 32)) * ‖v‖ < (r_disc' / (3 / 32)) * (3 / 32) := by nlinarith
        _ = r_disc' := by ring
    have hrdisc'_lt : r_disc' < 2 * r₀ := by
      have : r_disc' ≤ r₀ / 4 := hrdisc'_le_disc.trans (min_le_left _ _); linarith
    split_ifs
    · rw [hflip2_norm]; linarith
    · linarith
  refine ⟨Φ_2, K_2_euc, θ_min, h_cap, hK2_cpt, hK2_sub, hK2_geom, hΦ2_fix, hhcap_cd, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: Flat disc `u ∈ closedBall 0 (1/16)` lands on `(u₀, u₁, 13/8, 0)`!
    intro u hu
    have hnu : ‖u‖ ≤ 1 / 16 := by simpa using hu
    have hλu_le : ‖λ_sc • u‖ ≤ r_disc' := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hλ_pos]
      dsimp only [λ_sc]; nlinarith
    have hλu_disc : λ_sc • u ∈ Metric.closedBall (0 : Euc 2) r_disc := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hλu_le.trans hrdisc'_le_disc
    dsimp only
    rw [hΨ2_eq_comp, hΨ16_disc (λ_sc • u) hλu_disc]
    have hpt_dom : WithLp.toLp 2 ![(λ_sc • u) 0, (λ_sc • u) 1, x_min 2, 0] ∈ beltAnnDomOf R_big :=
      hKinner_sub ⟨by
        have hsq : ((λ_sc • u) 0) ^ 2 + ((λ_sc • u) 1) ^ 2 = ‖λ_sc • u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; nlinarith,
        by simp; linarith, by simp; norm_num⟩
    change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient).homeo 1 _ = _
    rw [DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient 1 (by rwa [he_tgt]),
        SmoothAmbientIsotopy4D.comp_apply_one]
    have hexp_pt : Φ_exp.toAmbient.homeo 1 (WithLp.toLp 2 ![(λ_sc • u) 0, (λ_sc • u) 1, x_min 2, 0]) =
        WithLp.toLp 2 ![u 0, u 1, x_min 2, 0] := by
      have hsq : ((λ_sc • u) 0) ^ 2 + ((λ_sc • u) 1) ^ 2 ≤ r_disc' ^ 2 := by
        have h1 : ((λ_sc • u) 0) ^ 2 + ((λ_sc • u) 1) ^ 2 = ‖λ_sc • u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (λ_sc • u)]
      have h2 := hexp_in ((λ_sc • u) 0) ((λ_sc • u) 1) (x_min 2) 0 hsq
        (by simp [c_sh3]; positivity) (by simp [c_sh3]; positivity)
      have hlhs : WithLp.toLp 2 ![c_sh3 0 + (λ_sc • u) 0, c_sh3 1 + (λ_sc • u) 1, x_min 2, 0] =
          WithLp.toLp 2 ![(λ_sc • u) 0, (λ_sc • u) 1, x_min 2, 0] := by ext i; fin_cases i <;> simp [c_sh3]
      rw [hlhs] at h2; rw [h2]
      ext i; fin_cases i
      · simp [c_sh3, PiLp.smul_apply, smul_eq_mul, λ_sc]; field_simp [hrdisc'_pos.ne']
      · simp [c_sh3, PiLp.smul_apply, smul_eq_mul, λ_sc]; field_simp [hrdisc'_pos.ne']
      · simp
      · simp
    rw [hexp_pt]
    let x_u : Euc4 := WithLp.toLp 2 ![u 0, u 1, x_min 2, 0]
    have hH2_u : H₂ x_u = d₂ := by
      dsimp only [H₂, χ₃, χ₀₁, x_u]
      have h3 : ((0 : ℝ) ^ 2 - (r_disc' / 8) ^ 2) / ((r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden3.le
      have h01_sq : u 0 ^ 2 + u 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
        have h1 : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg u]
      have h01 : (u 0 ^ 2 + u 1 ^ 2 - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hden01.le
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [bumpSmooth_eq_zero h3, bumpSmooth_eq_zero h01]; ring
    have hdp := hdrop2_push x_u (fun s hs => by
      rw [hH2_u]; change 13 / 8 ≤ x_min 2 + s * d₂ ∧ x_min 2 + s * d₂ ≤ x_min 2
      dsimp only [d₂]; constructor <;> nlinarith [hs.1, hs.2])
    change e_big.symm (Φ_drop2.toAmbient.homeo 1 x_u) = _
    rw [hdp, hH2_u]; congr 1; ext i; fin_cases i <;>
      simp [x_u, d₂, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
  · -- Clause 2: `fderiv ℝ h_cap u` is bijective on `Metric.ball 0 (3 / 256)`!
    intro u hu
    have hnu : ‖u‖ < 3 / 256 := by simpa using hu
    let T_lin : Euc 2 →L[ℝ] Euc 2 :=
      if useFlip then flip2.comp (λ_sc • ContinuousLinearMap.id ℝ (Euc 2))
      else λ_sc • ContinuousLinearMap.id ℝ (Euc 2)
    have hT_bij : Function.Bijective T_lin := by
      have hsc_bij : Function.Bijective (λ_sc • ContinuousLinearMap.id ℝ (Euc 2)) := by
        have hinj : Function.Injective (λ_sc • ContinuousLinearMap.id ℝ (Euc 2)) := fun a b hEq =>
          smul_right_injective (Euc 2) hλ_pos.ne' hEq
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      dsimp only [T_lin]; split_ifs
      · have hfl_inj : Function.Injective flip2 := fun a b hEq => by
          ext i; fin_cases i
          · have := congrArg (fun z : Euc 2 => z 0) hEq; simp [flip2] at this; exact this
          · have := congrArg (fun z : Euc 2 => z 1) hEq; simp [flip2] at this; exact this
        exact ⟨hfl_inj, LinearMap.injective_iff_surjective.mp hfl_inj⟩ |>.comp hsc_bij
      · exact hsc_bij
    have hTu_le : ‖T_lin u‖ ≤ r₀ := by
      have hsc : ‖λ_sc • u‖ < r_disc' := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hλ_pos]; dsimp only [λ_sc]; nlinarith
      have hdisc_r0 : r_disc' ≤ r₀ / 4 := hrdisc'_le_disc.trans (min_le_left _ _)
      dsimp only [T_lin]; split_ifs
      · change ‖flip2 (λ_sc • u)‖ ≤ r₀; rw [hflip2_norm]; linarith
      · change ‖λ_sc • u‖ ≤ r₀; linarith
    have hhcap_eq : h_cap = fun v => sphereLocalCoord4D θ_min + h_st (T_lin v) := by
      ext v i; dsimp only [h_cap, h_1, h_raw, T_lin]; split_ifs <;> rfl
    rw [hhcap_eq]
    have hfd_hst : DifferentiableAt ℝ h_st (T_lin u) :=
      (hhst_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))).differentiableAt (by simp)
    have hfd : HasFDerivAt (fun v => sphereLocalCoord4D θ_min + h_st (T_lin v))
        ((fderiv ℝ h_st (T_lin u)).comp T_lin) u := by
      have h1 : HasFDerivAt (fun v => h_st (T_lin v)) ((fderiv ℝ h_st (T_lin u)).comp T_lin) u :=
        hfd_hst.hasFDerivAt.comp u T_lin.hasFDerivAt
      exact ((hasFDerivAt_const _ u).add h1).congr_fderiv (by simp)
    rw [hfd.fderiv]
    exact (hhst_bij (T_lin u) (by simpa [Metric.mem_closedBall, dist_zero_right] using hTu_le)).comp hT_bij
  · -- Clause 3: hemisphere & inverse check on `Metric.ball 0 (3 / 256)`!
    intro u hu
    have hnu : ‖u‖ < 3 / 256 := by simpa using hu
    have hfu_le : ‖(if useFlip then flip2 (λ_sc • u) else λ_sc • u)‖ ≤ r₀ := by
      have hsc : ‖λ_sc • u‖ < r_disc' := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hλ_pos]; dsimp only [λ_sc]; nlinarith
      have hdisc_r0 : r_disc' ≤ r₀ / 4 := hrdisc'_le_disc.trans (min_le_left _ _)
      split_ifs; rw [hflip2_norm]; linarith; linarith
    have hz_ball : h_raw (λ_sc • u) ∈ Metric.ball (0 : Euc 2) r_f :=
      hhst_in _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hfu_le)
    exact ⟨(hf4_good (h_raw (λ_sc • u)) hz_ball).2, sphereLocalInv4D_sphereLocalParam4D_self θ_min (h_cap u)⟩
  · -- Clause 4: determinant sign matches `pos : Bool`!
    let T_lin : Euc 2 →L[ℝ] Euc 2 :=
      if useFlip then flip2.comp (λ_sc • ContinuousLinearMap.id ℝ (Euc 2))
      else λ_sc • ContinuousLinearMap.id ℝ (Euc 2)
    have hhcap_eq : h_cap = fun v => sphereLocalCoord4D θ_min + h_st (T_lin v) := by
      ext v i; dsimp only [h_cap, h_1, h_raw, T_lin]; split_ifs <;> rfl
    have hfd_hst0 : DifferentiableAt ℝ h_st 0 :=
      (hhst_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))).differentiableAt (by simp)
    have hfd0 : fderiv ℝ h_cap 0 = (fderiv ℝ h_st 0).comp T_lin := by
      rw [hhcap_eq]
      have h1 : HasFDerivAt (fun v => h_st (T_lin v)) ((fderiv ℝ h_st 0).comp T_lin) 0 := by
        have h0 : T_lin 0 = 0 := map_zero T_lin
        exact (h0 ▸ hfd_hst0.hasFDerivAt).comp 0 T_lin.hasFDerivAt
      exact ((hasFDerivAt_const _ 0).add h1 |>.congr_fderiv (by simp)).fderiv
    have hdet_sc : LinearMap.det (λ_sc • LinearMap.id (R := ℝ) (M := Euc 2)) = λ_sc ^ 2 := by
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    have hdet_T : LinearMap.det T_lin.toLinearMap = if useFlip then -(λ_sc ^ 2) else λ_sc ^ 2 := by
      dsimp only [T_lin]; split_ifs
      · change LinearMap.det (flip2.toLinearMap.comp (λ_sc • LinearMap.id)) = _
        rw [LinearMap.det_comp, hflip2_det, hdet_sc]; ring
      · exact hdet_sc
    have hdet_cap : LinearMap.det (fderiv ℝ h_cap 0).toLinearMap =
        LinearMap.det (fderiv ℝ h_st 0).toLinearMap * (if useFlip then -(λ_sc ^ 2) else λ_sc ^ 2) := by
      rw [hfd0]; change LinearMap.det ((fderiv ℝ h_st 0).toLinearMap.comp T_lin.toLinearMap) = _
      rw [LinearMap.det_comp, hdet_T]
    rw [hdet_cap]
    set D : ℝ := LinearMap.det (fderiv ℝ σ 0).toLinearMap * LinearMap.det (fderiv ℝ h_st 0).toLinearMap
    have hD_ne : D ≠ 0 := mul_ne_zero hσ_det0_ne hhst_det0_ne
    have hλ2_pos : 0 < λ_sc ^ 2 := sq_pos_of_pos hλ_pos
    have hprod_eq : LinearMap.det (fderiv ℝ σ 0).toLinearMap *
        (LinearMap.det (fderiv ℝ h_st 0).toLinearMap * (if useFlip then -(λ_sc ^ 2) else λ_sc ^ 2)) =
        D * (if useFlip then -(λ_sc ^ 2) else λ_sc ^ 2) := by ring
    rw [hprod_eq]
    by_cases hfl : useFlip = true
    · rw [if_pos hfl]
      have hne : (0 < D) ≠ (pos = true) := of_decide_eq_true hfl
      cases pos
      · simp only [Bool.false_eq_true, iff_false, not_lt]
        have hD_pos : 0 < D := by by_contra hle; exact hne (propext ⟨fun h => absurd h hle, fun h => Bool.noConfusion h⟩)
        nlinarith
      · simp only [iff_true]
        have hD_neg : D < 0 := lt_of_le_of_ne (not_lt.mp fun hpos => hne (propext ⟨fun _ => rfl, fun _ => hpos⟩)) hD_ne
        nlinarith
    · rw [if_neg hfl]
      have heq : (0 < D) = (pos = true) := by
        have hnot : ¬((0 < D) ≠ (pos = true)) := of_decide_eq_false (Bool.eq_false_iff.mpr hfl)
        exact not_ne_iff.mp hnot
      rw [← heq]
      exact ⟨fun h => by nlinarith, fun h => mul_pos h hλ2_pos⟩
  · -- Clause 5: Global exact dichotomy inside `{x₀² + x₁² + x₂² ≤ (99/64)², |x₃| ≤ π/4}`!
    intro θ x hx hx99 hx3 hHit
    rw [hΨ2_eq_comp] at hHit
    set p_6 := Ψ_16.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core θ))
    have hp6_A6 : p_6 ∈ A_6 := ⟨Ψ_1.toGlobal.homeo 1 (att_a.core θ), ⟨_, ⟨θ, rfl⟩, rfl⟩, rfl⟩
    -- Pull `x` back through `Φ_drop2` and `Φ_exp`:
    by_cases hxK : x ∈ K_inner
    · have hp6_in : p_6 ∈ e_big.symm '' K_inner := by
        by_contra hnot
        have hfix : ((Φ_exp.comp Φ_drop2).liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 p_6 = p_6 := by
          by_cases hps : p_6 ∈ e_big.source
          · change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient).homeo 1 p_6 = p_6
            rw [DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient 1 hps,
                hcomp_fix K_inner _ _ hexp_fixK hdrop2_fixK 1 (e_big p_6) (fun h => hnot ⟨e_big p_6, h, e_big.left_inv hps⟩),
                e_big.left_inv hps]
          · exact DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient 1
              fun ⟨y, hy, hyp⟩ => hps (hyp ▸ e_big.map_target (by rwa [he_tgt]))
        exact hnot ⟨x, hxK, (hfix.symm.trans hHit).symm⟩
      rcases hp6_in with ⟨x_6, hx6_K, hp6_eq⟩
      have hx6_dom : x_6 ∈ beltAnnDomOf R_big := hKinner_sub hx6_K
      have hx6_tgt : x_6 ∈ e_big.target := by rwa [he_tgt]
      have hx6_ge : x_min 2 ≤ x_6 2 := hA6_min x_6 hx6_dom hx6_K.1 (hp6_eq ▸ hp6_A6)
      have hx_img : (Φ_exp.comp Φ_drop2).toAmbient.homeo 1 x_6 = x := by
        have h1 : (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient).homeo 1 (e_big.symm x_6) =
            e_big.symm ((Φ_exp.comp Φ_drop2).toAmbient.homeo 1 x_6) :=
          DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient 1 hx6_tgt
        have h2 : e_big.symm ((Φ_exp.comp Φ_drop2).toAmbient.homeo 1 x_6) = e_big.symm x := h1.symm.trans (hp6_eq ▸ hHit)
        have hdom_img : (Φ_exp.comp Φ_drop2).toAmbient.homeo 1 x_6 ∈ beltAnnDomOf R_big := by
          by_contra hnot
          have hnotK : (Φ_exp.comp Φ_drop2).toAmbient.homeo 1 x_6 ∉ K_inner := fun h => hnot (hKinner_sub h)
          have hEq := ((Φ_exp.comp Φ_drop2).toAmbient.homeo 1).injective
            (hcomp_fix K_inner _ _ hexp_fixK hdrop2_fixK 1 _ hnotK)
          exact hnotK (hEq.symm ▸ hx6_K)
        exact e_big.symm.injOn (by rwa [he_tgt]) (by rwa [he_tgt]) h2
      rw [SmoothAmbientIsotopy4D.comp_apply_one] at hx_img
      set x_7 := Φ_exp.toAmbient.homeo 1 x_6
      have hx7_2 : x_7 2 = x_6 2 := (hexp_23 x_6).1
      have hx7_3 : x_7 3 = x_6 3 := (hexp_23 x_6).2
      have hx7_ge : x_min 2 ≤ x_7 2 := hx7_2 ▸ hx6_ge
      have hx_0 : x 0 = x_7 0 := by rw [← hx_img]; exact hdrop2_other x_7 0 (by decide)
      have hx_1 : x 1 = x_7 1 := by rw [← hx_img]; exact hdrop2_other x_7 1 (by decide)
      have hx_3 : x 3 = x_7 3 := by rw [← hx_img]; exact hdrop2_other x_7 3 (by decide)
      have hH2_bd : d₂ ≤ H₂ x_7 ∧ H₂ x_7 ≤ 0 := by
        dsimp only [H₂]
        have h3 := hχ₃_mem (x_7 3 ^ 2)
        have h01 := hχ₀₁_mem (x_7 0 ^ 2 + x_7 1 ^ 2)
        have hmul : 0 ≤ χ₃ (x_7 3 ^ 2) * χ₀₁ (x_7 0 ^ 2 + x_7 1 ^ 2) ∧
            χ₃ (x_7 3 ^ 2) * χ₀₁ (x_7 0 ^ 2 + x_7 1 ^ 2) ≤ 1 := ⟨mul_nonneg h3.1 h01.1, by nlinarith⟩
        constructor <;> nlinarith
      have hx2_ge_138 : (13 / 8 : ℝ) ≤ x 2 := by
        have hbd := (hdrop2_bd x_7).1
        rw [hx_img, min_eq_right hH2_bd.2] at hbd
        dsimp only [d₂] at hH2_bd; linarith
      by_cases hact : x_7 0 ^ 2 + x_7 1 ^ 2 ≤ (3 / 32 : ℝ) ^ 2 ∧ |x_7 3| ≤ r_disc' / 4 ∧ x_7 2 ≤ x_min 2 + r_disc' / 4
      · -- Active region: by 4-line Isolation Lemma, `x_6` lies on the exact flat disc `u ↦ (u₀, u₁, x_min 2, 0)`!
        let u₀ : ℝ := λ_sc * x_7 0
        let u₁ : ℝ := λ_sc * x_7 1
        let x_pre : Euc4 := WithLp.toLp 2 ![u₀, u₁, x_7 2, x_7 3]
        have hu01_sq : u₀ ^ 2 + u₁ ^ 2 ≤ r_disc' ^ 2 := by
          dsimp only [u₀, u₁, λ_sc]
          have : (r_disc' / (3 / 32) * x_7 0) ^ 2 + (r_disc' / (3 / 32) * x_7 1) ^ 2 =
              (r_disc' / (3 / 32)) ^ 2 * (x_7 0 ^ 2 + x_7 1 ^ 2) := by ring
          rw [this]; nlinarith [hact.1, sq_nonneg (r_disc' / (3 / 32))]
        have hexp_pre : Φ_exp.toAmbient.homeo 1 x_pre = x_7 := by
          have h1 := hexp_in u₀ u₁ (x_7 2) (x_7 3) hu01_sq
            (by simp [c_sh3]; rw [abs_le]; constructor <;> linarith)
            (by simp [c_sh3]; linarith [hact.2.1])
          have hlhs : WithLp.toLp 2 ![c_sh3 0 + u₀, c_sh3 1 + u₁, x_7 2, x_7 3] = x_pre := by
            ext i; fin_cases i <;> simp [c_sh3, x_pre]
          rw [hlhs] at h1; rw [h1]
          ext i; fin_cases i
          · simp [c_sh3, u₀, λ_sc]; field_simp [hrdisc'_pos.ne']
          · simp [c_sh3, u₁, λ_sc]; field_simp [hrdisc'_pos.ne']
          · simp
          · simp
        have hx6_eq_pre : x_6 = x_pre := (Φ_exp.toAmbient.homeo 1).injective hexp_pre.symm
        have hx6_ball : x_6 ∈ Metric.ball c_sh3 r_far6 := by
          rw [Metric.mem_ball, dist_eq_norm, hx6_eq_pre]
          have hsq : ‖x_pre - c_sh3‖ ^ 2 = (u₀ ^ 2 + u₁ ^ 2) + (x_7 2 - x_min 2) ^ 2 + x_7 3 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
            simp [x_pre, c_sh3, Real.norm_eq_abs, sq_abs]; ring
          have h2s : (x_7 2 - x_min 2) ^ 2 ≤ (r_disc' / 4) ^ 2 := by nlinarith [hx7_ge, hact.2.2]
          have h3s : x_7 3 ^ 2 ≤ (r_disc' / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x_7 3), hact.2.1]
          have hlt_sq : ‖x_pre - c_sh3‖ ^ 2 < r_far6 ^ 2 := by nlinarith
          nlinarith [norm_nonneg (x_pre - c_sh3)]
        have hθ_near : dist θ θ_min < δ_m := by
          by_contra hge; push Not at hge
          exact (hrfar6_sub hx6_ball).2 ⟨θ, hge, hp6_eq.symm⟩
        obtain ⟨u_1, hu1_disc, hθ_eq_u1⟩ := hδm_spec θ hθ_near
        have hθ_sub : θ = ⟨sphereLocalParam4D θ_min (h_1 u_1), sphereLocalParam4D_mem_sphere θ_min (h_1 u_1)⟩ :=
          Subtype.ext hθ_eq_u1.symm
        have hx6_flat : x_6 = WithLp.toLp 2 ![u_1 0, u_1 1, x_min 2, 0] := by
          have h1 := hΨ16_disc u_1 hu1_disc
          rw [← hθ_sub] at h1
          have h2 : e_big.symm x_6 = e_big.symm (WithLp.toLp 2 ![u_1 0, u_1 1, x_min 2, 0]) := hp6_eq.trans h1
          have hdom_u1 : WithLp.toLp 2 ![u_1 0, u_1 1, x_min 2, 0] ∈ beltAnnDomOf R_big :=
            hKinner_sub ⟨by
              have hnu1 : ‖u_1‖ ≤ 1 / 256 := (by simpa using hu1_disc : ‖u_1‖ ≤ r_disc).trans (min_le_right _ _)
              have hsq : u_1 0 ^ 2 + u_1 1 ^ 2 = ‖u_1‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; nlinarith,
              by simp; linarith, by simp; norm_num⟩
          exact e_big.symm.injOn hx6_tgt (by rwa [he_tgt]) h2
        have hx7_2_eq : x_7 2 = x_min 2 := by rw [hx7_2, hx6_flat]; simp
        have hx7_3_eq : x_7 3 = 0 := by rw [hx7_3, hx6_flat]; simp
        by_cases h16 : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2
        · -- Left disjunct: `x = (u₀, u₁, 13/8, 0)` and `θ.1 = sphereLocalParam4D θ_min (h_cap u)`!
          left
          let v : Euc 2 := WithLp.toLp 2 ![x 0, x 1]
          have hv_cl : v ∈ Metric.closedBall (0 : Euc 2) (1 / 16) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hsq : ‖v‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v, Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg v]
          have hu1_eq : u_1 = λ_sc • v := by
            ext i; fin_cases i
            · have h0 := congrArg (fun z : Euc4 => z 0) (hx6_flat.symm.trans hx6_eq_pre)
              simpa [x_pre, u₀, v, hx_0, PiLp.smul_apply, smul_eq_mul] using h0
            · have h1 := congrArg (fun z : Euc4 => z 1) (hx6_flat.symm.trans hx6_eq_pre)
              simpa [x_pre, u₁, v, hx_1, PiLp.smul_apply, smul_eq_mul] using h1
          have hH2_x7 : H₂ x_7 = d₂ := by
            dsimp only [H₂, χ₃, χ₀₁]
            rw [hx7_3_eq, ← hx_0, ← hx_1]
            have h3 : ((0 : ℝ) ^ 2 - (r_disc' / 8) ^ 2) / ((r_disc' / 4) ^ 2 - (r_disc' / 8) ^ 2) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden3.le
            have h01 : (x 0 ^ 2 + x 1 ^ 2 - (1 / 16 : ℝ) ^ 2) / ((3 / 32 : ℝ) ^ 2 - (1 / 16 : ℝ) ^ 2) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) hden01.le
            rw [bumpSmooth_eq_zero h3, bumpSmooth_eq_zero h01]; ring
          have hx_eq_drop : x = x_7 + d₂ • EuclideanSpace.single (2 : Fin 4) 1 := by
            rw [← hx_img, ← hH2_x7]
            exact hdrop2_push x_7 (fun s hs => by
              rw [hx7_2_eq, hH2_x7]; dsimp only [d₂]; constructor <;> nlinarith [hs.1, hs.2])
          refine ⟨v, hv_cl, by dsimp only [h_cap]; rw [← hu1_eq, hθ_eq_u1], ?_⟩
          rw [hx_eq_drop]; ext i; fin_cases i
          · simp [v, hx_0, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
          · simp [v, hx_1, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
          · simp [hx7_2_eq, d₂, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
          · simp [hx7_3_eq, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
        · -- Right disjunct: `(1/16)² < x₀² + x₁² + x₃²` and `13/8 ≤ x 2`!
          push Not at h16
          right; exact ⟨hx2_ge_138, Or.inl (by nlinarith [sq_nonneg (x 3)])⟩
      · -- Outside active region: `Φ_drop2` fixes `x_7`, so `x 2 = x_7 2 ≥ x_min 2 > 111/64 > 105/64`!
        have hx2_eq_x7 : x 2 = x_7 2 := by
          by_cases hhi : x_min 2 + r_disc' / 4 < x_7 2
          · rw [← hx_img, hdrop2_out 1 x_7 (Or.inr (Or.inr hhi))]
          · push Not at hhi
            have hH2_0 : H₂ x_7 = 0 := by
              by_cases h01 : x_7 0 ^ 2 + x_7 1 ^ 2 ≤ (3 / 32 : ℝ) ^ 2
              · have h3_gt : r_disc' / 4 < |x_7 3| := by
                  by_contra h3_le; push Not at h3_le; exact hact ⟨h01, h3_le, hhi⟩
                apply hH₂_zero_3 x_7
                rw [← sq_abs]; nlinarith [abs_nonneg (x_7 3)]
              · push Not at h01; exact hH₂_zero_01 x_7 h01.le
            have hbd := hdrop2_bd x_7
            rw [hx_img, hH2_0, min_self, max_self, add_zero] at hbd
            linarith
        right; exact ⟨by linarith, Or.inr (by linarith)⟩
    · -- `x ∉ K_inner`: `Φ_exp.comp Φ_drop2` fixes `e_big.symm x`, so `e_big.symm x ∈ A_6`, hence `x 2 ≥ x_min 2 > 105/64`!
      have hfix_x : ((Φ_exp.comp Φ_drop2).liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1 (e_big.symm x) =
          e_big.symm x := by
        change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient).homeo 1 (e_big.symm x) = e_big.symm x
        rw [DiffTop.extendIsotopyOfChart_apply_chart e_big (by rw [he_tgt]) (Φ_exp.comp Φ_drop2).toAmbient 1 (by rwa [he_tgt]),
            hcomp_fix K_inner _ _ hexp_fixK hdrop2_fixK 1 x hxK]
      have hp6_eq : p_6 = e_big.symm x :=
        (((Φ_exp.comp Φ_drop2).liftToManifold e_big he_big (by rw [he_tgt])).toGlobal.homeo 1).injective
          (hHit.trans hfix_x.symm)
      have hx2_ge : x_min 2 ≤ x 2 := hA6_min x hx (by nlinarith) (hp6_eq ▸ hp6_A6)
      right; exact ⟨by linarith, Or.inr (by linarith)⟩

/-- Changing the second argument of `transverseSign` by ANY `C¹` local diffeomorphism
`T : Euc 2 → Euc 2` (`det(DT(x₂)) ≠ 0`) multiplies `transverseSign` by `sign(det(DT(x₂)))`! -/
lemma transverseSign_comp_right_nonzero_det
    {f₁ f₂ : Euc 2 → Euc4} {T : Euc 2 → Euc 2} {x₁ x₂ : Euc 2}
    (hf₂ : DifferentiableAt ℝ f₂ (T x₂)) (hT : DifferentiableAt ℝ T x₂)
    (hdetT : LinearMap.det (fderiv ℝ T x₂).toLinearMap ≠ 0) :
    transverseSign (show 2 + 2 = 4 by norm_num) f₁ (f₂ ∘ T) x₁ x₂ =
      (if 0 < LinearMap.det (fderiv ℝ T x₂).toLinearMap then (1 : ℤ) else -1) *
        transverseSign (show 2 + 2 = 4 by norm_num) f₁ f₂ x₁ (T x₂) := by
  let blockT : Euc4 →L[ℝ] Euc4 :=
    (inlEuc (show 2 + 2 = 4 by norm_num)).comp (projLeft (show 2 + 2 = 4 by norm_num)) +
    (inrEuc (show 2 + 2 = 4 by norm_num)).comp
      ((fderiv ℝ T x₂).comp (projRight (show 2 + 2 = 4 by norm_num)))
  have htd : transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ (f₂ ∘ T) x₁ x₂ =
      (transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ f₂ x₁ (T x₂)).comp blockT := by
    have hfd : fderiv ℝ (f₂ ∘ T) x₂ = (fderiv ℝ f₂ (T x₂)).comp (fderiv ℝ T x₂) :=
      (hf₂.hasFDerivAt.comp x₂ hT.hasFDerivAt).fderiv
    ext z i
    simp [transverseDiffMap, blockT, hfd, projLeft_inlEuc, projRight_inlEuc,
      projLeft_inrEuc, projRight_inrEuc]
  have hdet_block : LinearMap.det blockT.toLinearMap = LinearMap.det (fderiv ℝ T x₂).toLinearMap := by
    let eP : (Euc 2 × Euc 2) ≃ₗ[ℝ] Euc4 := (prodEucEquiv (show 2 + 2 = 4 by norm_num)).toLinearEquiv
    have hconj : blockT.toLinearMap =
        eP.toLinearMap.comp
          ((LinearMap.prodMap (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2) (fderiv ℝ T x₂).toLinearMap).comp
            eP.symm.toLinearMap) := by
      ext z i
      change (blockT z) i =
        (prodEucEquiv (show 2 + 2 = 4 by norm_num)
          (((prodEucEquiv (show 2 + 2 = 4 by norm_num)).symm z).1,
            fderiv ℝ T x₂ (((prodEucEquiv (show 2 + 2 = 4 by norm_num)).symm z).2))) i
      have hsum : blockT z =
          prodEucEquiv (show 2 + 2 = 4 by norm_num)
            (projLeft (show 2 + 2 = 4 by norm_num) z,
              fderiv ℝ T x₂ (projRight (show 2 + 2 = 4 by norm_num) z)) := by
        dsimp only [blockT, inlEuc, inrEuc]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          add_apply, ← map_add]
        congr 1; apply Prod.ext <;> simp
      rw [hsum]; rfl
    rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  unfold transverseSign
  rw [htd]
  change (if 0 < LinearMap.det ((transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ f₂ x₁ (T x₂)).toLinearMap.comp
        blockT.toLinearMap) then (1 : ℤ)
      else if LinearMap.det ((transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ f₂ x₁ (T x₂)).toLinearMap.comp
        blockT.toLinearMap) < 0 then -1 else 0) = _
  rw [LinearMap.det_comp, hdet_block, mul_comm]
  set a := LinearMap.det (fderiv ℝ T x₂).toLinearMap
  set b := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) f₁ f₂ x₁ (T x₂)).toLinearMap
  rcases lt_or_gt_of_ne hdetT with ha | ha
  · rw [if_neg (not_lt.mpr ha.le)]
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [if_pos (mul_pos_of_neg_of_neg ha hb), if_neg (not_lt.mpr hb.le), if_pos hb]; ring
    · simp
    · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos ha hb).le), if_pos (mul_neg_of_neg_of_pos ha hb), if_pos hb]; ring
  · rw [if_pos ha, one_mul]
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg ha hb).le), if_pos (mul_neg_of_pos_of_neg ha hb),
          if_neg (not_lt.mpr hb.le), if_pos hb]
    · simp
    · rw [if_pos (mul_pos ha hb), if_pos hb]

/-- **Exact Geometry of `Φ_3 := Φ_dent.comp Φ_exp` in `beltEucDom` (`dent_beltExpand_exact_geometry_4d`)**:
Packages `Φ_dent` (`exists_dentIsotopy4D`) followed by `Φ_exp` (`exists_smoothBeltExpand4D`) inside `beltEucDom`,
showing:
1. Supported in `{x₀² + x₁² + x₂² ≤ (99/64)² ∧ |x₃| ≤ π/4}`,
2. Maps the inner cap `(u₀, u₁, 13/8, 0)` (`‖u‖ < 3/256`) onto `((3/2) • capRayMap u, 0)`,
3. Maps the outer skirt (`3/256 ≤ ‖u‖ ≤ 1/16`) and the entire non-dent upper zone (`13/8 ≤ x₂`, `|x₃| ≤ 1/4`)
   into `{3/2 ≤ ‖Y‖ ≤ 99/64, |α| ≤ 1/4, 0 < Y₂}`! -/
set_option maxHeartbeats 800000 in
lemma dent_beltExpand_exact_geometry_4d :
    ∃ Φ_3 : SmoothAmbientIsotopy4D beltEucDom,
      (∀ t (x : Euc4), ((99 / 64 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
        Φ_3.toAmbient.homeo t x = x) ∧
      (∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
        Φ_3.toAmbient.homeo 1 (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) =
          WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1,
            (3 / 2 : ℝ) * capRayMap u 2, 0]) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) (1 / 16), (3 / 256 : ℝ) ≤ ‖u‖ →
        let y := Φ_3.toAmbient.homeo 1 (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0])
        (3 / 2 : ℝ) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ∧
        y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧
        y 3 = 0 ∧ 0 < y 2) ∧
      (∀ x : Euc4, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 → |x 3| ≤ 1 / 4 →
        (13 / 8 : ℝ) ≤ x 2 → ((1 / 16 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ∨ 105 / 64 < x 2) →
        let y := Φ_3.toAmbient.homeo 1 x
        (3 / 2 : ℝ) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ∧
        y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧
        y 3 = x 3 ∧ 0 < y 2) := by
  have hU_dent : {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 ∧
      23 / 16 ≤ x 2 ∧ x 2 ≤ 105 / 64} ⊆ beltEucDom := fun x ⟨htr, hlo, hhi⟩ => by
    have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 3)]
    have h3s : x 3 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h3a : |x 3| ≤ 1 / 16 := by rw [← sq_abs] at h3s; nlinarith [abs_nonneg (x 3)]
    exact ⟨by nlinarith, by linarith [Real.two_le_pi]⟩
  have hU_exp : {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4} ⊆ beltEucDom :=
    fun x ⟨h1, h2⟩ => ⟨by nlinarith, by linarith [Real.pi_pos]⟩
  obtain ⟨Φ_dent, hdent_out, hdent_flat⟩ := exists_dentIsotopy4D hU_dent
  obtain ⟨Φ_exp, hexp_out, hexp_sph, hexp_ray⟩ := exists_smoothBeltExpand4D hU_exp
  let Φ_3 : SmoothAmbientIsotopy4D beltEucDom := Φ_dent.comp Φ_exp
  have h3_out : ∀ t (x : Euc4), ((99 / 64 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
      Φ_3.toAmbient.homeo t x = x := fun t x hx => by
    have hd : ∀ s, Φ_dent.toAmbient.homeo s x = x := fun s => hdent_out s x (by
      by_contra h; push Not at h
      have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 3)]
      have h3s : x 3 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h3a : |x 3| ≤ 1 / 16 := by rw [← sq_abs] at h3s; nlinarith [abs_nonneg (x 3)]
      rcases hx with hx1 | hx2
      · nlinarith [h.2.1, h.2.2]
      · linarith [Real.two_le_pi])
    unfold Φ_3 SmoothAmbientIsotopy4D.comp; dsimp only; split_ifs
    · exact hd _
    · rw [Homeomorph.trans_apply, hd 1]; exact hexp_out _ x hx
  have h3_cap : ∀ u : Euc 2, u 0 ^ 2 + u 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2 →
      Φ_3.toAmbient.homeo 1 (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) =
        WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1,
          (3 / 2 : ℝ) * capRayMap u 2, 0] := fun u hu => by
    rw [SmoothAmbientIsotopy4D.comp_apply_one, hdent_flat, dentProfile_on_cap hu]
    let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
    let s : ℝ := (64 * u 0) ^ 2 + (64 * u 1) ^ 2
    have h1s : 0 ≤ 1 - s := by dsimp only [s]; nlinarith
    let ω : Euc 3 := WithLp.toLp 2 ![64 * u 0, 64 * u 1, -Real.sqrt (1 - s)]
    have hω : ‖ω‖ = 1 := by
      have hsq : ‖ω‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [ω, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, neg_sq, Real.sq_sqrt h1s]
        dsimp only [s]; ring
      nlinarith [norm_nonneg ω]
    have hrt : Real.sqrt ((1 / 64 : ℝ) ^ 2 - (u 0 ^ 2 + u 1 ^ 2)) = (1 / 64 : ℝ) * Real.sqrt (1 - s) := by
      rw [show (1 / 64 : ℝ) ^ 2 - (u 0 ^ 2 + u 1 ^ 2) = (1 / 64 : ℝ) ^ 2 * (1 - s) by dsimp only [s]; ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hxin : WithLp.toLp 2 ![u 0, u 1, (47 / 32 : ℝ) - Real.sqrt ((1 / 64 : ℝ) ^ 2 - (u 0 ^ 2 + u 1 ^ 2)), 0] =
        WithLp.toLp 2 ![(pc + (1 / 64 : ℝ) • ω) 0, (pc + (1 / 64 : ℝ) • ω) 1, (pc + (1 / 64 : ℝ) • ω) 2, 0] := by
      ext i; fin_cases i
      · simp [pc, ω, PiLp.add_apply, PiLp.smul_apply]; ring
      · simp [pc, ω, PiLp.add_apply, PiLp.smul_apply]; ring
      · simp [pc, ω, PiLp.add_apply, PiLp.smul_apply, hrt]; ring
      · simp
    rw [hxin, hexp_sph ω hω 0 (by rw [abs_zero]; positivity)]
    ext i; fin_cases i <;> simp [capRayMap, pc, ω, s, PiLp.add_apply, PiLp.smul_apply] <;> ring
  have hnorm_ray_le : ∀ {ω : Euc 3}, ‖ω‖ = 1 → ∀ {r' : ℝ}, 0 ≤ r' → r' ≤ beltRayRadius (99 / 64) (ω 2) →
      let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
      ‖pc + r' • ω‖ ^ 2 ≤ (99 / 64 : ℝ) ^ 2 := fun {ω} hω {r'} hr'0 hr'le => by
    intro pc
    have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
      have := congrArg (fun t : ℝ => t ^ 2) hω
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this; simpa [Real.norm_eq_abs, sq_abs] using this
    have hsq : ‖pc + r' • ω‖ ^ 2 = (47 / 32 : ℝ) ^ 2 + 2 * (47 / 32) * (ω 2) * r' + r' ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [pc, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
        Real.norm_eq_abs, sq_abs]; nlinarith [hωsq]
    have hsqR := beltRayRadius_sq_eq (R := 99 / 64) (by norm_num) ω hω
    have hsqR' : (47 / 32 : ℝ) ^ 2 + 2 * (47 / 32) * (ω 2) * beltRayRadius (99 / 64) (ω 2) +
        (beltRayRadius (99 / 64) (ω 2)) ^ 2 = (99 / 64 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsqR
      simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
        Real.norm_eq_abs, sq_abs] at hsqR; nlinarith [hωsq, hsqR]
    have hsum : 0 ≤ beltRayRadius (99 / 64) (ω 2) + r' + 2 * (47 / 32) * ω 2 := by
      have hR_def : beltRayRadius (99 / 64) (ω 2) + (47 / 32) * ω 2 =
          Real.sqrt (((47 / 32) * ω 2) ^ 2 + ((99 / 64) ^ 2 - (47 / 32) ^ 2)) := by unfold beltRayRadius; ring
      have h1 : (47 / 32 : ℝ) * |ω 2| ≤ Real.sqrt (((47 / 32) * ω 2) ^ 2 + ((99 / 64) ^ 2 - (47 / 32) ^ 2)) := by
        rw [← Real.sqrt_sq (mul_nonneg (by norm_num) (abs_nonneg (ω 2)))]
        exact Real.sqrt_le_sqrt (by rw [mul_pow, sq_abs]; nlinarith)
      have h2 : -(47 / 32 : ℝ) * ω 2 ≤ (47 / 32) * |ω 2| := by nlinarith [neg_abs_le (ω 2)]
      linarith [hR_def, h1, h2]
    nlinarith [hsq, hsqR', hr'le, hsum]
  have hnorm_in_99 : ∀ {ω : Euc 3}, ‖ω‖ = 1 → ∀ {r : ℝ}, 0 ≤ r →
      ‖WithLp.toLp 2 ![0, 0, 47 / 32] + r • ω‖ ^ 2 ≤ (99 / 64 : ℝ) ^ 2 → r ≤ beltRayRadius (99 / 64) (ω 2) :=
    fun {ω} hω {r} hr0 hle => by
      by_contra hgt; push Not at hgt
      have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
        have := congrArg (fun t : ℝ => t ^ 2) hω
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this; simpa [Real.norm_eq_abs, sq_abs] using this
      have hsq : ‖WithLp.toLp 2 ![0, 0, 47 / 32] + r • ω‖ ^ 2 = (47 / 32 : ℝ) ^ 2 + 2 * (47 / 32) * (ω 2) * r + r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
          Real.norm_eq_abs, sq_abs]; nlinarith [hωsq]
      have hsqR := beltRayRadius_sq_eq (R := 99 / 64) (by norm_num) ω hω
      have hsqR' : (47 / 32 : ℝ) ^ 2 + 2 * (47 / 32) * (ω 2) * beltRayRadius (99 / 64) (ω 2) +
          (beltRayRadius (99 / 64) (ω 2)) ^ 2 = (99 / 64 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsqR
        simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul,
          Real.norm_eq_abs, sq_abs] at hsqR; nlinarith [hωsq, hsqR]
      have hge0 : 0 < beltRayRadius (99 / 64) (ω 2) + (47 / 32) * ω 2 := by
        have hR_def : beltRayRadius (99 / 64) (ω 2) + (47 / 32) * ω 2 =
            Real.sqrt (((47 / 32) * ω 2) ^ 2 + ((99 / 64) ^ 2 - (47 / 32) ^ 2)) := by unfold beltRayRadius; ring
        rw [hR_def]; exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ((47 / 32 : ℝ) * ω 2)])
      nlinarith
  refine ⟨Φ_3, h3_out, ?_, ?_, ?_⟩
  · intro u hu
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2 := by
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg u]
    exact h3_cap u hu_sq
  · intro u hu hge
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hnu_le : ‖u‖ ≤ 1 / 16 := by simpa using hu
    by_cases hcap : u 0 ^ 2 + u 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2
    · dsimp only; rw [h3_cap u hcap]
      have hsph := capRayMap_mem_sphere hcap
      have hsq1 : capRayMap u 0 ^ 2 + capRayMap u 1 ^ 2 + capRayMap u 2 ^ 2 = 1 := by
        have h1 := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hsph)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1
      have hz_pos : 0 < capRayMap u 2 := by
        by_contra hle; push Not at hle
        have hlt := capRayMap_norm_lt_of_z_le_zero hcap hle
        nlinarith [hu_sq, hge]
      refine ⟨by simp; nlinarith, by simp; nlinarith, by simp, by simp; linarith⟩
    · push Not at hcap
      dsimp only; rw [SmoothAmbientIsotopy4D.comp_apply_one, hdent_flat]
      let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
      let d : Euc 3 := WithLp.toLp 2 ![u 0, u 1, dentProfile (u 0) (u 1) - 47 / 32]
      have hd_sq : ‖d‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + (dentProfile (u 0) (u 1) - 47 / 32) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [d, Real.norm_eq_abs, sq_abs]; ring
      have hd_ge : (1 / 64 : ℝ) ≤ ‖d‖ := by
        nlinarith [dentProfile_outside_ball (u 0) (u 1), norm_nonneg d, hd_sq]
      have hd_pos : 0 < ‖d‖ := by linarith
      let ω : Euc 3 := ‖d‖⁻¹ • d
      have hω : ‖ω‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd_pos, inv_mul_cancel₀ hd_pos.ne']
      have hx_eq : WithLp.toLp 2 ![u 0, u 1, dentProfile (u 0) (u 1), 0] =
          WithLp.toLp 2 ![(pc + ‖d‖ • ω) 0, (pc + ‖d‖ • ω) 1, (pc + ‖d‖ • ω) 2, 0] := by
        ext i; fin_cases i
        · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']
        · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']
        · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']; ring
        · simp
      rw [hx_eq]
      obtain ⟨r', hr'1, hr'2, hray⟩ := hexp_ray ω hω ‖d‖ 0 hd_ge (by rw [abs_zero]; positivity)
      rw [hray]
      have hd_in99 : ‖pc + ‖d‖ • ω‖ ^ 2 ≤ (99 / 64 : ℝ) ^ 2 := by
        have hbd := dentProfile_bounds (u 0) (u 1)
        have hY : pc + ‖d‖ • ω = WithLp.toLp 2 ![u 0, u 1, dentProfile (u 0) (u 1)] := by
          ext i; fin_cases i
          · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']
          · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']
          · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']; ring
        rw [hY, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        nlinarith [hu_sq, hnu_le, hbd.1, hbd.2]
      have hr'_leR : r' ≤ beltRayRadius (99 / 64) (ω 2) :=
        hr'2.trans (max_le (hnorm_in_99 hω hd_pos.le hd_in99) le_rfl)
      have hω2_ge : -(1 / 2 : ℝ) ≤ ω 2 := by
        have hsk := dentProfile_skirt_ge hcap.le
        have hrt_le : Real.sqrt ((1 / 64 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2) ≤ 1 / 128 := by
          rw [Real.sqrt_le_iff]; norm_num
        have hd2_ge : -(1 / 128 : ℝ) ≤ d 2 := by change -(1 / 128 : ℝ) ≤ dentProfile (u 0) (u 1) - 47 / 32; linarith
        change -(1 / 2 : ℝ) ≤ ‖d‖⁻¹ * d 2
        rw [show -(1 / 2 : ℝ) = ‖d‖⁻¹ * (-(1 / 2) * ‖d‖) by field_simp [hd_pos.ne']]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hd_pos.le)
      have hguard := beltExpand_y2_pos_of_omega2_ge_neg_half hω hω2_ge hr'1 hr'_leR
      have hsq_y : (pc + r' • ω) 0 ^ 2 + (pc + r' • ω) 1 ^ 2 + (pc + r' • ω) 2 ^ 2 = ‖pc + r' • ω‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
      have hr'_nn : 0 ≤ r' := le_trans (le_of_lt (beltRayRadius_bounds (by norm_num) (abs_le.mpr ⟨by
        have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
          have := congrArg (fun t : ℝ => t ^ 2) hω; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)], by
        have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
          have := congrArg (fun t : ℝ => t ^ 2) hω; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)]⟩)).1) hr'1
      have hle99 := hnorm_ray_le hω hr'_nn hr'_leR
      refine ⟨by simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]; rw [hsq_y]; nlinarith [hguard.1],
        by simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]; rw [hsq_y]; exact hle99,
        rfl, by simp only [WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; linarith [hguard.2]⟩
  · intro x hx99 hx3 hx2 hnot_dent
    dsimp only; rw [SmoothAmbientIsotopy4D.comp_apply_one]
    have hd_fix : Φ_dent.toAmbient.homeo 1 x = x := hdent_out 1 x (by
      rcases hnot_dent with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2))
    rw [hd_fix]
    let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
    let d : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2 - 47 / 32]
    have hd2_ge : (5 / 32 : ℝ) ≤ d 2 := by change (5 / 32 : ℝ) ≤ x 2 - 47 / 32; linarith
    have hd_ge : (1 / 64 : ℝ) ≤ ‖d‖ := by
      have h1 : |d 2| ≤ ‖d‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le d 2
      linarith [(abs_le.mp (le_trans (by linarith [abs_of_nonneg (by linarith : 0 ≤ d 2)] : |d 2| ≤ ‖d‖) le_rfl)).2]
    have hd_pos : 0 < ‖d‖ := by linarith
    let ω : Euc 3 := ‖d‖⁻¹ • d
    have hω : ‖ω‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd_pos, inv_mul_cancel₀ hd_pos.ne']
    have hx_eq : x = WithLp.toLp 2 ![(pc + ‖d‖ • ω) 0, (pc + ‖d‖ • ω) 1, (pc + ‖d‖ • ω) 2, x 3] := by
      ext i; fin_cases i
      · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']
      · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']
      · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']; ring
      · simp
    have hx3_pi : |x 3| ≤ Real.pi / 8 := by linarith [Real.two_le_pi]
    rw [hx_eq]
    obtain ⟨r', hr'1, hr'2, hray⟩ := hexp_ray ω hω ‖d‖ (x 3) hd_ge hx3_pi
    rw [hray]
    have hd_in99 : ‖pc + ‖d‖ • ω‖ ^ 2 ≤ (99 / 64 : ℝ) ^ 2 := by
      have hY : pc + ‖d‖ • ω = WithLp.toLp 2 ![x 0, x 1, x 2] := by
        ext i; fin_cases i
        · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']
        · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']
        · simp [pc, ω, d, PiLp.add_apply, PiLp.smul_apply]; field_simp [hd_pos.ne']; ring
      rw [hY, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simpa [Real.norm_eq_abs, sq_abs] using hx99
    have hr'_leR : r' ≤ beltRayRadius (99 / 64) (ω 2) :=
      hr'2.trans (max_le (hnorm_in_99 hω hd_pos.le hd_in99) le_rfl)
    have hω2_pos : 0 ≤ ω 2 := mul_nonneg (inv_nonneg.mpr hd_pos.le) (by linarith)
    have hguard := beltExpand_y2_pos_of_omega2_ge_neg_half hω (by linarith) hr'1 hr'_leR
    have hsq_y : (pc + r' • ω) 0 ^ 2 + (pc + r' • ω) 1 ^ 2 + (pc + r' • ω) 2 ^ 2 = ‖pc + r' • ω‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
    have hr'_nn : 0 ≤ r' := le_trans (le_of_lt (beltRayRadius_bounds (by norm_num) (abs_le.mpr ⟨by
      have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
        have := congrArg (fun t : ℝ => t ^ 2) hω; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)], by
      have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
        have := congrArg (fun t : ℝ => t ^ 2) hω; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)]⟩)).1) hr'1
    have hle99 := hnorm_ray_le hω hr'_nn hr'_leR
    refine ⟨by simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; rw [hsq_y]; nlinarith [hguard.1],
      by simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; rw [hsq_y]; exact hle99,
      rfl, by simp only [WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; linarith [hguard.2]⟩

/-! ### Exact Locality Lemmas for `reparamUpperHalf_5d`, `shrinkUpperHalf_5d`, & `slideUpperHalf_5d` -/

lemma reparamUpperHalf_5d_H3_eq {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (φ : κ → (unitSphere 3 ≃ₜ unitSphere 3)) (k : κ) (hk : φ k = Homeomorph.refl _) :
    (reparamUpperHalf_5d H φ).hi.H3 k = H.hi.H3 k ∧
    ∀ q : ModelH3, (((reparamUpperHalf_5d H φ).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1 := by
  refine ⟨rfl, fun q => ?_⟩
  change ((H.hi.h3Chart k).symm (reparamModelH3 (H.hi_r₀_pos k) (φ k) q)).1 = ((H.hi.h3Chart k).symm q).1
  congr 2; rw [hk]
  apply Subtype.ext; apply (modelH3ToDiskCap (H.hi_r₀_pos k)).injective
  rw [reparamModelH3_diskCap]; rfl

lemma shrinkUpperHalf_5d_H3_not_mem {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2)
    {k : κ} (hk : k ∉ S_idx) :
    (shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.H3 k = H.hi.H3 k ∧
    ∀ q : ModelH3, (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1 := by
  have hfix : ∀ w ∈ H.hi.H3 k,
      (shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.H3 k = H.hi.H3 k → True := fun _ _ _ => trivial
  have hΨ_fix : ∀ w ∈ H.hi.H3 k,
      w ∈ (⋃ j : S_idx, embL5UpperHalfOpen H j.1 (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num))ᶜ :=
    fun w hw hmem => by
      rcases mem_iUnion.mp hmem with ⟨j, p, _, hpEq⟩
      exact Set.disjoint_left.mp (embL5UpperHalf_disjoint_H3_ne H (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
        (fun h => hk (h ▸ j.2))) ⟨p, hpEq⟩ hw
  have hchart : ∀ q : ModelH3,
      (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1 := fun q => by
    unfold shrinkUpperHalf_5d pullbackUpperHalf_5d; dsimp only
    rw [blockPasteHomeo_symm_apply_out (hΨ_fix _ ((H.hi.h3Chart k).symm q).2)]; rfl
  refine ⟨?_, hchart⟩
  ext w; constructor
  · intro hw
    have h1 := ((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm_apply_apply ⟨w, hw⟩
    have h2 := congrArg Subtype.val h1
    rw [hchart] at h2
    exact h2 ▸ ((H.hi.h3Chart k).symm _).2
  · intro hw
    have h1 : w = (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm (H.hi.h3Chart k ⟨w, hw⟩)).1 := by
      rw [hchart, (H.hi.h3Chart k).symm_apply_apply]
    exact h1 ▸ (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart k).symm _).2

lemma shrinkUpperHalf_5d_collarHi_outside {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2)
    (m₁ : M₁) (s : unitInterval)
    (hout : m₁ ∉ (⋃ j ∈ S_idx, U_top H j) ∨ (1 / 2 : ℝ) ≤ s.1) :
    ((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.collarHiHomeo.symm (m₁, s)).1 =
      (H.hi.collarHiHomeo.symm (m₁, s)).1 := by
  have hnotU : (H.hi.collarHiHomeo.symm (m₁, s)).1 ∈
      (⋃ j : S_idx, embL5UpperHalfOpen H j.1 (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num))ᶜ := fun hmem => by
    rcases mem_iUnion.mp hmem with ⟨j, p, ⟨hp1, hp2⟩, hpEq⟩
    by_cases hy1 : 1 ≤ ‖p.1.2‖
    · rw [embL5UpperHalf_on_collar H j.1 (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) p hy1] at hpEq
      have hpair := H.hi.collarHiHomeo.symm.injective (Subtype.ext hpEq)
      have hm_eq : topSliceUpperHalf H j.1 _ = m₁ := congrArg Prod.fst hpair
      have hs_eq : (1 / 2 : ℝ) * (‖p.1.2‖ - 1) = s.1 := congrArg (fun q : M₁ × unitInterval => q.2.1) hpair
      rcases hout with hm_out | hs_ge
      · exact hm_out (mem_iUnion₂.mpr ⟨j.1, j.2, _, hp1, hm_eq⟩)
      · linarith
    · push Not at hy1
      have hx1 : ‖p.1.1‖ ≤ 1 := by rcases p.2.2.2 with h | h; exact h; linarith
      rw [embL5UpperHalf_on_H3 H j.1 (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) p ⟨hx1, hy1.le⟩] at hpEq
      obtain ⟨hB, hs0, hm₁_belt⟩ := H.hi_inter_collar_H3 j.1 m₁ s _ hpEq.symm
      rcases hout with hm_out | hs_ge
      · -- Wait: `m₁` is on the belt sphere of `j ∈ S_idx`, which lies INSIDE `U_top H j` (`‖p.1.1‖ = 0 < 2`)!
        have htop0 : m₁ ∈ U_top H j.1 := by
          have hy_pos : 0 < ‖p.1.2‖ := by
            have := (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j.1) _).mp hB
            rw [mem_sphere_zero_iff_norm] at this
            have hcap : (modelH3ToDiskCap (H.hi_r₀_pos j.1) _).2.1 = p.1.2 := by
              rw [Equiv.apply_symm_apply]; rfl
            rw [hcap] at this; linarith
          -- Actually `hB` gives `‖p.1.2‖ = 1`, contradicting `hy1 : ‖p.1.2‖ < 1`!!
          have h1 := (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j.1) _).mp hB
          rw [mem_sphere_zero_iff_norm] at h1
          have hcap : (modelH3ToDiskCap (H.hi_r₀_pos j.1) _).2.1 = p.1.2 := by
            rw [Equiv.apply_symm_apply]; rfl
          rw [hcap] at h1; linarith
        exact hm_out (mem_iUnion₂.mpr ⟨j.1, j.2, htop0⟩)
      · have : s.1 = 0 := congrArg Subtype.val hs0; linarith
  unfold shrinkUpperHalf_5d pullbackUpperHalf_5d; dsimp only
  rw [blockPasteHomeo_symm_apply_out hnotU]; rfl

lemma slideUpperHalf_5d_H3_not_mem {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j)) (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_lf : LocallyFinite (fun j => Set.range (T_new j)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = H.hiTube b)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active,
        (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hmem⟩).1 = H.hi.botEmb (H.hiTube j q))
    {k : κ} (hk : k ∉ S_active) :
    (slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.H3 k =
      H.hi.H3 k ∧
    ∀ q : ModelH3,
      (((slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.h3Chart k).symm q).1 =
        ((H.hi.h3Chart k).symm q).1 := by
  refine ⟨slideUpperHalf_5d_H3_inactive H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes hk,
    fun q => slideUpperHalf_5d_h3Chart_inactive H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes hk q⟩

lemma slideUpperHalf_5d_collarHi_outside {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j)) (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_lf : LocallyFinite (fun j => Set.range (T_new j)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = H.hiTube b)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active,
        (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hmem⟩).1 = H.hi.botEmb (H.hiTube j q))
    {m₁ : M₁} (hm₁ : m₁ ∈ (⋃ j ∈ S_active, U_top H j)ᶜ)
    (hΦ_fix : ∀ t : unitInterval,
      Φ.homeo t ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩ =
        ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩)
    (s : unitInterval) :
    ((slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.collarHiHomeo.symm
      (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1 := by
  have hout : (m₁, s) ∈ slideCollarOutDom H S_active hs₀0 hs₀1 := fun hmem => by
    rcases mem_iUnion₂.mp hmem with ⟨j, hj, hU, _⟩
    exact hm₁ (mem_iUnion₂.mpr ⟨j, hj, hU⟩)
  change (slideCollarHomeo H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj
    (fun j hj q => (hΦ_tubes j hj q).1) Φ (fun j hj q => (hΦ_tubes j hj q).2) (m₁, s)).1 = _
  rw [slideCollarHomeo_apply_out H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj
    (fun j hj q => (hΦ_tubes j hj q).1) Φ (fun j hj q => (hΦ_tubes j hj q).2) hout]
  by_cases hle : s.1 ≤ s₀ / 4
  · rw [slideCollarOutHomeo_apply_le H S_active hs₀0 hs₀1 Φ ⟨(m₁, s), hout⟩ hle hm₁]
    set x₀ : UpperHalfPeeledSlice H S_active :=
      ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩
    have hsym : (Φ.homeo 1).symm x₀ = x₀ := (Φ.homeo 1).injective (by rw [(Φ.homeo 1).apply_symm_apply, hΦ_fix 1])
    rw [hsym]
    change (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (Φ.homeo _ x₀, _)).1 = _
    rw [hΦ_fix _, peelCollarHomeo_upperHalf_apply_collar H S_active hs₀0 hs₀1 hm₁]
    congr 2; apply Prod.ext rfl (Subtype.ext (by change s₀ * (s.1 / s₀) = s.1; exact mul_div_cancel₀ s.1 hs₀0.ne'))
  · exact slideCollarOutHomeo_apply_gt H S_active hs₀0 hs₀1 Φ ⟨(m₁, s), hout⟩ hle

/-- **Exact Cap-Sum Algebraic Intersection Formula (`annularSphereAlgInter_single_slide_cap_4d`)**:
Computes transversality and exact `annularSphereAlgInter` of `T` against the slid sphere `att_a'`
from: (i) local identity at all original intersections of `T` with `att_a`, (ii) exact cap parametrization
`att_a' ∘ h_cap = g_shift ∘ capRayMap` on `Metric.ball 0 (3 / 256)` with sign `pos : Bool`, and
(iii) zero intersections outside those two disjoint sets! -/
set_option maxHeartbeats 1200000 in
lemma annularSphereAlgInter_single_slide_cap_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    (T att_a g_shift att_a' : AnnularCInfFramedSphere M ∅)
    (hg_inj : Function.Injective g_shift.core)
    (pos : Bool) (θ_min : SphereS2) (h_cap : Euc 2 → Euc 2)
    (hcap_cd : ContDiffOn ℝ ∞ h_cap (Metric.ball 0 (3 / 256)))
    (hcap_bij : ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), Function.Bijective (fderiv ℝ h_cap u))
    (hcap_det0 :
      let sp : SphereS2 := ⟨WithLp.toLp 2 ![0, 0, -1], by
        change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three]⟩
      0 < LinearMap.det (fderiv ℝ (fun v => sphereLocalInv4D sp (capRayMap v)) 0).toLinearMap *
          LinearMap.det (fderiv ℝ h_cap 0).toLinearMap ↔ pos = true)
    (hcap_eq : ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
      att_a'.core ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min (h_cap u)⟩ =
        g_shift.core ⟨capRayMap u, capRayMap_mem_sphere (by
          rw [Metric.mem_ball, dist_zero_right] at *
          have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg u])⟩)
    (hfin_a : {p : SphereS2 × SphereS2 | T.core p.1 = att_a.core p.2}.Finite)
    (htr_a : ∀ x y : SphereS2, T.core x = att_a.core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularLocalCoreMap4D att_a y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hfin_g : {p : SphereS2 × SphereS2 | T.core p.1 = g_shift.core p.2}.Finite)
    (htr_g : ∀ x y : SphereS2, T.core x = g_shift.core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularLocalCoreMap4D g_shift y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hsouth_g : ∀ x w : SphereS2, T.core x = g_shift.core w → w.1 2 < -(3 / 4 : ℝ))
    (horig_loc : ∀ x θ : SphereS2, T.core x = att_a.core θ →
      (∃ V_θ : Set SphereS2, IsOpen V_θ ∧ θ ∈ V_θ ∧ ∀ θ' ∈ V_θ, att_a'.core θ' = att_a.core θ') ∧
      ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), θ.1 ≠ sphereLocalParam4D θ_min (h_cap u))
    (hpart : ∀ x θ : SphereS2, T.core x = att_a'.core θ →
      (T.core x = att_a.core θ ∧ ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), θ.1 ≠ sphereLocalParam4D θ_min (h_cap u)) ∨
      (∃ u ∈ Metric.ball (0 : Euc 2) (3 / 256), θ.1 = sphereLocalParam4D θ_min (h_cap u))) :
    ∃ hfin' : {p : SphereS2 × SphereS2 | T.core p.1 = att_a'.core p.2}.Finite,
      (∀ x y : SphereS2, T.core x = att_a'.core y →
        manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularLocalCoreMap4D att_a' y)
          (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
      annularSphereAlgInter orient T att_a' hfin' =
        annularSphereAlgInter orient T att_a hfin_a +
          (if pos then (1 : ℤ) else -1) * annularSphereAlgInter orient T g_shift hfin_g := by
  classical
  let sp : SphereS2 := ⟨WithLp.toLp 2 ![0, 0, -1], by
    change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩
  let σ : Euc 2 → Euc 2 := fun v => sphereLocalInv4D sp (capRayMap v)
  have hσ_props := capRayMap_coord_smooth_and_bijective
  -- Step 1: Constant sign of `det(Dσ(u)) * det(Dh_cap(u))` across `Metric.ball 0 (3 / 256)`!
  have hsign_u : ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
      (0 < LinearMap.det (fderiv ℝ σ u).toLinearMap * LinearMap.det (fderiv ℝ h_cap u).toLinearMap ↔ pos = true) ∧
      LinearMap.det (fderiv ℝ σ u).toLinearMap ≠ 0 ∧
      LinearMap.det (fderiv ℝ h_cap u).toLinearMap ≠ 0 := fun u hu => by
    have hσ_eq := det_const_sign_on_ball_2d (R := 3 / 256) (by norm_num) hσ_props.1 hσ_props.2 u hu
    have hh_eq := det_const_sign_on_ball_2d (R := 3 / 256) (by norm_num) hcap_cd hcap_bij u hu
    have hσ_ne : LinearMap.det (fderiv ℝ σ u).toLinearMap ≠ 0 := LinearMap.det_ne_zero_of_bijective (hσ_props.2 u hu)
    have hh_ne : LinearMap.det (fderiv ℝ h_cap u).toLinearMap ≠ 0 := LinearMap.det_ne_zero_of_bijective (hcap_bij u hu)
    have hσ0_ne : LinearMap.det (fderiv ℝ σ 0).toLinearMap ≠ 0 :=
      LinearMap.det_ne_zero_of_bijective (hσ_props.2 0 (Metric.mem_ball_self (by norm_num)))
    have hh0_ne : LinearMap.det (fderiv ℝ h_cap 0).toLinearMap ≠ 0 :=
      LinearMap.det_ne_zero_of_bijective (hcap_bij 0 (Metric.mem_ball_self (by norm_num)))
    refine ⟨?_, hσ_ne, hh_ne⟩
    rw [← hcap_det0]
    have hmul_pos_iff : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → (0 < a * b ↔ (0 < a ↔ 0 < b)) := fun a b ha hb => by
      rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
      · exact ⟨fun _ => ⟨fun h => absurd h (not_lt.mpr ha'.le), fun h => absurd h (not_lt.mpr hb'.le)⟩,
          fun _ => mul_pos_of_neg_of_neg ha' hb'⟩
      · exact ⟨fun h => absurd h (not_lt.mpr (mul_neg_of_neg_of_pos ha' hb').le),
          fun h => absurd (h.mpr hb') (not_lt.mpr ha'.le)⟩
      · exact ⟨fun h => absurd h (not_lt.mpr (mul_neg_of_pos_of_neg ha' hb').le),
          fun h => absurd (h.mp ha') (not_lt.mpr hb'.le)⟩
      · exact ⟨fun _ => ⟨fun _ => hb', fun _ => ha'⟩, fun _ => mul_pos ha' hb'⟩
    rw [hmul_pos_iff _ _ hσ_ne hh_ne, hmul_pos_iff _ _ hσ0_ne hh0_ne, hσ_eq, hh_eq]
  -- Step 2: Sign equality at original hits `(x, θ)` and at cap hits `(x, θ_u)`!
  have hsgn_orig : ∀ x θ : SphereS2, T.core x = att_a.core θ →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularLocalCoreMap4D att_a' θ)
        (sphereLocalCoord4D x) (sphereLocalCoord4D θ) =
      manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularLocalCoreMap4D att_a θ)
        (sphereLocalCoord4D x) (sphereLocalCoord4D θ) := fun x θ hEq => by
    obtain ⟨⟨V_θ, hV_op, hθ_V, hV_eq⟩, _⟩ := horig_loc x θ hEq
    have hparam_cont : Continuous (fun v : Euc 2 => (⟨sphereLocalParam4D θ v, sphereLocalParam4D_mem_sphere θ v⟩ : SphereS2)) :=
      Continuous.subtype_mk (contDiff_sphereLocalParam4D_ann θ).continuous (fun v => sphereLocalParam4D_mem_sphere θ v)
    have hnhds : (fun v : Euc 2 => (⟨sphereLocalParam4D θ v, sphereLocalParam4D_mem_sphere θ v⟩ : SphereS2)) ⁻¹' V_θ ∈
        𝓝 (sphereLocalCoord4D θ) :=
      (hV_op.preimage hparam_cont).mem_nhds (by
        show (⟨sphereLocalParam4D θ (sphereLocalCoord4D θ), sphereLocalParam4D_mem_sphere θ _⟩ : SphereS2) ∈ V_θ
        have : (⟨sphereLocalParam4D θ (sphereLocalCoord4D θ), sphereLocalParam4D_mem_sphere θ _⟩ : SphereS2) = θ :=
          Subtype.ext (sphereLocalParam4D_coord θ)
        rwa [this])
    have hev : annularLocalCoreMap4D att_a' θ =ᶠ[𝓝 (sphereLocalCoord4D θ)] annularLocalCoreMap4D att_a θ := by
      filter_upwards [hnhds] with v hv
      change att_a'.extMap (sphereLocalParam4D θ v, 0) = att_a.extMap (sphereLocalParam4D θ v, 0)
      rw [att_a'.extMap_eq ⟨sphereLocalParam4D θ v, sphereLocalParam4D_mem_sphere θ v⟩ 0,
          att_a.extMap_eq ⟨sphereLocalParam4D θ v, sphereLocalParam4D_mem_sphere θ v⟩ 0]
      exact hV_eq _ hv
    unfold manifoldTransverseSign4D transverseSign transverseDiffMap
    congr 1; dsimp only
    rw [(hev.fun_comp (chartAt Euc4 (annularLocalCoreMap4D T x (sphereLocalCoord4D x)))).fderiv_eq]
  have hsgn_cap : ∀ (x : SphereS2) (u : Euc 2) (hu : u ∈ Metric.ball (0 : Euc 2) (3 / 256)),
      let θ_u : SphereS2 := ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min (h_cap u)⟩
      let w_u : SphereS2 := ⟨capRayMap u, capRayMap_mem_sphere (by
        rw [Metric.mem_ball, dist_zero_right] at hu
        have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg u])⟩
      T.core x = g_shift.core w_u →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularLocalCoreMap4D att_a' θ_u)
        (sphereLocalCoord4D x) (sphereLocalCoord4D θ_u) =
      (if pos then (1 : ℤ) else -1) *
        manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularLocalCoreMap4D g_shift w_u)
          (sphereLocalCoord4D x) (sphereLocalCoord4D w_u) := fun x u hu θ_u w_u hEq => by
    have hsp_lt : w_u.1 2 < 1 / 2 := capRayMap_z_lt_half hu
    have hparam_g : sphereLocalParam4D sp (σ u) = w_u.1 :=
      sphereLocalParam4D_sphereLocalInv4D sp w_u.2 (by
        have hsp2 : ¬(0 ≤ sp.1 2) := by simp [sp]
        rw [if_neg hsp2]; exact hsp_lt)
    have hinv_a := manifoldTransverseSign4D_annular_invariant_right orient att_a'
      (α := annularLocalCoreMap4D T x) (a := sphereLocalCoord4D x) (y₀ := θ_min) (y := θ_u) (u := h_cap u) rfl
    have hinv_g := manifoldTransverseSign4D_annular_invariant_right orient g_shift
      (α := annularLocalCoreMap4D T x) (a := sphereLocalCoord4D x) (y₀ := sp) (y := w_u) (u := σ u) hparam_g
    change manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularSphereLocalCoreMap4D att_a' θ_u)
        (sphereLocalCoord4D x) (sphereLocalCoord4D θ_u) =
      (if pos then (1 : ℤ) else -1) *
        manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularSphereLocalCoreMap4D g_shift w_u)
          (sphereLocalCoord4D x) (sphereLocalCoord4D w_u)
    rw [← hinv_a, ← hinv_g]
    unfold manifoldTransverseSign4D; dsimp only
    rw [← mul_assoc, mul_comm (if pos then (1 : ℤ) else -1) _, mul_assoc]
    congr 1
    let e := chartAt Euc4 (annularLocalCoreMap4D T x (sphereLocalCoord4D x))
    let f₁ : Euc 2 → Euc4 := e ∘ annularLocalCoreMap4D T x
    let f_a : Euc 2 → Euc4 := e ∘ annularSphereLocalCoreMap4D att_a' θ_min
    let f_g : Euc 2 → Euc4 := e ∘ annularSphereLocalCoreMap4D g_shift sp
    have hev : (f_a ∘ h_cap) =ᶠ[𝓝 u] (f_g ∘ σ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
      change e (att_a'.extMap (sphereLocalParam4D θ_min (h_cap v), 0)) =
        e (g_shift.extMap (sphereLocalParam4D sp (σ v), 0))
      have hvw : capRayMap v ∈ SphereS2 := capRayMap_mem_sphere (by
        rw [Metric.mem_ball, dist_zero_right] at hv
        have hsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg v])
      have hpg : sphereLocalParam4D sp (σ v) = capRayMap v :=
        sphereLocalParam4D_sphereLocalInv4D sp hvw (by
          have hsp2 : ¬(0 ≤ sp.1 2) := by simp [sp]
          rw [if_neg hsp2]; exact capRayMap_z_lt_half hv)
      rw [hpg, att_a'.extMap_eq ⟨sphereLocalParam4D θ_min (h_cap v), sphereLocalParam4D_mem_sphere θ_min _⟩ 0,
          g_shift.extMap_eq ⟨capRayMap v, hvw⟩ 0, hcap_eq v hv]
    have hpt_T : annularLocalCoreMap4D T x (sphereLocalCoord4D x) = T.core x := by
      change T.extMap (sphereLocalParam4D x (sphereLocalCoord4D x), 0) = T.core x
      rw [sphereLocalParam4D_coord]; exact T.extMap_eq x 0
    have hfa_diff : DifferentiableAt ℝ f_a (h_cap u) := by
      have hsrc : annularSphereLocalCoreMap4D att_a' θ_min (h_cap u) ∈ e.source := by
        change att_a'.extMap (sphereLocalParam4D θ_min (h_cap u), 0) ∈ e.source
        rw [att_a'.extMap_eq θ_u 0, hcap_eq u hu, ← hEq, ← hpt_T]; exact mem_chart_source Euc4 _
      have hmd := ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) _)).contMDiffAt
        (e.open_source.mem_nhds hsrc)).comp (h_cap u) (contMDiff_annularSphereLocalCoreMap4D att_a' θ_min).contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have hfg_diff : DifferentiableAt ℝ f_g (σ u) := by
      have hsrc : annularSphereLocalCoreMap4D g_shift sp (σ u) ∈ e.source := by
        change g_shift.extMap (sphereLocalParam4D sp (σ u), 0) ∈ e.source
        rw [hparam_g, g_shift.extMap_eq w_u 0, ← hEq, ← hpt_T]; exact mem_chart_source Euc4 _
      have hmd := ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) _)).contMDiffAt
        (e.open_source.mem_nhds hsrc)).comp (σ u) (contMDiff_annularSphereLocalCoreMap4D g_shift sp).contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have hh_diff : DifferentiableAt ℝ h_cap u :=
      (hcap_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
    have hσ_diff : DifferentiableAt ℝ σ u :=
      (hσ_props.1.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
    obtain ⟨hpos_iff, hσ_ne, hh_ne⟩ := hsign_u u hu
    have hts_eq : transverseSign (show 2 + 2 = 4 by norm_num) f₁ (f_a ∘ h_cap) (sphereLocalCoord4D x) u =
        transverseSign (show 2 + 2 = 4 by norm_num) f₁ (f_g ∘ σ) (sphereLocalCoord4D x) u := by
      unfold transverseSign transverseDiffMap; rw [hev.fderiv_eq]
    rw [transverseSign_comp_right_nonzero_det hfa_diff hh_diff hh_ne,
        transverseSign_comp_right_nonzero_det hfg_diff hσ_diff hσ_ne] at hts_eq
    set sa : ℤ := if 0 < LinearMap.det (fderiv ℝ h_cap u).toLinearMap then 1 else -1
    set sg : ℤ := if 0 < LinearMap.det (fderiv ℝ σ u).toLinearMap then 1 else -1
    have hsa_sq : sa * sa = 1 := by dsimp only [sa]; split_ifs <;> norm_num
    have hmul_eq : sa * sg = if pos then (1 : ℤ) else -1 := by
      dsimp only [sa, sg]
      rcases lt_or_gt_of_ne hσ_ne with hσ | hσ <;> rcases lt_or_gt_of_ne hh_ne with hh | hh
      · rw [if_neg (not_lt.mpr hh.le), if_neg (not_lt.mpr hσ.le)]
        have hp : pos = true := hpos_iff.mp (mul_pos_of_neg_of_neg hσ hh)
        rw [hp]; norm_num
      · rw [if_pos hh, if_neg (not_lt.mpr hσ.le)]
        have hp : pos = false := Bool.eq_false_iff.mpr fun h =>
          not_lt.mpr (mul_neg_of_neg_of_pos hσ hh).le (hpos_iff.mpr h)
        rw [hp]; norm_num
      · rw [if_neg (not_lt.mpr hh.le), if_pos hσ]
        have hp : pos = false := Bool.eq_false_iff.mpr fun h =>
          not_lt.mpr (mul_neg_of_pos_of_neg hσ hh).le (hpos_iff.mpr h)
        rw [hp]; norm_num
      · rw [if_pos hh, if_pos hσ]
        have hp : pos = true := hpos_iff.mp (mul_pos hσ hh)
        rw [hp]; norm_num
    have hstep := congrArg (fun z : ℤ => sa * z) hts_eq
    dsimp only at hstep
    rw [← mul_assoc, hsa_sq, one_mul, ← mul_assoc, hmul_eq] at hstep
    exact hstep
  -- Step 3: Build explicit bijection `(Hit_a ⊕ Hit_g) ≃ Hit_a'`!
  let Hit_a := {p : SphereS2 × SphereS2 | T.core p.1 = att_a.core p.2}
  let Hit_g := {p : SphereS2 × SphereS2 | T.core p.1 = g_shift.core p.2}
  let Hit_a' := {p : SphereS2 × SphereS2 | T.core p.1 = att_a'.core p.2}
  have hu_of_w : ∀ q : Hit_g, ∃! u : Euc 2, u ∈ Metric.ball (0 : Euc 2) (3 / 256) ∧ capRayMap u = q.1.2.1 := fun q => by
    have hlt := hsouth_g q.1.1 q.1.2 q.2
    obtain ⟨u₀, ⟨hu₀_bd, hu₀_eq⟩, hu₀_uniq⟩ := capRayMap_existsUnique_of_z_le_zero (w := q.1.2) (by linarith)
    have hu₀_ball : u₀ ∈ Metric.ball (0 : Euc 2) (3 / 256) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖u₀‖ ^ 2 = u₀ 0 ^ 2 + u₀ 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hlt2 := capRayMap_norm_lt_of_z_le_zero hu₀_bd (by rw [hu₀_eq]; linarith)
      nlinarith [norm_nonneg u₀]
    refine ⟨u₀, ⟨hu₀_ball, hu₀_eq⟩, fun u ⟨hu_b, hu_eq⟩ => hu₀_uniq u ⟨?_, hu_eq⟩⟩
    rw [Metric.mem_ball, dist_zero_right] at hu_b
    have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg u]
  let toHit : Hit_a ⊕ Hit_g → Hit_a' := fun s =>
    match s with
    | Sum.inl q => ⟨q.1, by
        obtain ⟨⟨V, _, hV, hV_eq⟩, _⟩ := horig_loc q.1.1 q.1.2 q.2
        rw [hV_eq _ hV]; exact q.2⟩
    | Sum.inr q =>
        let u := (hu_of_w q).choose
        let hu := (hu_of_w q).choose_spec.1.1
        let hw := (hu_of_w q).choose_spec.1.2
        ⟨(q.1.1, ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min _⟩), by
          rw [hcap_eq u hu]; convert q.2 using 2; exact Subtype.ext hw⟩
  have htoHit_bij : Function.Bijective toHit := by
    constructor
    · rintro (q₁ | q₁) (q₂ | q₂) hEq
      · congr 1; exact Subtype.ext (congrArg Subtype.val hEq)
      · exfalso
        have hθ : q₁.1.2.1 = sphereLocalParam4D θ_min (h_cap (hu_of_w q₂).choose) :=
          congrArg (fun p : Hit_a' => p.1.2.1) hEq
        exact (horig_loc q₁.1.1 q₁.1.2 q₁.2).2 _ (hu_of_w q₂).choose_spec.1.1 hθ
      · exfalso
        have hθ : q₂.1.2.1 = sphereLocalParam4D θ_min (h_cap (hu_of_w q₁).choose) :=
          (congrArg (fun p : Hit_a' => p.1.2.1) hEq).symm
        exact (horig_loc q₂.1.1 q₂.1.2 q₂.2).2 _ (hu_of_w q₁).choose_spec.1.1 hθ
      · congr 1; apply Subtype.ext
        have hx : q₁.1.1 = q₂.1.1 := congrArg (fun p : Hit_a' => p.1.1.1) hEq
        have hθ : (⟨sphereLocalParam4D θ_min (h_cap (hu_of_w q₁).choose), _⟩ : SphereS2) =
            ⟨sphereLocalParam4D θ_min (h_cap (hu_of_w q₂).choose), _⟩ :=
          congrArg (fun p : Hit_a' => p.1.1.2) hEq
        have hcore := congrArg att_a'.core hθ
        rw [hcap_eq _ (hu_of_w q₁).choose_spec.1.1, hcap_eq _ (hu_of_w q₂).choose_spec.1.1] at hcore
        have hw12 := hg_inj hcore
        have hw : q₁.1.2 = q₂.1.2 := Subtype.ext (by
          rw [← (hu_of_w q₁).choose_spec.1.2, ← (hu_of_w q₂).choose_spec.1.2]
          exact congrArg Subtype.val hw12)
        exact Prod.ext hx hw
    · intro p
      rcases hpart p.1.1 p.1.2 p.2 with ⟨horig, _⟩ | ⟨u, hu, hθu⟩
      · exact ⟨Sum.inl ⟨p.1, horig⟩, Subtype.ext rfl⟩
      · let w : SphereS2 := ⟨capRayMap u, capRayMap_mem_sphere (by
          rw [Metric.mem_ball, dist_zero_right] at hu
          have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg u])⟩
        have hp_sub : p.1.2 = ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min _⟩ :=
          Subtype.ext hθu
        have hgw : T.core p.1.1 = g_shift.core w := by
          rw [p.2, hp_sub, hcap_eq u hu]
        let q : Hit_g := ⟨(p.1.1, w), hgw⟩
        have hu_eq : (hu_of_w q).choose = u := ((hu_of_w q).choose_spec.2 u ⟨hu, rfl⟩).symm
        refine ⟨Sum.inr q, Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
        dsimp only [toHit]; rw [hu_eq, hθu]
  let eBij : (Hit_a ⊕ Hit_g) ≃ Hit_a' := Equiv.ofBijective toHit htoHit_bij
  haveI : Finite Hit_a := hfin_a.to_subtype
  haveI : Finite Hit_g := hfin_g.to_subtype
  have hfin' : Hit_a'.Finite := Set.finite_coe_iff.mp (Finite.of_equiv _ eBij)
  refine ⟨hfin', fun x y hxy => ?_, ?_⟩
  · rcases hpart x y hxy with ⟨horig, _⟩ | ⟨u, hu, hθu⟩
    · rw [hsgn_orig x y horig]; exact htr_a x y horig
    · let w : SphereS2 := ⟨capRayMap u, capRayMap_mem_sphere (by
        rw [Metric.mem_ball, dist_zero_right] at hu
        have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg u])⟩
      have hy_sub : y = ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min _⟩ := Subtype.ext hθu
      have hgw : T.core x = g_shift.core w := by rw [hxy, hy_sub, hcap_eq u hu]
      rw [hy_sub, hsgn_cap x u hu hgw]
      exact mul_ne_zero (by split_ifs <;> norm_num) (htr_g x w hgw)
  · unfold annularSphereAlgInter
    letI : Fintype Hit_a' := hfin'.fintype
    letI : Fintype Hit_a := hfin_a.fintype
    letI : Fintype Hit_g := hfin_g.fintype
    rw [← Equiv.sum_comp eBij, Fintype.sum_sum_type, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun q _ => hsgn_orig q.1.1 q.1.2 q.2
    · exact Finset.sum_congr rfl fun q _ => by
        dsimp only [eBij, Equiv.ofBijective_apply, toHit]
        have h1 := hsgn_cap q.1.1 (hu_of_w q).choose (hu_of_w q).choose_spec.1.1 (by
          convert q.2 using 2; exact Subtype.ext (hu_of_w q).choose_spec.1.2)
        convert h1 using 2; exact Subtype.ext (hu_of_w q).choose_spec.1.2.symm

/-- **4D Middle-Level Single-Slide Geometric Engine (`exists_single_slide_mid_map_4d`)**:
Given regular embedded `att_a`, `att_b2` (with `att_b2` already polar-concentrated so all intersections with `T i`
have `w.1 2 < -7/8` and `Set.range att_b2.framing ⊆ U_blk` disjoint from `att_a.core` and `Z_other`),
runs Global Pushoff Persistence + Theorem A + Extended Belt Chart + Theorem B + `Φ_3 = Φ_dent.comp Φ_exp`,
and builds the slid framed sphere `att_a'` with exact algebraic intersection additivity/subtraction and the
exact 2-case `beltMap` bridge needed by `slideUpperHalf_5d`! -/
set_option maxHeartbeats 1600000 in
lemma exists_single_slide_mid_map_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    (att_a att_b2 : AnnularCInfFramedSphere M ∅)
    (ha_inj : Function.Injective att_a.framing) (ha_reg : att_a.IsRegular)
    (hb_inj : Function.Injective att_b2.framing) (hb_reg : att_b2.IsRegular)
    (hdisj_ab : Disjoint (Set.range att_a.core) (Set.range att_b2.framing))
    {U_blk Z_other : Set M} (hU_open : IsOpen U_blk) (hU_path : IsPathConnected U_blk)
    (ha_U : Set.range att_a.core ⊆ U_blk) (hb_U : Set.range att_b2.framing ⊆ U_blk)
    (hZ_cl : IsClosed Z_other) (hZ_tr : IsSmooth2DTrace Z_other)
    (hZ_disj_a : Disjoint (Set.range att_a.core) Z_other)
    (hZ_disj_b : Disjoint (Set.range att_b2.framing) Z_other)
    {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M ∅)
    (hT_fin_a : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a.core p.2}.Finite)
    (hT_tr_a : ∀ (i : Fin m) (x y : SphereS2), (T i).core x = att_a.core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_a y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hT_fin_b : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2}.Finite)
    (hT_tr_b : ∀ (i : Fin m) (x y : SphereS2), (T i).core x = att_b2.core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_b2 y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hsouth_b : ∀ (i : Fin m) (x y : SphereS2), (T i).core x = att_b2.core y → y.1 2 < -(7 / 8 : ℝ))
    (pos : Bool) :
    ∃ (Ψ_12 : ManifoldSmoothIsotopy4D M) (K_12 : Set M)
      (cT_b2' : ℝ) (Φ_3 : SmoothAmbientIsotopy4D beltEucDom)
      (ρ_a : ℝ) (att_a' : AnnularCInfFramedSphere M ∅),
      IsCompact K_12 ∧ K_12 ⊆ U_blk ∧ Disjoint K_12 Z_other ∧
      0 < cT_b2' ∧ 4 * cT_b2' ≤ 1 ∧
      Disjoint K_12 (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) ∧
      (∀ t p, p ∉ K_12 → Ψ_12.toGlobal.homeo t p = p) ∧
      (∀ t (x : Euc4), ((99 / 64 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
        Φ_3.toAmbient.homeo t x = x) ∧
      0 < ρ_a ∧ 2 * ρ_a ≤ 1 ∧
      Function.Injective att_a'.framing ∧ att_a'.IsRegular ∧
      Set.range att_a'.framing ⊆ U_blk ∧
      Disjoint (Set.range att_a'.framing) Z_other ∧
      Disjoint (Set.range att_a'.framing) (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) ∧
      (∀ (θ : SphereS2) (v : ClosedD2),
        let p₀ := att_a.framing (θ, ⟨ρ_a • v.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ‹0 < ρ_a›]
          nlinarith [mem_closedBall_zero_iff.mp v.2])⟩)
        let p₂ := Ψ_12.toGlobal.homeo 1 p₀
        p₂ ∉ att_b2.framing '' (Set.univ ×ˢ {w : ClosedD2 | ‖w.1‖ ≤ cT_b2'}) ∧
        ((att_a'.framing (θ, v) = p₂ ∧
            ∀ (x : Euc4), x ∈ beltAnnDom → x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 → |x 3| ≤ Real.pi / 4 →
              let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
              p₂ ≠ att_b2.extMap (‖Y‖⁻¹ • Y, (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)])) ∨
         (∃ x ∈ beltAnnDom, Φ_3.toAmbient.homeo 1 x ∈ beltAnnDom ∧
            let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
            let y := Φ_3.toAmbient.homeo 1 x
            let Y' : Euc 3 := WithLp.toLp 2 ![y 0, y 1, y 2]
            p₂ = att_b2.extMap (‖Y‖⁻¹ • Y, (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]) ∧
            att_a'.framing (θ, v) =
              att_b2.extMap (‖Y'‖⁻¹ • Y', (2 * cT_b2' * ‖Y'‖) • WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)])))) ∧
      (∀ i : Fin m,
        ∃ hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite,
          (∀ x y : SphereS2, (T i).core x = att_a'.core y →
            manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_a' y)
              (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
          annularSphereAlgInter orient (T i) att_a' hfin' =
            annularSphereAlgInter orient (T i) att_a (hT_fin_a i) +
              (if pos then (1 : ℤ) else -1) * annularSphereAlgInter orient (T i) att_b2 (hT_fin_b i)) := by
  classical
  -- Step 1: Global parallel-pushoff persistence for `att_b2` against `T`:
  obtain ⟨ρ_tr, hρtr_pos, hρtr_spec⟩ :=
    exists_global_annular_pushoff_persistence_4d orient att_b2 hb_reg T hT_fin_b hT_tr_b hsouth_b
  let r_q : ℝ := min (1 / 4) (ρ_tr / 4)
  have hrq_pos : 0 < r_q := lt_min (by norm_num) (by positivity)
  have hrq_le : r_q ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hrq_lt_tr : r_q < ρ_tr := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- Step 2: Run Theorem A (`exists_push_to_north_ray_4d`) avoiding `Z_extra := (⋃ i, range (T i).core) ∪ Z_other`!
  let Z_T : Set M := ⋃ i : Fin m, Set.range (T i).core
  let Z_extra : Set M := Z_T ∪ Z_other
  have hZT_cl : IsClosed Z_T := isClosed_iUnion_of_finite fun i => (isCompact_range (T i).core.continuous).isClosed
  have hZex_cl : IsClosed Z_extra := hZT_cl.union hZ_cl
  have hZT_tr : IsSmooth2DTrace Z_T := by
    have hfin : ∀ s : Finset (Fin m), IsSmooth2DTrace (⋃ i ∈ s, Set.range (T i).core) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using isSmooth2DTrace_empty (M := M)
      | insert i s _ ih =>
        rw [Finset.set_biUnion_insert]
        exact (isSmooth2DTrace_annularCore (T i)).union ih
    have heq : Z_T = ⋃ i ∈ (Finset.univ : Finset (Fin m)), Set.range (T i).core := by simp [Z_T]
    rw [heq]; exact hfin Finset.univ
  have hZex_tr : IsSmooth2DTrace Z_extra := hZT_tr.union hZ_tr
  let F_bad_a : Set SphereS2 := ⋃ i : Fin m, Prod.snd '' {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a.core p.2}
  have hFbad_fin : F_bad_a.Finite := Set.finite_iUnion fun i => (hT_fin_a i).image Prod.snd
  have hFbad_cov : ∀ θ : SphereS2, att_a.core θ ∈ Z_extra → θ ∈ F_bad_a := fun θ hmem => by
    rcases hmem with hT | hZ
    · rcases mem_iUnion.mp hT with ⟨i, x, hx⟩
      exact mem_iUnion.mpr ⟨i, (x, θ), hx, rfl⟩
    · exact False.elim (Set.disjoint_left.mp hZ_disj_a ⟨θ, rfl⟩ hZ)
  have hdisj_ab_core : Disjoint (Set.range att_a.core) (Set.range att_b2.core) :=
    hdisj_ab.mono_right fun _ ⟨θ, hθ⟩ => ⟨(θ, 0), hθ⟩
  have hq_good : let q₀ := att_b2.framing (northPoleS2, ⟨WithLp.toLp 2 ![r_q, 0], by
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [abs_of_pos hrq_pos]; linarith⟩)
      q₀ ∈ U_blk ∧ q₀ ∉ Z_extra ∧ q₀ ∉ Set.range att_a.core ∧ q₀ ∉ Set.range att_b2.core := by
    intro q₀
    have hq_rng : q₀ ∈ Set.range att_b2.framing := ⟨_, rfl⟩
    refine ⟨hb_U hq_rng, ?_, fun h => Set.disjoint_left.mp hdisj_ab h hq_rng, fun ⟨θ, hθ⟩ => ?_⟩
    · rintro (hT | hZ)
      · rcases mem_iUnion.mp hT with ⟨i, x, hx⟩
        let v_q : Euc 2 := WithLp.toLp 2 ![r_q, 0]
        have hvq_norm : ‖v_q‖ = r_q := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v_q, abs_of_pos hrq_pos]
        obtain ⟨_, hpers⟩ := hρtr_spec v_q (by rw [hvq_norm]; exact hrq_lt_tr) (1 / 4) (by norm_num)
          (by rw [hvq_norm]; linarith [min_le_left (1 / 4 : ℝ) (ρ_tr / 4)])
        obtain ⟨_, hsouth, _, _⟩ := hpers i
        have hhit : (T i).core x = (att_b2.shiftFrame v_q (1 / 4) (by norm_num)
            (by rw [hvq_norm]; linarith [min_le_left (1 / 4 : ℝ) (ρ_tr / 4)])).core northPoleS2 := by
          rw [hx]; change q₀ = att_b2.framing (northPoleS2, ⟨v_q + (1 / 4 : ℝ) • 0, _⟩)
          congr 1; apply Prod.ext rfl (Subtype.ext (by simp [v_q]))
        have hlt := hsouth x northPoleS2 hhit
        simp [northPoleS2] at hlt; linarith
      · exact Set.disjoint_left.mp hZ_disj_b hq_rng hZ
    · have hEq := hb_inj hθ
      have hv0 := congrArg (fun p : SphereS2 × ClosedD2 => p.2.1 0) hEq
      simp at hv0; linarith
  obtain ⟨Ψ_1, K_1, t_min, r_clear, hK1_cpt, hK1_U, hK1_Zex, hK1_bcore, hΨ1_fix,
    hrc_pos, hrc_lt_tmin, htmin_le_rq, hq_tmin_hit, hq_ray_miss, hrc_disj⟩ :=
    exists_push_to_north_ray_4d att_a att_b2 ha_inj ha_reg hb_inj hdisj_ab_core
      hU_open hU_path hZex_cl hZex_tr ha_U hFbad_fin hFbad_cov hrq_pos hrq_le hq_good
  -- Shrink `cT_b2'` so `att_b2.framing '' {‖v‖ ≤ 2 * cT_b2'}` avoids `K_1` AND `4 * cT_b2' ≤ r_clear / 2`!
  have hK1_b_rad : ∃ r_k1 > 0, Disjoint K_1 (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ r_k1})) := by
    haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    let O : Set (SphereS2 × ClosedD2) := att_b2.framing ⁻¹' K_1ᶜ
    have hO_op : IsOpen O := hK1_cpt.isClosed.isOpen_compl.preimage att_b2.framing.continuous
    have hcov : ∀ θ : SphereS2, ∃ r > 0, Metric.ball θ r ×ˢ Metric.ball (0 : ClosedD2) r ⊆ O := fun θ => by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO_op (θ, 0) (fun h => Set.disjoint_left.mp hK1_bcore h ⟨θ, rfl⟩)
      exact ⟨r, hr, fun p hp => hsub (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hp.1, Metric.mem_ball.mp hp.2⟩)⟩
    obtain ⟨S_fin, hS_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun θ : SphereS2 => Metric.ball θ (Classical.choose (hcov θ))) (fun _ => Metric.isOpen_ball)
      (fun θ _ => mem_iUnion.mpr ⟨θ, Metric.mem_ball_self (Classical.choose_spec (hcov θ)).1⟩)
    let r_c : ℝ := if hne : S_fin.Nonempty then (S_fin.inf' hne fun θ => Classical.choose (hcov θ)) / 2 else 1 / 2
    have hrc_p : 0 < r_c := by
      dsimp only [r_c]; split_ifs with hne
      · exact half_pos ((Finset.lt_inf'_iff hne).mpr fun θ _ => (Classical.choose_spec (hcov θ)).1)
      · norm_num
    refine ⟨r_c, hrc_p, ?_⟩
    rw [Set.disjoint_left]; rintro _ hK ⟨⟨θ, v⟩, ⟨_, hv⟩, rfl⟩
    rcases mem_iUnion₂.mp (hS_cov (Set.mem_univ θ)) with ⟨θ₀, hθ₀S, hθ_b⟩
    have hv_b : v ∈ Metric.ball (0 : ClosedD2) (Classical.choose (hcov θ₀)) := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
      have hle : r_c ≤ Classical.choose (hcov θ₀) / 2 := by
        dsimp only [r_c]; rw [dite_eq_left ⟨θ₀, hθ₀S⟩]
        exact div_le_div_of_nonneg_right (Finset.inf'_le _ hθ₀S) (by norm_num)
      linarith [(Classical.choose_spec (hcov θ₀)).1]
    exact (Classical.choose_spec (hcov θ₀)).2 ⟨hθ_b, hv_b⟩ hK
  obtain ⟨r_k1, hrk1_pos, hrk1_disj⟩ := hK1_b_rad
  let cT_b2' : ℝ := min (r_clear / 8) (r_k1 / 4)
  have hcT_pos : 0 < cT_b2' := lt_min (by positivity) (by positivity)
  have hcT_le_rc : cT_b2' ≤ r_clear / 8 := min_le_left _ _
  have hcT_le_rk1 : cT_b2' ≤ r_k1 / 4 := min_le_right _ _
  have hcT4_le1 : 4 * cT_b2' ≤ 1 := by linarith [min_le_left (1 / 4 : ℝ) (ρ_tr / 4)]
  -- Step 3: Extended belt chart `e_big` (`R_big := t_min / (2 * cT_b2') + 1 > 2`)!
  let y_min : ℝ := t_min / (2 * cT_b2')
  let R_big : ℝ := y_min + 1
  have hy_gt2 : 2 < y_min := by
    dsimp only [y_min]; rw [lt_div_iff₀ (by positivity)]; linarith
  have hR_gt : y_min < R_big := by dsimp only [R_big]; linarith
  have h2cTR_eq : 2 * cT_b2' * R_big = t_min + 2 * cT_b2' := by
    dsimp only [R_big, y_min]; field_simp [hcT_pos.ne']; ring
  have h2cTR_le1 : 2 * cT_b2' * R_big ≤ 1 := by
    rw [h2cTR_eq]; linarith [min_le_left (1 / 4 : ℝ) (ρ_tr / 4)]
  have h2cTR_lt_tr : 2 * cT_b2' * R_big < ρ_tr := by
    rw [h2cTR_eq]; linarith [min_le_right (1 / 4 : ℝ) (ρ_tr / 4)]
  obtain ⟨e_big, he_big, he_tgt, he_symm⟩ :=
    exists_extendedBeltSmoothChart att_b2 hb_inj (R := R_big) (cT_b := cT_b2') (ρ_reg := ρ_tr)
      (by linarith) hcT_pos h2cTR_le1 h2cTR_lt_tr
      (fun v₀ r₀ hr₀ hball hv₀ => (hρtr_spec v₀ hv₀ r₀ hr₀ hball).1)
  have he_symm_ext : ∀ (x : Euc4), x ∈ beltAnnDomOf R_big →
      let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
      e_big.symm x = att_b2.extMap (‖Y‖⁻¹ • Y, (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]) :=
    fun x hx => by
      have h1 := he_symm x hx
      dsimp only at h1 ⊢
      rw [h1, ← att_b2.extMap_eq]
  -- Helper: `e_big.symm x ∈ Set.range att_b2.framing` for ALL `x ∈ beltAnnDomOf R_big`!
  have he_in_b2 : ∀ x ∈ beltAnnDomOf R_big, e_big.symm x ∈ Set.range att_b2.framing := fun x hx => by
    rw [he_symm x hx]; exact ⟨_, rfl⟩
  -- Check Theorem B hypotheses on `e_big`:
  have hq_hit_B : e_big.symm (WithLp.toLp 2 ![0, 0, y_min, 0]) ∈ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core := by
    have hdom : WithLp.toLp 2 ![(0 : ℝ), 0, y_min, 0] ∈ beltAnnDomOf R_big :=
      ⟨by change (1 / 4 : ℝ) < 0 ^ 2 + 0 ^ 2 + y_min ^ 2; nlinarith,
       by change (0 : ℝ) ^ 2 + 0 ^ 2 + y_min ^ 2 < R_big ^ 2; nlinarith,
       by change |(0 : ℝ)| < Real.pi / 2; rw [abs_zero]; positivity⟩
    rw [he_symm _ hdom]
    convert hq_tmin_hit using 2
    apply Prod.ext <;> apply Subtype.ext <;> ext i
    · have hnorm : ‖(WithLp.toLp 2 ![(0 : ℝ), 0, y_min] : Euc 3)‖ = y_min := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [abs_of_pos (by linarith : 0 < y_min)]
      fin_cases i <;> simp [northPoleS2, hnorm, PiLp.smul_apply]
      exact inv_mul_cancel₀ (by linarith)
    · have hnorm : ‖(WithLp.toLp 2 ![(0 : ℝ), 0, y_min] : Euc 3)‖ = y_min := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [abs_of_pos (by linarith : 0 < y_min)]
      fin_cases i
      · simp [hnorm, PiLp.smul_apply, y_min]; field_simp [hcT_pos.ne']
      · simp [hnorm, PiLp.smul_apply]
  have hA3_out2_B : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 →
      e_big.symm x ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core := fun x hx hx4 hmem => by
    rw [he_symm x hx] at hmem
    apply Set.disjoint_left.mp hrc_disj hmem
    refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
    change ‖(2 * cT_b2' * ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖) •
      WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]‖ ≤ r_clear
    have hY_le2 : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ≤ 2 := by
      have hsq : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)]
    have hu1 : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one]
    nlinarith
  have hA3_ray_B : ∀ y : ℝ, 2 ≤ y → y < y_min →
      e_big.symm (WithLp.toLp 2 ![0, 0, y, 0]) ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core := fun y hy2 hylt hmem => by
    have hdom : WithLp.toLp 2 ![(0 : ℝ), 0, y, 0] ∈ beltAnnDomOf R_big :=
      ⟨by change (1 / 4 : ℝ) < 0 ^ 2 + 0 ^ 2 + y ^ 2; nlinarith,
       by change (0 : ℝ) ^ 2 + 0 ^ 2 + y ^ 2 < R_big ^ 2; nlinarith,
       by change |(0 : ℝ)| < Real.pi / 2; rw [abs_zero]; positivity⟩
    rw [he_symm _ hdom] at hmem
    have ht_lt : 2 * cT_b2' * y < t_min := by
      have h1 : y < t_min / (2 * cT_b2') := hylt
      rw [lt_div_iff₀ (by positivity)] at h1; linarith
    apply hq_ray_miss (2 * cT_b2' * y) (by positivity) ht_lt
    convert hmem using 2
    apply Prod.ext <;> apply Subtype.ext <;> ext i
    · have hnorm : ‖(WithLp.toLp 2 ![(0 : ℝ), 0, y] : Euc 3)‖ = y := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [abs_of_pos (by linarith : 0 < y)]
      fin_cases i <;> simp [northPoleS2, hnorm, PiLp.smul_apply]
      exact (inv_mul_cancel₀ (by linarith)).symm
    · have hnorm : ‖(WithLp.toLp 2 ![(0 : ℝ), 0, y] : Euc 3)‖ = y := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [abs_of_pos (by linarith : 0 < y)]
      fin_cases i <;> simp [hnorm, PiLp.smul_apply]
  -- Step 4: Run Theorem B (`exists_push2_in_extendedBelt_4d`)!
  obtain ⟨Φ_2, K_2_euc, θ_min, h_cap, hK2_cpt, hK2_sub, hK2_geom, hΦ2_fix,
    hhcap_cd, hΦ2_cap, hhcap_bij, hhcap_hemi, hhcap_det0, hΦ2_dich⟩ :=
    exists_push2_in_extendedBelt_4d att_a ha_inj ha_reg Ψ_1 pos e_big he_big hy_gt2 hR_gt he_tgt
      hq_hit_B hA3_out2_B hA3_ray_B
  let Ψ_2 : ManifoldSmoothIsotopy4D M := Φ_2.liftToManifold e_big he_big (by rw [he_tgt])
  let Ψ_12 : ManifoldSmoothIsotopy4D M := Ψ_1.trans Ψ_2
  let K_2 : Set M := e_big.symm '' K_2_euc
  let K_12 : Set M := K_1 ∪ K_2
  have hK2_M_cpt : IsCompact K_2 := hK2_cpt.image_of_continuousOn (e_big.continuousOn_symm.mono (by rw [he_tgt]; exact hK2_sub))
  have hK12_cpt : IsCompact K_12 := hK1_cpt.union hK2_M_cpt
  have hK2_in_b2 : K_2 ⊆ Set.range att_b2.framing := by rintro _ ⟨x, hx, rfl⟩; exact he_in_b2 x (hK2_sub hx)
  have hK12_U : K_12 ⊆ U_blk := Set.union_subset hK1_U (hK2_in_b2.trans hb_U)
  have hK12_Zother : Disjoint K_12 Z_other :=
    Set.disjoint_union_left.mpr ⟨hK1_Zex.mono_right Set.subset_union_right, hZ_disj_b.symm.mono_left hK2_in_b2⟩
  have hK2_disj_tube : Disjoint K_2 (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hxK, rfl⟩ ⟨⟨θ, v⟩, ⟨_, hv⟩, hEq⟩
    rw [he_symm x (hK2_sub hxK)] at hEq
    have hv_eq := congrArg (fun p : SphereS2 × ClosedD2 => ‖p.2.1‖) (hb_inj hEq)
    have hu1 : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)]
    have hY_gt1 : 1 < ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ := by
      have hsq : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
      nlinarith [(hK2_geom x hxK).1, sq_nonneg (x 0), sq_nonneg (x 1), norm_nonneg (WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)]
    dsimp only at hv_eq
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one] at hv_eq
    nlinarith
  have hK12_disj_tube : Disjoint K_12 (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) :=
    Set.disjoint_union_left.mpr
      ⟨hrk1_disj.mono_right (Set.image_mono fun p ⟨_, hv⟩ => ⟨trivial, by linarith⟩), hK2_disj_tube⟩
  have hΨ2_fix : ∀ t p, p ∉ K_2 → Ψ_2.toGlobal.homeo t p = p := fun t p hp => by
    by_cases hps : p ∈ e_big.source
    · change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_2.toAmbient).homeo t p = p
      rw [DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_2.toAmbient t hps]
      rw [hΦ2_fix t (e_big p) (fun h => hp ⟨e_big p, h, e_big.left_inv hps⟩), e_big.left_inv hps]
    · exact DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_2.toAmbient t
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
  have hΨ12_fix : ∀ t p, p ∉ K_12 → Ψ_12.toGlobal.homeo t p = p := fun t p hp => by
    unfold Ψ_12 ManifoldSmoothIsotopy4D.trans GlobalIsotopy.trans GlobalIsotopy.homeo; dsimp only; split_ifs
    · exact hΨ1_fix _ p fun h => hp (Or.inl h)
    · rw [hΨ1_fix 1 p fun h => hp (Or.inl h)]; exact hΨ2_fix _ p fun h => hp (Or.inr h)
  have hΨ12_one : ∀ p : M, Ψ_12.toGlobal.homeo 1 p = Ψ_2.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 p) := fun p => by
    unfold Ψ_12 ManifoldSmoothIsotopy4D.trans GlobalIsotopy.trans GlobalIsotopy.homeo; dsimp only
    rw [if_neg (by change ¬((1 : ℝ) ≤ 1 / 2); norm_num)]
    have h1 : (⟨2 * (1 : ℝ) - 1, by norm_num, by norm_num⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
    rw [h1]
  -- Crucial: `K_2` is ALSO disjoint from `Z_T = ⋃ i, range (T i).core` (since `x 2 ≥ 5/4 > 0` gives `θ.1 2 > 0 > -3/4`!)
  have hK2_disj_ZT : Disjoint K_2 Z_T := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hxK, rfl⟩ hZT
    rcases mem_iUnion.mp hZT with ⟨i, θT, hEq⟩
    rw [he_symm x (hK2_sub hxK)] at hEq
    let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
    have hY_sq : ‖Y‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Y, Real.norm_eq_abs, sq_abs]; ring
    have hY_pos : 0 < ‖Y‖ := by nlinarith [norm_nonneg Y, (hK2_sub hxK).1]
    have hY_ltR : ‖Y‖ < R_big := by nlinarith [norm_nonneg Y, (hK2_sub hxK).2.1]
    let v : Euc 2 := (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]
    have hu1 : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)]
    have hv_norm : ‖v‖ = 2 * cT_b2' * ‖Y‖ := by
      dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu1, mul_one]
    have hv_lt_tr : ‖v‖ < ρ_tr := by rw [hv_norm]; nlinarith
    have hv_lt1 : ‖v‖ < 1 := by rw [hv_norm]; nlinarith
    let r_v : ℝ := (1 - ‖v‖) / 2
    have hrv_pos : 0 < r_v := by dsimp only [r_v]; linarith
    obtain ⟨_, hpers⟩ := hρtr_spec v hv_lt_tr r_v hrv_pos (by dsimp only [r_v]; linarith)
    obtain ⟨_, hsouth, _, _⟩ := hpers i
    let w : SphereS2 := ⟨‖Y‖⁻¹ • Y, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hY_pos, inv_mul_cancel₀ hY_pos.ne']⟩
    have hhit : (T i).core θT = (att_b2.shiftFrame v r_v hrv_pos (by dsimp only [r_v]; linarith)).core w := by
      rw [hEq]; change att_b2.framing (w, ⟨v, _⟩) = att_b2.framing (w, ⟨v + r_v • 0, _⟩)
      congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
    have hlt := hsouth θT w hhit
    have hw2_pos : 0 < w.1 2 := by
      change 0 < ‖Y‖⁻¹ * x 2; exact mul_pos (inv_pos.mpr hY_pos) (by linarith [(hK2_geom x hxK).1])
    linarith
  -- Step 5: Construct `Φ_3 := Φ_dent.comp Φ_exp` and the glued local `C^∞` diffeomorphism `F_3` on `O_out ∪ O_belt`!
  obtain ⟨Φ_3, h3_out, h3_cap, h3_skirt, h3_upper⟩ := dent_beltExpand_exact_geometry_4d
  let K_3_euc : Set Euc4 := {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4}
  have hK3_euc_sub_dom : K_3_euc ∩ beltAnnDom ⊆ beltAnnDomOf R_big := fun x ⟨_, hdom⟩ =>
    ⟨hdom.1, by nlinarith [hdom.2.1], hdom.2.2⟩
  let K_3_ann : Set Euc4 := {x : Euc4 | (1 / 2 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4}
  -- Note: `K_3_M := att_b2.framing '' {q | ‖q.2.1‖ ≤ 2 * cT_b2' * (99 / 64)}` is compact; even simpler,
  -- `K_3_b := att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | cT_b2' ≤ ‖v.1‖ ∧ ‖v.1‖ ≤ 2 * cT_b2' * (99 / 64)})`?
  -- Better: `K_3_M := e_big.symm '' (K_3_euc ∩ {x | (3 / 4 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2})` vs `C_b`!
  -- Actually `K_3_M := (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) ∪ (e_big.symm '' {x | (3/4)^2 ≤ x₀²+x₁²+x₂² ≤ (99/64)^2 ∧ |x₃| ≤ π/4})`!
  let K_3_hi : Set Euc4 := {x : Euc4 | (3 / 4 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4}
  have hK3hi_sub : K_3_hi ⊆ beltAnnDom := fun x ⟨h1, h2, h3⟩ =>
    ⟨by nlinarith, by nlinarith, by linarith [Real.pi_pos]⟩
  have hK3hi_subR : K_3_hi ⊆ beltAnnDomOf R_big := fun x hx =>
    ⟨(hK3hi_sub hx).1, by nlinarith [(hK3hi_sub hx).2.1], (hK3hi_sub hx).2.2⟩
  have hK3hi_cpt : IsCompact K_3_hi := by
    have hcl : IsClosed K_3_hi :=
      (isClosed_le continuous_const ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
        ((PiLp.continuous_apply 2 _ 2).pow 2))).inter
      ((isClosed_le ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
        ((PiLp.continuous_apply 2 _ 2).pow 2)) continuous_const).inter
       (isClosed_le (PiLp.continuous_apply 2 _ 3).abs continuous_const))
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun x ⟨_, h2, h3⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + x 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]; ring
    have h3s : x 3 ^ 2 ≤ (Real.pi / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 3), Real.pi_pos]
    nlinarith [norm_nonneg x, Real.pi_lt_four]
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  haveI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let B_tube : Set M := att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})
  have hBtube_cpt : IsCompact B_tube :=
    (isCompact_univ.prod (isClosed_le (continuous_subtype_val.norm) continuous_const).isCompact).image att_b2.framing.continuous
  let K_3_M : Set M := B_tube ∪ e_big.symm '' K_3_hi
  have hK3M_cpt : IsCompact K_3_M :=
    hBtube_cpt.union (hK3hi_cpt.image_of_continuousOn (e_big.continuousOn_symm.mono (by rw [he_tgt]; exact hK3hi_subR)))
  let O_out : Set M := K_3_Mᶜ
  have hOout_open : IsOpen O_out := hK3M_cpt.isClosed.isOpen_compl
  let V_belt : Set Euc4 := beltAnnDom ∩ (Φ_3.toAmbient.homeo 1) ⁻¹' beltAnnDom
  have hVbelt_open : IsOpen V_belt := isOpen_beltAnnDom.inter (isOpen_beltAnnDom.preimage (Φ_3.toAmbient.homeo 1).continuous)
  have hVbelt_subR : V_belt ⊆ beltAnnDomOf R_big := fun x hx =>
    ⟨hx.1.1, by nlinarith [hx.1.2.1], hx.1.2.2⟩
  let O_belt : Set M := e_big.source ∩ e_big ⁻¹' V_belt
  have hObelt_open : IsOpen O_belt := e_big.continuousOn.isOpen_inter_preimage e_big.open_source hVbelt_open
  let F_3 : M → M := fun p => if p ∈ O_belt then e_big.symm (Φ_3.toAmbient.homeo 1 (e_big p)) else p
  have hF3_eq_id_out : ∀ p ∈ O_out, F_3 p = p := fun p hp => by
    dsimp only [F_3]; split_ifs with hB
    · have hx_ann : e_big p ∈ beltAnnDom := hB.2.1
      have hnot3 : e_big p ∉ K_3_hi := fun h3 => hp (Or.inr ⟨e_big p, h3, e_big.left_inv hB.1⟩)
      have hgt34 : (3 / 4 : ℝ) ^ 2 < e_big p 0 ^ 2 + e_big p 1 ^ 2 + e_big p 2 ^ 2 := by
        by_contra hle; push Not at hle
        apply hp; left
        have hp_eq : p = e_big.symm (e_big p) := (e_big.left_inv hB.1).symm
        rw [hp_eq, he_symm (e_big p) (hVbelt_subR hB.2)]
        refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
        change ‖(2 * cT_b2' * ‖(WithLp.toLp 2 ![e_big p 0, e_big p 1, e_big p 2] : Euc 3)‖) •
          WithLp.toLp 2 ![Real.cos (e_big p 3), Real.sin (e_big p 3)]‖ ≤ 2 * cT_b2'
        have hY_le : ‖(WithLp.toLp 2 ![e_big p 0, e_big p 1, e_big p 2] : Euc 3)‖ ≤ 3 / 4 := by
          have hsq : ‖(WithLp.toLp 2 ![e_big p 0, e_big p 1, e_big p 2] : Euc 3)‖ ^ 2 =
              e_big p 0 ^ 2 + e_big p 1 ^ 2 + e_big p 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
          nlinarith [norm_nonneg (WithLp.toLp 2 ![e_big p 0, e_big p 1, e_big p 2] : Euc 3)]
        have hu1 : ‖(WithLp.toLp 2 ![Real.cos (e_big p 3), Real.sin (e_big p 3)] : Euc 2)‖ = 1 := by
          have hsq : ‖(WithLp.toLp 2 ![Real.cos (e_big p 3), Real.sin (e_big p 3)] : Euc 2)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (e_big p 3), Real.sin (e_big p 3)] : Euc 2)]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one]
        nlinarith
      have hout_x : (99 / 64 : ℝ) ^ 2 < e_big p 0 ^ 2 + e_big p 1 ^ 2 + e_big p 2 ^ 2 ∨ Real.pi / 4 < |e_big p 3| := by
        by_contra hall; push Not at hall; exact hnot3 ⟨hgt34.le, hall.1, hall.2⟩
      rw [h3_out 1 (e_big p) hout_x, e_big.left_inv hB.1]
    · rfl
  let O_3 : Set M := O_out ∪ O_belt
  have hO3_open : IsOpen O_3 := hOout_open.union hObelt_open
  have hF3_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_3 O_3 := fun p hp => by
    rcases hp with hout | hbelt
    · refine (contMDiffAt_id.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hOout_open.mem_nhds hout] with q hq; exact hF3_eq_id_out q hq
    · have hev : F_3 =ᶠ[𝓝 p] fun q => e_big.symm (Φ_3.toAmbient.homeo 1 (e_big q)) := by
        filter_upwards [hObelt_open.mem_nhds hbelt] with q hq; dsimp only [F_3]; rw [if_pos hq]
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_big p :=
        (contMDiffOn_of_mem_maximalAtlas he_big).contMDiffAt (e_big.open_source.mem_nhds hbelt.1)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_3.toAmbient.homeo 1) (e_big p) :=
        Φ_3.contDiff_one.contMDiff.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_big.symm (Φ_3.toAmbient.homeo 1 (e_big p)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas he_big).contMDiffAt
          (e_big.open_target.mem_nhds (by rw [he_tgt]; exact ⟨hbelt.2.2.1, by nlinarith [hbelt.2.2.2.1], hbelt.2.2.2.2⟩))
      exact ((h3.comp p (h2.comp p h1)).congr_of_eventuallyEq hev).contMDiffWithinAt
  have hF3_inj : Set.InjOn F_3 O_3 := fun p₁ hp₁ p₂ hp₂ hEq => by
    by_cases h1 : p₁ ∈ O_belt <;> by_cases h2 : p₂ ∈ O_belt
    · dsimp only [F_3] at hEq; rw [if_pos h1, if_pos h2] at hEq
      have ht1 : Φ_3.toAmbient.homeo 1 (e_big p₁) ∈ e_big.target := by
        rw [he_tgt]; exact ⟨h1.2.2.1, by nlinarith [h1.2.2.2.1], h1.2.2.2.2⟩
      have ht2 : Φ_3.toAmbient.homeo 1 (e_big p₂) ∈ e_big.target := by
        rw [he_tgt]; exact ⟨h2.2.2.1, by nlinarith [h2.2.2.2.1], h2.2.2.2.2⟩
      exact e_big.injOn h1.1 h2.1 ((Φ_3.toAmbient.homeo 1).injective (e_big.symm.injOn ht1 ht2 hEq))
    · have hp₂_out : p₂ ∈ O_out := hp₂.resolve_right h2
      rw [hF3_eq_id_out p₂ hp₂_out] at hEq
      dsimp only [F_3] at hEq; rw [if_pos h1] at hEq
      have ht1 : Φ_3.toAmbient.homeo 1 (e_big p₁) ∈ e_big.target := by
        rw [he_tgt]; exact ⟨h1.2.2.1, by nlinarith [h1.2.2.2.1], h1.2.2.2.2⟩
      have hp₂_src : p₂ ∈ e_big.source := hEq ▸ e_big.map_target ht1
      have he2 : e_big p₂ = Φ_3.toAmbient.homeo 1 (e_big p₁) := by rw [← hEq, e_big.right_inv ht1]
      have hfix2 : Φ_3.toAmbient.homeo 1 (e_big p₂) = e_big p₂ := by
        have hnot3 : e_big p₂ ∉ K_3_hi := fun h3 => hp₂_out (Or.inr ⟨e_big p₂, h3, e_big.left_inv hp₂_src⟩)
        have hgt34 : (3 / 4 : ℝ) ^ 2 < e_big p₂ 0 ^ 2 + e_big p₂ 1 ^ 2 + e_big p₂ 2 ^ 2 := by
          by_contra hle; push Not at hle
          apply hp₂_out; left
          have hp_eq : p₂ = e_big.symm (e_big p₂) := (e_big.left_inv hp₂_src).symm
          rw [hp_eq, he_symm (e_big p₂) (by rw [← he_tgt]; exact e_big.map_source hp₂_src)]
          refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
          change ‖(2 * cT_b2' * ‖(WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3)‖) •
            WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)]‖ ≤ 2 * cT_b2'
          have hY_le : ‖(WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3)‖ ≤ 3 / 4 := by
            have hsq : ‖(WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3)‖ ^ 2 =
                e_big p₂ 0 ^ 2 + e_big p₂ 1 ^ 2 + e_big p₂ 2 ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
            nlinarith [norm_nonneg (WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3)]
          have hu1 : ‖(WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)] : Euc 2)‖ = 1 := by
            have hsq : ‖(WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)] : Euc 2)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)] : Euc 2)]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one]
          nlinarith
        have hout_x : (99 / 64 : ℝ) ^ 2 < e_big p₂ 0 ^ 2 + e_big p₂ 1 ^ 2 + e_big p₂ 2 ^ 2 ∨ Real.pi / 4 < |e_big p₂ 3| := by
          by_contra hall; push Not at hall; exact hnot3 ⟨hgt34.le, hall.1, hall.2⟩
        exact h3_out 1 (e_big p₂) hout_x
      exact e_big.injOn h1.1 hp₂_src ((Φ_3.toAmbient.homeo 1).injective (he2.symm.trans hfix2.symm))
    · have hp₁_out : p₁ ∈ O_out := hp₁.resolve_right h1
      rw [hF3_eq_id_out p₁ hp₁_out] at hEq
      dsimp only [F_3] at hEq; rw [if_pos h2] at hEq
      have ht2 : Φ_3.toAmbient.homeo 1 (e_big p₂) ∈ e_big.target := by
        rw [he_tgt]; exact ⟨h2.2.2.1, by nlinarith [h2.2.2.2.1], h2.2.2.2.2⟩
      have hp₁_src : p₁ ∈ e_big.source := hEq.symm ▸ e_big.map_target ht2
      have he1 : e_big p₁ = Φ_3.toAmbient.homeo 1 (e_big p₂) := by rw [hEq, e_big.right_inv ht2]
      have hfix1 : Φ_3.toAmbient.homeo 1 (e_big p₁) = e_big p₁ := by
        have hnot3 : e_big p₁ ∉ K_3_hi := fun h3 => hp₁_out (Or.inr ⟨e_big p₁, h3, e_big.left_inv hp₁_src⟩)
        have hgt34 : (3 / 4 : ℝ) ^ 2 < e_big p₁ 0 ^ 2 + e_big p₁ 1 ^ 2 + e_big p₁ 2 ^ 2 := by
          by_contra hle; push Not at hle
          apply hp₁_out; left
          have hp_eq : p₁ = e_big.symm (e_big p₁) := (e_big.left_inv hp₁_src).symm
          rw [hp_eq, he_symm (e_big p₁) (by rw [← he_tgt]; exact e_big.map_source hp₁_src)]
          refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
          change ‖(2 * cT_b2' * ‖(WithLp.toLp 2 ![e_big p₁ 0, e_big p₁ 1, e_big p₁ 2] : Euc 3)‖) •
            WithLp.toLp 2 ![Real.cos (e_big p₁ 3), Real.sin (e_big p₁ 3)]‖ ≤ 2 * cT_b2'
          have hY_le : ‖(WithLp.toLp 2 ![e_big p₁ 0, e_big p₁ 1, e_big p₁ 2] : Euc 3)‖ ≤ 3 / 4 := by
            have hsq : ‖(WithLp.toLp 2 ![e_big p₁ 0, e_big p₁ 1, e_big p₁ 2] : Euc 3)‖ ^ 2 =
                e_big p₁ 0 ^ 2 + e_big p₁ 1 ^ 2 + e_big p₁ 2 ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
            nlinarith [norm_nonneg (WithLp.toLp 2 ![e_big p₁ 0, e_big p₁ 1, e_big p₁ 2] : Euc 3)]
          have hu1 : ‖(WithLp.toLp 2 ![Real.cos (e_big p₁ 3), Real.sin (e_big p₁ 3)] : Euc 2)‖ = 1 := by
            have hsq : ‖(WithLp.toLp 2 ![Real.cos (e_big p₁ 3), Real.sin (e_big p₁ 3)] : Euc 2)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (e_big p₁ 3), Real.sin (e_big p₁ 3)] : Euc 2)]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one]
          nlinarith
        have hout_x : (99 / 64 : ℝ) ^ 2 < e_big p₁ 0 ^ 2 + e_big p₁ 1 ^ 2 + e_big p₁ 2 ^ 2 ∨ Real.pi / 4 < |e_big p₁ 3| := by
          by_contra hall; push Not at hall; exact hnot3 ⟨hgt34.le, hall.1, hall.2⟩
        exact h3_out 1 (e_big p₁) hout_x
      exact e_big.injOn hp₁_src h2.1 ((Φ_3.toAmbient.homeo 1).injective (hfix1.trans he1))
    · rw [hF3_eq_id_out p₁ (hp₁.resolve_right h1), hF3_eq_id_out p₂ (hp₂.resolve_right h2)] at hEq; exact hEq
  have hF3_imm : ∀ p ∈ O_3, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_3 p) ∘ F_3 ∘ (chartAt Euc4 p).symm) (chartAt Euc4 p p)) := fun p hp => by
    let chp := chartAt Euc4 p
    let chq := chartAt Euc4 (F_3 p)
    rcases hp with hout | hbelt
    · have hFp : F_3 p = p := hF3_eq_id_out p hout
      have hev : (chq ∘ F_3 ∘ chp.symm) =ᶠ[𝓝 (chp p)] id := by
        have h1 : ∀ᶠ z in 𝓝 (chp p), z ∈ chp.target := chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p))
        have h2 : ∀ᶠ z in 𝓝 (chp p), chp.symm z ∈ O_out :=
          (chp.continuousOn_symm.continuousAt (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p)))).eventually
            (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact hOout_open.mem_nhds hout)
        filter_upwards [h1, h2] with z hz1 hz2
        change chartAt Euc4 (F_3 p) (F_3 (chp.symm z)) = z
        rw [hFp, hF3_eq_id_out _ hz2]; exact chp.right_inv hz1
      rw [hev.fderiv_eq, (hasFDerivAt_id (chp p)).fderiv]; exact Function.bijective_id
    · have ht_img : Φ_3.toAmbient.homeo 1 (e_big p) ∈ e_big.target := by
        rw [he_tgt]; exact ⟨hbelt.2.2.1, by nlinarith [hbelt.2.2.2.1], hbelt.2.2.2.2⟩
      have hFp_eq : F_3 p = e_big.symm (Φ_3.toAmbient.homeo 1 (e_big p)) := by dsimp only [F_3]; rw [if_pos hbelt]
      let g_inv : Euc4 → Euc4 := chp ∘ e_big.symm ∘ (Φ_3.toAmbient.homeo 1).symm ∘ e_big ∘ chq.symm
      have hfwd_cd : ContDiffAt ℝ ∞ (chq ∘ F_3 ∘ chp.symm) (chp p) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chp.symm (chp p) :=
          (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)).contMDiffAt
            (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p)))
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_3 (chp.symm (chp p)) := by
          rw [chp.left_inv (mem_chart_source Euc4 p)]; exact hF3_sm.contMDiffAt (hO3_open.mem_nhds (Or.inr hbelt))
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chq (F_3 (chp.symm (chp p))) :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F_3 p))).contMDiffAt
            (chq.open_source.mem_nhds (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact mem_chart_source Euc4 (F_3 p)))
        exact contMDiffAt_iff_contDiffAt.mp (h3.comp (chp p) (h2.comp (chp p) h1))
      have hΦ3_symm_cd : ContDiffAt ℝ ∞ (Φ_3.toAmbient.homeo 1).symm (Φ_3.toAmbient.homeo 1 (e_big p)) := by
        let L := (LinearEquiv.ofBijective (fderiv ℝ (Φ_3.toAmbient.homeo 1) (e_big p)).toLinearMap
          (Φ_3.bijective_fderiv_one (e_big p))).toContinuousLinearEquiv
        have hfd : HasFDerivAt (Φ_3.toAmbient.homeo 1) (L : Euc4 →L[ℝ] Euc4) (e_big p) := by
          have : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (Φ_3.toAmbient.homeo 1) (e_big p) := ContinuousLinearMap.ext fun _ => rfl
          rw [this]; exact (Φ_3.contDiff_one.contDiffAt.differentiableAt (by simp)).hasFDerivAt
        let ph := Φ_3.contDiff_one.contDiffAt.toOpenPartialHomeomorph _ hfd (by simp)
        have h0s : e_big p ∈ ph.source := Φ_3.contDiff_one.contDiffAt.mem_toOpenPartialHomeomorph_source hfd (by simp)
        have h0t : Φ_3.toAmbient.homeo 1 (e_big p) ∈ ph.target := ph.map_source h0s
        have hcd_symm : ContDiffAt ℝ ∞ ph.symm (Φ_3.toAmbient.homeo 1 (e_big p)) :=
          ph.contDiffAt_symm h0t (by rwa [ph.left_inv h0s]) (by rwa [ph.left_inv h0s]; exact Φ_3.contDiff_one.contDiffAt)
        refine hcd_symm.congr_of_eventuallyEq ?_
        filter_upwards [ph.open_target.mem_nhds h0t] with y hy
        exact (Φ_3.toAmbient.homeo 1).injective (by rw [(Φ_3.toAmbient.homeo 1).apply_symm_apply]; exact (ph.right_inv hy).symm)
      have hinv_cd : ContDiffAt ℝ ∞ g_inv (chq (F_3 p)) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chq.symm (chq (F_3 p)) :=
          (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F_3 p))).contMDiffAt
            (chq.open_target.mem_nhds (chq.map_source (mem_chart_source Euc4 (F_3 p))))
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_big (chq.symm (chq (F_3 p))) :=
          (contMDiffOn_of_mem_maximalAtlas he_big).contMDiffAt
            (e_big.open_source.mem_nhds (by rw [chq.left_inv (mem_chart_source Euc4 (F_3 p)), hFp_eq]; exact e_big.map_target ht_img))
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_3.toAmbient.homeo 1).symm (e_big (chq.symm (chq (F_3 p)))) := by
          rw [chq.left_inv (mem_chart_source Euc4 (F_3 p)), hFp_eq, e_big.right_inv ht_img]
          exact contMDiffAt_iff_contDiffAt.mpr hΦ3_symm_cd
        have h4 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_big.symm ((Φ_3.toAmbient.homeo 1).symm (e_big (chq.symm (chq (F_3 p))))) :=
          (contMDiffOn_symm_of_mem_maximalAtlas he_big).contMDiffAt (e_big.open_target.mem_nhds (by
            rw [chq.left_inv (mem_chart_source Euc4 (F_3 p)), hFp_eq, e_big.right_inv ht_img, (Φ_3.toAmbient.homeo 1).symm_apply_apply]
            exact e_big.map_source hbelt.1))
        have h5 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chp (e_big.symm ((Φ_3.toAmbient.homeo 1).symm (e_big (chq.symm (chq (F_3 p)))))) :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)).contMDiffAt (chp.open_source.mem_nhds (by
            rw [chq.left_inv (mem_chart_source Euc4 (F_3 p)), hFp_eq, e_big.right_inv ht_img,
                (Φ_3.toAmbient.homeo 1).symm_apply_apply, e_big.left_inv hbelt.1]
            exact mem_chart_source Euc4 p))
        exact contMDiffAt_iff_contDiffAt.mp (h5.comp (chq (F_3 p)) (h4.comp (chq (F_3 p))
          (h3.comp (chq (F_3 p)) (h2.comp (chq (F_3 p)) h1))))
      have hleft : (g_inv ∘ (chq ∘ F_3 ∘ chp.symm)) =ᶠ[𝓝 (chp p)] id := by
        have h1 : ∀ᶠ z in 𝓝 (chp p), z ∈ chp.target := chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p))
        have h2 : ∀ᶠ z in 𝓝 (chp p), chp.symm z ∈ O_belt :=
          (chp.continuousOn_symm.continuousAt (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p)))).eventually
            (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact hObelt_open.mem_nhds hbelt)
        have h3 : ∀ᶠ z in 𝓝 (chp p), F_3 (chp.symm z) ∈ chq.source :=
          ((hF3_sm.continuousOn.continuousAt (hO3_open.mem_nhds (Or.inr hbelt))).comp
            (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact chp.continuousOn_symm.continuousAt
              (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p))))).eventually
            (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact chq.open_source.mem_nhds (mem_chart_source Euc4 (F_3 p)))
        filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
        dsimp only [Function.comp_apply, g_inv]
        rw [chq.left_inv hz3]
        have hFz : F_3 (chp.symm z) = e_big.symm (Φ_3.toAmbient.homeo 1 (e_big (chp.symm z))) := by
          dsimp only [F_3]; rw [if_pos hz2]
        rw [hFz, e_big.right_inv (by rw [he_tgt]; exact ⟨hz2.2.2.1, by nlinarith [hz2.2.2.2.1], hz2.2.2.2.2⟩),
            (Φ_3.toAmbient.homeo 1).symm_apply_apply, e_big.left_inv hz2.1, chp.right_inv hz1]
      have hpt : (chq ∘ F_3 ∘ chp.symm) (chp p) = chq (F_3 p) := by
        dsimp only [Function.comp_apply]; rw [chp.left_inv (mem_chart_source Euc4 p)]
      have hcomp := fderiv_comp (chp p) (by rw [hpt]; exact hinv_cd.differentiableAt (by simp))
        (hfwd_cd.differentiableAt (by simp))
      have hid : fderiv ℝ (g_inv ∘ (chq ∘ F_3 ∘ chp.symm)) (chp p) = ContinuousLinearMap.id ℝ Euc4 := by
        rw [hleft.fderiv_eq, (hasFDerivAt_id (chp p)).fderiv]
      have hinj : Function.Injective (fderiv ℝ (chq ∘ F_3 ∘ chp.symm) (chp p)) := fun a b hEq => by
        have h1 := congrArg (fderiv ℝ g_inv ((chq ∘ F_3 ∘ chp.symm) (chp p))) hEq
        change ((fderiv ℝ g_inv _).comp (fderiv ℝ (chq ∘ F_3 ∘ chp.symm) (chp p))) a =
          ((fderiv ℝ g_inv _).comp (fderiv ℝ (chq ∘ F_3 ∘ chp.symm) (chp p))) b at h1
        rw [← hcomp, hid] at h1; exact h1
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  -- Step 6: Verify `F_sl := F_3 ∘ Ψ_12.homeo 1` maps `att_a.core` into `U_blk \ (Z_other ∪ B_tube)` inside open `W_safe`!
  let F_sl : M → M := F_3 ∘ Ψ_12.toGlobal.homeo 1
  let W_0 : Set M := (Ψ_12.toGlobal.homeo 1) ⁻¹' O_3
  have hW0_open : IsOpen W_0 := hO3_open.preimage (Ψ_12.toGlobal.homeo 1).continuous
  let W_safe : Set M := W_0 ∩ (F_sl ⁻¹' (U_blk \ (Z_other ∪ B_tube)))
  have hWsafe_open : IsOpen W_safe := by
    have hFsl_cont : ContinuousOn F_sl W_0 :=
      hF3_sm.continuousOn.comp (Ψ_12.toGlobal.homeo 1).continuous.continuousOn fun _ hx => hx
    exact hFsl_cont.isOpen_inter_preimage hW0_open (hU_open.sdiff (hZ_cl.union hBtube_cpt.isClosed))
  -- Check EVERY `θ : SphereS2` has `att_a.core θ ∈ W_safe` (and track its exact image!):
  have hcore_good : ∀ θ : SphereS2,
      let p₂ := Ψ_12.toGlobal.homeo 1 (att_a.core θ)
      p₂ ∈ O_3 ∧ F_sl (att_a.core θ) ∈ U_blk \ (Z_other ∪ B_tube) ∧
      ((p₂ ∈ O_out ∧ F_sl (att_a.core θ) = p₂) ∨
       (∃ x ∈ beltAnnDom, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧ |x 3| ≤ 1 / 4 ∧
          p₂ = e_big.symm x ∧ Φ_3.toAmbient.homeo 1 x ∈ beltAnnDom ∧
          F_sl (att_a.core θ) = e_big.symm (Φ_3.toAmbient.homeo 1 x) ∧
          ((∃ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
              θ.1 = sphereLocalParam4D θ_min (h_cap u) ∧
              Φ_3.toAmbient.homeo 1 x = WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0,
                (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2, 0]) ∨
           ((3 / 2 : ℝ) ^ 2 ≤ (Φ_3.toAmbient.homeo 1 x) 0 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 1 ^ 2 +
              (Φ_3.toAmbient.homeo 1 x) 2 ^ 2 ∧
            (Φ_3.toAmbient.homeo 1 x) 0 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 1 ^ 2 +
              (Φ_3.toAmbient.homeo 1 x) 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧
            |(Φ_3.toAmbient.homeo 1 x) 3| ≤ 1 / 4 ∧ 0 < (Φ_3.toAmbient.homeo 1 x) 2)))) := fun θ => by
    intro p₂
    have hp2_not_Btube : p₂ ∉ B_tube := fun hbt => by
      have hfix := hΨ12_fix 1 p₂ (fun hK => Set.disjoint_left.mp hK12_disj_tube hK hbt)
      have ha_eq : att_a.core θ = p₂ := (Ψ_12.toGlobal.homeo 1).injective (hfix.symm)
      exact Set.disjoint_left.mp hdisj_ab ⟨θ, ha_eq⟩ (by rcases hbt with ⟨q, _, rfl⟩; exact ⟨q, rfl⟩)
    have hp2_U : p₂ ∈ U_blk := by
      by_cases hK : att_a.core θ ∈ K_12
      · by_contra hnotU
        have hnotK : p₂ ∉ K_12 := fun h => hnotU (hK12_U h)
        have hEq := (Ψ_12.toGlobal.homeo 1).injective (hΨ12_fix 1 p₂ hnotK)
        exact hnotK (hEq ▸ hK)
      · rw [show p₂ = att_a.core θ from hΨ12_fix 1 (att_a.core θ) hK]; exact ha_U ⟨θ, rfl⟩
    have hp2_notZ : p₂ ∉ Z_other := fun hZ => by
      have hfix := hΨ12_fix 1 p₂ (fun hK => Set.disjoint_left.mp hK12_Zother hK hZ)
      have ha_eq : att_a.core θ = p₂ := (Ψ_12.toGlobal.homeo 1).injective hfix.symm
      exact Set.disjoint_left.mp hZ_disj_a ⟨θ, ha_eq⟩ hZ
    by_cases hp2_out : p₂ ∈ O_out
    · have hF_eq : F_sl (att_a.core θ) = p₂ := hF3_eq_id_out p₂ hp2_out
      refine ⟨Or.inl hp2_out, ?_, Or.inl ⟨hp2_out, hF_eq⟩⟩
      rw [hF_eq]; exact ⟨hp2_U, fun h => h.elim hp2_notZ hp2_not_Btube⟩
    · have hp2_K3 : p₂ ∈ K_3_M := by by_contra hnot; exact hp2_out hnot
      have hp2_hi : p₂ ∈ e_big.symm '' K_3_hi := hp2_K3.resolve_left hp2_not_Btube
      rcases hp2_hi with ⟨x, hx3, hpx⟩
      have hx_dom : x ∈ beltAnnDom := hK3hi_sub hx3
      have hx_domR : x ∈ beltAnnDomOf R_big := hK3hi_subR hx3
      have hHit : Ψ_2.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core θ)) = e_big.symm x := by
        rw [← hΨ12_one]; exact hpx.symm
      -- Notice `x ∈ K_2_euc`, so `|x 3| ≤ 1 / 4`! (Because `A_3` avoids `{‖Y‖ ≤ 2}`!)
      have hx_abs3 : |x 3| ≤ 1 / 4 := by
        have hxK2 : x ∈ K_2_euc := by
          by_contra hnotK2
          have hp2_notK2 : e_big.symm x ∉ K_2 := fun ⟨y, hy, hyEq⟩ =>
            hnotK2 ((e_big.symm.injOn (by rw [he_tgt]; exact hK2_sub hy) (by rw [he_tgt]; exact hx_domR) hyEq) ▸ hy)
          have hfix2 := hΨ2_fix 1 (e_big.symm x) hp2_notK2
          have h1 : Ψ_1.toGlobal.homeo 1 (att_a.core θ) = e_big.symm x :=
            (Ψ_2.toGlobal.homeo 1).injective (hHit.trans hfix2.symm)
          exact hA3_out2_B x hx_domR (by nlinarith [hx3.2.1]) ⟨att_a.core θ, ⟨θ, rfl⟩, h1⟩
        exact (hK2_geom x hxK2).2
      have hdich := hΦ2_dich θ x hx_domR hx3.2.1 hx3.2.2 hHit
      have h3_props : Φ_3.toAmbient.homeo 1 x ∈ beltAnnDom ∧
          (3 / 2 : ℝ) ^ 2 ≤ (Φ_3.toAmbient.homeo 1 x) 0 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 1 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 2 ^ 2 ∧
          ((∃ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
              θ.1 = sphereLocalParam4D θ_min (h_cap u) ∧
              Φ_3.toAmbient.homeo 1 x = WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0,
                (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2, 0]) ∨
           ((3 / 2 : ℝ) ^ 2 ≤ (Φ_3.toAmbient.homeo 1 x) 0 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 1 ^ 2 +
              (Φ_3.toAmbient.homeo 1 x) 2 ^ 2 ∧
            (Φ_3.toAmbient.homeo 1 x) 0 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 1 ^ 2 +
              (Φ_3.toAmbient.homeo 1 x) 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧
            |(Φ_3.toAmbient.homeo 1 x) 3| ≤ 1 / 4 ∧ 0 < (Φ_3.toAmbient.homeo 1 x) 2)) := by
        rcases hdich with ⟨u, hu16, hθu, hxu⟩ | ⟨hx2_ge, hnot_dent⟩
        · rw [hxu]
          by_cases hu_ball : ‖u‖ < 3 / 256
          · have hu_m : u ∈ Metric.ball (0 : Euc 2) (3 / 256) := by rwa [Metric.mem_ball, dist_zero_right]
            have hcap := h3_cap u hu_m
            have hsph := capRayMap_mem_sphere (u := u) (by
              have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
              nlinarith [norm_nonneg u])
            have hsq1 : capRayMap u 0 ^ 2 + capRayMap u 1 ^ 2 + capRayMap u 2 ^ 2 = 1 := by
              have h1 := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hsph)
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1
            rw [hcap]
            refine ⟨⟨by simp; nlinarith, by simp; nlinarith, by simp; positivity⟩, by simp; nlinarith,
              Or.inl ⟨u, hu_m, hθu, rfl⟩⟩
          · push Not at hu_ball
            have hsk := h3_skirt u hu16 hu_ball
            refine ⟨⟨by nlinarith [hsk.1], by nlinarith [hsk.2.1], by rw [hsk.2.2.1, abs_zero]; positivity⟩,
              hsk.1, Or.inr ⟨hsk.1, hsk.2.1, by rw [hsk.2.2.1, abs_zero]; norm_num, hsk.2.2.2⟩⟩
        · have hup := h3_upper x hx3.2.1 hx_abs3 hx2_ge hnot_dent
          refine ⟨⟨by nlinarith [hup.1], by nlinarith [hup.2.1], by rw [hup.2.2.1]; linarith [Real.two_le_pi]⟩,
            hup.1, Or.inr ⟨hup.1, hup.2.1, by rw [hup.2.2.1]; exact hx_abs3, hup.2.2.2⟩⟩
      have hp2_belt : p₂ ∈ O_belt := ⟨hpx ▸ e_big.map_target (by rw [he_tgt]; exact hx_domR), by
        rw [← hpx, e_big.right_inv (by rw [he_tgt]; exact hx_domR)]; exact ⟨hx_dom, h3_props.1⟩⟩
      have hF_eq : F_sl (att_a.core θ) = e_big.symm (Φ_3.toAmbient.homeo 1 x) := by
        change F_3 p₂ = _; dsimp only [F_3]; rw [if_pos hp2_belt, ← hpx, e_big.right_inv (by rw [he_tgt]; exact hx_domR)]
      have hy_domR : Φ_3.toAmbient.homeo 1 x ∈ beltAnnDomOf R_big :=
        ⟨h3_props.1.1, by nlinarith [h3_props.1.2.1], h3_props.1.2.2⟩
      have hF_not_Btube : F_sl (att_a.core θ) ∉ B_tube := by
        rw [hF_eq, he_symm _ hy_domR]
        rintro ⟨⟨θ', v'⟩, ⟨_, hv'⟩, hEq⟩
        have hv_eq := congrArg (fun p : SphereS2 × ClosedD2 => ‖p.2.1‖) (hb_inj hEq)
        set y := Φ_3.toAmbient.homeo 1 x
        have hu1 : ‖(WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)‖ = 1 := by
          have hsq : ‖(WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)]
        have hY_ge : 3 / 2 ≤ ‖(WithLp.toLp 2 ![y 0, y 1, y 2] : Euc 3)‖ := by
          have hsq : ‖(WithLp.toLp 2 ![y 0, y 1, y 2] : Euc 3)‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
          nlinarith [norm_nonneg (WithLp.toLp 2 ![y 0, y 1, y 2] : Euc 3), h3_props.2.1]
        dsimp only at hv_eq
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one] at hv_eq
        nlinarith
      refine ⟨Or.inr hp2_belt, ⟨hb_U (hF_eq ▸ he_in_b2 _ hy_domR),
        fun h => h.elim (fun hZ => Set.disjoint_left.mp hZ_disj_b (hF_eq ▸ he_in_b2 _ hy_domR) hZ) hF_not_Btube⟩,
        Or.inr ⟨x, hx_dom, hx3.2.1, hx_abs3, hpx.symm, h3_props.1, hF_eq, h3_props.2.2⟩⟩
  -- Shrink `ρ_a` so `att_a.framing '' (S² × closedBall 0 (2 * ρ_a)) ⊆ W_safe`!
  have hρa_ex : ∃ ρ_a > 0, 2 * ρ_a ≤ 1 ∧ ∀ (θ : SphereS2) (v : Euc 2), ‖v‖ ≤ 2 * ρ_a →
      att_a.framing (θ, ⟨v, mem_closedBall_zero_iff.mpr (by linarith)⟩) ∈ W_safe := by
    let O : Set (SphereS2 × ClosedD2) := att_a.framing ⁻¹' W_safe
    have hO_op : IsOpen O := hWsafe_open.preimage att_a.framing.continuous
    have hcov : ∀ θ : SphereS2, ∃ r > 0, Metric.ball θ r ×ˢ Metric.ball (0 : ClosedD2) r ⊆ O := fun θ => by
      have hm : att_a.core θ ∈ W_safe := ⟨(hcore_good θ).1, (hcore_good θ).2.1⟩
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO_op (θ, 0) hm
      exact ⟨r, hr, fun p hp => hsub (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hp.1, Metric.mem_ball.mp hp.2⟩)⟩
    obtain ⟨S_fin, hS_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun θ : SphereS2 => Metric.ball θ (Classical.choose (hcov θ))) (fun _ => Metric.isOpen_ball)
      (fun θ _ => mem_iUnion.mpr ⟨θ, Metric.mem_ball_self (Classical.choose_spec (hcov θ)).1⟩)
    let r_c : ℝ := min (1 / 2) (if hne : S_fin.Nonempty then (S_fin.inf' hne fun θ => Classical.choose (hcov θ)) / 4 else 1 / 4)
    have hrc_p : 0 < r_c := lt_min (by norm_num) (by
      split_ifs with hne
      · exact div_pos ((Finset.lt_inf'_iff hne).mpr fun θ _ => (Classical.choose_spec (hcov θ)).1) (by norm_num)
      · norm_num)
    refine ⟨r_c, hrc_p, by linarith [min_le_left (1 / 2 : ℝ) _], fun θ v hv => ?_⟩
    rcases mem_iUnion₂.mp (hS_cov (Set.mem_univ θ)) with ⟨θ₀, hθ₀S, hθ_b⟩
    have hv_b : (⟨v, mem_closedBall_zero_iff.mpr (by linarith [min_le_left (1 / 2 : ℝ) _])⟩ : ClosedD2) ∈
        Metric.ball (0 : ClosedD2) (Classical.choose (hcov θ₀)) := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
      have hle : r_c ≤ Classical.choose (hcov θ₀) / 4 := by
        refine (min_le_right _ _).trans ?_
        rw [dite_eq_left ⟨θ₀, hθ₀S⟩]
        exact div_le_div_of_nonneg_right (Finset.inf'_le _ hθ₀S) (by norm_num)
      linarith [(Classical.choose_spec (hcov θ₀)).1]
    exact (Classical.choose_spec (hcov θ₀)).2 ⟨hθ_b, hv_b⟩
  obtain ⟨ρ_a, hρa_pos, h2ρa_le1, hρa_W⟩ := hρa_ex
  -- Step 7: Build `att_a'` via `pushForwardAnnularSphere4D`!
  have hFsl_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_sl W_safe :=
    hF3_sm.comp Ψ_12.contMDiff_one.contMDiffOn fun _ hx => hx.1
  have hFsl_inj : Set.InjOn F_sl W_safe := fun p₁ hp₁ p₂ hp₂ hEq =>
    (Ψ_12.toGlobal.homeo 1).injective (hF3_inj hp₁.1 hp₂.1 hEq)
  have hFsl_imm : ∀ p ∈ W_safe,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_sl p) ∘ F_sl ∘ (chartAt Euc4 p).symm) (chartAt Euc4 p p)) :=
    fun p hp => by
      let q := Ψ_12.toGlobal.homeo 1 p
      let chp := chartAt Euc4 p
      let chq := chartAt Euc4 q
      let chr := chartAt Euc4 (F_3 q)
      let G1 : Euc4 → Euc4 := chq ∘ Ψ_12.toGlobal.homeo 1 ∘ chp.symm
      let G2 : Euc4 → Euc4 := chr ∘ F_3 ∘ chq.symm
      have hev : (chr ∘ F_sl ∘ chp.symm) =ᶠ[𝓝 (chp p)] G2 ∘ G1 := by
        have hcont : ContinuousAt (fun z => Ψ_12.toGlobal.homeo 1 (chp.symm z)) (chp p) :=
          (Ψ_12.toGlobal.homeo 1).continuous.continuousAt.comp
            (chp.continuousOn_symm.continuousAt (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p))))
        filter_upwards [hcont.eventually (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact chq.open_source.mem_nhds (mem_chart_source Euc4 q))] with z hz
        change chr (F_3 (Ψ_12.toGlobal.homeo 1 (chp.symm z))) = chr (F_3 (chq.symm (chq (Ψ_12.toGlobal.homeo 1 (chp.symm z)))))
        rw [chq.left_inv hz]
      have hG1_cd : ContDiffAt ℝ ∞ G1 (chp p) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chp.symm (chp p) :=
          (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)).contMDiffAt
            (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p)))
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ_12.toGlobal.homeo 1) (chp.symm (chp p)) :=
          Ψ_12.contMDiff_one.contMDiffAt
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chq (Ψ_12.toGlobal.homeo 1 (chp.symm (chp p))) :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q)).contMDiffAt
            (chq.open_source.mem_nhds (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact mem_chart_source Euc4 q))
        exact contMDiffAt_iff_contDiffAt.mp (h3.comp (chp p) (h2.comp (chp p) h1))
      have hG1_pt : G1 (chp p) = chq q := by
        change chq (Ψ_12.toGlobal.homeo 1 (chp.symm (chp p))) = chq q; rw [chp.left_inv (mem_chart_source Euc4 p)]
      have hG2_cd : ContDiffAt ℝ ∞ G2 (chq q) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chq.symm (chq q) :=
          (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q)).contMDiffAt
            (chq.open_target.mem_nhds (chq.map_source (mem_chart_source Euc4 q)))
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_3 (chq.symm (chq q)) := by
          rw [chq.left_inv (mem_chart_source Euc4 q)]; exact hF3_sm.contMDiffAt (hO3_open.mem_nhds hp.1)
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chr (F_3 (chq.symm (chq q))) :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F_3 q))).contMDiffAt
            (chr.open_source.mem_nhds (by rw [chq.left_inv (mem_chart_source Euc4 q)]; exact mem_chart_source Euc4 (F_3 q)))
        exact contMDiffAt_iff_contDiffAt.mp (h3.comp (chq q) (h2.comp (chq q) h1))
      have hG1_bij : Function.Bijective (fderiv ℝ G1 (chp p)) := by
        let G1inv : Euc4 → Euc4 := chp ∘ (Ψ_12.toGlobal.homeo 1).symm ∘ chq.symm
        have hinv_cd : ContDiffAt ℝ ∞ G1inv (chq q) := by
          have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chq.symm (chq q) :=
            (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q)).contMDiffAt
              (chq.open_target.mem_nhds (chq.map_source (mem_chart_source Euc4 q)))
          have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ_12.toGlobal.homeo 1).symm (chq.symm (chq q)) :=
            Ψ_12.contMDiff_one_symm.contMDiffAt
          have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chp ((Ψ_12.toGlobal.homeo 1).symm (chq.symm (chq q))) :=
            (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)).contMDiffAt
              (chp.open_source.mem_nhds (by rw [chq.left_inv (mem_chart_source Euc4 q), (Ψ_12.toGlobal.homeo 1).symm_apply_apply]; exact mem_chart_source Euc4 p))
          exact contMDiffAt_iff_contDiffAt.mp (h3.comp (chq q) (h2.comp (chq q) h1))
        have hleft : (G1inv ∘ G1) =ᶠ[𝓝 (chp p)] id := by
          have h1 : ∀ᶠ z in 𝓝 (chp p), z ∈ chp.target := chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p))
          have h2 : ∀ᶠ z in 𝓝 (chp p), Ψ_12.toGlobal.homeo 1 (chp.symm z) ∈ chq.source :=
            ((Ψ_12.toGlobal.homeo 1).continuous.continuousAt.comp
              (chp.continuousOn_symm.continuousAt (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p))))).eventually
              (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact chq.open_source.mem_nhds (mem_chart_source Euc4 q))
          filter_upwards [h1, h2] with z hz1 hz2
          dsimp only [Function.comp_apply, G1inv, G1]
          rw [chq.left_inv hz2, (Ψ_12.toGlobal.homeo 1).symm_apply_apply, chp.right_inv hz1]
        have hcomp := fderiv_comp (chp p) (by rw [hG1_pt]; exact hinv_cd.differentiableAt (by simp))
          (hG1_cd.differentiableAt (by simp))
        have hid : fderiv ℝ (G1inv ∘ G1) (chp p) = ContinuousLinearMap.id ℝ Euc4 := by
          rw [hleft.fderiv_eq, (hasFDerivAt_id (chp p)).fderiv]
        have hinj : Function.Injective (fderiv ℝ G1 (chp p)) := fun a b hEq => by
          have h1 := congrArg (fderiv ℝ G1inv (G1 (chp p))) hEq
          change ((fderiv ℝ G1inv (G1 (chp p))).comp (fderiv ℝ G1 (chp p))) a =
            ((fderiv ℝ G1inv (G1 (chp p))).comp (fderiv ℝ G1 (chp p))) b at h1
          rw [← hcomp, hid] at h1; exact h1
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      rw [hev.fderiv_eq, fderiv_comp (chp p) (by rw [hG1_pt]; exact hG2_cd.differentiableAt (by simp))
        (hG1_cd.differentiableAt (by simp)), hG1_pt]
      exact (hF3_imm q hp.1).comp hG1_bij
  let pf := pushForwardAnnularSphere4D att_a ha_inj ha_reg hWsafe_open F_sl hFsl_sm hFsl_inj hFsl_imm
    hρa_pos h2ρa_le1 hρa_W
  let att_a' : AnnularCInfFramedSphere M ∅ := pf.1
  have hatt_a'_fr : ∀ (θ : SphereS2) (v : ClosedD2),
      att_a'.framing (θ, v) = F_sl (att_a.framing (θ, ⟨ρ_a • v.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v.2])⟩)) :=
    pf.2.1
  have hatt_a'_core : ∀ θ : SphereS2, att_a'.core θ = F_sl (att_a.core θ) := fun θ => by
    change att_a'.framing (θ, 0) = _
    rw [hatt_a'_fr θ 0]; congr 2; apply Prod.ext rfl (Subtype.ext (by simp))
  -- Step 8: Verify algebraic intersection formula against every `T i` via `annularSphereAlgInter_single_slide_cap_4d`!
  let v_sh : Euc 2 := WithLp.toLp 2 ![3 * cT_b2', 0]
  have hvsh_norm : ‖v_sh‖ = 3 * cT_b2' := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v_sh, abs_of_pos hcT_pos]
  have hvsh_lt_tr : ‖v_sh‖ < ρ_tr := by rw [hvsh_norm]; linarith [min_le_right (1 / 4 : ℝ) (ρ_tr / 4)]
  have hvsh_ball : ‖v_sh‖ + cT_b2' ≤ 1 := by rw [hvsh_norm]; linarith
  let g_shift : AnnularCInfFramedSphere M ∅ := att_b2.shiftFrame v_sh cT_b2' hcT_pos hvsh_ball
  have hg_inj : Function.Injective g_shift.core := fun w₁ w₂ hEq =>
    congrArg Prod.fst (hb_inj hEq)
  have hcap_eq_g : ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
      att_a'.core ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min (h_cap u)⟩ =
        g_shift.core ⟨capRayMap u, capRayMap_mem_sphere (by
          rw [Metric.mem_ball, dist_zero_right] at *
          have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg u])⟩ := fun u hu => by
    rw [hatt_a'_core]
    have hu16 : u ∈ Metric.closedBall (0 : Euc 2) (1 / 16) := by
      rw [Metric.mem_ball, dist_zero_right] at hu; rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have h2u : Ψ_12.toGlobal.homeo 1 (att_a.core ⟨sphereLocalParam4D θ_min (h_cap u),
        sphereLocalParam4D_mem_sphere θ_min (h_cap u)⟩) = e_big.symm (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) := by
      rw [hΨ12_one]; exact hΦ2_cap u hu16
    let xu : Euc4 := WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]
    have hxu_ann : xu ∈ beltAnnDom := by
      have hsq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [Metric.mem_ball, dist_zero_right] at hu
      exact ⟨by simp [xu]; nlinarith, by simp [xu]; nlinarith, by simp [xu]; positivity⟩
    have hxu_domR : xu ∈ beltAnnDomOf R_big := ⟨hxu_ann.1, by nlinarith [hxu_ann.2.1], hxu_ann.2.2⟩
    have hcap3 := h3_cap u hu
    have hsph := capRayMap_mem_sphere (u := u) (by
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg u])
    have hsq1 : capRayMap u 0 ^ 2 + capRayMap u 1 ^ 2 + capRayMap u 2 ^ 2 = 1 := by
      have h1 := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hsph)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1
    have h3u_ann : Φ_3.toAmbient.homeo 1 xu ∈ beltAnnDom := by
      rw [hcap3]; exact ⟨by simp; nlinarith, by simp; nlinarith, by simp; positivity⟩
    have h3u_domR : Φ_3.toAmbient.homeo 1 xu ∈ beltAnnDomOf R_big := ⟨h3u_ann.1, by nlinarith [h3u_ann.2.1], h3u_ann.2.2⟩
    have hbelt_u : e_big.symm xu ∈ O_belt := ⟨e_big.map_target (by rw [he_tgt]; exact hxu_domR), by
      rw [e_big.right_inv (by rw [he_tgt]; exact hxu_domR)]; exact ⟨hxu_ann, h3u_ann⟩⟩
    change F_3 (Ψ_12.toGlobal.homeo 1 _) = _
    rw [h2u]; dsimp only [F_3]; rw [if_pos hbelt_u, e_big.right_inv (by rw [he_tgt]; exact hxu_domR),
        he_symm _ h3u_domR]
    dsimp only [g_shift, AnnularCInfFramedSphere.shiftFrame, AnnularCInfFramedSphere.core]
    congr 1; apply Prod.ext <;> apply Subtype.ext <;> ext j
    · rw [hcap3]
      have hnorm : ‖(WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2] : Euc 3)‖ = 3 / 2 := by
        have hsq : ‖(WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2] : Euc 3)‖ ^ 2 = (3 / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; nlinarith
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2] : Euc 3)]
      fin_cases j <;> simp [hnorm, PiLp.smul_apply] <;> ring
    · rw [hcap3]
      have hnorm : ‖(WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2] : Euc 3)‖ = 3 / 2 := by
        have hsq : ‖(WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2] : Euc 3)‖ ^ 2 = (3 / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; nlinarith
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2] : Euc 3)]
      fin_cases j <;> simp [hnorm, v_sh, PiLp.smul_apply] <;> ring
  refine ⟨Ψ_12, K_12, cT_b2', Φ_3, ρ_a, att_a', hK12_cpt, hK12_U, hK12_Zother, hcT_pos, hcT4_le1,
    hK12_disj_tube, hΨ12_fix, h3_out, hρa_pos, h2ρa_le1, pf.2.2.1, pf.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨θ, v⟩, rfl⟩
    rw [hatt_a'_fr θ v]
    exact (hρa_W θ (ρ_a • v.1) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v.2])).2.1
  · rw [Set.disjoint_left]; rintro _ ⟨⟨θ, v⟩, rfl⟩ hZ
    rw [hatt_a'_fr θ v] at hZ
    exact (hρa_W θ (ρ_a • v.1) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v.2])).2.2 (Or.inl hZ)
  · rw [Set.disjoint_left]; rintro _ ⟨⟨θ, v⟩, rfl⟩ hB
    rw [hatt_a'_fr θ v] at hB
    exact (hρa_W θ (ρ_a • v.1) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v.2])).2.2 (Or.inr hB)
  · -- Exact 2-case `beltMap` bridge on `(θ, v) ∈ SphereS2 × ClosedD2`:
    intro θ v p₀ p₂
    have hp0_W : p₀ ∈ W_safe := hρa_W θ (ρ_a • v.1) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v.2])
    have hp2_not_Cb : p₂ ∉ att_b2.framing '' (Set.univ ×ˢ {w : ClosedD2 | ‖w.1‖ ≤ cT_b2'}) := fun ⟨⟨θ', w'⟩, ⟨_, hw'⟩, hEq⟩ => by
      have hp2_Btube : p₂ ∈ B_tube := ⟨(θ', w'), ⟨trivial, by linarith⟩, hEq⟩
      rcases hp0_W.1 with hout | hbelt
      · exact hout (Or.inl hp2_Btube)
      · have h2 := he_symm (e_big p₂) (hVbelt_subR hbelt.2)
        rw [e_big.left_inv hbelt.1] at h2
        have hv_eq := congrArg (fun q : SphereS2 × ClosedD2 => ‖q.2.1‖) (hb_inj (h2.symm.trans hEq.symm))
        have hu1 : ‖(WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)] : Euc 2)‖ = 1 := by
          have hsq : ‖(WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)] : Euc 2)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)] : Euc 2)]
        have hY_gt : 1 / 2 < ‖(WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3)‖ := by
          have hsq : ‖(WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3)‖ ^ 2 =
              e_big p₂ 0 ^ 2 + e_big p₂ 1 ^ 2 + e_big p₂ 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
          nlinarith [norm_nonneg (WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3), hbelt.2.1.1]
        dsimp only at hv_eq
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one] at hv_eq
        nlinarith
    refine ⟨hp2_not_Cb, ?_⟩
    rcases hp0_W.1 with hout | hbelt
    · left
      refine ⟨by rw [hatt_a'_fr θ v]; exact hF3_eq_id_out p₂ hout, fun x hx_ann hx99 hx3 hEq => ?_⟩
      have hx_domR : x ∈ beltAnnDomOf R_big := ⟨hx_ann.1, by nlinarith [hx_ann.2.1], hx_ann.2.2⟩
      rw [← he_symm_ext x hx_domR] at hEq
      by_cases hx34 : (3 / 4 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
      · exact hout (Or.inr ⟨x, ⟨hx34, hx99, hx3⟩, hEq.symm⟩)
      · push Not at hx34
        apply hout; left; rw [hEq, he_symm x hx_domR]
        refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
        change ‖(2 * cT_b2' * ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖) •
          WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]‖ ≤ 2 * cT_b2'
        have hY_le : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ≤ 3 / 4 := by
          have hsq : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
          nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)]
        have hu1 : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ = 1 := by
          have hsq : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one]
        nlinarith
    · right
      refine ⟨e_big p₂, hbelt.2.1, hbelt.2.2, ?_, ?_⟩
      · rw [← he_symm_ext (e_big p₂) (hVbelt_subR hbelt.2), e_big.left_inv hbelt.1]
      · rw [hatt_a'_fr θ v]; change F_3 p₂ = _; dsimp only [F_3]; rw [if_pos hbelt]
        exact he_symm_ext _ ⟨hbelt.2.2.1, by nlinarith [hbelt.2.2.2.1], hbelt.2.2.2.2⟩
  · -- Exact transversality & algebraic intersection additivity/subtraction for every `i : Fin m`!
    intro i
    obtain ⟨_, hpers⟩ := hρtr_spec v_sh hvsh_lt_tr cT_b2' hcT_pos hvsh_ball
    obtain ⟨hfin_g, hsouth_g, htr_g, halg_g⟩ := hpers i
    have hK12_disj_Ti : Disjoint K_12 (Set.range (T i).core) :=
      Set.disjoint_union_left.mpr
        ⟨hK1_Zex.mono_right (Set.subset_union_of_subset_left (Set.subset_iUnion (fun j => Set.range (T j).core) i) _),
         hK2_disj_ZT.mono_right (Set.subset_iUnion (fun j => Set.range (T j).core) i)⟩
    have horig_loc : ∀ x θ : SphereS2, (T i).core x = att_a.core θ →
        (∃ V_θ : Set SphereS2, IsOpen V_θ ∧ θ ∈ V_θ ∧ ∀ θ' ∈ V_θ, att_a'.core θ' = att_a.core θ') ∧
        ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), θ.1 ≠ sphereLocalParam4D θ_min (h_cap u) := fun x θ hEq => by
      have ha_notK12 : att_a.core θ ∉ K_12 := fun h => Set.disjoint_left.mp hK12_disj_Ti h ⟨x, hEq⟩
      have ha_notK3 : att_a.core θ ∉ K_3_M := fun h => by
        rcases h with hbt | ⟨y, hy3, hyEq⟩
        · exact Set.disjoint_left.mp hdisj_ab ⟨θ, rfl⟩ (by rcases hbt with ⟨q, _, rfl⟩; exact ⟨q, rfl⟩)
        · exact Set.disjoint_left.mp hdisj_ab ⟨θ, rfl⟩ (hyEq ▸ he_in_b2 y (hK3hi_subR hy3))
      let V_M : Set M := K_12ᶜ ∩ O_out
      have hVM_op : IsOpen V_M := hK12_cpt.isClosed.isOpen_compl.inter hOout_open
      let V_θ : Set SphereS2 := att_a.core ⁻¹' V_M
      refine ⟨⟨V_θ, hVM_op.preimage att_a.core.continuous, ⟨ha_notK12, ha_notK3⟩, fun θ' hθ' => ?_⟩,
        fun u hu hθu => ?_⟩
      · rw [hatt_a'_core]
        change F_3 (Ψ_12.toGlobal.homeo 1 (att_a.core θ')) = att_a.core θ'
        rw [hΨ12_fix 1 (att_a.core θ') hθ'.1, hF3_eq_id_out (att_a.core θ') hθ'.2]
      · have hθ_sub : θ = ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min _⟩ := Subtype.ext hθu
        have h1 : att_a'.core θ = att_a.core θ := by
          rw [hatt_a'_core]; change F_3 (Ψ_12.toGlobal.homeo 1 (att_a.core θ)) = att_a.core θ
          rw [hΨ12_fix 1 (att_a.core θ) ha_notK12, hF3_eq_id_out (att_a.core θ) ha_notK3]
        rw [hθ_sub, hcap_eq_g u hu] at h1
        exact Set.disjoint_left.mp hdisj_ab ⟨θ, rfl⟩ (h1 ▸ ⟨_, rfl⟩)
    have hpart : ∀ x θ : SphereS2, (T i).core x = att_a'.core θ →
        ((T i).core x = att_a.core θ ∧ ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), θ.1 ≠ sphereLocalParam4D θ_min (h_cap u)) ∨
        (∃ u ∈ Metric.ball (0 : Euc 2) (3 / 256), θ.1 = sphereLocalParam4D θ_min (h_cap u)) := fun x θ hEq => by
      rw [hatt_a'_core] at hEq
      rcases (hcore_good θ).2.2 with ⟨_, hF_p2⟩ | ⟨x_e, hx_ann, hx99, hx3, hp2_eq, hy_ann, hF_y, hcap_or_pos⟩
      · rw [hF_p2] at hEq
        have hp2_notK12 : Ψ_12.toGlobal.homeo 1 (att_a.core θ) ∉ K_12 := fun h =>
          Set.disjoint_left.mp hK12_disj_Ti h ⟨x, hEq⟩
        have hfix := hΨ12_fix 1 (Ψ_12.toGlobal.homeo 1 (att_a.core θ)) hp2_notK12
        have ha_eq : att_a.core θ = Ψ_12.toGlobal.homeo 1 (att_a.core θ) := (Ψ_12.toGlobal.homeo 1).injective hfix.symm
        have horig : (T i).core x = att_a.core θ := hEq.trans ha_eq.symm
        exact Or.inl ⟨horig, (horig_loc x θ horig).2⟩
      · rcases hcap_or_pos with ⟨u, hu, hθu, _⟩ | ⟨hy32, hy99, hy3, hy2_pos⟩
        · exact Or.inr ⟨u, hu, hθu⟩
        · exfalso
          set y := Φ_3.toAmbient.homeo 1 x_e
          have hy_domR : y ∈ beltAnnDomOf R_big := ⟨hy_ann.1, by nlinarith [hy_ann.2.1], hy_ann.2.2⟩
          rw [hF_y, he_symm y hy_domR] at hEq
          let Y : Euc 3 := WithLp.toLp 2 ![y 0, y 1, y 2]
          have hY_sq : ‖Y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Y, Real.norm_eq_abs, sq_abs]; ring
          have hY_pos : 0 < ‖Y‖ := by nlinarith [norm_nonneg Y, hy32]
          have hY_lt2 : ‖Y‖ < 2 := by nlinarith [norm_nonneg Y, hy99]
          let v : Euc 2 := (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)]
          have hu1 : ‖(WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)‖ = 1 := by
            have hsq : ‖(WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)]
          have hv_norm : ‖v‖ = 2 * cT_b2' * ‖Y‖ := by
            dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu1, mul_one]
          have hv_lt_tr : ‖v‖ < ρ_tr := by rw [hv_norm]; linarith [min_le_right (1 / 4 : ℝ) (ρ_tr / 4)]
          have hv_lt1 : ‖v‖ < 1 := by rw [hv_norm]; linarith [min_le_left (1 / 4 : ℝ) (ρ_tr / 4)]
          let r_v : ℝ := (1 - ‖v‖) / 2
          have hrv_pos : 0 < r_v := by dsimp only [r_v]; linarith
          obtain ⟨_, hpers_v⟩ := hρtr_spec v hv_lt_tr r_v hrv_pos (by dsimp only [r_v]; linarith)
          obtain ⟨_, hsouth_v, _, _⟩ := hpers_v i
          let w : SphereS2 := ⟨‖Y‖⁻¹ • Y, by
            change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hY_pos, inv_mul_cancel₀ hY_pos.ne']⟩
          have hhit : (T i).core x = (att_b2.shiftFrame v r_v hrv_pos (by dsimp only [r_v]; linarith)).core w := by
            rw [hEq]; change att_b2.framing (w, ⟨v, _⟩) = att_b2.framing (w, ⟨v + r_v • 0, _⟩)
            congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
          have hlt := hsouth_v x w hhit
          have hw2_pos : 0 < w.1 2 := by change 0 < ‖Y‖⁻¹ * y 2; exact mul_pos (inv_pos.mpr hY_pos) hy2_pos
          linarith
    obtain ⟨hfin', htr', halg'⟩ :=
      annularSphereAlgInter_single_slide_cap_4d orient (T i) att_a g_shift att_a' hg_inj pos θ_min h_cap
        (hhcap_cd.mono (Metric.ball_subset_ball (by norm_num))) hhcap_bij hhcap_det0 hcap_eq_g
        (hT_fin_a i) (hT_tr_a i) hfin_g htr_g hsouth_g horig_loc hpart
    exact ⟨hfin', htr', by rw [halg', halg_g]⟩

/-- Helper: `m₁ ∈ U_top H k` forces `(H.hi.collarHiHomeo.symm (m₁, 0)).1` to lie in `H.hi.H3 k ∪ H.hi.botEmb '' range (H.hiTube k)`. -/
lemma collarZero_mem_of_mem_U_top {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (k : κ) {m₁ : M₁} (hm₁ : m₁ ∈ U_top H k) :
    (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k ∨
    (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.botEmb '' Set.range (H.hiTube k) := by
  rcases hm₁ with ⟨p, _, rfl⟩
  by_cases hp1 : ‖p.1.1‖ ≤ 1
  · left
    rw [topSliceUpperHalf_le_one H k p hp1]
    set qB := (modelH3ToDiskCap (H.hi_r₀_pos k)).symm (⟨p.1.1, mem_closedBall_zero_iff.mpr hp1⟩,
      ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩)
    have hqB_belt : qB.1 ∈ ModelBelt3 :=
      (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos k) qB).mpr (by
        rw [Equiv.apply_symm_apply]; exact p.2.2)
    have hcol := H.hiBelt3_collar k ⟨qB.1, hqB_belt⟩
    change (H.hi.collarHiHomeo.symm (H.hiBelt3 k ⟨qB.1, hqB_belt⟩, 0)).1 ∈ H.hi.H3 k
    rw [hcol]; exact ((H.hi.h3Chart k).symm ⟨qB.1, hqB_belt.1⟩).2
  · push Not at hp1
    right
    rw [topSliceUpperHalf_ge_one H k p hp1.le, H.hiFlow_collar]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩

/-- **Theorem C (`exists_single_annular_handle_slide_upperHalf_5d`)**:
Performs a single genuine, zero-quotient, in-place 5D annular 3-handle slide of `a` over `b` with sign `pos : Bool`
inside an open path-connected block region `U_blk ⊆ M_mid` (containing `S_blk := insert a (insert b K_other)` and
disjoint from all other `H.hiTube k`), updating `H` in place to `H'` and `att a` to `att_a'` while:
- keeping `botEmb` 100% IDENTICAL,
- keeping every handle `k ∉ S_blk` (`hiTube`, `H3`, `h3Chart`) 100% IDENTICAL,
- keeping `collarHiHomeo.symm (m₁, s)` 100% IDENTICAL for all `s ≥ s₀` AND for all `m₁` outside `U_blk` / `H.hi.H3 k` (`k ∈ S_blk`),
- preserving `att k` 100% IDENTICAL for all `k ∈ insert b K_other` (with updated tube scale `cT' k`),
- achieving exact transversality and exact algebraic intersection additivity/subtraction:
  `I(T i, att_a') = I(T i, att_a) + (±1) · I(T i, att_b)` for every `i : Fin m`! -/
set_option maxHeartbeats 1600000 in
lemma beltChartUpperHalfPeeled_mem_H3_of_le_one
    {W_hi M_mid M₁ κ : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {b : κ} (hb : b ∉ S_active)
    (x : Metric.ball (0 : Euc 3) 2) (hx : ‖x.1‖ ≤ 1) (u : unitSphere 2) :
    (beltChartUpperHalfPeeled H S_active hb (x, u)).1 ∈ H.hi.H3 b := by
  dsimp only [beltChartUpperHalfPeeled]
  rw [topSliceUpperHalf_le_one H b _ hx]
  unfold hiBelt3DiskCap; dsimp only
  rw [H.hiBelt3_collar b]
  exact ((H.hi.h3Chart b).symm _).2

theorem exists_single_annular_handle_slide_upperHalf_5d
    {W_hi M_mid M₁ κ : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (orient : SmoothOrientation4D M_mid)
    (a b : κ) (hab : a ≠ b) (pos : Bool)
    (K_other : Finset κ) (ha_other : a ∉ K_other) (hb_other : b ∉ K_other)
    {U_blk : Set M_mid} (hU_open : IsOpen U_blk) (hU_path : IsPathConnected U_blk)
    (hU_contains : ∀ k ∈ insert a (insert b K_other), Set.range (H.hiTube k) ⊆ U_blk)
    (hU_disj : ∀ k : κ, k ∉ insert a (insert b K_other) → Disjoint U_blk (Set.range (H.hiTube k)))
    (att : ∀ k ∈ insert a (insert b K_other), AnnularCInfFramedSphere M_mid ∅)
    (cT : κ → ℝ)
    (hcT_pos : ∀ k ∈ insert a (insert b K_other), 0 < cT k)
    (hcT_le : ∀ k ∈ insert a (insert b K_other), 2 * cT k ≤ 1)
    (hatt_inj : ∀ k (hk : k ∈ insert a (insert b K_other)), Function.Injective (att k hk).framing)
    (hatt_reg : ∀ k (hk : k ∈ insert a (insert b K_other)), (att k hk).IsRegular)
    (hatt_tube : ∀ k (hk : k ∈ insert a (insert b K_other)) (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube k (θ, w) = (att k hk).framing (θ, ⟨cT k • w.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos k hk)]
        nlinarith [mem_closedBall_zero_iff.mp w.2, hcT_le k hk])⟩))
    {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M_mid ∅)
    (hT_fin_a : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 = (att a (Finset.mem_insert_self _ _)).core p.2}.Finite)
    (hT_tr_a : ∀ (i : Fin m) (x y : SphereS2), (T i).core x = (att a (Finset.mem_insert_self _ _)).core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
        (annularLocalCoreMap4D (att a (Finset.mem_insert_self _ _)) y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hT_fin_b : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 =
      (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).core p.2}.Finite)
    (hT_tr_b : ∀ (i : Fin m) (x y : SphereS2), (T i).core x =
      (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
        (annularLocalCoreMap4D (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    {s₀ : ℝ} (hs₀_lo : (1 / 2 : ℝ) ≤ s₀) (hs₀_hi : s₀ < 1) :
    ∃ (H' : RegularUpper3Half5D W_hi M_mid M₁ κ)
      (att_a' : AnnularCInfFramedSphere M_mid ∅)
      (cT' : κ → ℝ)
      (hcT' : ∀ k ∈ insert a (insert b K_other), 0 < cT' k ∧ 2 * cT' k ≤ 1),
      H'.hi.botEmb = H.hi.botEmb ∧
      (∀ k : κ, k ∉ insert a (insert b K_other) →
        H'.hiTube k = H.hiTube k ∧ H'.hi.H3 k = H.hi.H3 k ∧
        ∀ q : ModelH3, ((H'.hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1) ∧
      (∀ (m₁ : M₁) (s : unitInterval), s₀ ≤ s.1 →
        (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ (m₁ : M₁),
        (∀ k ∈ insert a (insert b K_other), (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H.hi.H3 k) →
        (∀ m ∈ U_blk, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁, 0)).1) →
        (∀ s : unitInterval, (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
        (∀ k ∈ insert a (insert b K_other), (H'.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H'.hi.H3 k)) ∧
      Function.Injective att_a'.framing ∧ att_a'.IsRegular ∧
      (∀ k ∈ insert a (insert b K_other), Set.range (H'.hiTube k) ⊆ U_blk) ∧
      (∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube a (θ, w) = att_a'.framing (θ, ⟨cT' a • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT' a (Finset.mem_insert_self _ _)).1]
          nlinarith [mem_closedBall_zero_iff.mp w.2, (hcT' a (Finset.mem_insert_self _ _)).2])⟩)) ∧
      (∀ k (hk : k ∈ insert b K_other) (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube k (θ, w) = (att k (Finset.mem_insert_of_mem hk)).framing (θ, ⟨cT' k • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT' k (Finset.mem_insert_of_mem hk)).1]
          nlinarith [mem_closedBall_zero_iff.mp w.2, (hcT' k (Finset.mem_insert_of_mem hk)).2])⟩)) ∧
      (∀ i : Fin m,
        ∃ hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite,
          (∀ x y : SphereS2, (T i).core x = att_a'.core y →
            manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_a' y)
              (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
          annularSphereAlgInter orient (T i) att_a' hfin' =
            annularSphereAlgInter orient (T i) (att a (Finset.mem_insert_self _ _)) (hT_fin_a i) +
              (if pos then (1 : ℤ) else -1) *
                annularSphereAlgInter orient (T i)
                  (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) (hT_fin_b i)) := by
  classical
  let S_blk : Finset κ := insert a (insert b K_other)
  have ha_S : a ∈ S_blk := Finset.mem_insert_self _ _
  have hb_S : b ∈ S_blk := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  let att_a := att a ha_S
  let att_b := att b hb_S
  -- Step 1: Polar-concentrate `att_b` via `φ_b`, shift to `att_b2` (`range = range (H.hiTube b)`), and reparam `H → H_1`!
  let F_b : Set SphereS2 := ⋃ i : Fin m, Prod.snd '' {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b.core p.2}
  have hFb_fin : F_b.Finite := Set.finite_iUnion fun i => (hT_fin_b i).image Prod.snd
  obtain ⟨θ₀, hθ₀⟩ := exists_sphereS2_not_mem_finite hFb_fin
  obtain ⟨φ_b, _, hφb_south⟩ := exists_orientPreservingS2_push_finite_south hFb_fin hθ₀
  let att_b1 := att_b.reparamS2 φ_b
  have hb1_inj : Function.Injective att_b1.framing := (hatt_inj b hb_S).reparamS2_framing_inj φ_b
  have hb1_reg : att_b1.IsRegular := (hatt_reg b hb_S).reparamS2_isRegular φ_b
  let att_b2 := att_b1.shiftFrame 0 (2 * cT b) (by linarith [hcT_pos b hb_S]) (by simp; exact hcT_le b hb_S)
  have hb2_inj : Function.Injective att_b2.framing := fun p₁ p₂ hEq => by
    have h1 := hb1_inj hEq
    have hθ : p₁.1 = p₂.1 := congrArg Prod.fst h1
    have hv : (2 * cT b) • p₁.2.1 = (2 * cT b) • p₂.2.1 := by
      have := congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h1; simpa using this
    exact Prod.ext hθ (Subtype.ext (smul_right_injective (Euc 2) (by linarith [hcT_pos b hb_S]) hv))
  have hb2_reg : att_b2.IsRegular :=
    hb1_reg.shiftFrame_zero_isRegular (2 * cT b) (by linarith [hcT_pos b hb_S]) (by simp; exact hcT_le b hb_S)
  have hb2_core : att_b2.core = att_b1.core := att_b1.shiftFrame_zero_core _ _ _
  have hb2_range : Set.range att_b2.framing = Set.range (H.hiTube b) := by
    ext p; constructor
    · rintro ⟨⟨θ, v⟩, rfl⟩
      refine ⟨(φ_b.toHomeo θ, ⟨(2 : ℝ) • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        nlinarith [mem_closedBall_zero_iff.mp v.2]⟩), ?_⟩
      rw [hatt_tube b hb_S]
      change att_b.framing (φ_b.toHomeo θ, ⟨cT b • ((2 : ℝ) • v.1), _⟩) =
        att_b.framing (φ_b.toHomeo θ, ⟨0 + (2 * cT b) • v.1, _⟩)
      congr 1; exact Prod.ext rfl (Subtype.ext (by rw [zero_add, smul_smul]; congr 1; ring))
    · rintro ⟨⟨θ, w⟩, rfl⟩
      rw [hatt_tube b hb_S]
      refine ⟨(φ_b.toHomeo.symm θ, ⟨(1 / 2 : ℝ) • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        nlinarith [mem_closedBall_zero_iff.mp w.2]⟩), ?_⟩
      change att_b.framing (φ_b.toHomeo (φ_b.toHomeo.symm θ), ⟨0 + (2 * cT b) • ((1 / 2 : ℝ) • w.1), _⟩) = _
      congr 1; apply Prod.ext (φ_b.toHomeo.apply_symm_apply θ); apply Subtype.ext
      rw [zero_add, smul_smul]; congr 1; ring
  have hT_b2_props : ∀ i : Fin m,
      ∃ hfin2 : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2}.Finite,
        (∀ x y : SphereS2, (T i).core x = att_b2.core y →
          manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_b2 y)
            (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
        (∀ x y : SphereS2, (T i).core x = att_b2.core y → y.1 2 < -(7 / 8 : ℝ)) ∧
        annularSphereAlgInter orient (T i) att_b2 hfin2 = annularSphereAlgInter orient (T i) att_b (hT_fin_b i) := fun i => by
    obtain ⟨hfin1, halg1⟩ := annularSphereAlgInter_reparamS2_right orient (T i) att_b φ_b (hT_fin_b i)
    have hfin2 : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2}.Finite := by rwa [hb2_core]
    refine ⟨hfin2, fun x y hxy => ?_, fun x y hxy => ?_, ?_⟩
    · rw [att_b1.shiftFrame_zero_localCoreMap _ _ _ y]
      have hxy1 : (T i).core x = att_b.core (φ_b.toHomeo y) := by rw [hb2_core] at hxy; exact hxy
      have h1 := manifoldTransverseSign4D_reparamS2_right orient (annularLocalCoreMap4D (T i) x) att_b φ_b
        (sphereLocalCoord4D x) y (by rw [annularLocalCoreMap4D_apply_coord]; exact hxy1)
      rw [h1]; exact hT_tr_b i x (φ_b.toHomeo y) hxy1
    · rw [hb2_core] at hxy
      exact hφb_south y (mem_iUnion.mpr ⟨i, (x, φ_b.toHomeo y), hxy, rfl⟩)
    · rw [← halg1]; unfold annularSphereAlgInter
      have hset : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2} =
          {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b1.core p.2} := by rw [hb2_core]
      let eSet : ↥{p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2} ≃
          ↥{p : SphereS2 × SphereS2 | (T i).core p.1 = att_b1.core p.2} := Equiv.setCongr hset
      letI : Fintype ↥{p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2} := hfin2.fintype
      letI : Fintype ↥{p : SphereS2 × SphereS2 | (T i).core p.1 = att_b1.core p.2} := hfin1.fintype
      rw [← Equiv.sum_comp eSet.symm]
      exact Finset.sum_congr rfl fun p _ => by
        dsimp only [eSet, Equiv.setCongr_symm, Equiv.setCongr_apply]
        rw [att_b1.shiftFrame_zero_localCoreMap]
  let φ_fn : κ → (unitSphere 3 ≃ₜ unitSphere 3) := fun k => if k = b then φ_b.toHomeo else Homeomorph.refl _
  let H_1 : RegularUpper3Half5D W_hi M_mid M₁ κ := reparamUpperHalf_5d H φ_fn
  -- Step 2: Run 4D geometric engine `exists_single_slide_mid_map_4d`!
  -- Avoid dependent binder inside biUnion using `dite`:
  let coreOf : κ → Set M_mid := fun k => if hk : k ∈ S_blk then Set.range (att k hk).core else ∅
  let Z_oth : Set M_mid := ⋃ k ∈ K_other, coreOf k
  have hZoth_cl : IsClosed Z_oth := isClosed_biUnion_finset fun k _ => by
    dsimp only [coreOf]; split_ifs; exact (isCompact_range (att k _).core.continuous).isClosed; exact isClosed_empty
  have hZoth_tr : IsSmooth2DTrace Z_oth := by
    have hind : ∀ s : Finset κ, IsSmooth2DTrace (⋃ k ∈ s, coreOf k) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using isSmooth2DTrace_empty (M := M_mid)
      | insert k s _ ih =>
        rw [Finset.set_biUnion_insert]
        refine IsSmooth2DTrace.union ?_ ih
        dsimp only [coreOf]; split_ifs
        · exact isSmooth2DTrace_annularCore (att k _)
        · exact isSmooth2DTrace_empty
    exact hind K_other
  have hcore_sub_tube : ∀ k (hk : k ∈ S_blk), Set.range (att k hk).core ⊆ Set.range (H.hiTube k) := fun k hk => by
    rintro _ ⟨θ, rfl⟩
    refine ⟨(θ, 0), ?_⟩; rw [hatt_tube k hk]; congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
  have hdisj_ab : Disjoint (Set.range att_a.core) (Set.range att_b2.framing) := by
    rw [hb2_range]; exact (H.disjoint_hiTube hab).mono_left (hcore_sub_tube a ha_S)
  have hZoth_disj_a : Disjoint (Set.range att_a.core) Z_oth := by
    rw [Set.disjoint_left]; rintro p hp hZ
    rcases mem_iUnion₂.mp hZ with ⟨k, hk, hpk⟩
    have hka : a ≠ k := fun h => ha_other (h ▸ hk)
    dsimp only [coreOf] at hpk; rw [dite_eq_left (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))] at hpk
    exact Set.disjoint_left.mp (H.disjoint_hiTube hka) (hcore_sub_tube a ha_S hp) (hcore_sub_tube k _ hpk)
  have hZoth_disj_b : Disjoint (Set.range att_b2.framing) Z_oth := by
    rw [hb2_range, Set.disjoint_left]; rintro p hp hZ
    rcases mem_iUnion₂.mp hZ with ⟨k, hk, hpk⟩
    have hkb : b ≠ k := fun h => hb_other (h ▸ hk)
    dsimp only [coreOf] at hpk; rw [dite_eq_left (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))] at hpk
    exact Set.disjoint_left.mp (H.disjoint_hiTube hkb) hp (hcore_sub_tube k _ hpk)
  obtain ⟨Ψ_12, K_12, cT_b2', Φ_3, ρ_a, att_a'_raw,
    hK12_cpt, hK12_U, hK12_Zoth, hcT'_pos, hcT'4, hK12_disj_btube, hΨ12_fix, h3_out,
    hρa_pos, h2ρa_le1, hatt_a'_inj_raw, hatt_a'_reg_raw, hatt_a'_U, hatt_a'_Zoth, hatt_a'_btube,
    hbridge, halg_raw⟩ :=
    exists_single_slide_mid_map_4d orient att_a att_b2 (hatt_inj a ha_S) (hatt_reg a ha_S) hb2_inj hb2_reg
      hdisj_ab hU_open hU_path ((hcore_sub_tube a ha_S).trans (hU_contains a ha_S))
      (hb2_range ▸ hU_contains b hb_S) hZoth_cl hZoth_tr hZoth_disj_a hZoth_disj_b T
      hT_fin_a hT_tr_a (fun i => (hT_b2_props i).choose) (fun i => (hT_b2_props i).choose_spec.1)
      (fun i => (hT_b2_props i).choose_spec.2.1) pos
  -- Step 3: Shrink `insert b K_other` on `H_1` so `b` has scale `cT_b2'` and `K_other` avoids `K_12 ∪ range att_a'_raw.framing`!
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  haveI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_avoid : Set M_mid := K_12 ∪ Set.range att_a'_raw.framing
  have hKavoid_cpt : IsCompact K_avoid := hK12_cpt.union (isCompact_range att_a'_raw.framing.continuous)
  have hρk_ex : ∀ k : κ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      (∀ hk : k ∈ K_other, Disjoint K_avoid
        ((att k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))).framing ''
          (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * r * cT k}))) := fun k => by
    by_cases hk : k ∈ K_other
    · have hkS : k ∈ S_blk := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)
      have hdisj_core : Disjoint K_avoid (Set.range (att k hkS).core) :=
        Set.disjoint_union_left.mpr
          ⟨hK12_Zoth.mono_right (fun p hp => mem_iUnion₂.mpr ⟨k, hk, by dsimp only [coreOf]; rw [dite_eq_left hkS]; exact hp⟩),
           hatt_a'_Zoth.mono_right (fun p hp => mem_iUnion₂.mpr ⟨k, hk, by dsimp only [coreOf]; rw [dite_eq_left hkS]; exact hp⟩)⟩
      let O : Set (SphereS2 × ClosedD2) := (att k hkS).framing ⁻¹' K_avoidᶜ
      have hO_op : IsOpen O := hKavoid_cpt.isClosed.isOpen_compl.preimage (att k hkS).framing.continuous
      have hcov : ∀ θ : SphereS2, ∃ r > 0, Metric.ball θ r ×ˢ Metric.ball (0 : ClosedD2) r ⊆ O := fun θ => by
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO_op (θ, 0) (fun h => Set.disjoint_left.mp hdisj_core h ⟨θ, rfl⟩)
        exact ⟨r, hr, fun p hp => hsub (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hp.1, Metric.mem_ball.mp hp.2⟩)⟩
      obtain ⟨S_fin, hS_cov⟩ := isCompact_univ.elim_finite_subcover
        (fun θ : SphereS2 => Metric.ball θ (Classical.choose (hcov θ))) (fun _ => Metric.isOpen_ball)
        (fun θ _ => mem_iUnion.mpr ⟨θ, Metric.mem_ball_self (Classical.choose_spec (hcov θ)).1⟩)
      let r_rad : ℝ := if hne : S_fin.Nonempty then (S_fin.inf' hne fun θ => Classical.choose (hcov θ)) / 2 else 1 / 2
      have hrr_pos : 0 < r_rad := by
        dsimp only [r_rad]; split_ifs with hne
        · exact half_pos ((Finset.lt_inf'_iff hne).mpr fun θ _ => (Classical.choose_spec (hcov θ)).1)
        · norm_num
      let r : ℝ := min (1 / 2) (r_rad / (2 * cT k))
      have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hrr_pos (by linarith [hcT_pos k hkS]))
      refine ⟨r, hr_pos, min_le_left _ _, fun _ => ?_⟩
      rw [Set.disjoint_left]; rintro _ hKA ⟨⟨θ, v⟩, ⟨_, hv⟩, rfl⟩
      rcases mem_iUnion₂.mp (hS_cov (Set.mem_univ θ)) with ⟨θ₀, hθ₀S, hθ_b⟩
      have hv_le_rr : ‖v.1‖ ≤ r_rad := by
        have hr_le : r ≤ r_rad / (2 * cT k) := min_le_right _ _
        have hmul : 2 * r * cT k ≤ r_rad := by
          have := mul_le_mul_of_nonneg_right hr_le (show 0 ≤ 2 * cT k by linarith [hcT_pos k hkS])
          rw [div_mul_cancel₀ _ (by linarith [hcT_pos k hkS])] at this; linarith
        linarith
      have hv_b : v ∈ Metric.ball (0 : ClosedD2) (Classical.choose (hcov θ₀)) := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
        have hle : r_rad ≤ Classical.choose (hcov θ₀) / 2 := by
          dsimp only [r_rad]; rw [dite_eq_left ⟨θ₀, hθ₀S⟩]
          exact div_le_div_of_nonneg_right (Finset.inf'_le _ hθ₀S) (by norm_num)
        linarith [(Classical.choose_spec (hcov θ₀)).1]
      exact (Classical.choose_spec (hcov θ₀)).2 ⟨hθ_b, hv_b⟩ hKA
    · exact ⟨1 / 2, by norm_num, le_rfl, fun h => False.elim (hk h)⟩
  let S_shr2 : Set κ := insert b (K_other : Set κ)
  let ρ_2 : κ → ℝ := fun k => if k = b then 2 * cT_b2' else Classical.choose (hρk_ex k)
  have hρ2_pos : ∀ k, 0 < ρ_2 k := fun k => by
    dsimp only [ρ_2]; split_ifs; linarith; exact (Classical.choose_spec (hρk_ex k)).1
  have hρ2_le : ∀ k, ρ_2 k ≤ 1 / 2 := fun k => by
    dsimp only [ρ_2]; split_ifs; linarith; exact (Classical.choose_spec (hρk_ex k)).2.1
  let H_2 : RegularUpper3Half5D W_hi M_mid M₁ κ := shrinkUpperHalf_5d H_1 S_shr2 ρ_2 hρ2_pos hρ2_le
  -- Step 4: Shrink `{a}` on `H_2` to `H_3` so `H_3.hiTube a` sits inside `att_a` radius `ρ_a`!
  let ρ_a_shr : ℝ := min (1 / 2) (ρ_a / (2 * cT a))
  have hρashr_pos : 0 < ρ_a_shr := lt_min (by norm_num) (div_pos hρa_pos (by linarith [hcT_pos a ha_S]))
  have hρashr_le : ρ_a_shr ≤ 1 / 2 := min_le_left _ _
  let H_3 : RegularUpper3Half5D W_hi M_mid M₁ κ :=
    shrinkUpperHalf_5d H_2 {a} (fun _ => ρ_a_shr) (fun _ => hρashr_pos) (fun _ => hρashr_le)
  let λ_a : ℝ := (2 * ρ_a_shr * cT a) / ρ_a
  have hλa_pos : 0 < λ_a := div_pos (by nlinarith [hρashr_pos, hcT_pos a ha_S]) hρa_pos
  have hλa_le1 : λ_a ≤ 1 := by
    dsimp only [λ_a]; rw [div_le_one hρa_pos]
    have h1 : ρ_a_shr ≤ ρ_a / (2 * cT a) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * cT a by linarith [hcT_pos a ha_S])
    rw [div_mul_cancel₀ _ (by linarith [hcT_pos a ha_S])] at h2; linarith
  let att_a' : AnnularCInfFramedSphere M_mid ∅ := att_a'_raw.shiftFrame 0 λ_a hλa_pos (by simp; exact hλa_le1)
  have hatt_a'_inj : Function.Injective att_a'.framing := fun p₁ p₂ hEq => by
    have h1 := hatt_a'_inj_raw hEq
    have hθ : p₁.1 = p₂.1 := congrArg Prod.fst h1
    have hv : λ_a • p₁.2.1 = λ_a • p₂.2.1 := by
      have := congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h1; simpa using this
    exact Prod.ext hθ (Subtype.ext (smul_right_injective (Euc 2) hλa_pos.ne' hv))
  have hatt_a'_reg : att_a'.IsRegular := hatt_a'_reg_raw.shiftFrame_zero_isRegular λ_a hλa_pos (by simp; exact hλa_le1)
  have hatt_a'_core : att_a'.core = att_a'_raw.core := att_a'_raw.shiftFrame_zero_core λ_a hλa_pos (by simp; exact hλa_le1)
  -- Exact tube formulas on `H_3`:
  have hH3_tube_a : ∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H_3.hiTube a (θ, w) = att_a.framing (θ, ⟨(ρ_a_shr * cT a) • w.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hρashr_pos (hcT_pos a ha_S))]
        nlinarith [mem_closedBall_zero_iff.mp w.2, hρashr_le, hcT_le a ha_S])⟩) := fun θ w => by
    have ha_not2 : a ∉ S_shr2 := fun h => by rcases h with rfl | hK; exact hab rfl; exact ha_other hK
    rw [shrinkUpperHalf_5d_hiTube_mem H_2 {a} _ _ _ (Set.mem_singleton a),
        shrinkUpperHalf_5d_hiTube_not_mem H_1 S_shr2 _ _ _ ha_not2]
    change H.hiTube a (φ_fn a θ, _) = _
    have hφa : φ_fn a = Homeomorph.refl _ := if_neg hab
    rw [hφa]; dsimp only [Homeomorph.refl_apply]; rw [hatt_tube a ha_S]
    congr 1; exact Prod.ext rfl (Subtype.ext (by rw [smul_smul]; congr 1; ring))
  have hH3_tube_b : ∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H_3.hiTube b (θ, w) = att_b2.framing (θ, ⟨cT_b2' • w.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT'_pos]
        nlinarith [mem_closedBall_zero_iff.mp w.2, hcT'4])⟩) := fun θ w => by
    rw [shrinkUpperHalf_5d_hiTube_not_mem H_2 {a} _ _ _ hab.symm,
        shrinkUpperHalf_5d_hiTube_mem H_1 S_shr2 _ _ _ (Set.mem_insert b _)]
    change H.hiTube b (φ_fn b θ, _) = _
    have hφb : φ_fn b = φ_b.toHomeo := if_pos rfl
    have hρb : ρ_2 b = 2 * cT_b2' := if_pos rfl
    rw [hφb, hatt_tube b hb_S]
    change att_b.framing (φ_b.toHomeo θ, ⟨cT b • (ρ_2 b • w.1), _⟩) =
      att_b.framing (φ_b.toHomeo θ, ⟨0 + (2 * cT b) • (cT_b2' • w.1), _⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (by rw [hρb, zero_add, smul_smul, smul_smul]; congr 1; ring))
  have hH3_tube_other : ∀ k (hk : k ∈ K_other) (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H_3.hiTube k (θ, w) = (att k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))).framing
        (θ, ⟨(ρ_2 k * cT k) • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (hρ2_pos k) (hcT_pos k _))]
          nlinarith [mem_closedBall_zero_iff.mp w.2, hρ2_le k, hcT_le k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))])⟩) :=
    fun k hk θ w => by
      have hka : k ≠ a := fun h => ha_other (h ▸ hk)
      have hkb : k ≠ b := fun h => hb_other (h ▸ hk)
      rw [shrinkUpperHalf_5d_hiTube_not_mem H_2 {a} _ _ _ hka,
          shrinkUpperHalf_5d_hiTube_mem H_1 S_shr2 _ _ _ (Set.mem_insert_of_mem b hk)]
      change H.hiTube k (φ_fn k θ, _) = _
      have hφk : φ_fn k = Homeomorph.refl _ := if_neg hkb
      rw [hφk]; dsimp only [Homeomorph.refl_apply]; rw [hatt_tube k _]
      congr 1; exact Prod.ext rfl (Subtype.ext (by rw [smul_smul]; congr 1; ring))
  have hH3_tube_inact : ∀ k : κ, k ∉ S_blk → H_3.hiTube k = H.hiTube k := fun k hk => by
    have hka : k ≠ a := fun h => hk (h ▸ ha_S)
    have hkb : k ≠ b := fun h => hk (h ▸ hb_S)
    have hk_not2 : k ∉ S_shr2 := fun h => by
      rcases h with rfl | hK; exact hkb rfl; exact hk (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hK))
    funext q
    rw [shrinkUpperHalf_5d_hiTube_not_mem H_2 {a} _ _ _ hka,
        shrinkUpperHalf_5d_hiTube_not_mem H_1 S_shr2 _ _ _ hk_not2]
    change H.hiTube k (φ_fn k q.1, q.2) = H.hiTube k q
    have hφk : φ_fn k = Homeomorph.refl _ := if_neg hkb
    rw [hφk]; rfl
  have hH3_C_sub_tube : ∀ k : κ, H_3.hi.C k ⊆ Set.range (H_3.hiTube k) := fun k p hp => by
    let q := (H_3.hi.attach3 k).symm ⟨p, hp⟩
    have hqEq : (H_3.hi.attach3 k q).1 = p := congrArg Subtype.val ((H_3.hi.attach3 k).apply_symm_apply ⟨p, hp⟩)
    rw [H_3.hiAtt_eq_hiTube k q] at hqEq; exact ⟨_, hqEq⟩
  -- Define `T_new` for `slideUpperHalf_5d`!
  let T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid := fun k q =>
    if k = a then att_a'.framing (q.1, ⟨(1 / 2 : ℝ) • q.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; nlinarith [mem_closedBall_zero_iff.mp q.2.2])⟩)
    else H_3.hiTube k q
  have hT_cont : ∀ k, Continuous (T_new k) := fun k => by
    dsimp only [T_new]; split_ifs
    · exact att_a'.framing.continuous.comp (continuous_fst.prodMk
        ((continuous_const.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _))
    · exact H_3.continuous_hiTube k
  have hT_inj : ∀ k, Function.Injective (T_new k) := fun k p₁ p₂ hEq => by
    dsimp only [T_new] at hEq; split_ifs at hEq
    · have h1 := hatt_a'_inj hEq
      have hv : (1 / 2 : ℝ) • p₁.2.1 = (1 / 2 : ℝ) • p₂.2.1 := congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h1
      exact Prod.ext (congrArg Prod.fst h1) (Subtype.ext (smul_right_injective (Euc 2) (by norm_num) hv))
    · exact H_3.injective_hiTube k hEq
  have hT_range_a_sub : Set.range (T_new a) ⊆ Set.range att_a'_raw.framing := by
    rintro _ ⟨q, rfl⟩; dsimp only [T_new]; rw [if_pos rfl]
    exact att_a'_raw.shiftFrame_range_subset 0 λ_a hλa_pos (by simp; exact hλa_le1) ⟨_, rfl⟩
  have hH3_tube_disj_avoid : ∀ k : κ, k ≠ a → Disjoint K_avoid (Set.range (H_3.hiTube k)) := fun k hka => by
    by_cases hkb : k = b
    · subst hkb
      have hsub : Set.range (H_3.hiTube k) ⊆ att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'}) := by
        rintro _ ⟨⟨θ, w⟩, rfl⟩; rw [hH3_tube_b]
        refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
        change ‖cT_b2' • w.1‖ ≤ 2 * cT_b2'
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT'_pos]; nlinarith [mem_closedBall_zero_iff.mp w.2]
      exact (Set.disjoint_union_left.mpr ⟨hK12_disj_btube, hatt_a'_btube.symm⟩).mono_right hsub
    · by_cases hkO : k ∈ K_other
      · have hsub : Set.range (H_3.hiTube k) ⊆
            (att k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hkO))).framing ''
              (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * ρ_2 k * cT k}) := by
          rintro _ ⟨⟨θ, w⟩, rfl⟩; rw [hH3_tube_other k hkO]
          refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
          change ‖(ρ_2 k * cT k) • w.1‖ ≤ 2 * ρ_2 k * cT k
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (hρ2_pos k) (hcT_pos k _))]
          nlinarith [mem_closedBall_zero_iff.mp w.2]
        have hρ_eq : ρ_2 k = Classical.choose (hρk_ex k) := if_neg hkb
        rw [hρ_eq] at hsub
        exact ((Classical.choose_spec (hρk_ex k)).2.2 hkO).mono_right hsub
      · have hk_notS : k ∉ S_blk := fun h => by
          rcases Finset.mem_insert.mp h with rfl | h1
          · exact hka rfl
          · rcases Finset.mem_insert.mp h1 with rfl | h2; exact hkb rfl; exact hkO h2
        rw [hH3_tube_inact k hk_notS]
        exact (hU_disj k hk_notS).mono_left (Set.union_subset hK12_U hatt_a'_U)
  have hT_disj : Pairwise (Disjoint on fun k => Set.range (T_new k)) := fun k₁ k₂ hne => by
    by_cases h1 : k₁ = a
    · subst h1
      have h2 : k₂ ≠ k₁ := hne.symm
      have hT2 : T_new k₂ = H_3.hiTube k₂ := by funext q; dsimp only [T_new]; rw [if_neg h2]
      rw [hT2]
      exact (hH3_tube_disj_avoid k₂ h2).mono_left (hT_range_a_sub.trans Set.subset_union_right)
    · by_cases h2 : k₂ = a
      · subst h2
        have hT1 : T_new k₁ = H_3.hiTube k₁ := by funext q; dsimp only [T_new]; rw [if_neg h1]
        rw [hT1]
        exact (hH3_tube_disj_avoid k₁ h1).symm.mono_right (hT_range_a_sub.trans Set.subset_union_right)
      · have hT1 : T_new k₁ = H_3.hiTube k₁ := by funext q; dsimp only [T_new]; rw [if_neg h1]
        have hT2 : T_new k₂ = H_3.hiTube k₂ := by funext q; dsimp only [T_new]; rw [if_neg h2]
        rw [hT1, hT2]; exact H_3.disjoint_hiTube hne
  have hT_lf : LocallyFinite (fun k => Set.range (T_new k)) := fun m => by
    obtain ⟨U, hU_nhds, hU_fin⟩ := H_3.locallyFinite_hiTube m
    refine ⟨U, hU_nhds, (hU_fin.insert a).subset fun k hk => ?_⟩
    by_cases hka : k = a
    · exact Set.mem_insert_iff.mpr (Or.inl hka)
    · refine Set.mem_insert_iff.mpr (Or.inr ?_)
      have hTk : T_new k = H_3.hiTube k := by funext q; dsimp only [T_new]; rw [if_neg hka]
      rwa [hTk] at hk
  have hT_inact : ∀ k, k ∉ ({a} : Set κ) → T_new k = H_3.hiTube k := fun k hk => by
    funext q; dsimp only [T_new]; rw [if_neg hk]
  -- Step 5: Lift `Ψ_12` & `Φ_3` to `UpperHalfPeeledSlice H_3 {a}` and compose `Ψ_tot = Ψ_12_sl.trans Ψ_3`!
  have hK12_disj_C3 : Disjoint K_12 (⋃ k ∈ ({a} : Set κ)ᶜ, H_3.hi.C k) := by
    rw [Set.disjoint_iUnion_right]; intro k; rw [Set.disjoint_iUnion_right]; intro hk
    exact (hH3_tube_disj_avoid k hk).mono Set.subset_union_left (hH3_C_sub_tube k)
  let Ψ_12_sl : GlobalIsotopy (UpperHalfPeeledSlice H_3 {a}) :=
    liftIsotopyToPeeledSlice H_3 {a} Ψ_12.toGlobal K_12 hK12_cpt hΨ12_fix hK12_disj_C3
  have hDisj_C3_b : ∀ k : κ, k ∉ ({a} : Set κ) → k ≠ b → Disjoint (Set.range att_b2.framing) (H_3.hi.C k) :=
    fun k hka hkb => by
      rw [hb2_range]
      have hsub : Set.range (H_3.hiTube k) ⊆ Set.range (H.hiTube k) := by
        by_cases hkO : k ∈ K_other
        · rintro _ ⟨⟨θ, w⟩, rfl⟩; rw [hH3_tube_other k hkO]
          refine ⟨(θ, ⟨ρ_2 k • w.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ2_pos k)]
            nlinarith [mem_closedBall_zero_iff.mp w.2, hρ2_le k]⟩), ?_⟩
          rw [hatt_tube k _]; congr 1; exact Prod.ext rfl (Subtype.ext (by rw [smul_smul]; congr 1; ring))
        · have hk_notS : k ∉ S_blk := fun h => by
            rcases Finset.mem_insert.mp h with rfl | h1
            · exact hka rfl
            · rcases Finset.mem_insert.mp h1 with rfl | h2; exact hkb rfl; exact hkO h2
          rw [hH3_tube_inact k hk_notS]
      exact (H.disjoint_hiTube hkb.symm).mono_right ((hH3_C_sub_tube k).trans hsub)
  let φ_belt : beltEucDom → UpperHalfPeeledSlice H_3 {a} :=
    (extendedBeltChartUpperHalfPeeled H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b) ∘
      beltEucToBallSphere
  have hφ_belt_emb : Topology.IsOpenEmbedding φ_belt :=
    (isOpenEmbedding_extendedBeltChartUpperHalfPeeled H_3 {a} hab.symm att_b2 hb2_inj hb2_reg
      hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b).comp isOpenEmbedding_beltEucToBallSphere
  let Ψ_3 : GlobalIsotopy (UpperHalfPeeledSlice H_3 {a}) :=
    extendIsotopyOfOpenEmbEuc4 isOpen_beltEucDom Subset.rfl φ_belt hφ_belt_emb Φ_3.toAmbient
  let Ψ_tot : GlobalIsotopy (UpperHalfPeeledSlice H_3 {a}) := Ψ_12_sl.trans Ψ_3
  have hΨtot_one : ∀ z : UpperHalfPeeledSlice H_3 {a},
      Ψ_tot.homeo 1 z = Ψ_3.homeo 1 (Ψ_12_sl.homeo 1 z) := fun z => by
    unfold Ψ_tot GlobalIsotopy.trans GlobalIsotopy.homeo; dsimp only
    rw [if_neg (by change ¬((1 : ℝ) ≤ 1 / 2); norm_num)]
    have h1 : (⟨2 * (1 : ℝ) - 1, by norm_num, by norm_num⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
    rw [h1]
  have hφ_belt_ann : ∀ (x : Euc4) (hx : x ∈ beltAnnDom),
      let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
      (φ_belt ⟨x, ⟨hx.2.1, hx.2.2⟩⟩).1 =
        H_3.hi.botEmb (att_b2.extMap (‖Y‖⁻¹ • Y, (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)])) :=
    fun x hx => by
      dsimp only [φ_belt, Function.comp_apply]
      have hhalf : (1 / 2 : ℝ) < ‖(beltEucToBallSphere ⟨x, ⟨hx.2.1, hx.2.2⟩⟩).1.1‖ := by
        have hsq : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
        nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3), hx.1]
      rw [extendedBeltChartUpperHalfPeeled_gt_half H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b _ hhalf]
      congr 1; exact (att_b2.extMap_eq _ _).symm
  -- Verify `hΦ_tubes` for `Ψ_tot.symm` on `{a}`!
  have hΦ_tubes : ∀ (j : κ) (hj : j ∈ ({a} : Set κ)) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H_3.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H_3 {a},
        (Ψ_tot.symm.homeo 1 ⟨H_3.hi.botEmb (T_new j q), hmem⟩).1 = H_3.hi.botEmb (H_3.hiTube j q) := by
    intro j hj q; rw [Set.mem_singleton_iff.mp hj]
    let v_raw : ClosedD2 := ⟨(λ_a / 2) • q.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; nlinarith [mem_closedBall_zero_iff.mp q.2.2, hλa_le1])⟩
    have hT_eq_raw : T_new a q = att_a'_raw.framing (q.1, v_raw) := by
      dsimp only [T_new]; rw [if_pos rfl]
      change att_a'_raw.framing (q.1, ⟨0 + λ_a • ((1 / 2 : ℝ) • q.2.1), _⟩) = _
      congr 1; exact Prod.ext rfl (Subtype.ext (by rw [zero_add, smul_smul]; congr 1; ring))
    have hH3_eq_p0 : H_3.hiTube a q = att_a.framing (q.1, ⟨ρ_a • v_raw.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v_raw.2, h2ρa_le1])⟩) := by
      rw [hH3_tube_a]; congr 1; exact Prod.ext rfl (Subtype.ext (by
        dsimp only [v_raw, λ_a]; rw [smul_smul]; congr 1; field_simp [hρa_pos.ne']; ring))
    have hbr := hbridge q.1 v_raw
    set p₀ := att_a.framing (q.1, ⟨ρ_a • v_raw.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v_raw.2, h2ρa_le1])⟩)
    set p₂ := Ψ_12.toGlobal.homeo 1 p₀
    have hmem_src : H_3.hi.botEmb (H_3.hiTube a q) ∈ UpperHalfPeeledSlice H_3 {a} :=
      botEmb_hiTube_mem_peeledSlice H_3 {a} rfl q
    have hstep1 : (Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).1 = H_3.hi.botEmb p₂ := by
      have hnotC : H_3.hiTube a q ∈ (⋃ k ∈ ({a} : Set κ)ᶜ, H_3.hi.C k)ᶜ := fun hmem => by
        rcases mem_iUnion₂.mp hmem with ⟨k, hk, hC⟩
        exact Set.disjoint_left.mp (H_3.disjoint_hiTube (fun h => hk h.symm)) ⟨q, rfl⟩ (hH3_C_sub_tube k hC)
      rw [liftIsotopyToPeeledSlice_apply_bot H_3 {a} Ψ_12.toGlobal K_12 hK12_cpt hΨ12_fix hK12_disj_C3 1 hnotC]
      rw [hH3_eq_p0]
    have hfwd : (Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).1 = H_3.hi.botEmb (T_new a q) := by
      rw [hΨtot_one, hT_eq_raw]
      rcases hbr.2 with ⟨hraw_eq, hnot_belt⟩ | ⟨x, hx_ann, hy_ann, hp2_eq, hraw_eq⟩
      · -- Outside support of `Φ_3`: `Ψ_3` fixes `Ψ_12_sl.homeo 1 ...`!
        have hnot_supp : Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩ ∉
            φ_belt '' (Subtype.val ⁻¹' {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4}) := by
          rintro ⟨z, hzK, hzEq⟩
          have hval : (φ_belt z).1 = H_3.hi.botEmb p₂ := (congrArg Subtype.val hzEq).trans hstep1
          by_cases hgt : (1 / 4 : ℝ) < z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2
          · have hz_ann : z.1 ∈ beltAnnDom := ⟨hgt, z.2.1, z.2.2⟩
            have hsub_z : (⟨z.1, ⟨hz_ann.2.1, hz_ann.2.2⟩⟩ : beltEucDom) = z := Subtype.ext rfl
            rw [← hsub_z, hφ_belt_ann z.1 hz_ann] at hval
            exact hnot_belt z.1 hz_ann hzK.1 hzK.2 (injective_botEmb_upperHalf H_3 hval.symm)
          · push Not at hgt
            have hlt1 : ‖(beltEucToBallSphere z).1.1‖ < 1 := by
              have hsq : ‖(WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3)‖ ^ 2 = z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
              nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3)]
            have hlt_eq := extendedBeltChartUpperHalfPeeled_lt_one H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4
              hH3_tube_b hDisj_C3_b (beltEucToBallSphere z) hlt1
            have hle_half : ‖(beltEucToBallSphere z).1.1‖ ≤ 1 / 2 := by
              have hsq : ‖(WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3)‖ ^ 2 = z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
              nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3)]
            -- Inside `‖Y‖ ≤ 1/2`, `beltChartUpperHalfPeeled` at `2 • Y` (`‖2 • Y‖ ≤ 1`) lies in `H_3.hi.H3 b`!
            have hin_H3b : (φ_belt z).1 ∈ H_3.hi.H3 b := by
              dsimp only [φ_belt, Function.comp_apply]; rw [hlt_eq]
              have h2Y : ‖(2 : ℝ) • (beltEucToBallSphere z).1.1‖ ≤ 1 := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
              exact beltChartUpperHalfPeeled_mem_H3_of_le_one H_3 {a} hab.symm _ h2Y _
            rw [hval] at hin_H3b
            obtain ⟨hA, hm⟩ := H_3.hi_inter_bot_H3 b p₂ _ (by
              have hch := (H_3.hi.h3Chart b).symm_apply_apply ⟨H_3.hi.botEmb p₂, hin_H3b⟩
              exact (congrArg Subtype.val hch).symm)
            rw [H_3.hiAtt_eq_hiTube, hH3_tube_b] at hm
            apply hbr.1; rw [hm]
            refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
            change ‖cT_b2' • (modelH3ToDiskCap (H_3.hi_r₀_pos b) _).2.1‖ ≤ cT_b2'
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT'_pos]
            nlinarith [mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H_3.hi_r₀_pos b) _).2.2]
        have hΨ3_fix : Ψ_3.homeo 1 (Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩) =
            Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩ := by
          unfold Ψ_3
          by_cases hmem_belt : Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩ ∈ Set.range φ_belt
          · rcases hmem_belt with ⟨z, hzEq⟩
            rw [← hzEq, extendIsotopyOfOpenEmbEuc4_apply_chart]
            congr 1; apply Subtype.ext
            have hout_z : (99 / 64 : ℝ) ^ 2 < z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 ∨ Real.pi / 4 < |z.1 3| := by
              by_contra hall; push Not at hall; exact hnot_supp ⟨z, hall, hzEq⟩
            exact h3_out 1 z.1 hout_z
          · exact extendIsotopyOfOpenEmbEuc4_apply_outside isOpen_beltEucDom Subset.rfl φ_belt hφ_belt_emb Φ_3.toAmbient 1
              fun ⟨z, _, hzEq⟩ => hmem_belt ⟨z, hzEq⟩
        rw [hΨ3_fix, hstep1, hraw_eq]
      · -- Inside `O_belt`: `Ψ_3` maps `φ_belt x ↦ φ_belt (Φ_3.homeo 1 x)`!
        let zx : beltEucDom := ⟨x, ⟨hx_ann.2.1, hx_ann.2.2⟩⟩
        have hstep1_eq : Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩ = φ_belt zx :=
          Subtype.ext (by rw [hstep1, hp2_eq, hφ_belt_ann x hx_ann])
        rw [hstep1_eq]
        dsimp only [Ψ_3]
        rw [extendIsotopyOfOpenEmbEuc4_apply_chart]
        have hzy : (⟨Φ_3.toAmbient.homeo 1 zx.1, _⟩ : beltEucDom) = ⟨Φ_3.toAmbient.homeo 1 x, ⟨hy_ann.2.1, hy_ann.2.2⟩⟩ :=
          Subtype.ext rfl
        rw [hzy, hφ_belt_ann _ hy_ann, hraw_eq]
    refine ⟨hfwd ▸ (Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).2, ?_⟩
    have hsub : (⟨H_3.hi.botEmb (T_new a q), hfwd ▸ (Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).2⟩ :
        UpperHalfPeeledSlice H_3 {a}) = Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩ := Subtype.ext hfwd.symm
    rw [hsub]
    change (Ψ_tot.symm.homeo 1 (Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩)).1 = _
    have hsym_eq : Ψ_tot.symm.homeo 1 = (Ψ_tot.homeo 1).symm := by
      ext z; unfold GlobalIsotopy.symm GlobalIsotopy.homeo; dsimp only; rfl
    rw [hsym_eq, (Ψ_tot.homeo 1).symm_apply_apply]
  -- Step 6: Run `slideUpperHalf_5d` on `H_3` with `{a}` and `Ψ_tot.symm`, then un-reparam `b` back!
  have hs₀0 : 0 < s₀ := by linarith
  let H_4 : RegularUpper3Half5D W_hi M_mid M₁ κ :=
    slideUpperHalf_5d H_3 {a} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj hT_lf hT_inact Ψ_tot.symm hΦ_tubes
  let φ_inv : κ → (unitSphere 3 ≃ₜ unitSphere 3) := fun k => if k = b then φ_b.toHomeo.symm else Homeomorph.refl _
  let H' : RegularUpper3Half5D W_hi M_mid M₁ κ := reparamUpperHalf_5d H_4 φ_inv
  -- Assemble `cT'`!
  let cT' : κ → ℝ := fun k =>
    if k = a then 1 / 2
    else if k = b then 2 * cT b * cT_b2'
    else ρ_2 k * cT k
  have hcT' : ∀ k ∈ S_blk, 0 < cT' k ∧ 2 * cT' k ≤ 1 := fun k hk => by
    dsimp only [cT']; split_ifs with h1 h2
    · norm_num
    · subst h2; exact ⟨by nlinarith [hcT_pos k hk, hcT'_pos], by nlinarith [hcT_le k hk, hcT'4]⟩
    · exact ⟨mul_pos (hρ2_pos k) (hcT_pos k hk), by nlinarith [hρ2_le k, hcT_le k hk, hcT_pos k hk]⟩
  -- Helper: `H_2.hi.H3 k` (`k ∈ S_blk`) lies inside `H.hi.H3 k ∪ H.hi.collarHi(U_top H k × [0, 1/2))` (so outside `x₀`)!
  have hH_col_out_step : ∀ (m₁ : M₁),
      (∀ k ∈ S_blk, (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H.hi.H3 k) →
      (∀ m ∈ U_blk, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁, 0)).1) →
      (∀ s : unitInterval, (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k ∈ S_blk, (H'.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H'.hi.H3 k) := fun m₁ hm_H3 hm_U => by
    have hm_notU1 : ∀ k ∈ S_blk, m₁ ∉ U_top H_1 k := fun k hk hmem => by
      rcases collarZero_mem_of_mem_U_top H_1 k hmem with hH3 | ⟨m, ⟨q, rfl⟩, hmEq⟩
      · exact hm_H3 k hk hH3
      · exact hm_U (H_1.hiTube k q) (by
          change H.hiTube k (φ_fn k q.1, q.2) ∈ U_blk; exact hU_contains k hk ⟨_, rfl⟩) hmEq
    have hcol2 : ∀ s : unitInterval, (H_2.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1 := fun s =>
      shrinkUpperHalf_5d_collarHi_outside H_1 S_shr2 ρ_2 hρ2_pos hρ2_le m₁ s (Or.inl fun hmem => by
        rcases mem_iUnion₂.mp hmem with ⟨k, hk, hU⟩
        exact hm_notU1 k (by rcases hk with rfl | hO; exact hb_S; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hO)) hU)
    have hnot_H3_2 : ∀ k ∈ S_blk, (H_2.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H_2.hi.H3 k := fun k hk hmem => by
      rw [hcol2 0] at hmem
      by_cases hk2 : k ∈ S_shr2
      · -- `H_2.hi.H3 k ⊆ Set.range (embL5UpperHalf H_1 k (1/2))`!
        have hsub : H_2.hi.H3 k ⊆ Set.range (embL5UpperHalf H_1 k (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)) := by
          intro w hw
          have h1 := (H_2.hi.h3Chart k).symm_apply_apply ⟨w, hw⟩
          have h2 : w = ((H_2.hi.h3Chart k).symm (H_2.hi.h3Chart k ⟨w, hw⟩)).1 := (congrArg Subtype.val h1).symm
          rw [h2]; unfold H_2 shrinkUpperHalf_5d pullbackUpperHalf_5d; dsimp only
          have hmem_K : ((H_1.hi.h3Chart k).symm (H_2.hi.h3Chart k ⟨w, hw⟩)).1 ∈
              Set.range (embL5UpperHalf H_1 k (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)) := by
            let qH := H_2.hi.h3Chart k ⟨w, hw⟩
            let d := modelH3ToDiskCap (H_1.hi_r₀_pos k) qH
            refine ⟨⟨(d.1.1, d.2.1), ⟨by linarith [mem_closedBall_zero_iff.mp d.1.2],
              by linarith [mem_closedBall_zero_iff.mp d.2.2], Or.inl (mem_closedBall_zero_iff.mp d.1.2)⟩⟩, ?_⟩
            rw [embL5UpperHalf_on_H3 H_1 k _ _ _ ⟨mem_closedBall_zero_iff.mp d.1.2, mem_closedBall_zero_iff.mp d.2.2⟩]
            congr 2; exact (modelH3ToDiskCap (H_1.hi_r₀_pos k)).symm_apply_apply qH
          rw [blockPasteHomeo_symm_apply_mem (j := ⟨k, hk2⟩) hmem_K]
          exact ((embL5UpperHalfHomeo H_1 k (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)) _).2
        rcases hsub hmem with ⟨p, hpEq⟩
        by_cases hy1 : 1 ≤ ‖p.1.2‖
        · rw [embL5UpperHalf_on_collar H_1 k _ _ p hy1] at hpEq
          have hpair := H.hi.collarHiHomeo.symm.injective (Subtype.ext hpEq)
          have hny : ‖p.1.2‖ = 1 := by
            have : (1 / 2 : ℝ) * (‖p.1.2‖ - 1) = 0 := congrArg (fun q : M₁ × unitInterval => q.2.1) hpair
            linarith
          have hm_top : m₁ = topSliceUpperHalf H_1 k _ := (congrArg Prod.fst hpair).symm
          by_cases hx1 : ‖p.1.1‖ ≤ 1
          · rw [hm_top, topSliceUpperHalf_le_one H_1 k _ hx1] at hm_H3
            have hcol := H_1.hiBelt3_collar k _
            exact hm_H3 k hk (by change (H_1.hi.collarHiHomeo.symm (H_1.hiBelt3 k _, 0)).1 ∈ H_1.hi.H3 k; rw [hcol]; exact ((H_1.hi.h3Chart k).symm _).2)
          · push Not at hx1
            rw [hm_top, topSliceUpperHalf_ge_one H_1 k _ hx1.le] at hm_U
            have hfl := H_1.hiFlow_collar _
            exact hm_U _ (by change H.hiTube k _ ∈ U_blk; exact hU_contains k hk ⟨_, rfl⟩) hfl.symm
        · push Not at hy1
          have hx1 : ‖p.1.1‖ ≤ 1 := by rcases p.2.2.2 with h | h; exact h; linarith
          rw [embL5UpperHalf_on_H3 H_1 k _ _ p ⟨hx1, hy1.le⟩] at hpEq
          exact hm_H3 k hk (hpEq ▸ ((H_1.hi.h3Chart k).symm _).2)
      · rw [(shrinkUpperHalf_5d_H3_not_mem H_1 S_shr2 ρ_2 hρ2_pos hρ2_le hk2).1] at hmem
        exact hm_H3 k hk hmem
    have hm_notU2_a : m₁ ∉ U_top H_2 a := fun hmem => by
      rcases collarZero_mem_of_mem_U_top H_2 a hmem with hH3 | ⟨m, ⟨q, rfl⟩, hmEq⟩
      · exact hnot_H3_2 a ha_S hH3
      · rw [hcol2 0] at hmEq
        have ha_not2 : a ∉ S_shr2 := fun h => by rcases h with rfl | hK; exact hab rfl; exact ha_other hK
        rw [shrinkUpperHalf_5d_hiTube_not_mem H_1 S_shr2 _ _ _ ha_not2] at hmEq
        have hφa : φ_fn a = Homeomorph.refl _ := if_neg hab
        exact hm_U (H.hiTube a q) (hU_contains a ha_S ⟨q, rfl⟩) (by simpa [H_1, reparamUpperHalf_5d, hφa] using hmEq)
    have hcol3 : ∀ s : unitInterval, (H_3.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1 := fun s =>
      (shrinkUpperHalf_5d_collarHi_outside H_2 {a} _ _ _ m₁ s (Or.inl fun hmem => by
        rcases mem_iUnion₂.mp hmem with ⟨k, hk, hU⟩; rw [Set.mem_singleton_iff.mp hk] at hU; exact hm_notU2_a hU)).trans (hcol2 s)
    have hnot_H3_3_ne : ∀ k ∈ S_blk, k ≠ a → (H_3.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H_3.hi.H3 k := fun k hk hka hmem => by
      rw [(shrinkUpperHalf_5d_H3_not_mem H_2 {a} _ _ _ hka).1, hcol3 0, ← hcol2 0] at hmem
      exact hnot_H3_2 k hk hmem
    have hm_notU3_a : m₁ ∉ U_top H_3 a := fun hmem => by
      rcases collarZero_mem_of_mem_U_top H_3 a hmem with hH3 | ⟨m, ⟨q, rfl⟩, hmEq⟩
      · -- `H_3.hi.H3 a ⊆ embL5UpperHalf H_2 a`:
        rw [hcol3 0] at hH3
        have hsub : H_3.hi.H3 a ⊆ Set.range (embL5UpperHalf H_2 a (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)) := by
          intro w hw
          have h1 := (H_3.hi.h3Chart a).symm_apply_apply ⟨w, hw⟩
          have h2 : w = ((H_3.hi.h3Chart a).symm (H_3.hi.h3Chart a ⟨w, hw⟩)).1 := (congrArg Subtype.val h1).symm
          rw [h2]; unfold H_3 shrinkUpperHalf_5d pullbackUpperHalf_5d; dsimp only
          have hmem_K : ((H_2.hi.h3Chart a).symm (H_3.hi.h3Chart a ⟨w, hw⟩)).1 ∈
              Set.range (embL5UpperHalf H_2 a (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)) := by
            let qH := H_3.hi.h3Chart a ⟨w, hw⟩
            let d := modelH3ToDiskCap (H_2.hi_r₀_pos a) qH
            refine ⟨⟨(d.1.1, d.2.1), ⟨by linarith [mem_closedBall_zero_iff.mp d.1.2],
              by linarith [mem_closedBall_zero_iff.mp d.2.2], Or.inl (mem_closedBall_zero_iff.mp d.1.2)⟩⟩, ?_⟩
            rw [embL5UpperHalf_on_H3 H_2 a _ _ _ ⟨mem_closedBall_zero_iff.mp d.1.2, mem_closedBall_zero_iff.mp d.2.2⟩]
            congr 2; exact (modelH3ToDiskCap (H_2.hi_r₀_pos a)).symm_apply_apply qH
          rw [blockPasteHomeo_symm_apply_mem (j := ⟨a, Set.mem_singleton a⟩) hmem_K]
          exact ((embL5UpperHalfHomeo H_2 a (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)) _).2
        rcases hsub hH3 with ⟨p, hpEq⟩
        by_cases hy1 : 1 ≤ ‖p.1.2‖
        · rw [embL5UpperHalf_on_collar H_2 a _ _ p hy1] at hpEq
          rw [← hcol2 0] at hpEq
          have hpair := H_2.hi.collarHiHomeo.symm.injective (Subtype.ext hpEq)
          have hm_top : m₁ = topSliceUpperHalf H_2 a _ := (congrArg Prod.fst hpair).symm
          by_cases hx1 : ‖p.1.1‖ ≤ 1
          · rw [hm_top, topSliceUpperHalf_le_one H_2 a _ hx1] at hnot_H3_2
            exact hnot_H3_2 a ha_S (by rw [H_2.hiBelt3_collar a _]; exact ((H_2.hi.h3Chart a).symm _).2)
          · push Not at hx1
            have hfl := H_2.hiFlow_collar _
            rw [← hm_top, hcol2 0] at hfl
            have ha_not2 : a ∉ S_shr2 := fun h => by rcases h with rfl | hK; exact hab rfl; exact ha_other hK
            rw [shrinkUpperHalf_5d_hiTube_not_mem H_1 S_shr2 _ _ _ ha_not2] at hfl
            have hφa : φ_fn a = Homeomorph.refl _ := if_neg hab
            exact hm_U _ (hU_contains a ha_S ⟨_, rfl⟩) (by simpa [H_1, reparamUpperHalf_5d, hφa] using hfl.symm)
        · push Not at hy1
          have hx1 : ‖p.1.1‖ ≤ 1 := by rcases p.2.2.2 with h | h; exact h; linarith
          rw [embL5UpperHalf_on_H3 H_2 a _ _ p ⟨hx1, hy1.le⟩] at hpEq
          exact hnot_H3_2 a ha_S (by rw [hcol2 0, ← hpEq]; exact ((H_2.hi.h3Chart a).symm _).2)
      · rw [hcol3 0, hH3_tube_a] at hmEq
        refine hm_U (att_a.framing (q.1, ⟨(ρ_a_shr * cT a) • q.2.1, _⟩)) ?_ hmEq
        refine hU_contains a ha_S ⟨(q.1, ⟨ρ_a_shr • q.2.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρashr_pos]
          nlinarith [mem_closedBall_zero_iff.mp q.2.2, hρashr_le]⟩), ?_⟩
        rw [hatt_tube a ha_S]; congr 1; exact Prod.ext rfl (Subtype.ext (by rw [smul_smul]; congr 1; ring))
    have hm_out3 : m₁ ∈ (⋃ j ∈ ({a} : Set κ), U_top H_3 j)ᶜ := fun hmem => by
      rcases mem_iUnion₂.mp hmem with ⟨k, hk, hU⟩; rw [Set.mem_singleton_iff.mp hk] at hU; exact hm_notU3_a hU
    set x₀ : UpperHalfPeeledSlice H_3 {a} :=
      ⟨(H_3.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H_3 {a} hm_out3⟩
    have hΨ12_fix_x0 : ∀ t : unitInterval, Ψ_12_sl.homeo t x₀ = x₀ := fun t =>
      liftIsotopyToPeeledSlice_apply_outside H_3 {a} Ψ_12.toGlobal K_12 hK12_cpt hΨ12_fix hK12_disj_C3 t
        fun ⟨m, hmK, hmEq⟩ => hm_U m (hK12_U hmK) (hmEq.trans (hcol3 0))
    have hΨ3_fix_x0 : ∀ t : unitInterval, Ψ_3.homeo t x₀ = x₀ := fun t =>
      extendIsotopyOfOpenEmbEuc4_apply_outside isOpen_beltEucDom Subset.rfl φ_belt hφ_belt_emb Φ_3.toAmbient t
        fun ⟨z, _, hzEq⟩ => by
          have hval : (φ_belt z).1 = (H_3.hi.collarHiHomeo.symm (m₁, 0)).1 := congrArg Subtype.val hzEq
          by_cases hgt : (1 / 2 : ℝ) < ‖(beltEucToBallSphere z).1.1‖
          · dsimp only [φ_belt, Function.comp_apply] at hval
            rw [extendedBeltChartUpperHalfPeeled_gt_half H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b _ hgt] at hval
            exact hm_U _ (hb2_range ▸ hU_contains b hb_S <| ⟨_, rfl⟩) (hval.trans (hcol3 0))
          · push Not at hgt
            have hlt1 : ‖(beltEucToBallSphere z).1.1‖ < 1 := by linarith
            dsimp only [φ_belt, Function.comp_apply] at hval
            rw [extendedBeltChartUpperHalfPeeled_lt_one H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b _ hlt1] at hval
            have h2Y : ‖(2 : ℝ) • (beltEucToBallSphere z).1.1‖ ≤ 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
            exact hnot_H3_3_ne b hb_S hab.symm (hval ▸ beltChartUpperHalfPeeled_mem_H3_of_le_one H_3 {a} hab.symm _ h2Y _)
    have hΨtot_symm_fix : ∀ t : unitInterval, Ψ_tot.symm.homeo t x₀ = x₀ := fun t => by
      have hfwd_fix : ∀ s : unitInterval, Ψ_tot.homeo s x₀ = x₀ := fun s => by
        unfold Ψ_tot GlobalIsotopy.trans GlobalIsotopy.homeo; dsimp only; split_ifs
        · exact hΨ12_fix_x0 _
        · rw [hΨ12_fix_x0 1]; exact hΨ3_fix_x0 _
      have hsym_eq : Ψ_tot.symm.homeo t = (Ψ_tot.homeo t).symm := by
        ext z; unfold GlobalIsotopy.symm GlobalIsotopy.homeo; dsimp only; rfl
      rw [hsym_eq]; exact (Ψ_tot.homeo t).injective (by rw [(Ψ_tot.homeo t).apply_symm_apply, hfwd_fix t])
    have hcol4 : ∀ s : unitInterval, (H_4.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1 := fun s =>
      (slideUpperHalf_5d_collarHi_outside H_3 {a} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj hT_lf hT_inact
        Ψ_tot.symm hΦ_tubes hm_out3 hΨtot_symm_fix s).trans (hcol3 s)
    refine ⟨hcol4, fun k hk hmem => ?_⟩
    change (H_4.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H_4.hi.H3 k at hmem
    by_cases hka : k = a
    · subst hka
      obtain ⟨hB, _, _⟩ := H_4.hi_inter_collar_H3 k m₁ 0 _ (by
        have hch := (H_4.hi.h3Chart k).symm_apply_apply ⟨(H_4.hi.collarHiHomeo.symm (m₁, 0)).1, hmem⟩
        exact (congrArg Subtype.val hch).symm)
      -- `H_4.hi.H3 a` ONLY meets `H_4.hi.collarHiHomeo.symm (m₁, 0)` on `U_top H_3 a`!
      set qH := H_4.hi.h3Chart k ⟨(H_4.hi.collarHiHomeo.symm (m₁, 0)).1, hmem⟩
      have h1 : (H_4.hi.collarHiHomeo.symm (m₁, 0)).1 = ((H_4.hi.h3Chart k).symm qH).1 :=
        (congrArg Subtype.val ((H_4.hi.h3Chart k).symm_apply_apply _)).symm
      rw [hcol4 0, ← hcol3 0] at h1
      -- `qH.1 ∈ ModelBelt3` means `‖(modelH3ToDiskCap qH).2‖ = 1` and `‖(modelH3ToDiskCap qH).1‖ ≤ 1`,
      -- so `((H_4.hi.h3Chart k).symm qH).1 = embL5Slide k pH` lies in `slideCollarHomeo` at `topSliceUpperHalf H_3 k p ∈ U_top H_3 k`!
      let d := modelH3ToDiskCap (H_3.hi_r₀_pos k) qH
      have hd1 : ‖d.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.1.2
      have hd2 : ‖d.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelBelt3 (H_3.hi_r₀_pos k) qH).mp hB)
      let pH : L5 := ⟨(d.1.1, d.2.1), ⟨by linarith, by linarith, Or.inl hd1⟩⟩
      have hRhs : ((H_4.hi.h3Chart k).symm qH).1 = embL5Slide H_3 {k} hs₀0 hs₀_hi T_new
          (fun j hj q => (hΦ_tubes j hj q).1) Ψ_tot.symm k rfl pH :=
        slideUpperHalf_5d_h3Chart_active H_3 {k} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj hT_lf hT_inact
          Ψ_tot.symm hΦ_tubes rfl qH
      rw [hRhs] at h1
      let pj : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
        (⟨d.1.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨d.2.1, mem_sphere_zero_iff_norm.mpr hd2⟩)
      have hact := slideCollarHomeo_apply_active H_3 {k} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj
        (fun j hj q => (hΦ_tubes j hj q).1) Ψ_tot.symm (fun j hj q => (hΦ_tubes j hj q).2) rfl pj 0 hs₀0.le
      have hp_eq : (⟨(pj.1.1, (1 + (0 : unitInterval).1 / s₀) • pj.2.1), _⟩ : L5) = pH := by
        apply Subtype.ext; apply Prod.ext rfl; change (1 + (0 : ℝ) / s₀) • d.2.1 = d.2.1
        rw [zero_div, add_zero, one_smul]
      rw [hp_eq] at hact
      have hcol_eq : (H_4.hi.collarHiHomeo.symm (m₁, 0)).1 = (H_4.hi.collarHiHomeo.symm (topSliceUpperHalf H_3 k pj, 0)).1 := by
        rw [hcol4 0, ← hcol3 0, h1, ← hact]; rfl
      have hm_eq : m₁ = topSliceUpperHalf H_3 k pj :=
        congrArg Prod.fst (H_4.hi.collarHiHomeo.symm.injective (Subtype.ext hcol_eq))
      exact hm_notU3_a ⟨pj, by change ‖d.1.1‖ < 2; linarith, hm_eq.symm⟩
    · rw [(slideUpperHalf_5d_H3_not_mem H_3 {a} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj hT_lf hT_inact
        Ψ_tot.symm hΦ_tubes hka).1, hcol4 0, ← hcol3 0] at hmem
      exact hnot_H3_3_ne k hk hka hmem
  -- Final return tuple!
  refine ⟨H', att_a', cT', hcT', rfl, ?_, ?_, hH_col_out_step, hatt_a'_inj, hatt_a'_reg, ?_, ?_, ?_, ?_⟩
  · -- Inactive handles `k ∉ S_blk` 100% untouched!
    intro k hk
    have hka : k ≠ a := fun h => hk (h ▸ ha_S)
    have hkb : k ≠ b := fun h => hk (h ▸ hb_S)
    have hk_not2 : k ∉ S_shr2 := fun h => by
      rcases h with rfl | hO; exact hkb rfl; exact hk (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hO))
    have hφ1 : φ_fn k = Homeomorph.refl _ := if_neg hkb
    have hφ4 : φ_inv k = Homeomorph.refl _ := if_neg hkb
    have h1 := reparamUpperHalf_5d_H3_eq H φ_fn k hφ1
    have h2 := shrinkUpperHalf_5d_H3_not_mem H_1 S_shr2 ρ_2 hρ2_pos hρ2_le hk_not2
    have h3 := shrinkUpperHalf_5d_H3_not_mem H_2 {a} _ _ _ hka
    have h4 := slideUpperHalf_5d_H3_not_mem H_3 {a} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj hT_lf hT_inact
      Ψ_tot.symm hΦ_tubes hka
    have h5 := reparamUpperHalf_5d_H3_eq H_4 φ_inv k hφ4
    refine ⟨?_, by rw [h5.1, h4.1, h3.1, h2.1, h1.1], fun q => by rw [h5.2, h4.2, h3.2, h2.2, h1.2]⟩
    funext q; change H_4.hiTube k (φ_inv k q.1, q.2) = H.hiTube k q
    rw [hφ4]; dsimp only [Homeomorph.refl_apply]
    rw [slideUpperHalf_5d_hiTube, hT_inact k hka, hH3_tube_inact k hk]
  · -- Collar above `s₀` 100% untouched!
    intro m₁ s hs
    have hs12 : (1 / 2 : ℝ) ≤ s.1 := le_trans hs₀_lo hs
    change (H_4.hi.collarHiHomeo.symm (m₁, s)).1 = _
    rw [slideUpperHalf_5d_collarHi_high H_3 {a} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj hT_lf hT_inact
      Ψ_tot.symm hΦ_tubes m₁ s hs,
      shrinkUpperHalf_5d_collarHi_outside H_2 {a} _ _ _ m₁ s (Or.inr hs12),
      shrinkUpperHalf_5d_collarHi_outside H_1 S_shr2 ρ_2 hρ2_pos hρ2_le m₁ s (Or.inr hs12)]
    rfl
  · -- All block tubes `H'.hiTube k` (`k ∈ S_blk`) stay inside `U_blk`!
    intro k hk; rintro _ ⟨⟨θ, w⟩, rfl⟩
    change H_4.hiTube k (φ_inv k θ, w) ∈ U_blk
    rw [slideUpperHalf_5d_hiTube]
    by_cases hka : k = a
    · subst hka; exact hatt_a'_U (hT_range_a_sub ⟨(φ_inv k θ, w), rfl⟩)
    · rw [hT_inact k hka]
      by_cases hkb : k = b
      · subst hkb; rw [hH3_tube_b]; exact hb2_range ▸ hU_contains k hk <| ⟨_, rfl⟩
      · have hkO : k ∈ K_other := by
          rcases Finset.mem_insert.mp hk with rfl | h1
          · exact False.elim (hka rfl)
          · rcases Finset.mem_insert.mp h1 with rfl | h2; exact False.elim (hkb rfl); exact h2
        rw [hH3_tube_other k hkO]
        refine hU_contains k hk ⟨(φ_inv k θ, ⟨ρ_2 k • w.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ2_pos k)]
          nlinarith [mem_closedBall_zero_iff.mp w.2, hρ2_le k]⟩), ?_⟩
        rw [hatt_tube k hk]; congr 1; exact Prod.ext rfl (Subtype.ext (by rw [smul_smul]; congr 1; ring))
  · -- Tube formula for `a`:
    intro θ w
    change H_4.hiTube a (φ_inv a θ, w) = _
    have hφa : φ_inv a = Homeomorph.refl _ := if_neg hab
    rw [hφa, slideUpperHalf_5d_hiTube]; dsimp only [Homeomorph.refl_apply, T_new, cT']
    rw [if_pos rfl, if_pos rfl]
  · -- Tube formula for `k ∈ insert b K_other`:
    intro k hk θ w
    have hka : k ≠ a := by rcases Finset.mem_insert.mp hk with rfl | hO; exact hab.symm; exact fun h => ha_other (h ▸ hO)
    change H_4.hiTube k (φ_inv k θ, w) = _
    rw [slideUpperHalf_5d_hiTube, hT_inact k hka]
    by_cases hkb : k = b
    · subst hkb
      have hφb : φ_inv k = φ_b.toHomeo.symm := if_pos rfl
      rw [hφb, hH3_tube_b]
      change att_b.framing (φ_b.toHomeo (φ_b.toHomeo.symm θ), ⟨0 + (2 * cT k) • (cT_b2' • w.1), _⟩) = _
      congr 1; apply Prod.ext (φ_b.toHomeo.apply_symm_apply θ); apply Subtype.ext
      dsimp only [cT']; rw [if_neg hka, if_pos rfl, zero_add, smul_smul]; congr 1; ring
    · have hkO : k ∈ K_other := (Finset.mem_insert.mp hk).resolve_left hkb
      have hφk : φ_inv k = Homeomorph.refl _ := if_neg hkb
      rw [hφk]; dsimp only [Homeomorph.refl_apply]; rw [hH3_tube_other k hkO]
      congr 1; apply Prod.ext rfl; apply Subtype.ext
      dsimp only [cT']; rw [if_neg hka, if_neg hkb]
  · -- Exact transversality & algebraic intersection additivity/subtraction!
    intro i
    obtain ⟨hfin_raw, htr_raw, halg_raw_i⟩ := halg_raw i
    have hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite := by rwa [hatt_a'_core]
    refine ⟨hfin', fun x y hxy => ?_, ?_⟩
    · rw [att_a'_raw.shiftFrame_zero_localCoreMap _ _ _ y]
      exact htr_raw x y (by rwa [hatt_a'_core] at hxy)
    · have hsame : annularSphereAlgInter orient (T i) att_a' hfin' = annularSphereAlgInter orient (T i) att_a'_raw hfin_raw := by
        unfold annularSphereAlgInter
        let eSet : ↥{p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2} ≃
            ↥{p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'_raw.core p.2} := Equiv.setCongr (by rw [hatt_a'_core])
        letI : Fintype ↥{p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2} := hfin'.fintype
        letI : Fintype ↥{p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'_raw.core p.2} := hfin_raw.fintype
        rw [← Equiv.sum_comp eSet.symm]
        exact Finset.sum_congr rfl fun p _ => by
          dsimp only [eSet, Equiv.setCongr_symm, Equiv.setCongr_apply]
          rw [att_a'_raw.shiftFrame_zero_localCoreMap]
      rw [hsame, halg_raw_i, (hT_b2_props i).choose_spec.2.2]

end Part2BSingleAnnularHandleSlide

end Poincare4DModern.Outer
