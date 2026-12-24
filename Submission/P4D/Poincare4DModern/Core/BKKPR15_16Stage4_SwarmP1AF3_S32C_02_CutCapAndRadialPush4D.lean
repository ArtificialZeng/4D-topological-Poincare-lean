import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_01_ShellBudgetAndObstruction124D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module 02: Cut-and-Cap Surgery, Zero-`D₂` Commutator Cap & Radial Push-Out
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_02_CutCapAndRadialPush4D`)

Provides the four core continuous 4D topological surgery engines for Step C:
1. **`s32c_parabLens_cut_and_cap_many`**: simultaneous finite cut-and-cap surgery on `parabLens2D`,
   replacing finitely many pairwise-disjoint closed discs `closedBall (c a) (ρ a) ⊆ parabLensInt2D`
   by continuous replacement discs `D a : C(ClosedD2, M)` while keeping `f` identically unchanged
   outside `⋃ a, ball (c a) (ρ a)` (in particular on all of `parabLensBdry2D`).
2. **`s32c_cylinder_commutator_cap`**: caps ANY nonvanishing loop `p_in : BoundaryS1 → [-π, π]² \ {0}`
   on a cylinder `F : BoundaryS1 × [-π, π] → X` whose top/bottom circles `y = ±π` are capped by a
   **SINGLE** meridian cap `D_mer : C(ClosedD2, X)` (ZERO second cap `D₂` required!).
   Directly caps a meridian of ANY Stage-2 body `GA(l, j)` (at `θ₀ = (0, 1)`) or `GB(l, j)`
   (at `φ₀ = (0, 1)`) using ONLY the `(1 + ε)`-shell of `(S1.t l).torusMap j'` and ONE Stage-1
   meridian cap `D_μ`, never touching `GB`/`GA`, top caps, or re-entering `S1.T l`.
3. **`s32c_radial_push_handle_chart`**: constructs a global continuous radial push-out `Ψ : M → M`
   for any smooth regular 4D chart `F : Euc4 → M` injective on an open neighborhood of a compact
   box `K_supp = K_big × ClosedBall 0 (1 + 2 * ε)`, fixing `M \ F '' K_supp` and `{‖v‖ ≤ c_min / 2}`,
   never shrinking `‖v‖`, and pushing `K_u × {c_min ≤ ‖v‖ ≤ 1 + ε}` strictly into `{1 + ε ≤ ‖v‖ < 1 + 2 * ε}`.
4. **`s32c_transverse_hit_cap_at_pushed_radius`**: connects the pushed boundary circle
   `z ↦ Ψ (W (p₀ + r_h • z))` of a transverse core hit `W p₀ = F (u₀, 0)` strictly inside the
   pushed shell `1 + ε ≤ ‖v‖ < 1 + 2 * ε` to `z ↦ F (u₀, (1 + ε) • z)` via `r2b_gl2_circle_homotopy`
   and glues onto any meridian cap `D_mer : C(ClosedD2, M)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Finite-Disc Cut-and-Cap Surgery on `parabLens2D` -/

section CutAndCapMany

variable {X : Type*} [TopologicalSpace X]

private lemma s32c_continuousOn_biUnion_fin {Y : Type*} [TopologicalSpace Y]
    {N : ℕ} {g : Y → X} {S : Fin N → Set Y}
    (hS_cl : ∀ a : Fin N, IsClosed (S a))
    (hg : ∀ a : Fin N, ContinuousOn g (S a)) :
    ContinuousOn g (⋃ a : Fin N, S a) := by
  induction N with
  | zero => simp [continuousOn_empty]
  | succ n ih =>
    have hEq : (⋃ a : Fin (n + 1), S a) = S 0 ∪ ⋃ a : Fin n, S a.succ := by
      ext y; simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨a, ha⟩
        refine Fin.cases ?_ (fun i hi => Or.inr ⟨i, hi⟩) a ha
        exact Or.inl
      · rintro (h0 | ⟨i, hi⟩)
        · exact ⟨0, h0⟩
        · exact ⟨i.succ, hi⟩
    rw [hEq]
    have hTail_cl : IsClosed (⋃ a : Fin n, S a.succ) :=
      isClosed_iUnion_of_finite fun a => hS_cl a.succ
    exact (hg 0).union_of_isClosed (ih (fun a => hS_cl a.succ) (fun a => hg a.succ))
      (hS_cl 0) hTail_cl

/-- **Simultaneous Finite Cut-and-Cap Surgery on `parabLens2D` (`s32c_parabLens_cut_and_cap_many`)**:
Given `f₀ : Euc 2 → X` continuous on `parabLens2D`, finitely many pairwise-disjoint closed discs
`closedBall (c a) (ρ a) ⊆ parabLensInt2D`, and continuous replacement discs `D a : C(ClosedD2, X)`
agreeing with `f₀` on `∂(closedBall (c a) (ρ a))`, produces `f : Euc 2 → X` continuous on
`parabLens2D`, equal to `f₀` outside `⋃ a, ball (c a) (ρ a)` (hence identical on `parabLensBdry2D`),
with image inside `(f₀ '' (parabLens2D \ ⋃ a, ball (c a) (ρ a))) ∪ ⋃ a, Set.range (D a)`. -/
theorem s32c_parabLens_cut_and_cap_many
    {f₀ : Euc 2 → X} (hf₀ : ContinuousOn f₀ parabLens2D)
    {N : ℕ} {c : Fin N → Euc 2} {ρ : Fin N → ℝ}
    (hρ : ∀ a, 0 < ρ a)
    (hsub : ∀ a, Metric.closedBall (c a) (ρ a) ⊆ parabLensInt2D)
    (hpw : Pairwise fun a b : Fin N =>
      Disjoint (Metric.closedBall (c a) (ρ a)) (Metric.closedBall (c b) (ρ b)))
    (D : Fin N → C(ClosedD2, X))
    (hD_bdry : ∀ (a : Fin N) (z : BoundaryS1), D a (boundaryS1ToD2 z) = f₀ (c a + ρ a • z.1)) :
    ∃ f : Euc 2 → X,
      ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLens2D, (∀ a : Fin N, p ∉ Metric.ball (c a) (ρ a)) → f p = f₀ p) ∧
      (∀ p ∈ parabLensBdry2D, f p = f₀ p) ∧
      f '' parabLens2D ⊆
        (f₀ '' (parabLens2D \ ⋃ a : Fin N, Metric.ball (c a) (ρ a))) ∪
          ⋃ a : Fin N, Set.range (D a) := by
  classical
  let toD2 (a : Fin N) (p : Euc 2) (hp : p ∈ Metric.closedBall (c a) (ρ a)) : ClosedD2 :=
    ⟨(ρ a)⁻¹ • (p - c a), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ a).le)]
      have hle : ‖p - c a‖ ≤ ρ a := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp
      exact (inv_mul_le_iff₀ (hρ a)).mpr (by linarith)⟩
  let f : Euc 2 → X := fun p =>
    if h : ∃ a : Fin N, p ∈ Metric.closedBall (c a) (ρ a) then
      D h.choose (toD2 h.choose p h.choose_spec)
    else
      f₀ p
  have hf_on_ball (a : Fin N) (p : Euc 2) (hp : p ∈ Metric.closedBall (c a) (ρ a)) :
      f p = D a (toD2 a p hp) := by
    have hex : ∃ b : Fin N, p ∈ Metric.closedBall (c b) (ρ b) := ⟨a, hp⟩
    dsimp only [f]; simp only [hex, ↓reduceDIte]
    have huniq : hex.choose = a := by
      by_contra hne
      exact Set.disjoint_left.mp (hpw hne) hex.choose_spec hp
    subst huniq; rfl
  have hf_on_sphere (a : Fin N) (p : Euc 2) (hp : dist p (c a) = ρ a) :
      f p = f₀ p := by
    have hcl : p ∈ Metric.closedBall (c a) (ρ a) := Metric.mem_closedBall.mpr hp.le
    rw [hf_on_ball a p hcl]
    let z : BoundaryS1 := ⟨(ρ a)⁻¹ • (p - c a), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hρ a).le)]
      have hn : ‖p - c a‖ = ρ a := by simpa [dist_eq_norm] using hp
      rw [hn, inv_mul_cancel₀ (hρ a).ne']⟩
    have hEq : toD2 a p hcl = boundaryS1ToD2 z := rfl
    rw [hEq, hD_bdry a z]
    congr 1
    change c a + ρ a • ((ρ a)⁻¹ • (p - c a)) = p
    rw [smul_smul, mul_inv_cancel₀ (hρ a).ne', one_smul, add_sub_cancel]
  let K_out : Set (Euc 2) := parabLens2D \ ⋃ a : Fin N, Metric.ball (c a) (ρ a)
  have hf_out : ∀ p ∈ K_out, f p = f₀ p := fun p hp => by
    by_cases hex : ∃ a : Fin N, p ∈ Metric.closedBall (c a) (ρ a)
    · rcases hex with ⟨a, ha⟩
      have hnot_lt : ¬ dist p (c a) < ρ a := fun hlt =>
        hp.2 (Set.mem_iUnion.mpr ⟨a, Metric.mem_ball.mpr hlt⟩)
      exact hf_on_sphere a p (le_antisymm (Metric.mem_closedBall.mp ha) (not_lt.mp hnot_lt))
    · dsimp only [f]; simp only [hex, ↓reduceDIte]
  have hKout_cl : IsClosed K_out :=
    isCompact_parabLens2D.isClosed.inter (isOpen_iUnion fun a => Metric.isOpen_ball).isClosed_compl
  have hKout_cont : ContinuousOn f K_out :=
    (hf₀.mono Set.sdiff_subset).congr hf_out
  have hBall_cont (a : Fin N) : ContinuousOn f (Metric.closedBall (c a) (ρ a)) := by
    let g_a : Euc 2 → ClosedD2 := fun p =>
      if h : p ∈ Metric.closedBall (c a) (ρ a) then toD2 a p h else ⟨0, mem_closedBall_self zero_le_one⟩
    have hga_cont : ContinuousOn g_a (Metric.closedBall (c a) (ρ a)) := by
      have hval : ContinuousOn (fun p : Euc 2 => (ρ a)⁻¹ • (p - c a)) (Metric.closedBall (c a) (ρ a)) :=
        ((continuous_id.sub continuous_const).const_smul (ρ a)⁻¹).continuousOn
      rw [continuousOn_iff_continuous_domRestrict] at hval ⊢
      refine Continuous.subtype_mk ?_ _
      exact hval.congr fun p => by
        change (ρ a)⁻¹ • (p.1 - c a) = (g_a p.1).1
        dsimp only [g_a]; simp only [p.2, ↓reduceDIte]; rfl
    exact ((D a).continuous.comp_continuousOn hga_cont).congr fun p hp => by
      rw [hf_on_ball a p hp]; change D a (toD2 a p hp) = D a (g_a p)
      dsimp only [g_a]; simp only [hp, ↓reduceDIte]
  have hCov : parabLens2D = K_out ∪ ⋃ a : Fin N, Metric.closedBall (c a) (ρ a) := by
    ext p; constructor
    · intro hp
      by_cases hb : ∃ a : Fin N, p ∈ Metric.ball (c a) (ρ a)
      · rcases hb with ⟨a, ha⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨a, Metric.ball_subset_closedBall ha⟩)
      · exact Or.inl ⟨hp, fun h => hb (Set.mem_iUnion.mp h)⟩
    · rintro (⟨hp, _⟩ | hU)
      · exact hp
      · rcases Set.mem_iUnion.mp hU with ⟨a, ha⟩
        exact parabLensInt2D_subset_parabLens2D (hsub a ha)
  have hf_cont : ContinuousOn f parabLens2D := by
    rw [hCov]
    exact hKout_cont.union_of_isClosed
      (s32c_continuousOn_biUnion_fin (fun a => Metric.isClosed_closedBall) hBall_cont)
      hKout_cl (isClosed_iUnion_of_finite fun a => Metric.isClosed_closedBall)
  refine ⟨f, hf_cont, fun p hp hout => hf_out p ⟨hp, fun h => by
    rcases Set.mem_iUnion.mp h with ⟨a, ha⟩; exact hout a ha⟩,
    fun p hp => hf_out p ⟨⟨hp.1, by rcases hp.2 with h | h <;> constructor <;> nlinarith [sq_nonneg (p 0), abs_le.mp hp.1]⟩, fun h => by
      rcases Set.mem_iUnion.mp h with ⟨a, ha⟩
      have hint := hsub a (Metric.ball_subset_closedBall ha)
      rcases hp.2 with hbot | htop
      · linarith [hint.2.1]
      · linarith [hint.2.2]⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [hCov] at hp
  rcases hp with hK | hB
  · left; exact ⟨p, hK, (hf_out p hK).symm⟩
  · right
    rcases Set.mem_iUnion.mp hB with ⟨a, ha⟩
    exact Set.mem_iUnion.mpr ⟨a, toD2 a p ha, (hf_on_ball a p ha).symm⟩

end CutAndCapMany

/-! ## Section 2: Zero-`D₂` Cylinder Commutator Cap -/

section CylinderCommutatorCap

variable {X : Type*} [TopologicalSpace X]

/-- **Zero-`D₂` Cylinder Commutator Cap (`s32c_cylinder_commutator_cap`)**:
Given a continuous map `F : BoundaryS1 × ℝ → X` and a **SINGLE** capping disc `D_mer : C(ClosedD2, X)`
for its top and bottom circles `y = ±π`, and ANY continuous nonvanishing loop
`p_in : C(BoundaryS1, Euc 2)` inside `[-π, π]² \ {0}`, constructs a continuous disc
`D_out : C(ClosedD2, X)` bounding `z ↦ F (r2bUnitCircle ((p_in z) 0), (p_in z) 1)` whose image
lies strictly inside the radial expansion of `p_in` to `∂([-π, π]²)`, the antipodal meridian line
`F '' ({torusAntiE0} × [-π, π])`, and `Set.range D_mer`! -/
theorem s32c_cylinder_commutator_cap
    (F : C(BoundaryS1 × ℝ, X)) (D_mer : C(ClosedD2, X))
    (hTop : ∀ z : BoundaryS1, F (z, Real.pi) = D_mer (boundaryS1ToD2 z))
    (hBot : ∀ z : BoundaryS1, F (z, -Real.pi) = D_mer (boundaryS1ToD2 z))
    (p_in : C(BoundaryS1, Euc 2))
    (hp_ne : ∀ z : BoundaryS1, p_in z ≠ 0) :
    ∃ D_out : C(ClosedD2, X),
      (∀ z : BoundaryS1, D_out (boundaryS1ToD2 z) = F (r2bUnitCircle ((p_in z) 0), (p_in z) 1)) ∧
      Set.range D_out ⊆
        (F '' {q : BoundaryS1 × ℝ | ∃ (z : BoundaryS1) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
          let v := ((1 - t) + t * (Real.pi / max |(p_in z) 0| |(p_in z) 1|)) • p_in z
          q = (r2bUnitCircle (v 0), v 1)}) ∪
        (F '' (({r2bUnitCircle Real.pi} : Set BoundaryS1) ×ˢ Set.Icc (-Real.pi) Real.pi)) ∪
        Set.range D_mer := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmax_pos : ∀ z : BoundaryS1, 0 < max |(p_in z) 0| |(p_in z) 1| := fun z => by
    by_contra hle; push Not at hle
    have h0 : (p_in z) 0 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
    have h1 : (p_in z) 1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
    exact hp_ne z (by ext i; fin_cases i <;> assumption)
  let lam : BoundaryS1 → ℝ := fun z => Real.pi / max |(p_in z) 0| |(p_in z) 1|
  have hlam_c : Continuous lam :=
    continuous_const.div
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp p_in.continuous).abs).max
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp p_in.continuous).abs))
      (fun z => (hmax_pos z).ne')
  let Psq : BoundaryS1 → Euc 2 := fun z => lam z • p_in z
  have hPsq_c : Continuous Psq := hlam_c.smul p_in.continuous
  have hPsq_abs : ∀ z : BoundaryS1, |(Psq z) 0| ≤ Real.pi ∧ |(Psq z) 1| ≤ Real.pi := fun z => by
    have hlp : 0 < lam z := div_pos hpi (hmax_pos z)
    constructor
    · change |lam z * (p_in z) 0| ≤ Real.pi
      rw [abs_mul, abs_of_pos hlp, div_mul_eq_mul_div, div_le_iff₀ (hmax_pos z)]
      nlinarith [le_max_left |(p_in z) 0| |(p_in z) 1|]
    · change |lam z * (p_in z) 1| ≤ Real.pi
      rw [abs_mul, abs_of_pos hlp, div_mul_eq_mul_div, div_le_iff₀ (hmax_pos z)]
      nlinarith [le_max_right |(p_in z) 0| |(p_in z) 1|]
  have hPsq_max : ∀ z : BoundaryS1, max |(Psq z) 0| |(Psq z) 1| = Real.pi := fun z => by
    have hlp : 0 < lam z := div_pos hpi (hmax_pos z)
    have h0 : |(Psq z) 0| = lam z * |(p_in z) 0| := by
      simp only [Psq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hlp]
    have h1 : |(Psq z) 1| = lam z * |(p_in z) 1| := by
      simp only [Psq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hlp]
    rw [h0, h1, ← mul_max_of_nonneg _ _ hlp.le]
    dsimp only [lam]; exact div_mul_cancel₀ Real.pi (hmax_pos z).ne'
  -- Homotopy 1: radial expansion in `[-π, π]²` from `p_in z` to `Psq z ∈ ∂([-π, π]²)`.
  let vFun : unitInterval × BoundaryS1 → Euc 2 :=
    fun p => ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * lam p.2) • p_in p.2
  have hvFun_c : Continuous vFun :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul (hlam_c.comp continuous_snd))).smul
      (p_in.continuous.comp continuous_snd))
  let H₁ : C(unitInterval × BoundaryS1, X) :=
    ⟨fun p => F (r2bUnitCircle ((vFun p) 0), (vFun p) 1),
     F.continuous.comp
       ((r2bUnitCircle_continuous.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hvFun_c)).prodMk
         ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hvFun_c))⟩
  -- Homotopy 2: contract top & bottom edges `|y| = π` across `D_mer` to `antiD2`, keeping `|x| = π` fixed!
  let antiS1 : BoundaryS1 := r2bUnitCircle Real.pi
  let antiD2 : ClosedD2 := boundaryS1ToD2 antiS1
  have hanti_neg : r2bUnitCircle (-Real.pi) = antiS1 :=
    Subtype.ext (by rw [r2bUnitCircle_neg_pi, r2bUnitCircle_pi])
  let segD2 : unitInterval × ℝ → ClosedD2 := fun p =>
    ⟨(1 - (p.1 : ℝ)) • (r2bUnitCircle p.2 : Euc 2) + (p.1 : ℝ) • (antiD2 : Euc 2), by
      rw [mem_closedBall_zero_iff]
      calc ‖(1 - (p.1 : ℝ)) • (r2bUnitCircle p.2 : Euc 2) + (p.1 : ℝ) • (antiD2 : Euc 2)‖
          ≤ ‖(1 - (p.1 : ℝ)) • (r2bUnitCircle p.2 : Euc 2)‖ + ‖(p.1 : ℝ) • (antiD2 : Euc 2)‖ := norm_add_le _ _
        _ = (1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * 1 := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [p.1.2.2]),
              Real.norm_of_nonneg p.1.2.1, norm_eq_one_of_boundaryS1 (r2bUnitCircle p.2),
              show ‖(antiD2 : Euc 2)‖ = 1 from norm_eq_one_of_boundaryS1 antiS1]
        _ = 1 := by ring⟩
  have hseg_c : Continuous segD2 :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (r2bUnitCircle_continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).subtype_mk _
  have hseg_corner : ∀ (t : unitInterval) (θ : ℝ), |θ| = Real.pi → segD2 (t, θ) = antiD2 := fun t θ hθ => by
    apply Subtype.ext
    have huc : (r2bUnitCircle θ : Euc 2) = (antiD2 : Euc 2) := by
      rcases (abs_eq hpi.le).mp hθ with rfl | rfl
      · rfl
      · exact congrArg Subtype.val hanti_neg
    change (1 - (t : ℝ)) • (r2bUnitCircle θ : Euc 2) + (t : ℝ) • (antiD2 : Euc 2) = (antiD2 : Euc 2)
    rw [huc, ← add_smul, sub_add_cancel, one_smul]
  let H₂_fun : unitInterval × BoundaryS1 → X := fun p =>
    if |(Psq p.2) 1| = Real.pi then D_mer (segD2 (p.1, (Psq p.2) 0)) else F (antiS1, (Psq p.2) 1)
  have hH₂_c : Continuous H₂_fun := by
    let S₁ : Set (unitInterval × BoundaryS1) := {p | |(Psq p.2) 1| = Real.pi}
    let S₂ : Set (unitInterval × BoundaryS1) := {p | |(Psq p.2) 0| = Real.pi}
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext p; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      rcases max_choice |(Psq p.2) 0| |(Psq p.2) 1| with hm | hm
      · exact Or.inr (hm.symm.trans (hPsq_max p.2))
      · exact Or.inl (hm.symm.trans (hPsq_max p.2))
    rw [← continuousOn_univ, ← hcov]
    have hS1_cl : IsClosed S₁ :=
      isClosed_eq (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (hPsq_c.comp continuous_snd)).abs) continuous_const
    have hS2_cl : IsClosed S₂ :=
      isClosed_eq (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (hPsq_c.comp continuous_snd)).abs) continuous_const
    have h1 : ContinuousOn H₂_fun S₁ :=
      (D_mer.continuous.comp (hseg_c.comp (continuous_fst.prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (hPsq_c.comp continuous_snd))))).continuousOn.congr
        fun p hp => by
          change (if |(Psq p.2) 1| = Real.pi then D_mer (segD2 (p.1, (Psq p.2) 0)) else F (antiS1, (Psq p.2) 1)) = _
          split_ifs with h1'
          · rfl
          · exact (h1' hp).elim
    have h2 : ContinuousOn H₂_fun S₂ :=
      (F.continuous.comp (continuous_const.prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (hPsq_c.comp continuous_snd)))).continuousOn.congr
        fun p hp => by
          change (if |(Psq p.2) 1| = Real.pi then D_mer (segD2 (p.1, (Psq p.2) 0)) else F (antiS1, (Psq p.2) 1)) =
            F (antiS1, (Psq p.2) 1)
          split_ifs with h1'
          · rw [hseg_corner p.1 ((Psq p.2) 0) hp]
            rcases (abs_eq hpi.le).mp h1' with hy | hy
            · rw [hy]; exact (hTop antiS1).symm
            · rw [hy]; exact (hBot antiS1).symm
          · rfl
    exact h1.union_of_isClosed h2 hS1_cl hS2_cl
  let H₂ : C(unitInterval × BoundaryS1, X) := ⟨H₂_fun, hH₂_c⟩
  -- Homotopy 3: contract the vertical loop `z ↦ F (antiS1, (Psq z) 1)` straight to `F (antiS1, Real.pi)`!
  let H₃ : C(unitInterval × BoundaryS1, X) :=
    ⟨fun p => F (antiS1, (1 - (p.1 : ℝ)) * (Psq p.2) 1 + (p.1 : ℝ) * Real.pi),
     F.continuous.comp (continuous_const.prodMk
       (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
         ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (hPsq_c.comp continuous_snd))).add
         ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))⟩
  have h12 : ∀ z : BoundaryS1, H₁ (1, z) = H₂ (0, z) := fun z => by
    have hv1 : vFun (1, z) = Psq z := by dsimp only [vFun, Psq]; simp
    change F (r2bUnitCircle ((vFun (1, z)) 0), (vFun (1, z)) 1) = H₂_fun (0, z)
    rw [hv1]; dsimp only [H₂_fun]
    split_ifs with hy
    · have hs0 : segD2 (0, (Psq z) 0) = boundaryS1ToD2 (r2bUnitCircle ((Psq z) 0)) := by
        apply Subtype.ext; dsimp only [segD2]; simp [boundaryS1ToD2]
      rw [hs0]
      rcases (abs_eq hpi.le).mp hy with hy' | hy'
      · rw [hy']; exact hTop _
      · rw [hy']; exact hBot _
    · have hx : |(Psq z) 0| = Real.pi := by
        rcases max_choice |(Psq z) 0| |(Psq z) 1| with hm | hm
        · exact hm.symm.trans (hPsq_max z)
        · exact False.elim (hy (hm.symm.trans (hPsq_max z)))
      rcases (abs_eq hpi.le).mp hx with hx' | hx'
      · rw [hx']
      · rw [hx', hanti_neg]
  have h23 : ∀ z : BoundaryS1, H₂ (1, z) = H₃ (0, z) := fun z => by
    change H₂_fun (1, z) = F (antiS1, (1 - (0 : ℝ)) * (Psq z) 1 + (0 : ℝ) * Real.pi)
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    dsimp only [H₂_fun]
    split_ifs with hy
    · have hs1 : segD2 (1, (Psq z) 0) = antiD2 := by apply Subtype.ext; dsimp only [segD2]; simp
      rw [hs1]
      rcases (abs_eq hpi.le).mp hy with hy' | hy'
      · rw [hy']; exact (hTop antiS1).symm
      · rw [hy']; exact (hBot antiS1).symm
    · rfl
  obtain ⟨H₁₂, hH12_0, hH12_1, hH12_sub⟩ := r2b_homotopy_trans H₁ H₂ h12
  obtain ⟨H_all, hHall_0, hHall_1, hHall_sub⟩ :=
    r2b_homotopy_trans H₁₂ H₃ (fun z => (hH12_1 z).trans (h23 z))
  let D_const : C(ClosedD2, X) := ContinuousMap.const ClosedD2 (F (antiS1, Real.pi))
  let γ_in : C(BoundaryS1, X) :=
    ⟨fun z => F (r2bUnitCircle ((p_in z) 0), (p_in z) 1),
     F.continuous.comp
       ((r2bUnitCircle_continuous.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp p_in.continuous)).prodMk
         ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp p_in.continuous))⟩
  have hHall_0_eq : ∀ z : BoundaryS1, H_all (0, z) = γ_in z := fun z => by
    rw [hHall_0 z, hH12_0 z]
    change F (r2bUnitCircle ((vFun (0, z)) 0), (vFun (0, z)) 1) = F (r2bUnitCircle ((p_in z) 0), (p_in z) 1)
    have hv0 : vFun (0, z) = p_in z := by dsimp only [vFun]; simp
    rw [hv0]
  have hHall_1_eq : ∀ z : BoundaryS1, H_all (1, z) = D_const (boundaryS1ToD2 z) := fun z => by
    rw [hHall_1 z]
    change F (antiS1, (1 - (1 : ℝ)) * (Psq z) 1 + (1 : ℝ) * Real.pi) = F (antiS1, Real.pi)
    simp
  obtain ⟨D_out, hDout_bdry, hDout_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_const γ_in H_all hHall_0_eq hHall_1_eq
  refine ⟨D_out, hDout_bdry, ?_⟩
  rintro _ ⟨w, rfl⟩
  rcases hDout_sub w with ⟨w', hw'⟩ | hHmem
  · left; right
    refine ⟨(antiS1, Real.pi), ⟨rfl, ⟨by linarith, le_rfl⟩⟩, hw'⟩
  · rcases hHall_sub hHmem with h12m | ⟨⟨t, z⟩, hEq⟩
    · rcases hH12_sub h12m with ⟨⟨t, z⟩, hEq⟩ | ⟨⟨t, z⟩, hEq⟩
      · left; left
        exact ⟨(r2bUnitCircle ((vFun (t, z)) 0), (vFun (t, z)) 1), ⟨z, t.1, t.2.1, t.2.2, rfl⟩, hEq⟩
      · rw [← hEq]
        change H₂_fun (t, z) ∈ _
        dsimp only [H₂_fun]
        split_ifs
        · right; exact ⟨_, rfl⟩
        · left; right
          exact ⟨(antiS1, (Psq z) 1), ⟨rfl, abs_le.mp (hPsq_abs z).2⟩, rfl⟩
    · left; right
      have hy_bd := abs_le.mp (hPsq_abs z).2
      refine ⟨(antiS1, (1 - (t : ℝ)) * (Psq z) 1 + (t : ℝ) * Real.pi),
        ⟨rfl, ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩⟩, hEq⟩

end CylinderCommutatorCap

/-! ## Section 3: Global Continuous Radial Push-Out on a Smooth 4D Handle Chart -/

section RadialPushChart

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Piecewise-linear continuous radial bump `ρ_rad : ℝ → ℝ`:
identity on `[0, c_min / 2]` and `[1 + 2 * ε, ∞)`, strictly mapping `[c_min, 1 + ε]` into
`[1 + ε, 1 + 2 * ε)`, and satisfying `s ≤ ρ_rad s` everywhere! -/
def s32cRadialStretch (c_min ε s : ℝ) : ℝ :=
  if s ≤ c_min / 2 then s
  else if s ≤ c_min then
    c_min / 2 + ((s - c_min / 2) / (c_min / 2)) * (1 + ε - c_min / 2)
  else if s ≤ 1 + 2 * ε then
    (1 + ε) + ((s - c_min) / (1 + 2 * ε - c_min)) * ε
  else s

lemma s32cRadialStretch_continuous {c_min ε : ℝ} (hc0 : 0 < c_min) (hc1 : c_min ≤ 1) (hε0 : 0 < ε) :
    Continuous (s32cRadialStretch c_min ε) := by
  have hc2 : c_min / 2 ≠ 0 := (half_pos hc0).ne'
  have hden : 1 + 2 * ε - c_min ≠ 0 := by linarith
  have h1 : ContinuousOn (s32cRadialStretch c_min ε) (Set.Iic (c_min / 2)) :=
    continuous_id.continuousOn.congr fun s hs => by
      change s32cRadialStretch c_min ε s = s
      have hs' : s ≤ c_min / 2 := hs
      simp [s32cRadialStretch, hs']
  have h2 : ContinuousOn (s32cRadialStretch c_min ε) (Set.Icc (c_min / 2) c_min) := by
    have hlin : Continuous (fun s : ℝ => c_min / 2 + ((s - c_min / 2) / (c_min / 2)) * (1 + ε - c_min / 2)) :=
      continuous_const.add (((continuous_id.sub continuous_const).div_const _).mul continuous_const)
    refine hlin.continuousOn.congr fun s hs => ?_
    unfold s32cRadialStretch
    by_cases hle : s ≤ c_min / 2
    · simp only [hle, ↓reduceIte]
      have heq : s = c_min / 2 := le_antisymm hle hs.1
      rw [heq]; simp
    · simp only [hle, hs.2, ↓reduceIte]
  have h3 : ContinuousOn (s32cRadialStretch c_min ε) (Set.Icc c_min (1 + 2 * ε)) := by
    have hlin : Continuous (fun s : ℝ => (1 + ε) + ((s - c_min) / (1 + 2 * ε - c_min)) * ε) :=
      continuous_const.add (((continuous_id.sub continuous_const).div_const _).mul continuous_const)
    refine hlin.continuousOn.congr fun s hs => ?_
    unfold s32cRadialStretch
    split_ifs with hle1 hle2 hle3
    · linarith [hs.1]
    · have heq : s = c_min := le_antisymm hle2 hs.1
      rw [heq, show c_min - c_min / 2 = c_min / 2 by ring, div_self hc2]; ring
    · rfl
    · exact (hle3 hs.2).elim
  have h4 : ContinuousOn (s32cRadialStretch c_min ε) (Set.Ici (1 + 2 * ε)) :=
    continuous_id.continuousOn.congr fun s hs => by
      have hs' : 1 + 2 * ε ≤ s := hs
      change s32cRadialStretch c_min ε s = s
      unfold s32cRadialStretch
      split_ifs with hle1 hle2 hle3
      · linarith
      · linarith
      · have heq : s = 1 + 2 * ε := le_antisymm hle3 hs'
        rw [heq, div_self hden]; ring
      · rfl
  have hcov : (Set.Iic (c_min / 2) ∪ Set.Icc (c_min / 2) c_min) ∪
      (Set.Icc c_min (1 + 2 * ε) ∪ Set.Ici (1 + 2 * ε)) = Set.univ := by
    ext s; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    by_cases a : s ≤ c_min / 2
    · exact Or.inl (Or.inl a)
    · by_cases b : s ≤ c_min
      · exact Or.inl (Or.inr ⟨by linarith, b⟩)
      · by_cases c : s ≤ 1 + 2 * ε
        · exact Or.inr (Or.inl ⟨by linarith, c⟩)
        · exact Or.inr (Or.inr (by linarith))
  rw [← continuousOn_univ, ← hcov]
  exact (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed
    (h3.union_of_isClosed h4 isClosed_Icc isClosed_Ici)
    (isClosed_Iic.union isClosed_Icc) (isClosed_Icc.union isClosed_Ici)

lemma s32cRadialStretch_ge_self {c_min ε s : ℝ} (hc0 : 0 < c_min) (hc1 : c_min ≤ 1) (hε0 : 0 < ε) :
    s ≤ s32cRadialStretch c_min ε s := by
  unfold s32cRadialStretch
  split_ifs with h1 h2 h3
  · exact le_rfl
  · have hpos : 0 < c_min / 2 := half_pos hc0
    have hge1 : 1 ≤ (1 + ε - c_min / 2) / (c_min / 2) := (one_le_div hpos).mpr (by linarith)
    have hmul : s - c_min / 2 ≤ (s - c_min / 2) * ((1 + ε - c_min / 2) / (c_min / 2)) :=
      le_mul_of_one_le_right (by linarith) hge1
    have hrw : (s - c_min / 2) / (c_min / 2) * (1 + ε - c_min / 2) =
        (s - c_min / 2) * ((1 + ε - c_min / 2) / (c_min / 2)) := by ring
    linarith
  · have hpos : 0 < 1 + 2 * ε - c_min := by linarith
    have hmul_eq : ((1 + ε) + (s - c_min) / (1 + 2 * ε - c_min) * ε - s) * (1 + 2 * ε - c_min) =
        (1 + 2 * ε - s) * (1 + ε - c_min) := by
      have hdiv : (s - c_min) / (1 + 2 * ε - c_min) * (1 + 2 * ε - c_min) = s - c_min :=
        div_mul_cancel₀ _ hpos.ne'
      linear_combination ε * hdiv
    have hnn : 0 ≤ (1 + 2 * ε - s) * (1 + ε - c_min) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · exact le_rfl

lemma s32cRadialStretch_lt_top {c_min ε s : ℝ} (hc0 : 0 < c_min) (hc1 : c_min ≤ 1) (hε0 : 0 < ε)
    (hs : s < 1 + 2 * ε) : s32cRadialStretch c_min ε s < 1 + 2 * ε := by
  unfold s32cRadialStretch
  split_ifs with h1 h2 h3
  · linarith
  · have hpos : 0 < c_min / 2 := half_pos hc0
    have hle1 : (s - c_min / 2) / (c_min / 2) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    nlinarith
  · have hpos : 0 < 1 + 2 * ε - c_min := by linarith
    have hlt1 : (s - c_min) / (1 + 2 * ε - c_min) < 1 := (div_lt_one hpos).mpr (by linarith)
    nlinarith
  · exact False.elim (h3 hs.le)

lemma s32cRadialStretch_mem_shell {c_min ε s : ℝ} (hc0 : 0 < c_min) (hc1 : c_min ≤ 1) (hε0 : 0 < ε)
    (hs_lo : c_min ≤ s) (hs_hi : s ≤ 1 + ε) :
    1 + ε ≤ s32cRadialStretch c_min ε s ∧ s32cRadialStretch c_min ε s < 1 + 2 * ε := by
  refine ⟨?_, s32cRadialStretch_lt_top hc0 hc1 hε0 (by linarith)⟩
  unfold s32cRadialStretch
  split_ifs with h1 h2 h3
  · linarith
  · have heq : s = c_min := le_antisymm h2 hs_lo
    rw [heq, show c_min - c_min / 2 = c_min / 2 by ring, div_self (half_pos hc0).ne']; linarith
  · have hpos : 0 < 1 + 2 * ε - c_min := by linarith
    have hnonneg : 0 ≤ (s - c_min) / (1 + 2 * ε - c_min) * ε :=
      mul_nonneg (div_nonneg (by linarith) hpos.le) hε0.le
    linarith
  · linarith

lemma s32cRadialStretch_eq_self_small {c_min ε s : ℝ} (hs : s ≤ c_min / 2) :
    s32cRadialStretch c_min ε s = s := by
  unfold s32cRadialStretch; split_ifs with h
  · rfl
  · exact (h hs).elim

lemma s32cRadialStretch_eq_self_large {c_min ε s : ℝ} (hc0 : 0 < c_min) (hc1 : c_min ≤ 1) (hε0 : 0 < ε)
    (hs : 1 + 2 * ε ≤ s) : s32cRadialStretch c_min ε s = s := by
  unfold s32cRadialStretch
  split_ifs with h1 h2 h3
  · linarith
  · linarith
  · have heq : s = 1 + 2 * ε := le_antisymm h3 hs
    rw [heq, div_self (by linarith : 1 + 2 * ε - c_min ≠ 0)]; ring
  · rfl

/-- **Global Continuous Radial Push-Out on a Smooth Regular 4D Chart (`s32c_radial_push_handle_chart`)**:
Given a smooth regular 4D chart `F : Euc4 → M` on open `UF`, injective on an open set `V_big ⊆ UF`
containing compact `K_supp := euc2ProdToEuc4 '' (K_big ×ˢ closedBall 0 (1 + 2 * ε))` with
`K_u ⊆ interior K_big` (`K_u` closed), constructs a globally continuous map `Ψ : M → M` that:
1. fixes `M \ F '' K_supp` pointwise and maps `F '' K_supp` into itself,
2. fixes every `F (u, v)` with `u ∈ K_big, ‖v‖ ≤ c_min / 2`,
3. scales every `v ≠ 0` radially outward by a factor `≥ 1` (keeping `u` fixed and `‖v'‖ < 1 + 2 * ε` when `‖v‖ < 1 + 2 * ε`),
4. pushes EVERY `F (u, v)` with `u ∈ K_u` and `c_min ≤ ‖v‖ ≤ 1 + ε` strictly into `1 + ε ≤ ‖v'‖ < 1 + 2 * ε`! -/
theorem s32c_radial_push_handle_chart
    {F : Euc4 → M} {UF V_big : Set Euc4}
    (hUF_open : IsOpen UF) (hV_open : IsOpen V_big) (hV_sub : V_big ⊆ UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hF_inj : Set.InjOn F V_big)
    {K_u K_big : Set (Euc 2)} (hKu_cl : IsClosed K_u) (hKbig_cpt : IsCompact K_big)
    (hKu_sub : K_u ⊆ interior K_big)
    {c_min ε : ℝ} (hc0 : 0 < c_min) (hc1 : c_min ≤ 1) (hε0 : 0 < ε)
    (hKsupp_sub : euc2ProdToEuc4 '' (K_big ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ V_big) :
    let K_supp : Set Euc4 := euc2ProdToEuc4 '' (K_big ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
    ∃ (Ψ : M → M) (scale : Euc 2 → Euc 2 → ℝ),
      Continuous Ψ ∧
      Continuous (fun p : Euc 2 × Euc 2 => scale p.1 p.2) ∧
      (∀ y, y ∉ F '' K_supp → Ψ y = y) ∧
      (∀ y ∈ F '' K_supp, Ψ y ∈ F '' K_supp) ∧
      (∀ u ∈ K_big, ∀ v : Euc 2, ‖v‖ ≤ c_min / 2 → Ψ (F (euc2ProdToEuc4 (u, v))) = F (euc2ProdToEuc4 (u, v))) ∧
      (∀ u ∈ K_big, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε →
        1 ≤ scale u v ∧
          (‖v‖ < 1 + 2 * ε → scale u v * ‖v‖ < 1 + 2 * ε) ∧
          Ψ (F (euc2ProdToEuc4 (u, v))) = F (euc2ProdToEuc4 (u, scale u v • v))) ∧
      (∀ u ∈ K_u, ∀ v : Euc 2, c_min ≤ ‖v‖ → ‖v‖ ≤ 1 + ε →
        1 ≤ scale u v ∧ 1 + ε ≤ scale u v * ‖v‖ ∧ scale u v * ‖v‖ < 1 + 2 * ε ∧
          Ψ (F (euc2ProdToEuc4 (u, v))) = F (euc2ProdToEuc4 (u, scale u v • v))) := by
  classical
  intro K_supp
  -- Continuous bump `χ : Euc 2 → ℝ` with `χ = 1` on `K_u`, `χ = 0` outside `interior K_big`:
  let U_c : Set (Euc 2) := (interior K_big)ᶜ
  have hUc_cl : IsClosed U_c := isOpen_interior.isClosed_compl
  have hKu_disj_Uc : Disjoint K_u U_c := Set.disjoint_compl_right_iff_subset.mpr hKu_sub
  let χ : Euc 2 → ℝ := fun u =>
    if K_u = ∅ then 0
    else if U_c = ∅ then 1
    else Metric.infDist u U_c / (Metric.infDist u K_u + Metric.infDist u U_c)
  have hχ_bounds : ∀ u : Euc 2, 0 ≤ χ u ∧ χ u ≤ 1 := fun u => by
    dsimp only [χ]; split_ifs with h1 h2
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · have d1 : 0 ≤ Metric.infDist u K_u := Metric.infDist_nonneg
      have d2 : 0 ≤ Metric.infDist u U_c := Metric.infDist_nonneg
      have hpos : 0 < Metric.infDist u K_u + Metric.infDist u U_c := by
        by_contra hle; push Not at hle
        have h10 : Metric.infDist u K_u = 0 := le_antisymm (by linarith) d1
        have h20 : Metric.infDist u U_c = 0 := le_antisymm (by linarith) d2
        have hne1 : K_u.Nonempty := Set.nonempty_iff_ne_empty.mpr h1
        have hne2 : U_c.Nonempty := Set.nonempty_iff_ne_empty.mpr h2
        have hu1 : u ∈ K_u := (hKu_cl.mem_iff_infDist_zero hne1).mpr h10
        have hu2 : u ∈ U_c := (hUc_cl.mem_iff_infDist_zero hne2).mpr h20
        exact Set.disjoint_left.mp hKu_disj_Uc hu1 hu2
      exact ⟨div_nonneg d2 hpos.le, (div_le_one hpos).mpr (by linarith)⟩
  have hχ_cont : Continuous χ := by
    dsimp only [χ]; split_ifs with h1 h2
    · exact continuous_const
    · exact continuous_const
    · refine (Metric.continuous_infDist_pt U_c).div
        ((Metric.continuous_infDist_pt K_u).add (Metric.continuous_infDist_pt U_c)) fun u h0 => ?_
      have d1 : 0 ≤ Metric.infDist u K_u := Metric.infDist_nonneg
      have d2 : 0 ≤ Metric.infDist u U_c := Metric.infDist_nonneg
      have h10 : Metric.infDist u K_u = 0 := by linarith
      have h20 : Metric.infDist u U_c = 0 := by linarith
      have hu1 : u ∈ K_u := (hKu_cl.mem_iff_infDist_zero (Set.nonempty_iff_ne_empty.mpr h1)).mpr h10
      have hu2 : u ∈ U_c := (hUc_cl.mem_iff_infDist_zero (Set.nonempty_iff_ne_empty.mpr h2)).mpr h20
      exact Set.disjoint_left.mp hKu_disj_Uc hu1 hu2
  have hχ_one : ∀ u ∈ K_u, χ u = 1 := fun u hu => by
    have hne : K_u ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨u, hu⟩
    dsimp only [χ]; split_ifs with h1 h2
    · exact (hne h1).elim
    · rfl
    · have h0 : Metric.infDist u K_u = 0 := Metric.infDist_zero_of_mem hu
      have hpos : Metric.infDist u U_c ≠ 0 := fun hz =>
        Set.disjoint_left.mp hKu_disj_Uc hu ((hUc_cl.mem_iff_infDist_zero (Set.nonempty_iff_ne_empty.mpr h2)).mpr hz)
      rw [h0, zero_add, div_self hpos]
  have hχ_zero : ∀ u, u ∉ interior K_big → χ u = 0 := fun u hu => by
    have huU : u ∈ U_c := hu
    have hne : U_c ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨u, huU⟩
    by_cases h1 : K_u = ∅
    · simp [χ, h1]
    · simp [χ, h1, hne, Metric.infDist_zero_of_mem huU]
  -- Continuous radial scale factor `scale (u, v) ≥ 1`, equal to `1` on `{‖v‖ ≤ c_min / 2}` and outside `K_supp`!
  let scale : Euc 2 → Euc 2 → ℝ := fun u v =>
    if ‖v‖ ≤ c_min / 2 then 1
    else ((1 - χ u) * ‖v‖ + χ u * s32cRadialStretch c_min ε ‖v‖) / ‖v‖
  have hscale_cont : Continuous (fun p : Euc 2 × Euc 2 => scale p.1 p.2) := by
    let A : Set (Euc 2 × Euc 2) := {p | ‖p.2‖ ≤ c_min / 2}
    let B : Set (Euc 2 × Euc 2) := {p | c_min / 2 ≤ ‖p.2‖}
    have hcov : A ∪ B = Set.univ := by
      ext p; simp only [A, B, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    have hA_cl : IsClosed A := isClosed_le continuous_snd.norm continuous_const
    have hB_cl : IsClosed B := isClosed_le continuous_const continuous_snd.norm
    have hA_c : ContinuousOn (fun p : Euc 2 × Euc 2 => scale p.1 p.2) A :=
      continuous_const.continuousOn.congr fun p hp => by
        change scale p.1 p.2 = 1; dsimp only [scale]; split_ifs with h
        · rfl
        · exact (h hp).elim
    have hB_c : ContinuousOn (fun p : Euc 2 × Euc 2 => scale p.1 p.2) B := by
      have hnum_c : Continuous (fun p : Euc 2 × Euc 2 =>
          (1 - χ p.1) * ‖p.2‖ + χ p.1 * s32cRadialStretch c_min ε ‖p.2‖) :=
        ((continuous_const.sub (hχ_cont.comp continuous_fst)).mul continuous_snd.norm).add
          ((hχ_cont.comp continuous_fst).mul
            ((s32cRadialStretch_continuous hc0 hc1 hε0).comp continuous_snd.norm))
      have hdiv_c : ContinuousOn (fun p : Euc 2 × Euc 2 =>
          ((1 - χ p.1) * ‖p.2‖ + χ p.1 * s32cRadialStretch c_min ε ‖p.2‖) / ‖p.2‖) B :=
        hnum_c.continuousOn.div continuous_snd.norm.continuousOn fun p hp => by
          have : 0 < ‖p.2‖ := lt_of_lt_of_le (half_pos hc0) hp
          exact this.ne'
      refine hdiv_c.congr fun p hp => ?_
      dsimp only [scale]; split_ifs with hle
      · rw [s32cRadialStretch_eq_self_small hle]
        have hpos : ‖p.2‖ ≠ 0 := by linarith [half_pos hc0, show c_min / 2 ≤ ‖p.2‖ from hp]
        field_simp [hpos]; ring
      · rfl
    exact hA_c.union_of_isClosed hB_c hA_cl hB_cl
  have hscale_ge1 : ∀ u v : Euc 2, 1 ≤ scale u v := fun u v => by
    dsimp only [scale]; split_ifs with hle
    · exact le_rfl
    · have hv : 0 < ‖v‖ := lt_of_lt_of_le (half_pos hc0) (not_le.mp hle).le
      rw [one_le_div hv]
      have hge := s32cRadialStretch_ge_self (s := ‖v‖) hc0 hc1 hε0
      nlinarith [(hχ_bounds u).1]
  have hscale_mul_lt : ∀ u v : Euc 2, ‖v‖ < 1 + 2 * ε → scale u v * ‖v‖ < 1 + 2 * ε := fun u v hv => by
    dsimp only [scale]; split_ifs with hle
    · linarith
    · have hvpos : 0 < ‖v‖ := lt_of_lt_of_le (half_pos hc0) (not_le.mp hle).le
      rw [div_mul_cancel₀ _ hvpos.ne']
      have hlt := s32cRadialStretch_lt_top hc0 hc1 hε0 hv
      by_cases hχ0 : χ u = 0
      · rw [hχ0]; linarith
      · have hχpos : 0 < χ u := lt_of_le_of_ne (hχ_bounds u).1 (Ne.symm hχ0)
        nlinarith [(hχ_bounds u).2, hv, hlt]
  have hscale_mul_le : ∀ u v : Euc 2, ‖v‖ ≤ 1 + 2 * ε → scale u v * ‖v‖ ≤ 1 + 2 * ε := fun u v hv => by
    rcases lt_or_eq_of_le hv with hlt | heq
    · exact (hscale_mul_lt u v hlt).le
    · dsimp only [scale]; split_ifs with hle
      · linarith
      · rw [s32cRadialStretch_eq_self_large hc0 hc1 hε0 heq.ge]
        have hvpos : ‖v‖ ≠ 0 := by linarith
        rw [div_mul_cancel₀ _ hvpos]; linarith
  let G_rad : Euc4 → Euc4 := fun z =>
    let p := euc4ToEuc2Prod z
    euc2ProdToEuc4 (p.1, scale p.1 p.2 • p.2)
  have hGrad_cont : Continuous G_rad :=
    euc2ProdToEuc4CLM.continuous.comp
      (euc4FstCLM.continuous.prodMk
        ((hscale_cont.comp (euc4FstCLM.continuous.prodMk euc4SndCLM.continuous)).smul euc4SndCLM.continuous))
  have hGrad_id_outside : ∀ z, z ∉ K_supp → G_rad z = z := fun z hz => by
    let p := euc4ToEuc2Prod z
    have hnot : ¬ (p.1 ∈ K_big ∧ ‖p.2‖ ≤ 1 + 2 * ε) := fun h =>
      hz ⟨(p.1, p.2), ⟨h.1, mem_closedBall_zero_iff.mpr h.2⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    have hsc1 : scale p.1 p.2 = 1 := by
      by_cases h1 : p.1 ∈ interior K_big
      · have hle : ¬ ‖p.2‖ ≤ 1 + 2 * ε := fun h2 => hnot ⟨interior_subset h1, h2⟩
        have hgt_top : 1 + 2 * ε < ‖p.2‖ := not_le.mp hle
        dsimp only [scale]; split_ifs with hsm
        · linarith
        · rw [s32cRadialStretch_eq_self_large hc0 hc1 hε0 hgt_top.le]
          have hvpos : ‖p.2‖ ≠ 0 := by linarith
          field_simp [hvpos]; ring
      · dsimp only [scale]; split_ifs with hle
        · rfl
        · rw [hχ_zero p.1 h1]; simp only [sub_zero, one_mul, zero_mul, add_zero]
          exact div_self (lt_of_lt_of_le (half_pos hc0) (not_le.mp hle).le).ne'
    change euc2ProdToEuc4 (p.1, scale p.1 p.2 • p.2) = z
    rw [hsc1, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hGrad_mem_Ksupp : ∀ z ∈ K_supp, G_rad z ∈ K_supp := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    refine ⟨(u, scale u v • v), ⟨hu, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (hscale_ge1 u v))]
      exact hscale_mul_le u v (mem_closedBall_zero_iff.mp hv)
    · dsimp only [G_rad]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hGrad_mem_Vbig : ∀ z ∈ V_big, G_rad z ∈ V_big := fun z hz => by
    by_cases hK : z ∈ K_supp
    · exact hKsupp_sub (hGrad_mem_Ksupp z hK)
    · rw [hGrad_id_outside z hK]; exact hz
  -- Build global continuous `Ψ : M → M` by open-cover pasting on `F '' V_big` and `(F '' K_supp)ᶜ`!
  have hOpen_FV : IsOpen (F '' V_big) :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hUF_open hF_cd hF_bij hV_open hV_sub
  have hKsupp_cpt : IsCompact K_supp :=
    (hKbig_cpt.prod (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε))).image euc2ProdToEuc4CLM.continuous
  have hFK_cl : IsClosed (F '' K_supp) :=
    (hKsupp_cpt.image_of_continuousOn (hF_cd.continuousOn.mono (hKsupp_sub.trans hV_sub))).isClosed
  let Ψ : M → M := fun y =>
    if h : y ∈ F '' V_big then F (G_rad h.choose) else y
  have hΨ_on_V : ∀ z ∈ V_big, Ψ (F z) = F (G_rad z) := fun z hz => by
    have hmem : F z ∈ F '' V_big := ⟨z, hz, rfl⟩
    dsimp only [Ψ]; simp only [hmem, ↓reduceDIte]
    have heq : hmem.choose = z := hF_inj hmem.choose_spec.1 hz hmem.choose_spec.2
    rw [heq]
  have hΨ_outside : ∀ y, y ∉ F '' K_supp → Ψ y = y := fun y hy => by
    by_cases hV : y ∈ F '' V_big
    · rcases hV with ⟨z, hz, rfl⟩
      rw [hΨ_on_V z hz]
      have hzK : z ∉ K_supp := fun hK => hy ⟨z, hK, rfl⟩
      rw [hGrad_id_outside z hzK]
    · dsimp only [Ψ]; simp only [hV, ↓reduceDIte]
  have hΨ_cont : Continuous Ψ := by
    have hcov : (F '' V_big) ∪ (F '' K_supp)ᶜ = Set.univ := by
      ext y; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases hK : y ∈ F '' K_supp
      · exact Or.inl (Set.image_mono hKsupp_sub hK)
      · exact Or.inr hK
    have h1 : ContinuousOn Ψ (F '' V_big) := by
      have hOpenMap : IsOpenMap (fun z : V_big => F z.1) := by
        intro W hW
        obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.mp hW
        rw [show (fun z : V_big => F z.1) '' (Subtype.val ⁻¹' W') = F '' (W' ∩ V_big) by
          ext y; constructor
          · rintro ⟨z, hz, rfl⟩; exact ⟨z.1, ⟨hz, z.2⟩, rfl⟩
          · rintro ⟨z, ⟨hz, hzv⟩, rfl⟩; exact ⟨⟨z, hzv⟩, hz, rfl⟩]
        exact isOpen_image_of_contMDiffOn_bijective_fderiv hUF_open hF_cd hF_bij
          (hW'.inter hV_open) (inter_subset_right.trans hV_sub)
      have hFsub_cont : Continuous (fun z : V_big => F z.1) :=
        (hF_cd.continuousOn.mono hV_sub).domRestrict
      have hOpenEmb : Topology.IsOpenEmbedding (fun z : V_big => F z.1) :=
        Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hFsub_cont
          (fun x y hxy => Subtype.ext (hF_inj x.2 y.2 hxy)) hOpenMap
      rw [continuousOn_iff_continuous_domRestrict]
      let invF : F '' V_big → V_big := fun y =>
        ⟨y.2.choose, y.2.choose_spec.1⟩
      have hinvF_left : ∀ y : F '' V_big, F (invF y).1 = y.1 := fun y => y.2.choose_spec.2
      have hinvF_cont : Continuous invF := by
        rw [hOpenEmb.isInducing.continuous_iff]
        exact continuous_subtype_val.congr fun y => (hinvF_left y).symm
      have hcomp_cont : Continuous (fun y : F '' V_big => F (G_rad (invF y).1)) :=
        hF_cd.continuousOn.comp_continuous (hGrad_cont.comp (continuous_subtype_val.comp hinvF_cont))
          fun y => hV_sub (hGrad_mem_Vbig _ (invF y).2)
      exact hcomp_cont.congr fun y => by
        change F (G_rad (invF y).1) = Ψ y.1
        rw [← hinvF_left y, hΨ_on_V _ (invF y).2]
    have h2 : ContinuousOn Ψ (F '' K_supp)ᶜ :=
      continuous_id.continuousOn.congr fun y hy => hΨ_outside y hy
    rw [continuous_iff_continuousAt]; intro y
    have hy : y ∈ (F '' V_big) ∪ (F '' K_supp)ᶜ := hcov.symm ▸ Set.mem_univ y
    rcases hy with hy1 | hy2
    · exact h1.continuousAt (hOpen_FV.mem_nhds hy1)
    · exact h2.continuousAt (hFK_cl.isOpen_compl.mem_nhds hy2)
  refine ⟨Ψ, scale, hΨ_cont, hscale_cont, hΨ_outside, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hΨ_on_V z (hKsupp_sub hz)]
    exact ⟨G_rad z, hGrad_mem_Ksupp z hz, rfl⟩
  · intro u hu v hv
    have hzK : euc2ProdToEuc4 (u, v) ∈ K_supp :=
      ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    rw [hΨ_on_V _ (hKsupp_sub hzK)]
    dsimp only [G_rad]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsc1 : scale u v = 1 := by simp [scale, hv]
    rw [hsc1, one_smul]
  · intro u hu v hv
    have hzK : euc2ProdToEuc4 (u, v) ∈ K_supp :=
      ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
    refine ⟨hscale_ge1 u v, hscale_mul_lt u v, ?_⟩
    rw [hΨ_on_V _ (hKsupp_sub hzK)]
    dsimp only [G_rad]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · intro u hu v hv_lo hv_hi
    have hu_big : u ∈ K_big := interior_subset (hKu_sub hu)
    have hzK : euc2ProdToEuc4 (u, v) ∈ K_supp :=
      ⟨(u, v), ⟨hu_big, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    have hsc_mul : scale u v * ‖v‖ = s32cRadialStretch c_min ε ‖v‖ := by
      dsimp only [scale]; split_ifs with hle
      · linarith
      · rw [hχ_one u hu]; simp only [sub_self, zero_mul, one_mul, zero_add]
        exact div_mul_cancel₀ _ (by linarith)
    have hsh := s32cRadialStretch_mem_shell hc0 hc1 hε0 hv_lo hv_hi
    refine ⟨hscale_ge1 u v, by linarith, by linarith, ?_⟩
    rw [hΨ_on_V _ (hKsupp_sub hzK)]
    dsimp only [G_rad]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

end RadialPushChart

/-! ## Section 4: Transverse Core Hit → Pushed-Shell Meridian Cap Connector -/

section TransverseHitConnector

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Transverse Hit to Pushed-Shell Meridian Cap (`s32c_transverse_hit_cap_at_pushed_radius`)**:
Given a smooth map `W : Euc 2 → M` crossing the 2D core `u ↦ F (u, 0)` transversely at `p₀` with
`W p₀ = F (u₀, 0)` (`u₀ ∈ interior K_u`), and a continuous radial push-out `Ψ : M → M` pushing
`K_u × {c_min ≤ ‖v‖ ≤ 1 + ε}` radially into `1 + ε ≤ ‖v'‖ < 1 + 2 * ε`, connects the pushed
boundary circle `z ↦ Ψ (W (p₀ + r_h • z))` strictly inside the pushed collar
`F '' (ball u₀ δ_u ×ˢ {v | 1 + ε ≤ ‖v‖ ∧ ‖v‖ < 1 + 2 * ε})` to `z ↦ F (u₀, (1 + ε) • z)`
and glues onto ANY meridian cap `D_mer : C(ClosedD2, M)`! -/
theorem s32c_transverse_hit_cap_at_pushed_radius
    {F : Euc4 → M} {UF : Set Euc4}
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    {W : Euc 2 → M} {p₀ u₀ : Euc 2}
    (hW_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W p₀)
    (hW_hit : W p₀ = F (euc2ProdToEuc4 (u₀, 0)))
    (hz₀_UF : euc2ProdToEuc4 (u₀, 0) ∈ UF)
    (hTr : IsManifoldTransverseAt 4 (fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) W u₀ p₀)
    {δ_u ε : ℝ} (hδu0 : 0 < δ_u) (hε0 : 0 < ε)
    (hCollar_UF : ∀ u ∈ Metric.ball u₀ δ_u, ∀ v : Euc 2,
      1 + ε ≤ ‖v‖ → ‖v‖ < 1 + 2 * ε → euc2ProdToEuc4 (u, v) ∈ UF)
    (D_mer : C(ClosedD2, M))
    (hDmer_bdry : ∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = F (euc2ProdToEuc4 (u₀, (1 + ε) • z.1))) :
    ∃ r_max : ℝ, 0 < r_max ∧
      ∀ r_h : ℝ, 0 < r_h → r_h ≤ r_max →
        ∃ (c_lo : ℝ), 0 < c_lo ∧ c_lo ≤ 1 ∧
          (∀ z : BoundaryS1,
            ∃ u v : Euc 2, u ∈ Metric.ball u₀ δ_u ∧ c_lo ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + ε ∧
              W (p₀ + r_h • z.1) = F (euc2ProdToEuc4 (u, v))) ∧
          ∀ (Ψ : M → M) (scale : Euc 2 → Euc 2 → ℝ),
            Continuous (fun p : Euc 2 × Euc 2 => scale p.1 p.2) →
            (∀ u ∈ Metric.ball u₀ δ_u, ∀ v : Euc 2, c_lo ≤ ‖v‖ → ‖v‖ ≤ 1 + ε →
              1 ≤ scale u v ∧ 1 + ε ≤ scale u v * ‖v‖ ∧ scale u v * ‖v‖ < 1 + 2 * ε ∧
                Ψ (F (euc2ProdToEuc4 (u, v))) = F (euc2ProdToEuc4 (u, scale u v • v))) →
            ∃ D_rep : C(ClosedD2, M),
              (∀ z : BoundaryS1, D_rep (boundaryS1ToD2 z) = Ψ (W (p₀ + r_h • z.1))) ∧
              Set.range D_rep ⊆
                Set.range D_mer ∪
                (F '' {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ Metric.ball u₀ δ_u ∧
                  1 + ε ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + 2 * ε}) := by
  let z₀ : Euc4 := euc2ProdToEuc4 (u₀, 0)
  let e := chartAt Euc4 (F z₀)
  have hFz_src : F z₀ ∈ e.source := mem_chart_source Euc4 (F z₀)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F z₀))
  have hfF_cd : ContDiffAt ℝ ∞ (e ∘ F) z₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hFz_src)).comp z₀ (hF_cd.contMDiffAt (hUF_open.mem_nhds hz₀_UF)))
  let LF : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F) z₀).toLinearMap (hF_bij z₀ hz₀_UF)).toContinuousLinearEquiv
  have hLF_st : HasStrictFDerivAt (e ∘ F) (LF : Euc4 →L[ℝ] Euc4) z₀ := by
    have : (LF : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F) z₀ := by ext v; rfl
    rw [this]; exact hfF_cd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hfF_cd.toOpenPartialHomeomorph (e ∘ F) hLF_st.hasFDerivAt (by simp)
  have hz₀_ph : z₀ ∈ ph.source := hfF_cd.mem_toOpenPartialHomeomorph_source hLF_st.hasFDerivAt (by simp)
  have hW_e_cd : ContDiffAt ℝ ∞ (e ∘ W) p₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds (hW_hit.symm ▸ hFz_src))).comp p₀ hW_cd)
  let ψ : Euc 2 → Euc4 := fun p => ph.symm (e (W p))
  have hψ_cd : ContDiffAt ℝ ∞ ψ p₀ := by
    have hinv : ContDiffAt ℝ ∞ ph.symm (e (W p₀)) := by
      rw [hW_hit]; exact hfF_cd.to_localInverse hLF_st.hasFDerivAt (by simp)
    exact hinv.comp p₀ hW_e_cd
  have hψ0 : ψ p₀ = z₀ := by
    dsimp only [ψ]; rw [hW_hit]; exact ph.left_inv hz₀_ph
  let a : Euc 2 → Euc 2 := fun p => euc4FstCLM (ψ p)
  let b : Euc 2 → Euc 2 := fun p => euc4SndCLM (ψ p)
  have ha_cd : ContDiffAt ℝ ∞ a p₀ := euc4FstCLM.contDiff.contDiffAt.comp p₀ hψ_cd
  have hb_cd : ContDiffAt ℝ ∞ b p₀ := euc4SndCLM.contDiff.contDiffAt.comp p₀ hψ_cd
  have ha0 : a p₀ = u₀ := by
    dsimp only [a]; rw [hψ0]
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, 0))).1 = u₀
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hb0 : b p₀ = 0 := by
    dsimp only [b]; rw [hψ0]
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, 0))).2 = 0
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Extract bijectivity of `L := fderiv ℝ b p₀ : Euc 2 →L[ℝ] Euc 2` from `hTr`!
  let L : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ b p₀
  have hL_bij : Function.Bijective L := by
    -- By `hTr`, `range (fderiv (e ∘ F(·,0)) u₀) ⊔ range (fderiv (e ∘ W) p₀) = ⊤`.
    -- Applying `LF.symm`, `range (u ↦ (u, 0)) ⊔ range (fderiv ψ p₀) = ⊤`, so `euc4SndCLM ∘ fderiv ψ p₀ = L` is surjective!
    have hsurj : Function.Surjective L := by
      intro w
      have hspan := hTr hW_hit.symm
      let v4 : Euc4 := LF (euc2ProdToEuc4 (0, w))
      have hv4_mem : v4 ∈ LinearMap.range (fderiv ℝ (e ∘ fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) u₀).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (e ∘ W) p₀).toLinearMap := by
        rw [hspan]; trivial
      rcases Submodule.mem_sup.mp hv4_mem with ⟨_, ⟨du, rfl⟩, _, ⟨dp, rfl⟩, hsum⟩
      refine ⟨dp, ?_⟩
      -- Compute `fderiv (e ∘ F(·, 0)) u₀ du = LF (du, 0)` and `fderiv (e ∘ W) p₀ dp = LF (fderiv ψ p₀ dp)`:
      have hinc_fd : fderiv ℝ (fun u : Euc 2 => euc2ProdToEuc4 (u, (0 : Euc 2))) u₀ =
          euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)) :=
        (euc2ProdToEuc4CLM.hasFDerivAt.comp u₀ ((hasFDerivAt_id u₀).prodMk (hasFDerivAt_const _ u₀))).fderiv
      have hF0_fd : fderiv ℝ (e ∘ fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) u₀ du =
          LF (euc2ProdToEuc4 (du, 0)) := by
        let inc : Euc 2 → Euc4 := fun u => euc2ProdToEuc4 (u, 0)
        have hinc_d : DifferentiableAt ℝ inc u₀ :=
          (euc2ProdToEuc4CLM.hasFDerivAt.comp u₀ ((hasFDerivAt_id u₀).prodMk (hasFDerivAt_const _ u₀))).differentiableAt
        have hcomp := fderiv_comp u₀ (hfF_cd.differentiableAt (by simp)) hinc_d
        change fderiv ℝ ((e ∘ F) ∘ inc) u₀ du = _
        rw [hcomp, hinc_fd]
        have hLF_eq : fderiv ℝ (e ∘ F) z₀ = (LF : Euc4 →L[ℝ] Euc4) := hLF_st.hasFDerivAt.fderiv
        rw [hLF_eq]; rfl
      have hψ_comp : (e ∘ W) =ᶠ[𝓝 p₀] (e ∘ F) ∘ ψ := by
        have h1 : (e ∘ W) ⁻¹' ph.target ∈ 𝓝 p₀ :=
          hW_e_cd.continuousAt.preimage_mem_nhds
            (ph.open_target.mem_nhds (by change e (W p₀) ∈ ph.target; rw [hW_hit]; exact ph.map_source hz₀_ph))
        filter_upwards [h1] with p hp
        exact (ph.right_inv hp).symm
      have hW_fd : fderiv ℝ (e ∘ W) p₀ dp = LF (fderiv ℝ ψ p₀ dp) := by
        rw [hψ_comp.fderiv_eq, fderiv_comp p₀ (by rw [hψ0]; exact hfF_cd.differentiableAt (by simp))
          (hψ_cd.differentiableAt (by simp)), hψ0, hLF_st.hasFDerivAt.fderiv]
        rfl
      change fderiv ℝ (e ∘ fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) u₀ du +
          fderiv ℝ (e ∘ W) p₀ dp = v4 at hsum
      rw [hF0_fd, hW_fd, ← map_add] at hsum
      have heq4 : euc2ProdToEuc4 (du, 0) + fderiv ℝ ψ p₀ dp = euc2ProdToEuc4 (0, w) :=
        LF.injective hsum
      have hsnd := congrArg euc4SndCLM heq4
      rw [map_add] at hsnd
      have h0 : euc4SndCLM (euc2ProdToEuc4 (du, (0 : Euc 2))) = 0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (du, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hw : euc4SndCLM (euc2ProdToEuc4 ((0 : Euc 2), w)) = w := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, w))).2 = w; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h0, zero_add, hw] at hsnd
      have hL_eq : L dp = euc4SndCLM (fderiv ℝ ψ p₀ dp) := by
        change fderiv ℝ (euc4SndCLM ∘ ψ) p₀ dp = _
        rw [fderiv_comp p₀ euc4SndCLM.differentiableAt (hψ_cd.differentiableAt (by simp)),
          euc4SndCLM.fderiv]; rfl
      rw [hL_eq, hsnd]
    exact ⟨(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mpr hsurj, hsurj⟩
  -- Positive lower bound `c_L > 0` on `‖L z‖` for `‖z‖ = 1`:
  let L_equiv : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  have hcL_pos : 0 < (‖(L_equiv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)⁻¹ := by positivity
  let c_L : ℝ := (‖(L_equiv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)⁻¹
  have hL_lower : ∀ v : Euc 2, c_L * ‖v‖ ≤ ‖L v‖ := fun v => by
    have h1 : ‖v‖ = ‖L_equiv.symm (L v)‖ := by
      have : L_equiv.symm (L v) = v := L_equiv.symm_apply_apply v
      rw [this]
    have h2 : ‖L_equiv.symm (L v)‖ ≤ ‖(L_equiv.symm : Euc 2 →L[ℝ] Euc 2)‖ * ‖L v‖ :=
      (L_equiv.symm : Euc 2 →L[ℝ] Euc 2).le_opNorm (L v)
    have h3 : ‖v‖ ≤ (‖(L_equiv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1) * ‖L v‖ := by
      nlinarith [norm_nonneg (L v)]
    dsimp only [c_L]
    rw [inv_mul_le_iff₀ (by positivity : 0 < ‖(L_equiv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)]
    exact h3
  -- Small neighborhood around `p₀` where `W = F ∘ ψ`, `a ∈ ball u₀ δ_u`, `‖b(p) - L(p - p₀)‖ ≤ (c_L/2) * ‖p - p₀‖`, and `‖b(p)‖ ≤ 1`:
  have hnb : ∀ᶠ p in 𝓝 p₀,
      W p = F (euc2ProdToEuc4 (a p, b p)) ∧
      a p ∈ Metric.ball u₀ δ_u ∧
      ‖b p - L (p - p₀)‖ ≤ (c_L / 2) * ‖p - p₀‖ ∧
      ‖b p‖ ≤ 1 := by
    have h1 : ∀ᶠ p in 𝓝 p₀, W p ∈ e.source ∧ e (W p) ∈ ph.target ∧ F (ψ p) ∈ e.source := by
      have ha1 : W ⁻¹' e.source ∈ 𝓝 p₀ :=
        hW_cd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hW_hit.symm ▸ hFz_src))
      have ha2 : (e ∘ W) ⁻¹' ph.target ∈ 𝓝 p₀ :=
        hW_e_cd.continuousAt.preimage_mem_nhds
          (ph.open_target.mem_nhds (by change e (W p₀) ∈ ph.target; rw [hW_hit]; exact ph.map_source hz₀_ph))
      have ha3 : (F ∘ ψ) ⁻¹' e.source ∈ 𝓝 p₀ :=
        ((hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds (hψ0 ▸ hz₀_UF))).comp hψ_cd.continuousAt).preimage_mem_nhds
          (e.open_source.mem_nhds (by change F (ψ p₀) ∈ e.source; rw [hψ0]; exact hFz_src))
      filter_upwards [ha1, ha2, ha3] with p x1 x2 x3; exact ⟨x1, x2, x3⟩
    have h2 : ∀ᶠ p in 𝓝 p₀, a p ∈ Metric.ball u₀ δ_u :=
      ha_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [ha0]; exact Metric.mem_ball_self hδu0))
    have h3 : ∀ᶠ p in 𝓝 p₀, ‖b p - L (p - p₀)‖ ≤ (c_L / 2) * ‖p - p₀‖ := by
      have ho := (Asymptotics.isLittleO_iff.mp ((hb_cd.differentiableAt (by simp)).hasFDerivAt.isLittleO)) (half_pos hcL_pos)
      filter_upwards [ho] with p hp
      simpa [hb0, sub_zero] using hp
    have h4 : ∀ᶠ p in 𝓝 p₀, ‖b p‖ ≤ 1 := by
      have hball : ∀ᶠ p in 𝓝 p₀, b p ∈ Metric.ball (0 : Euc 2) 1 :=
        hb_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [hb0]; exact Metric.mem_ball_self zero_lt_one))
      filter_upwards [hball] with p hp
      exact (mem_ball_zero_iff.mp hp).le
    filter_upwards [h1, h2, h3, h4] with p x1 x2 x3 x4
    refine ⟨?_, x2, x3, x4⟩
    have heq_e : e (W p) = e (F (ψ p)) := (ph.right_inv x1.2.1).symm
    have heq_M : W p = F (ψ p) := e.injOn x1.1 x1.2.2 heq_e
    rw [heq_M]; congr 1; exact (euc2ProdToEuc4_euc4ToEuc2Prod (ψ p)).symm
  obtain ⟨r₀, hr₀0, hr₀⟩ := Metric.mem_nhds_iff.mp hnb
  -- Also ensure `a, b` are continuous on `ball p₀ r₁`:
  have hcont_nb : ∀ᶠ p in 𝓝 p₀, ContinuousAt a p ∧ ContinuousAt b p := by
    have h1 : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ 1 a p :=
      (ha_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    have h2 : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ 1 b p :=
      (hb_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    filter_upwards [h1, h2] with p x1 x2; exact ⟨x1.continuousAt, x2.continuousAt⟩
  obtain ⟨r₁, hr₁0, hr₁⟩ := Metric.mem_nhds_iff.mp hcont_nb
  let r_max : ℝ := min (r₀ / 2) (r₁ / 2)
  have hrmax0 : 0 < r_max := lt_min (half_pos hr₀0) (half_pos hr₁0)
  refine ⟨r_max, hrmax0, fun r_h hrh0 hrh_le => ?_⟩
  have hrh_lt0 : r_h < r₀ := hrh_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀0))
  have hrh_lt1 : r_h < r₁ := hrh_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₁0))
  let c_lo : ℝ := min (c_L / 2 * r_h) 1
  have hclo0 : 0 < c_lo := lt_min (by positivity) zero_lt_one
  have hclo1 : c_lo ≤ 1 := min_le_right _ _
  have hz_info : ∀ z : BoundaryS1,
      W (p₀ + r_h • z.1) = F (euc2ProdToEuc4 (a (p₀ + r_h • z.1), b (p₀ + r_h • z.1))) ∧
      a (p₀ + r_h • z.1) ∈ Metric.ball u₀ δ_u ∧
      ‖b (p₀ + r_h • z.1) - L (r_h • z.1)‖ ≤ (c_L / 2) * r_h ∧
      c_lo ≤ ‖b (p₀ + r_h • z.1)‖ ∧
      ‖b (p₀ + r_h • z.1)‖ ≤ 1 := fun z => by
    have hdist : dist (p₀ + r_h • z.1) p₀ = r_h := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrh0.le,
        norm_eq_one_of_boundaryS1 z, mul_one]
    have hi := hr₀ (Metric.mem_ball.mpr (hdist.trans_lt hrh_lt0))
    have hsub : p₀ + r_h • z.1 - p₀ = r_h • z.1 := add_sub_cancel_left _ _
    have hnorm : ‖p₀ + r_h • z.1 - p₀‖ = r_h := by
      rw [hsub, norm_smul, Real.norm_of_nonneg hrh0.le, norm_eq_one_of_boundaryS1 z, mul_one]
    have herr : ‖b (p₀ + r_h • z.1) - L (r_h • z.1)‖ ≤ (c_L / 2) * r_h := by
      have h3 := hi.2.2.1; rw [hnorm, hsub] at h3; exact h3
    have hL_ge : c_L * r_h ≤ ‖L (r_h • z.1)‖ := by
      have h := hL_lower (r_h • z.1)
      rwa [norm_smul, Real.norm_of_nonneg hrh0.le, norm_eq_one_of_boundaryS1 z, mul_one] at h
    have hb_ge : c_L / 2 * r_h ≤ ‖b (p₀ + r_h • z.1)‖ := by
      have htri := norm_sub_norm_le (L (r_h • z.1)) (b (p₀ + r_h • z.1))
      rw [norm_sub_rev] at htri; linarith
    exact ⟨hi.1, hi.2.1, herr, (min_le_left _ _).trans hb_ge, hi.2.2.2⟩
  refine ⟨c_lo, hclo0, hclo1, fun z =>
    ⟨a (p₀ + r_h • z.1), b (p₀ + r_h • z.1), (hz_info z).2.1, (hz_info z).2.2.2.1,
      (hz_info z).2.2.2.2.trans (by linarith), (hz_info z).1⟩, fun Ψ scale hscale_c hΨ => ?_⟩
  let a_s : BoundaryS1 → Euc 2 := fun z => a (p₀ + r_h • z.1)
  let b_s : BoundaryS1 → Euc 2 := fun z => b (p₀ + r_h • z.1)
  have hshift_c : Continuous (fun z : BoundaryS1 => p₀ + r_h • z.1) :=
    continuous_const.add (continuous_subtype_val.const_smul r_h)
  have ha_s_c : Continuous a_s := by
    rw [continuous_iff_continuousAt]; intro z
    have hdist : dist (p₀ + r_h • z.1) p₀ < r₁ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrh0.le,
        norm_eq_one_of_boundaryS1 z, mul_one]; exact hrh_lt1
    exact ContinuousAt.comp (g := a) (f := fun z : BoundaryS1 => p₀ + r_h • z.1)
      (hr₁ (Metric.mem_ball.mpr hdist)).1 hshift_c.continuousAt
  have hb_s_c : Continuous b_s := by
    rw [continuous_iff_continuousAt]; intro z
    have hdist : dist (p₀ + r_h • z.1) p₀ < r₁ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrh0.le,
        norm_eq_one_of_boundaryS1 z, mul_one]; exact hrh_lt1
    exact ContinuousAt.comp (g := b) (f := fun z : BoundaryS1 => p₀ + r_h • z.1)
      (hr₁ (Metric.mem_ball.mpr hdist)).2 hshift_c.continuousAt
  have hb_s_ne : ∀ z : BoundaryS1, b_s z ≠ 0 := fun z h => by
    have hge := (hz_info z).2.2.2.1; change c_lo ≤ ‖b_s z‖ at hge
    rw [h, norm_zero] at hge; linarith
  -- Homotopy 1: shrink radius from `scale (a_s z) (b_s z) * ‖b_s z‖ ∈ [1+ε, 1+2ε)` to `1+ε` and slide `a_s z → u₀`:
  let rad_z : BoundaryS1 → ℝ := fun z => scale (a_s z) (b_s z) * ‖b_s z‖
  have hrad_c : Continuous rad_z := (hscale_c.comp (ha_s_c.prodMk hb_s_c)).mul hb_s_c.norm
  have hrad_bd : ∀ z : BoundaryS1, 1 + ε ≤ rad_z z ∧ rad_z z < 1 + 2 * ε := fun z => by
    have h1 := hΨ (a_s z) (hz_info z).2.1 (b_s z) (hz_info z).2.2.2.1 ((hz_info z).2.2.2.2.trans (by linarith))
    exact ⟨h1.2.1, h1.2.2.1⟩
  let u1 : unitInterval × BoundaryS1 → Euc 2 := fun p => (1 - (p.1 : ℝ)) • a_s p.2 + (p.1 : ℝ) • u₀
  let v1 : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    ((1 - (p.1 : ℝ)) * rad_z p.2 + (p.1 : ℝ) * (1 + ε)) • (‖b_s p.2‖⁻¹ • b_s p.2)
  have hu1_c : Continuous u1 :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (ha_s_c.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hv1_c : Continuous v1 :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (hrad_c.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
      (((hb_s_c.comp continuous_snd).norm.inv₀ fun p => norm_ne_zero_iff.mpr (hb_s_ne p.2)).smul
        (hb_s_c.comp continuous_snd))
  have h1_mem : ∀ p : unitInterval × BoundaryS1,
      u1 p ∈ Metric.ball u₀ δ_u ∧ 1 + ε ≤ ‖v1 p‖ ∧ ‖v1 p‖ < 1 + 2 * ε := fun p => by
    have hrb := hrad_bd p.2
    have hsc_lo : 1 + ε ≤ (1 - (p.1 : ℝ)) * rad_z p.2 + (p.1 : ℝ) * (1 + ε) := by
      nlinarith [p.1.2.1, p.1.2.2, hrb.1]
    have hsc_hi : (1 - (p.1 : ℝ)) * rad_z p.2 + (p.1 : ℝ) * (1 + ε) < 1 + 2 * ε := by
      by_cases ht : (p.1 : ℝ) = 1
      · rw [ht]; linarith
      · have hlt : (p.1 : ℝ) < 1 := lt_of_le_of_ne p.1.2.2 ht
        nlinarith [p.1.2.1, hrb.2, hε0]
    have hnv : ‖v1 p‖ = (1 - (p.1 : ℝ)) * rad_z p.2 + (p.1 : ℝ) * (1 + ε) := by
      dsimp only [v1]
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hb_s_ne p.2)), mul_one]
    refine ⟨?_, by linarith, by linarith⟩
    rw [Metric.mem_ball, dist_eq_norm,
      show u1 p - u₀ = (1 - (p.1 : ℝ)) • (a_s p.2 - u₀) by dsimp only [u1]; module,
      norm_smul, Real.norm_of_nonneg (by linarith [p.1.2.2])]
    have ha_lt : ‖a_s p.2 - u₀‖ < δ_u := by simpa [Metric.mem_ball, dist_eq_norm] using (hz_info p.2).2.1
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [p.1.2.1])).trans_lt ha_lt
  let H₁ : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (u1 p, v1 p)),
     hF_cd.continuousOn.comp_continuous (euc2ProdToEuc4CLM.continuous.comp (hu1_c.prodMk hv1_c))
       fun p => hCollar_UF _ (h1_mem p).1 _ (h1_mem p).2.1 (h1_mem p).2.2⟩
  -- Homotopy 2: linear homotopy in `BoundaryS1` from `b_s z / ‖b_s z‖` to `L z / ‖L z‖`:
  let linVec : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (1 - (p.1 : ℝ)) • b_s p.2 + (p.1 : ℝ) • L (r_h • p.2.1)
  have hlin_ne : ∀ p : unitInterval × BoundaryS1, linVec p ≠ 0 := fun p h => by
    have herr := (hz_info p.2).2.2.1
    have hL_ge : c_L * r_h ≤ ‖L (r_h • p.2.1)‖ := by
      have h' := hL_lower (r_h • p.2.1)
      rwa [norm_smul, Real.norm_of_nonneg hrh0.le, norm_eq_one_of_boundaryS1 p.2, mul_one] at h'
    have hsub : linVec p - L (r_h • p.2.1) = (1 - (p.1 : ℝ)) • (b_s p.2 - L (r_h • p.2.1)) := by
      dsimp only [linVec]; module
    have hle : ‖linVec p - L (r_h • p.2.1)‖ ≤ (c_L / 2) * r_h := by
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith [p.1.2.2])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [p.1.2.1])).trans herr
    rw [h, zero_sub, norm_neg] at hle
    nlinarith [mul_pos hcL_pos hrh0]
  have hlin_c : Continuous linVec :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hb_s_c.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (L.continuous.comp ((continuous_subtype_val.comp continuous_snd).const_smul r_h)))
  have hHlin_mem : ∀ p : unitInterval × BoundaryS1,
      ‖linVec p‖⁻¹ • linVec p ∈ Metric.sphere (0 : Euc 2) 1 := fun p => by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hlin_ne p))]
  let H_lin : C(unitInterval × BoundaryS1, BoundaryS1) :=
    ⟨fun p => ⟨‖linVec p‖⁻¹ • linVec p, hHlin_mem p⟩,
     Continuous.subtype_mk
       ((hlin_c.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hlin_ne p)).smul hlin_c) hHlin_mem⟩
  -- Homotopy 3: reverse `r2b_gl2_circle_homotopy L hL_bij` from `L z / ‖L z‖` to `if sgn then id else r2bReflS1`:
  obtain ⟨sgn, H_gl, hHgl0, hHgl1⟩ := r2b_gl2_circle_homotopy L hL_bij
  let rev : unitInterval → unitInterval := fun t => ⟨1 - (t : ℝ), by linarith [t.2.2], by linarith [t.2.1]⟩
  have hrev_c : Continuous rev := (continuous_const.sub continuous_subtype_val).subtype_mk _
  let H_gl_rev : C(unitInterval × BoundaryS1, BoundaryS1) :=
    ⟨fun p => H_gl (rev p.1, p.2),
     H_gl.continuous.comp ((hrev_c.comp continuous_fst).prodMk continuous_snd)⟩
  have hlin_gl : ∀ z : BoundaryS1, H_lin (1, z) = H_gl_rev (0, z) := fun z => by
    apply Subtype.ext
    have h1 : linVec (1, z) = r_h • L z.1 := by dsimp only [linVec]; simp [map_smul]
    have hr0 : rev 0 = 1 := Subtype.ext (by simp [rev])
    change ‖linVec (1, z)‖⁻¹ • linVec (1, z) = (H_gl (rev 0, z) : Euc 2)
    rw [hr0, hHgl1 z, h1, norm_smul, Real.norm_of_nonneg hrh0.le, mul_inv, smul_smul]
    congr 1; field_simp [hrh0.ne']
  obtain ⟨H_s1, hHs1_0, hHs1_1, -⟩ := r2b_homotopy_trans H_lin H_gl_rev hlin_gl
  let H₂ : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (u₀, (1 + ε) • (H_s1 p : Euc 2))),
     hF_cd.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         (continuous_const.prodMk ((continuous_subtype_val.comp H_s1.continuous).const_smul (1 + ε))))
       fun p => hCollar_UF u₀ (Metric.mem_ball_self hδu0) _
         (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one])
         (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩
  have hH12 : ∀ z : BoundaryS1, H₁ (1, z) = H₂ (0, z) := fun z => by
    change F (euc2ProdToEuc4 (u1 (1, z), v1 (1, z))) = F (euc2ProdToEuc4 (u₀, (1 + ε) • (H_s1 (0, z) : Euc 2)))
    congr 1; congr 1; apply Prod.ext
    · dsimp only [u1]; simp
    · rw [hHs1_0 z]
      have hl0 : linVec (0, z) = b_s z := by dsimp only [linVec]; simp
      change ((1 - (1 : ℝ)) * rad_z z + (1 : ℝ) * (1 + ε)) • (‖b_s z‖⁻¹ • b_s z) =
        (1 + ε) • (‖linVec (0, z)‖⁻¹ • linVec (0, z))
      rw [hl0]; simp
  obtain ⟨H_all, hHall0, hHall1, hHall_sub⟩ := r2b_homotopy_trans H₁ H₂ hH12
  let D_sgn : C(ClosedD2, M) :=
    if sgn then D_mer else D_mer.comp ⟨r2bReflD2, r2bReflD2_continuous⟩
  have hDsgn_range : Set.range D_sgn ⊆ Set.range D_mer := by
    dsimp only [D_sgn]; split_ifs
    · exact subset_rfl
    · rintro _ ⟨w, rfl⟩; exact ⟨r2bReflD2 w, rfl⟩
  let γ_in : C(BoundaryS1, M) :=
    ⟨fun z => H₁ (0, z), H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hγ_eq : ∀ z : BoundaryS1, γ_in z = Ψ (W (p₀ + r_h • z.1)) := fun z => by
    have hi := hz_info z
    have hψ := hΨ (a_s z) hi.2.1 (b_s z) hi.2.2.2.1 (hi.2.2.2.2.trans (by linarith))
    rw [hi.1, hψ.2.2.2]
    change F (euc2ProdToEuc4 (u1 (0, z), v1 (0, z))) = F (euc2ProdToEuc4 (a_s z, scale (a_s z) (b_s z) • b_s z))
    congr 1; congr 1; apply Prod.ext
    · dsimp only [u1]; simp
    · dsimp only [v1, rad_z]
      simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hb_s_ne z)), mul_one]
  have hHall1_eq : ∀ z : BoundaryS1, H_all (1, z) = D_sgn (boundaryS1ToD2 z) := fun z => by
    rw [hHall1 z]
    change F (euc2ProdToEuc4 (u₀, (1 + ε) • (H_s1 (1, z) : Euc 2))) = D_sgn (boundaryS1ToD2 z)
    rw [hHs1_1 z]
    have hr1 : rev 1 = 0 := Subtype.ext (by simp [rev])
    change F (euc2ProdToEuc4 (u₀, (1 + ε) • (H_gl (rev 1, z) : Euc 2))) = _
    rw [hr1, hHgl0 z]
    dsimp only [D_sgn]; split_ifs with hs
    · exact (hDmer_bdry z).symm
    · change F (euc2ProdToEuc4 (u₀, (1 + ε) • (r2bReflS1 z).1)) = D_mer (r2bReflD2 (boundaryS1ToD2 z))
      rw [r2bReflD2_boundary, hDmer_bdry (r2bReflS1 z)]
  obtain ⟨D_rep, hDrep_bdry, hDrep_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_sgn γ_in H_all (fun z => hHall0 z) hHall1_eq
  refine ⟨D_rep, fun z => (hDrep_bdry z).trans (hγ_eq z), ?_⟩
  rintro _ ⟨w, rfl⟩
  rcases hDrep_sub w with ⟨w', hw'⟩ | hHmem
  · left; exact hDsgn_range ⟨w', hw'⟩
  · right
    rcases hHall_sub hHmem with ⟨p, hEq⟩ | ⟨p, hEq⟩
    · exact ⟨euc2ProdToEuc4 (u1 p, v1 p), by
        show (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 ∈ _ ∧ _ ∧ _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact h1_mem p, hEq⟩
    · refine ⟨euc2ProdToEuc4 (u₀, (1 + ε) • (H_s1 p : Euc 2)), ?_, hEq⟩
      show (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 ∈ _ ∧ _ ∧ _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hn : ‖(1 + ε) • (H_s1 p : Euc 2)‖ = 1 + ε := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
      exact ⟨Metric.mem_ball_self hδu0, hn.ge, by linarith⟩

end TransverseHitConnector

#print axioms s32c_parabLens_cut_and_cap_many
#print axioms s32c_cylinder_commutator_cap
#print axioms s32c_radial_push_handle_chart
#print axioms s32c_transverse_hit_cap_at_pushed_radius

end Poincare4DModern.Core
