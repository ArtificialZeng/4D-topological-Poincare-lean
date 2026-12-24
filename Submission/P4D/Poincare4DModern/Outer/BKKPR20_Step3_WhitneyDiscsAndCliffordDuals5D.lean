import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step34_CliffordDualsAndDET5D
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelCInfAndCancelUnconditional5D
import Submission.P4D.Poincare4DModern.Outer.SimplyConnectedOrientationAndL0Control5D
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 20 Step 3 — Constructive Inner Whitney Discs, Thin Superellipsoid Linking Duals,
and Automatic Algebraic Duality / `SmoothTransverseChart` Assembly

This module closes the constructive Step 3 machinery feeding `BKKPR20_Step34_CliffordDualsAndDET5D`:

1. **Part 1 — Automatic Discharge of ALL 16 Signed-Duality, Sign-Agreement & `SmoothTransverseChart`
   Fields of `BKKPR20Step34Input`**:
   - Pure finite combinatorics:
     - `exists_signReversing_involution_of_sum_zero`: `∑ p : S, signToInt (sign p) = 0` →
       fixed-point-free sign-reversing involution `inv : S → S`.
     - `exists_distinguished_and_signReversing_involution_of_sum_one`: `∑ p : S, signToInt (sign p) = 1` →
       distinguished `+` point `p₀` + fixed-point-free sign-reversing involution on `{p // p ≠ p₀}`.
   - `exists_controlledWhitneyPairing_on_cinfSphere`: ANY two points `g.core y₁, g.core y₂` on a
     `CInfFramedSphere M K_W` avoiding `B` with `HasControlDiameter r δ (Set.range g.framing)`
     admit a `ControlledWhitneyPairing r δ (K_W ∪ B) (g.core y₁) (g.core y₂)` inside `g.core`.
   - `isManifoldTransverseAt_of_manifoldTransverseSign4D_ne_zero` +
     `fderiv_range_sphereLocalCoreMap4D_eq_cinf` +
     `exists_smoothTransverseChart_on_union_bdy_disc_sphere` /
     `exists_smoothTransverseChart_on_union_bdy_sphere_sphere`.
   - **`BKKPR20Step34GeomData`** and **`BKKPR20Step34GeomData.toBKKPR20Step34Input`**:
     automatically discharges ALL 16 signed-duality, sign-agreement, and `SmoothTransverseChart`
     fields of `BKKPR20Step34Input` from finiteness + non-vanishing `manifoldTransverseSign4D` +
     algebraic intersection sums (`δ_{k₁, k₂}` for disc–dual, `0` for dual–dual & dual–self)!

2. **Part 2 — Parametric Arbitrarily-Thin Smooth Superellipsoid Linking 2-Sphere (`thinSuperEllipsoidSphere4D`)**:
   - For EVERY `η ∈ (0, 1 / 16)`, constructs an explicit globally `C^∞` embedded framed 2-sphere
     `thinSuperEllipsoidSphere4D m η : CInfFramedSphere Euc4 ∅` lying inside the arbitrarily thin
     open neighborhood `{|x₀| < η, 13/8 - η < x₁ < 3 + η, x₂² + x₃² < (1 + η)²}` of the upper
     cross-section of `whitneyModelOuterCollar`:
     - 100% disjoint (full framed tube!) from BOTH `whitneyModelOuterCollar` and `{x₁ = 1 ∧ x₂ = 0}`,
     - meets `whitneyInnerParam (u, 0)` in **EXACTLY ONE** interior point `(0, 13/8 - η/2, 0, 0)`
       (`u = (0, 1 - 4 η) ∈ OpenD2`, strictly inside the `η`-inward collar of `b_int`!),
     - meets the extended parabolic arch `{x₁ = 2 - 2 x₀², x₃ = 0}` in **EXACTLY TWO** points
       `(0, 2, ±r_hit, 0)` with `1 < r_hit < 1 + η` (strictly outside `whitneyModelOuterCollar`!).

3. **Part 3 — Unconditional Two-Scale Inner Whitney Disc Spanning & Relative `C^∞` Smoothing in `M \ ObsAll`**:
   - `exists_controlled_inner_disc_in_compl_ObsAll`: combines
     `isDeltaEtaOneConnected_compl_spheres_and_collars_4d` (at `δ_circ = chainControlRadius δ_det 2`)
     with smooth open Whitney collar embeddings `φ_k : Ω_k → M` to construct a continuous `< δ_det`-
     controlled inner Whitney disc `D_tot k : C(ClosedD2, M)` agreeing identically with
     `φ_k ∘ whitneyInnerParam (·, 0)` on the inward collar annulus `1 - 4 η_k ≤ ‖u‖ ≤ 1`,
     mapping `OpenD2` strictly into `(S_sys.ObsAll)ᶜ`, and meeting the pushed-forward thin
     superellipsoid at `(0, 13/8 - η_k / 2, 0, 0)`!
   - `exists_smooth_inner_disc_rel_inward_collar_4d`: applies
     `Smooth4DApproximation.exists_smooth_disc_approx_controlled_4d` relative to the closed inward
     collar annulus `1 - 3 η_k ≤ ‖u‖ ≤ 1`, producing a `C^∞` disc `D_sm k` agreeing identically
     with `φ_k ∘ whitneyInnerParam (·, 0)` near `BoundaryS1`, avoiding `ObsAll` on `OpenD2`, and
     satisfying `HasControlDiameter r δ_det`!

4. **Part 4 — Concrete Non-Vacuity Witnesses & `#print axioms`**.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap Manifold ContDiff BigOperators

/-! ## Part 1 — Combinatorial Sign-Pairing, Sphere Pairings & Automatic `SmoothTransverseChart`s -/

section Part1SignPairingAndCharts

/-- Pure finite combinatorics: if `sign : S → Bool` on a finite subtype `S` has
`∑ p : S, signToInt (sign p) = 0`, then `S` admits a fixed-point-free sign-reversing involution. -/
theorem exists_signReversing_involution_of_sum_zero
    {α : Type*} {S : Set α} [Fintype S] (sign : S → Bool)
    (hsum : (∑ p : S, signToInt (sign p)) = 0) :
    ∃ inv : S → S,
      Function.Involutive inv ∧
      (∀ p : S, inv p ≠ p) ∧
      (∀ p : S, sign (inv p) = !(sign p)) := by
  classical
  let posS : Finset S := Finset.univ.filter (fun p => sign p = true)
  let negS : Finset S := Finset.univ.filter (fun p => sign p = false)
  have hdisj : Disjoint posS negS := by
    rw [Finset.disjoint_left]
    intro p hp hn
    have h1 : sign p = true := (Finset.mem_filter.mp hp).2
    have h2 : sign p = false := (Finset.mem_filter.mp hn).2
    rw [h1] at h2; cases h2
  have hunion : posS ∪ negS = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, posS, negS]
    cases sign p <;> simp
  have hsum_split : (∑ p : S, signToInt (sign p)) = (posS.card : ℤ) - (negS.card : ℤ) := by
    have h1 : (∑ p : S, signToInt (sign p)) =
        (∑ p ∈ posS, signToInt (sign p)) + (∑ p ∈ negS, signToInt (sign p)) := by
      rw [← Finset.sum_union hdisj, hunion]
    have hpos : (∑ p ∈ posS, signToInt (sign p)) = (posS.card : ℤ) := by
      have : ∀ p ∈ posS, signToInt (sign p) = (1 : ℤ) := fun p hp => by
        simp [signToInt, (Finset.mem_filter.mp hp).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hneg : (∑ p ∈ negS, signToInt (sign p)) = -(negS.card : ℤ) := by
      have : ∀ p ∈ negS, signToInt (sign p) = (-1 : ℤ) := fun p hp => by
        simp [signToInt, (Finset.mem_filter.mp hp).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h1, hpos, hneg]; ring
  have hcard : posS.card = negS.card := by
    have : (posS.card : ℤ) = (negS.card : ℤ) := by linarith
    exact Int.ofNat.inj this
  have hcard_ty : Fintype.card posS = Fintype.card negS := by
    simp only [Fintype.card_coe]; exact hcard
  let e : posS ≃ negS := Fintype.equivOfCardEq hcard_ty
  let inv : S → S := fun p =>
    if hp : sign p = true then (e ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩).1
    else (e.symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, Bool.eq_false_iff.mpr hp⟩⟩).1
  have hsign_inv : ∀ p : S, sign (inv p) = !(sign p) := fun p => by
    unfold inv
    by_cases hp : sign p = true
    · rw [dite_eq_left hp]
      have hmem := (e ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩).2
      have hf : sign (e ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩).1 = false :=
        (Finset.mem_filter.mp hmem).2
      rw [hf, hp]; rfl
    · rw [dite_eq_right hp]
      have hmem := (e.symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, Bool.eq_false_iff.mpr hp⟩⟩).2
      have ht : sign (e.symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, Bool.eq_false_iff.mpr hp⟩⟩).1 = true :=
        (Finset.mem_filter.mp hmem).2
      rw [ht, Bool.eq_false_iff.mpr hp]; rfl
  refine ⟨inv, fun p => ?_, fun p heq => ?_, hsign_inv⟩
  · by_cases hp : sign p = true
    · have h1 : inv p = (e ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩).1 := by
        unfold inv; rw [dite_eq_left hp]
      have h2 : sign (inv p) ≠ true := by
        rw [hsign_inv p, hp]; decide
      unfold inv
      rw [dite_eq_right h2]
      have hsub : (⟨inv p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr h2⟩⟩ : negS) =
          e ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩ := Subtype.ext h1
      rw [hsub, e.symm_apply_apply]
    · have h1 : inv p = (e.symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, Bool.eq_false_iff.mpr hp⟩⟩).1 := by
        unfold inv; rw [dite_eq_right hp]
      have h2 : sign (inv p) = true := by
        rw [hsign_inv p, Bool.eq_false_iff.mpr hp]; rfl
      unfold inv
      rw [dite_eq_left h2]
      have hsub : (⟨inv p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩ : posS) =
          e.symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, Bool.eq_false_iff.mpr hp⟩⟩ := Subtype.ext h1
      rw [hsub, e.apply_symm_apply]
  · have h := hsign_inv p
    rw [heq] at h
    cases hp : sign p <;> rw [hp] at h <;> cases h

/-- Pure finite combinatorics: if `sign : S → Bool` on a finite subtype `S` has
`∑ p : S, signToInt (sign p) = 1`, then `S` admits a distinguished `+` point `p₀` and a
fixed-point-free sign-reversing involution on `{p : S // p ≠ p₀}`. -/
theorem exists_distinguished_and_signReversing_involution_of_sum_one
    {α : Type*} {S : Set α} [Fintype S] (sign : S → Bool)
    (hsum : (∑ p : S, signToInt (sign p)) = 1) :
    ∃ (p₀ : S),
      sign p₀ = true ∧
      ∃ inv : {p : S // p ≠ p₀} → {p : S // p ≠ p₀},
        Function.Involutive inv ∧
        (∀ p, inv p ≠ p) ∧
        (∀ p, sign (inv p).1 = !(sign p.1)) := by
  classical
  have hex_pos : ∃ p₀ : S, sign p₀ = true := by
    by_contra hall
    push Not at hall
    have hle : (∑ p : S, signToInt (sign p)) ≤ 0 := by
      refine Finset.sum_nonpos fun p _ => ?_
      have hf : sign p = false := Bool.eq_false_iff.mpr (hall p)
      simp [signToInt, hf]
    linarith
  rcases hex_pos with ⟨p₀, hp₀⟩
  let R : Set S := {p : S | p ≠ p₀}
  have hsum_R : (∑ p : R, signToInt (sign p.1)) = 0 := by
    have hsplit : (∑ p : S, signToInt (sign p)) =
        signToInt (sign p₀) + ∑ p ∈ Finset.univ.erase p₀, signToInt (sign p) :=
      (Finset.add_sum_erase Finset.univ (fun p : S => signToInt (sign p)) (Finset.mem_univ p₀)).symm
    have hsub : ∑ p ∈ Finset.univ.erase p₀, signToInt (sign p) = ∑ p : R, signToInt (sign p.1) := by
      let eR : {p : S // p ∈ Finset.univ.erase p₀} ≃ R :=
        { toFun := fun p => ⟨p.1, (Finset.mem_erase.mp p.2).1⟩
          invFun := fun p => ⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Finset.sum_attach (Finset.univ.erase p₀)]
      exact Fintype.sum_equiv eR (fun p => signToInt (sign p.1)) (fun p => signToInt (sign p.1)) (fun _ => rfl)
    have h1 : signToInt (sign p₀) = 1 := by simp [signToInt, hp₀]
    linarith
  obtain ⟨inv, hinv, hnofix, hopp⟩ := exists_signReversing_involution_of_sum_zero (S := R) (fun p => sign p.1) hsum_R
  exact ⟨p₀, hp₀, inv, hinv, hnofix, hopp⟩

/-- `SphereS2` (`Metric.sphere (0 : Euc 3) 1`) is path-connected (`PathConnectedSpace SphereS2`). -/
lemma pathConnectedSpace_sphereS2 : PathConnectedSpace SphereS2 := by
  let e1 : SphereS2 := ⟨WithLp.toLp 2 ![1, 0, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩
  have hlin : ∀ a b : Euc 2, Joined a b := fun a b =>
    ⟨{ toFun := fun t => (1 - t.1) • a + t.1 • b
       continuous_toFun :=
         ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
           (continuous_subtype_val.smul continuous_const)
       source' := by simp
       target' := by simp }⟩
  have hjoin_e1 : ∀ y : SphereS2, Joined y e1 := by
    intro y
    let u₀ : Euc 2 := WithLp.toLp 2 ![1, 0]
    by_cases hy : 0 ≤ y.1 2
    · let f : Euc 2 → SphereS2 := fun u => ⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩
      have hf : Continuous f := Continuous.subtype_mk contDiff_sphereS2HemispherePlus.continuous _
      have hy_eq : f (sphereLocalCoord y) = y := by
        apply Subtype.ext
        have hsq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
          have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp y.2)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
          simpa [Real.norm_eq_abs, sq_abs] using h
        have hd : 0 < 1 + y.1 2 := by linarith
        have hcoord : sphereLocalCoord y = WithLp.toLp 2 ![y.1 0 / (1 + y.1 2), y.1 1 / (1 + y.1 2)] := by
          simp [sphereLocalCoord, hy]
        have hden : stereoDenom (sphereLocalCoord y) = 2 / (1 + y.1 2) := by
          rw [stereoDenom, hcoord]
          change 1 + (y.1 0 / (1 + y.1 2)) ^ 2 + (y.1 1 / (1 + y.1 2)) ^ 2 = 2 / (1 + y.1 2)
          field_simp [hd.ne']; nlinarith
        ext i; fin_cases i
        · dsimp only [f, sphereS2HemispherePlus]; rw [hden, hcoord]
          change 2 * (y.1 0 / (1 + y.1 2)) / (2 / (1 + y.1 2)) = y.1 0
          field_simp [hd.ne']
        · dsimp only [f, sphereS2HemispherePlus]; rw [hden, hcoord]
          change 2 * (y.1 1 / (1 + y.1 2)) / (2 / (1 + y.1 2)) = y.1 1
          field_simp [hd.ne']
        · dsimp only [f, sphereS2HemispherePlus]; rw [hden, hcoord]
          change (1 - (y.1 0 / (1 + y.1 2)) ^ 2 - (y.1 1 / (1 + y.1 2)) ^ 2) / (2 / (1 + y.1 2)) = y.1 2
          field_simp [hd.ne']; nlinarith
      have he1_eq : f u₀ = e1 := by
        apply Subtype.ext
        have hden : stereoDenom u₀ = 2 := by simp [stereoDenom, u₀]; norm_num
        ext i; fin_cases i <;> simp [f, e1, u₀, sphereS2HemispherePlus, hden]
      rw [← hy_eq, ← he1_eq]
      exact (hlin (sphereLocalCoord y) u₀).map hf
    · let f : Euc 2 → SphereS2 := fun u => ⟨sphereS2HemisphereMinus u, sphereS2HemisphereMinus_mem_sphere u⟩
      have hf : Continuous f := Continuous.subtype_mk contDiff_sphereS2HemisphereMinus.continuous _
      have hy_eq : f (sphereLocalCoord y) = y := by
        apply Subtype.ext
        have hsq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
          have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp y.2)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
          simpa [Real.norm_eq_abs, sq_abs] using h
        have hd : 0 < 1 - y.1 2 := by linarith
        have hcoord : sphereLocalCoord y = WithLp.toLp 2 ![y.1 0 / (1 - y.1 2), y.1 1 / (1 - y.1 2)] := by
          simp [sphereLocalCoord, hy]
        have hden : stereoDenom (sphereLocalCoord y) = 2 / (1 - y.1 2) := by
          rw [stereoDenom, hcoord]
          change 1 + (y.1 0 / (1 - y.1 2)) ^ 2 + (y.1 1 / (1 - y.1 2)) ^ 2 = 2 / (1 - y.1 2)
          field_simp [hd.ne']; nlinarith
        ext i; fin_cases i
        · dsimp only [f, sphereS2HemisphereMinus]; rw [hden, hcoord]
          change 2 * (y.1 0 / (1 - y.1 2)) / (2 / (1 - y.1 2)) = y.1 0
          field_simp [hd.ne']
        · dsimp only [f, sphereS2HemisphereMinus]; rw [hden, hcoord]
          change 2 * (y.1 1 / (1 - y.1 2)) / (2 / (1 - y.1 2)) = y.1 1
          field_simp [hd.ne']
        · dsimp only [f, sphereS2HemisphereMinus]; rw [hden, hcoord]
          change ((y.1 0 / (1 - y.1 2)) ^ 2 + (y.1 1 / (1 - y.1 2)) ^ 2 - 1) / (2 / (1 - y.1 2)) = y.1 2
          field_simp [hd.ne']; nlinarith
      have he1_eq : f u₀ = e1 := by
        apply Subtype.ext
        have hden : stereoDenom u₀ = 2 := by simp [stereoDenom, u₀]; norm_num
        ext i; fin_cases i <;> simp [f, e1, u₀, sphereS2HemisphereMinus, hden]
      rw [← hy_eq, ← he1_eq]
      exact (hlin (sphereLocalCoord y) u₀).map hf
  exact ⟨⟨e1⟩, fun x y => (hjoin_e1 x).trans (hjoin_e1 y).symm⟩

/-- **Automatic `ControlledWhitneyPairing` Inside Any `CInfFramedSphere`**:
Any two points `g.core y₁, g.core y₂` on a `CInfFramedSphere M K_W` whose full framed tube avoids
`B` and has `HasControlDiameter r δ` admit a `ControlledWhitneyPairing r δ (K_W ∪ B)` whose disc
factors through a path inside `SphereS2`! -/
theorem exists_controlledWhitneyPairing_on_cinfSphere
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K_W B : Set M}
    (g : CInfFramedSphere M K_W)
    (hdisjB : Disjoint (Set.range g.framing) B)
    (hsmall : HasControlDiameter r δ (Set.range g.framing))
    (y₁ y₂ : SphereS2) :
    Nonempty (ControlledWhitneyPairing r δ (K_W ∪ B) (g.core y₁) (g.core y₂)) := by
  have _ : PathConnectedSpace SphereS2 := pathConnectedSpace_sphereS2
  let γ : Path y₁ y₂ := PathConnectedSpace.somePath y₁ y₂
  let projI : ClosedD2 → unitInterval := fun u =>
    ⟨((u.1 : Euc 2) 0 + 1) / 2, by
      have hu : |(u.1 : Euc 2) 0| ≤ 1 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp u.2)
      constructor <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2]⟩
  have hproj_cont : Continuous projI :=
    Continuous.subtype_mk
      ((((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val).add
        continuous_const).div_const 2) _
  let disc : C(ClosedD2, M) :=
    ⟨fun u => g.core (γ (projI u)), g.core.continuous.comp (γ.continuous.comp hproj_cont)⟩
  let zNeg : BoundaryS1 := ⟨WithLp.toLp 2 ![-1, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
  let zPos : BoundaryS1 := ⟨WithLp.toLp 2 ![1, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
  have hrange_sub : Set.range disc ⊆ Set.range g.framing := by
    rintro _ ⟨u, rfl⟩
    exact g.range_core_subset ⟨γ (projI u), rfl⟩
  refine ⟨⟨disc, ⟨zNeg, ?_⟩, ⟨zPos, ?_⟩, ?_, ?_⟩⟩
  · change g.core (γ (projI (boundaryS1ToD2 zNeg))) = g.core y₁
    have h0 : projI (boundaryS1ToD2 zNeg) = 0 := Subtype.ext (by
      change (((-1 : ℝ) + 1) / 2) = 0; norm_num)
    rw [h0, γ.source]
  · change g.core (γ (projI (boundaryS1ToD2 zPos))) = g.core y₂
    have h1 : projI (boundaryS1ToD2 zPos) = 1 := Subtype.ext (by
      change (((1 : ℝ) + 1) / 2) = 1; norm_num)
    rw [h1, γ.target]
  · exact (Disjoint.union_right g.disjoint_K hdisjB).mono_left hrange_sub
  · intro a ha b hb
    exact hsmall a (hrange_sub ha) b (hrange_sub hb)

/-- Non-vanishing `manifoldTransverseSign4D` implies `IsManifoldTransverseAt 4`! -/
theorem isManifoldTransverseAt_of_manifoldTransverseSign4D_ne_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M} {x y : Euc 2}
    (hne : manifoldTransverseSign4D orient α β x y ≠ 0) :
    IsManifoldTransverseAt 4 α β x y := by
  intro _
  dsimp only [manifoldTransverseSign4D] at hne
  have hts_ne : transverseSign (show 2 + 2 = 4 by norm_num)
      ((chartAt Euc4 (α x)) ∘ α) ((chartAt Euc4 (α x)) ∘ β) x y ≠ 0 :=
    right_ne_zero_of_mul hne
  have hdet_ne : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      ((chartAt Euc4 (α x)) ∘ α) ((chartAt Euc4 (α x)) ∘ β) x y).toLinearMap ≠ 0 := by
    intro h0
    unfold transverseSign at hts_ne
    rw [h0] at hts_ne
    simp at hts_ne
  exact (transverseDiffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num)
    ((chartAt Euc4 (α x)) ∘ α) ((chartAt Euc4 (α x)) ∘ β) x y).mp hdet_ne

/-- Linear reflection `(u₀, u₁) ↦ (u₀, -u₁)` as a `ContinuousLinearEquiv` on `Euc 2`. -/
private def reflectY2CLE : Euc 2 ≃L[ℝ] Euc 2 := by
  let fwd : Euc 2 →ₗ[ℝ] Euc 2 :=
    { toFun := fun u => WithLp.toLp 2 ![u 0, -u 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c u => by ext i; fin_cases i <;> simp }
  exact (LinearEquiv.ofLinearMap fwd fwd
    (LinearMap.ext fun u => by ext i; fin_cases i <;> simp [fwd])
    (LinearMap.ext fun u => by ext i; fin_cases i <;> simp [fwd])).toContinuousLinearEquiv

private lemma reflectY2CLE_sphereLocalCoord4D (y : SphereS2) (hy : ¬ (0 ≤ y.1 2)) :
    reflectY2CLE (sphereLocalCoord4D y) = sphereLocalCoord y := by
  ext i; fin_cases i <;> simp [reflectY2CLE, sphereLocalCoord4D, sphereLocalCoord, hy]

/-- `LinearMap.range` of `fderiv` of `sphereLocalCoreMap4D` equals that of `cinfSphereLocalCoreMap`! -/
lemma fderiv_range_sphereLocalCoreMap4D_eq_cinf
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) (y : SphereS2) (e : M → Euc4) :
    LinearMap.range (fderiv ℝ (e ∘ sphereLocalCoreMap4D g y) (sphereLocalCoord4D y)).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ cinfSphereLocalCoreMap g y) (sphereLocalCoord y)).toLinearMap := by
  by_cases hy : 0 ≤ y.1 2
  · have hcoord : sphereLocalCoord4D y = sphereLocalCoord y := by
      simp [sphereLocalCoord4D, sphereLocalCoord, hy]
    have hmap : sphereLocalCoreMap4D g y = cinfSphereLocalCoreMap g y := by
      funext u; simp [sphereLocalCoreMap4D, sphereLocalParam4D, cinfSphereLocalCoreMap, hy]
    rw [hcoord, hmap]
  · have hmap : e ∘ sphereLocalCoreMap4D g y = (e ∘ cinfSphereLocalCoreMap g y) ∘ reflectY2CLE := by
      funext u
      simp [Function.comp, sphereLocalCoreMap4D, sphereLocalParam4D, sphereS2HemisphereMinusOriented,
        cinfSphereLocalCoreMap, reflectY2CLE, hy]
    rw [hmap, reflectY2CLE.comp_right_fderiv, reflectY2CLE_sphereLocalCoord4D y hy]
    ext v; constructor
    · rintro ⟨u, hu⟩
      exact ⟨reflectY2CLE u, hu⟩
    · rintro ⟨w, hw⟩
      refine ⟨reflectY2CLE.symm w, ?_⟩
      change (fderiv ℝ (e ∘ cinfSphereLocalCoreMap g y) (sphereLocalCoord y))
        (reflectY2CLE (reflectY2CLE.symm w)) = v
      rw [reflectY2CLE.apply_symm_apply]
      exact hw

lemma sphereLocalCoreMap4D_apply_coord
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) (y : SphereS2) :
    sphereLocalCoreMap4D g y (sphereLocalCoord4D y) = g.core y := by
  by_cases hy : 0 ≤ y.1 2
  · have h1 : sphereLocalCoreMap4D g y (sphereLocalCoord4D y) =
        cinfSphereLocalCoreMap g y (sphereLocalCoord y) := by
      simp [sphereLocalCoreMap4D, sphereLocalParam4D, cinfSphereLocalCoreMap,
        sphereLocalCoord4D, sphereLocalCoord, hy]
    rw [h1, cinfSphereLocalCoreMap_apply_coord]
  · have h1 : sphereLocalCoreMap4D g y (sphereLocalCoord4D y) =
        cinfSphereLocalCoreMap g y (reflectY2CLE (sphereLocalCoord4D y)) := by
      simp [sphereLocalCoreMap4D, sphereLocalParam4D, sphereS2HemisphereMinusOriented,
        cinfSphereLocalCoreMap, reflectY2CLE, hy]
    rw [h1, reflectY2CLE_sphereLocalCoord4D y hy, cinfSphereLocalCoreMap_apply_coord]

lemma isManifoldTransverseAt_cinf_disc_sphere_of_sign_ne_zero
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (f : CInfFramedDisc b) (g : CInfFramedSphere M K) {x : ClosedD2} {y : SphereS2}
    (hEq : f.core x = g.core y)
    (hne : manifoldTransverseSign4D orient (discCoreMap4D f) (sphereLocalCoreMap4D g y)
      x.1 (sphereLocalCoord4D y) ≠ 0) :
    IsManifoldTransverseAt 4 (cinfDiscCoreMap f) (cinfSphereLocalCoreMap g y)
      x.1 (sphereLocalCoord y) := by
  have hraw := isManifoldTransverseAt_of_manifoldTransverseSign4D_ne_zero orient hne
  have hEq1 : discCoreMap4D f x.1 = sphereLocalCoreMap4D g y (sphereLocalCoord4D y) := by
    change cinfDiscCoreMap f x.1 = _
    rw [cinfDiscCoreMap_eq_core f x, sphereLocalCoreMap4D_apply_coord g y, hEq]
  have h1 := hraw hEq1
  intro _
  dsimp only at h1 ⊢
  change (LinearMap.range (fderiv ℝ (chartAt Euc4 (cinfDiscCoreMap f x.1) ∘ cinfDiscCoreMap f) x.1).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (chartAt Euc4 (cinfDiscCoreMap f x.1) ∘ cinfSphereLocalCoreMap g y)
      (sphereLocalCoord y)).toLinearMap) = ⊤
  rw [← fderiv_range_sphereLocalCoreMap4D_eq_cinf g y (chartAt Euc4 (cinfDiscCoreMap f x.1))]
  exact h1

lemma isManifoldTransverseAt_cinf_sphere_sphere_of_sign_ne_zero
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    (g₁ g₂ : CInfFramedSphere M K) {y₁ y₂ : SphereS2}
    (hEq : g₁.core y₁ = g₂.core y₂)
    (hne : manifoldTransverseSign4D orient (sphereLocalCoreMap4D g₁ y₁) (sphereLocalCoreMap4D g₂ y₂)
      (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0) :
    IsManifoldTransverseAt 4 (cinfSphereLocalCoreMap g₁ y₁) (cinfSphereLocalCoreMap g₂ y₂)
      (sphereLocalCoord y₁) (sphereLocalCoord y₂) := by
  have hraw := isManifoldTransverseAt_of_manifoldTransverseSign4D_ne_zero orient hne
  have hEq1 : sphereLocalCoreMap4D g₁ y₁ (sphereLocalCoord4D y₁) =
      sphereLocalCoreMap4D g₂ y₂ (sphereLocalCoord4D y₂) := by
    rw [sphereLocalCoreMap4D_apply_coord g₁ y₁, sphereLocalCoreMap4D_apply_coord g₂ y₂, hEq]
  have h1 := hraw hEq1
  intro _
  dsimp only at h1 ⊢
  rw [sphereLocalCoreMap4D_apply_coord g₁ y₁] at h1
  rw [cinfSphereLocalCoreMap_apply_coord g₁ y₁]
  rw [← fderiv_range_sphereLocalCoreMap4D_eq_cinf g₁ y₁ (chartAt Euc4 (g₁.core y₁)),
      ← fderiv_range_sphereLocalCoreMap4D_eq_cinf g₂ y₂ (chartAt Euc4 (g₁.core y₁))]
  exact h1

/-- Direct `SmoothTransverseChart` on `K_tot = K_W ∪ B` for a transverse disc–sphere intersection
(requiring ONLY `Disjoint (Set.range g.framing) B`, `IsClosed K_tot`, and interior `x ∈ OpenD2`)! -/
theorem exists_smoothTransverseChart_on_union_bdy_disc_sphere
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) (δ : ControlRadius)
    {K_W B : Set M} (hKtot : IsClosed (K_W ∪ B))
    {b : FramedDiskBoundary M K_W} (f : CInfFramedDisc b) (g : CInfFramedSphere M K_W)
    (hdisjB : Disjoint (Set.range g.framing) B)
    {x : ClosedD2} (hx_open : (x : Euc 2) ∈ OpenD2) {y : SphereS2}
    (hEq : f.core x = g.core y)
    (htrans : IsManifoldTransverseAt 4 (cinfDiscCoreMap f) (cinfSphereLocalCoreMap g y)
      x.1 (sphereLocalCoord y)) :
    Nonempty (SmoothTransverseChart r δ (K_W ∪ B) (Set.range f.core) (Set.range g.core) (f.core x)) := by
  have hEq' : cinfDiscCoreMap f x.1 = cinfSphereLocalCoreMap g y (sphereLocalCoord y) := by
    rw [cinfDiscCoreMap_eq_core f x, cinfSphereLocalCoreMap_apply_coord g y, hEq]
  have hpK : cinfDiscCoreMap f x.1 ∉ K_W ∪ B := by
    rw [cinfDiscCoreMap_eq_core f x, hEq]
    exact Set.disjoint_left.mp
      ((Disjoint.union_right g.disjoint_K hdisjB).mono_left g.range_core_subset) ⟨y, rfl⟩
  obtain ⟨T⟩ := exists_smoothTransverseChart_of_manifold_transverse hr δ hKtot
    Metric.isOpen_ball isOpen_univ (contMDiff_cinfDiscCoreMap f).contMDiffOn
    (contMDiff_cinfSphereLocalCoreMap g y).contMDiffOn hx_open (mem_univ _) hEq' hpK htrans
  have hT' := smoothTransverseChartMono T (cinfDiscCoreMap_image_openD2_subset f)
    (cinfSphereLocalCoreMap_image_univ_subset g y)
  rw [cinfDiscCoreMap_eq_core f x] at hT'
  exact ⟨hT'⟩

/-- Direct `SmoothTransverseChart` on `K_tot = K_W ∪ B` for a transverse sphere–sphere intersection! -/
theorem exists_smoothTransverseChart_on_union_bdy_sphere_sphere
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) (δ : ControlRadius)
    {K_W B : Set M} (hKtot : IsClosed (K_W ∪ B))
    (g₁ g₂ : CInfFramedSphere M K_W)
    (hdisjB₁ : Disjoint (Set.range g₁.framing) B)
    {y₁ y₂ : SphereS2}
    (hEq : g₁.core y₁ = g₂.core y₂)
    (htrans : IsManifoldTransverseAt 4 (cinfSphereLocalCoreMap g₁ y₁) (cinfSphereLocalCoreMap g₂ y₂)
      (sphereLocalCoord y₁) (sphereLocalCoord y₂)) :
    Nonempty (SmoothTransverseChart r δ (K_W ∪ B) (Set.range g₁.core) (Set.range g₂.core) (g₁.core y₁)) := by
  have hEq' : cinfSphereLocalCoreMap g₁ y₁ (sphereLocalCoord y₁) =
      cinfSphereLocalCoreMap g₂ y₂ (sphereLocalCoord y₂) := by
    rw [cinfSphereLocalCoreMap_apply_coord g₁ y₁, cinfSphereLocalCoreMap_apply_coord g₂ y₂, hEq]
  have hpK : cinfSphereLocalCoreMap g₁ y₁ (sphereLocalCoord y₁) ∉ K_W ∪ B := by
    rw [cinfSphereLocalCoreMap_apply_coord g₁ y₁]
    exact Set.disjoint_left.mp
      ((Disjoint.union_right g₁.disjoint_K hdisjB₁).mono_left g₁.range_core_subset) ⟨y₁, rfl⟩
  obtain ⟨T⟩ := exists_smoothTransverseChart_of_manifold_transverse hr δ hKtot
    isOpen_univ isOpen_univ (contMDiff_cinfSphereLocalCoreMap g₁ y₁).contMDiffOn
    (contMDiff_cinfSphereLocalCoreMap g₂ y₂).contMDiffOn (mem_univ _) (mem_univ _) hEq' hpK htrans
  have hT' := smoothTransverseChartMono T (cinfSphereLocalCoreMap_image_univ_subset g₁ y₁)
    (cinfSphereLocalCoreMap_image_univ_subset g₂ y₂)
  rw [cinfSphereLocalCoreMap_apply_coord g₁ y₁] at hT'
  exact ⟨hT'⟩

/-- **Reduced Geometric Input for BKKPR Steps 3–4 (`BKKPR20Step34GeomData`)**:
Drops ALL 16 signed-duality, sign-agreement, and `SmoothTransverseChart` fields of
`BKKPR20Step34Input`, requiring ONLY finiteness, non-vanishing `manifoldTransverseSign4D`, and
algebraic intersection sums (`1` diagonal, `0` off-diagonal / dual–dual / dual–self)! -/
structure BKKPR20Step34GeomData
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → HalfLine) (δ_det : ControlRadius) (ι₁ ι₂ κ : Type) [DecidableEq ι₂] where
  continuous_r : Continuous r
  proper_r : Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact HalfLine)
  orient : SmoothOrientation4D M
  S_sys : SphereCollarDualSystem r δ_det (ι₁ ⊕ ι₂) κ
  hfill_M : ∀ γ : C(BoundaryS1, M),
    ∃ G : C(ClosedD2, M),
      (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
      ∀ u : ClosedD2, ∃ z : BoundaryS1,
        dist (r (G u)) (r (γ z)) < chainControlRadius δ_det 4 (by omega) (r (G u))
  perm : ι₁ ≃ ι₂
  p : ι₁ → M
  hp_in : ∀ x, p x ∈ Set.range (S_sys.sph (Sum.inr (perm x))).core ∩
                     Set.range (S_sys.sph (Sum.inl x)).core
  pairX : κ → ι₁
  pairY : κ → ι₂
  K_W : Set M
  b_int : κ → FramedDiskBoundary M K_W
  col : ∀ k : κ, WhitneyOuterCollarData (b_int k)
  K_W_eq : K_W = S_sys.ObsSph ∪
    ⋃ k : κ, (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelOuterOpen}
  col_range_eq : ∀ k : κ, Set.range (col k).collarMap = S_sys.colCore k
  col_disj_p : ∀ k : κ, Disjoint (Set.range (col k).collarMap) (Set.range p)
  col_A : ∀ k : κ, Set.range (S_sys.sph (Sum.inr (pairY k))).core ∩ Set.range (col k).collarMap =
    (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelSheetA}
  col_B : ∀ k : κ, Set.range (S_sys.sph (Sum.inl (pairX k))).core ∩ Set.range (col k).collarMap =
    (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelSheetB}
  col_otherA : ∀ k y, y ≠ pairY k →
    Disjoint (Set.range (S_sys.sph (Sum.inr y)).core) (Set.range (col k).collarMap)
  col_otherB : ∀ k x, x ≠ pairX k →
    Disjoint (Set.range (S_sys.sph (Sum.inl x)).core) (Set.range (col k).collarMap)
  excess_cover : ∀ x y m,
    m ∈ Set.range (S_sys.sph (Sum.inr y)).core ∩ Set.range (S_sys.sph (Sum.inl x)).core →
    ¬ (perm x = y ∧ m = p x) →
    ∃ k : κ, pairX k = x ∧ pairY k = y ∧ m ∈ Set.range (col k).collarMap
  discCInf : ∀ k : κ, CInfFramedDisc (b_int k)
  disc_small : ∀ k : κ, HasControlDiameter r δ_det (Set.range (discCInf k).framing)
  disc_bijective_fderiv : ∀ (k : κ) (q : StandardHandle),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((discCInf k).extMap (handleToEuc4 q)) ∘ (discCInf k).extMap)
        (handleToEuc4 q))
  disc_dp_open : ∀ (k : κ) (x y : ClosedD2), x ≠ y →
    (discCInf k).core x = (discCInf k).core y → (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2
  disc_finite_dp : ∀ k : κ,
    {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ (discCInf k).core q.1 = (discCInf k).core q.2}.Finite
  disc_disjoint_bdy_ne : ∀ k₁ k₂ : κ, k₁ ≠ k₂ →
    Disjoint (Set.range (discCInf k₁).framing) (Set.range (b_int k₂).map)
  disc_int_disjoint_bdy : ∀ k : κ,
    Disjoint ((discCInf k).framing '' handleInterior) (Set.range (b_int k).map)
  dualCInf : κ → CInfFramedSphere M K_W
  dual_small : ∀ k : κ, HasControlDiameter r δ_det (Set.range (dualCInf k).framing)
  dual_disjoint_bdy : ∀ k₁ k₂ : κ,
    Disjoint (Set.range (dualCInf k₁).framing) (Set.range (b_int k₂).map)
  dual_bijective_fderiv : ∀ (k : κ) (x : SphereS2) (v : ClosedD2),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((dualCInf k).framing (x, v)) ∘ sphereLocalFramedMap4D (dualCInf k) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))
  locally_finite : LocallyFinite (fun k : κ =>
    Set.range (discCInf k).framing ∪ Set.range (dualCInf k).framing)
  -- ONLY finiteness + transversality + algebraic sums (ZERO pairings, ZERO charts!):
  disc_dual_finite : ∀ k₁ k₂ : κ,
    {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2}.Finite
  disc_dual_trans : ∀ (k₁ k₂ : κ) (q : ClosedD2 × SphereS2),
    (discCInf k₁).core q.1 = (dualCInf k₂).core q.2 →
    manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
      (sphereLocalCoreMap4D (dualCInf k₂) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0
  disc_dual_diag_sum : ∀ k : κ,
    letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k).core q.1 = (dualCInf k).core q.2} :=
      (disc_dual_finite k k).fintype
    (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k).core q.1 = (dualCInf k).core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
        (sphereLocalCoreMap4D (dualCInf k) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 1
  disc_dual_off_sum : ∀ k₁ k₂ : κ, k₁ ≠ k₂ →
    letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2} :=
      (disc_dual_finite k₁ k₂).fintype
    (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
        (sphereLocalCoreMap4D (dualCInf k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0
  dual_dual_finite : ∀ k₁ k₂ : κ, k₁ ≠ k₂ →
    {q : SphereS2 × SphereS2 | (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2}.Finite
  dual_dual_trans : ∀ (k₁ k₂ : κ), k₁ ≠ k₂ → ∀ q : SphereS2 × SphereS2,
    (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2 →
    manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k₁) q.1)
      (sphereLocalCoreMap4D (dualCInf k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  dual_dual_sum : ∀ k₁ k₂ : κ, (hne : k₁ ≠ k₂) →
    letI : Fintype {q : SphereS2 × SphereS2 | (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2} :=
      (dual_dual_finite k₁ k₂ hne).fintype
    (∑ q : {q : SphereS2 × SphereS2 | (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2},
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k₁) q.1.1)
        (sphereLocalCoreMap4D (dualCInf k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0
  dual_self_finite : ∀ k : κ,
    {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2}.Finite
  dual_self_trans : ∀ (k : κ) (q : SphereS2 × SphereS2),
    q.1 ≠ q.2 → (dualCInf k).core q.1 = (dualCInf k).core q.2 →
    manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k) q.1)
      (sphereLocalCoreMap4D (dualCInf k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  dual_self_sum : ∀ k : κ,
    letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2} :=
      (dual_self_finite k).fintype
    (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2},
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k) q.1.1)
        (sphereLocalCoreMap4D (dualCInf k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0

private lemma signToInt_decide_pos_eq_of_pm_one {z : ℤ}
    (hpm : z = 1 ∨ z = -1) :
    signToInt (decide (0 < z)) = z := by
  rcases hpm with rfl | rfl <;> decide

private lemma manifoldTransverseSign4D_eq_pm_one_of_ne_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M} {x y : Euc 2}
    (hne : manifoldTransverseSign4D orient α β x y ≠ 0) :
    manifoldTransverseSign4D orient α β x y = 1 ∨
      manifoldTransverseSign4D orient α β x y = -1 := by
  dsimp only [manifoldTransverseSign4D] at hne ⊢
  have hcs := orient.chartSign_eq_pm_one (chartAt Euc4 (α x))
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α x))
    (α x) (mem_chart_source Euc4 (α x))
  have hts_ne : transverseSign (show 2 + 2 = 4 by norm_num)
      ((chartAt Euc4 (α x)) ∘ α) ((chartAt Euc4 (α x)) ∘ β) x y ≠ 0 :=
    right_ne_zero_of_mul hne
  have hts : transverseSign (show 2 + 2 = 4 by norm_num)
      ((chartAt Euc4 (α x)) ∘ α) ((chartAt Euc4 (α x)) ∘ β) x y = 1 ∨
      transverseSign (show 2 + 2 = 4 by norm_num)
      ((chartAt Euc4 (α x)) ∘ α) ((chartAt Euc4 (α x)) ∘ β) x y = -1 := by
    dsimp only [transverseSign] at hts_ne ⊢
    split_ifs at hts_ne ⊢
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hts_ne rfl)
  rcases hcs with h1 | h1 <;> rcases hts with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- **PART 1 HEADLINE CONSTRUCTOR (`BKKPR20Step34GeomData.toBKKPR20Step34Input`)**:
Automatically discharges ALL 16 signed-duality, sign-agreement, and `SmoothTransverseChart` fields
of `BKKPR20Step34Input` from `BKKPR20Step34GeomData`! -/
def BKKPR20Step34GeomData.toBKKPR20Step34Input
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ κ : Type} [DecidableEq ι₂]
    (G : BKKPR20Step34GeomData r δ_det ι₁ ι₂ κ) :
    BKKPR20Step34Input r δ_det ι₁ ι₂ κ := by
  classical
  let B_all : Set M := ⋃ l : κ, Set.range (G.b_int l).map
  have hKtot_eq : G.K_W ∪ B_all = G.S_sys.ObsAll := by
    ext m
    simp only [G.K_W_eq, B_all, SphereCollarDualSystem.ObsAll, SphereCollarDualSystem.ObsCol,
      mem_union, mem_iUnion]
    constructor
    · rintro ((hS | ⟨k, z, _, rfl⟩) | ⟨k, q, rfl⟩)
      · exact Or.inl hS
      · right; refine ⟨k, ?_⟩; rw [← G.col_range_eq k]; exact ⟨z, rfl⟩
      · right; refine ⟨k, ?_⟩; rw [← G.col_range_eq k, (G.col k).agrees_b_int q]; exact ⟨_, rfl⟩
    · rintro (hS | ⟨k, hk⟩)
      · exact Or.inl (Or.inl hS)
      · rw [← G.col_range_eq k] at hk
        rcases hk with ⟨z, rfl⟩
        by_cases hz : z.1 ∈ whitneyModelOuterOpen
        · exact Or.inl (Or.inr ⟨k, z, hz, rfl⟩)
        · right; refine ⟨k, ?_⟩
          have hz_eq : z.1 0 ^ 2 + (z.1 1 - 3 / 2) ^ 2 = (1 / 8 : ℝ) ^ 2 :=
            le_antisymm (le_of_not_gt fun h => hz ⟨z.2.1, h⟩) z.2.2
          have hz_in : z.1 ∈ Set.range whitneyInnerParam := by
            rw [whitneyInnerParam_range_eq]; exact ⟨z.2.1, hz_eq.le⟩
          rcases hz_in with ⟨p₀, hp₀⟩
          have hp_att : p₀ ∈ attachingRegion := (whitneyInnerParam_attaching_iff p₀).mpr (hp₀.symm ▸ hz_eq)
          refine ⟨⟨p₀, hp_att⟩, ?_⟩
          rw [(G.col k).agrees_b_int ⟨p₀, hp_att⟩]
          congr 1; exact Subtype.ext hp₀
  have hKtot_closed : IsClosed (G.K_W ∪ B_all) := by
    rw [hKtot_eq]
    have hSph_cl : IsClosed G.S_sys.ObsSph :=
      G.S_sys.sph_lf.isClosed_iUnion fun i => (isCompact_range (G.S_sys.sph i).core.continuous).isClosed
    have hCol_cl : IsClosed G.S_sys.ObsCol := by
      have hlf : LocallyFinite (fun k => G.S_sys.colCore k) :=
        G.S_sys.colTube_lf.subset fun k => Set.image_subset_range _ _
      have hcpt_col : ∀ k, IsCompact (G.S_sys.colCore k) := fun k => by
        rw [← G.col_range_eq k]
        have _ : CompactSpace whitneyModelOuterCollar :=
          isCompact_iff_compactSpace.mp isCompact_whitneyModelOuterCollar
        exact isCompact_range (G.col k).continuous_collarMap
      exact hlf.isClosed_iUnion fun k => (hcpt_col k).isClosed
    exact hSph_cl.union hCol_cl
  have hdual_disjB : ∀ k : κ, Disjoint (Set.range (G.dualCInf k).framing) B_all := fun k => by
    rw [Set.disjoint_iUnion_right]
    exact fun l => G.dual_disjoint_bdy k l
  -- Interiority of disc–dual intersections: since `dualCInf k₂` avoids `b_int k₁`, `x ∈ OpenD2`!
  have hdisc_dual_int : ∀ (k₁ k₂ : κ) (x : ClosedD2) (y : SphereS2),
      (G.discCInf k₁).core x = (G.dualCInf k₂).core y → (x : Euc 2) ∈ OpenD2 := fun k₁ k₂ x y hEq => by
    have hx_le : ‖(x : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    refine mem_ball_zero_iff.mpr (lt_of_le_of_ne hx_le fun h1 => ?_)
    have hx_att : (x, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ attachingRegion := by
      change (x : Euc 2) ∈ BoundaryS1
      exact mem_sphere_zero_iff_norm.mpr h1
    have hmem_bdy : (G.discCInf k₁).core x ∈ Set.range (G.b_int k₁).map := by
      refine ⟨⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx_att⟩, ?_⟩
      exact ((G.discCInf k₁).agrees_boundary ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx_att⟩).symm
    have hmem_dual : (G.discCInf k₁).core x ∈ Set.range (G.dualCInf k₂).framing := by
      rw [hEq]; exact (G.dualCInf k₂).range_core_subset ⟨y, rfl⟩
    exact Set.disjoint_left.mp (G.dual_disjoint_bdy k₂ k₁) hmem_dual hmem_bdy
  -- 1. Build `diag_dual k`
  let diag_sign_fn : ∀ k, {q : ClosedD2 × SphereS2 | (G.discCInf k).core q.1 = (G.dualCInf k).core q.2} → Bool :=
    fun k q => decide (0 < manifoldTransverseSign4D G.orient (discCoreMap4D (G.discCInf k))
      (sphereLocalCoreMap4D (G.dualCInf k) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2))
  have hdiag_sign_eq : ∀ k q,
      signToInt (diag_sign_fn k q) =
        manifoldTransverseSign4D G.orient (discCoreMap4D (G.discCInf k))
          (sphereLocalCoreMap4D (G.dualCInf k) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2) := fun k q =>
    signToInt_decide_pos_eq_of_pm_one
      (manifoldTransverseSign4D_eq_pm_one_of_ne_zero G.orient (G.disc_dual_trans k k q.1 q.2))
  have hdiag_ex : ∀ k : κ, ∃ p₀ : {q : ClosedD2 × SphereS2 | (G.discCInf k).core q.1 = (G.dualCInf k).core q.2},
      diag_sign_fn k p₀ = true ∧
      ∃ inv : {q : {q : ClosedD2 × SphereS2 | (G.discCInf k).core q.1 = (G.dualCInf k).core q.2} // q ≠ p₀} →
              {q : {q : ClosedD2 × SphereS2 | (G.discCInf k).core q.1 = (G.dualCInf k).core q.2} // q ≠ p₀},
        Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
        (∀ q, diag_sign_fn k (inv q).1 = !(diag_sign_fn k q.1)) := fun k => by
    let _ : Fintype {q : ClosedD2 × SphereS2 | (G.discCInf k).core q.1 = (G.dualCInf k).core q.2} :=
      (G.disc_dual_finite k k).fintype
    refine exists_distinguished_and_signReversing_involution_of_sum_one (diag_sign_fn k) ?_
    convert G.disc_dual_diag_sum k using 1
    exact Finset.sum_congr rfl fun q _ => hdiag_sign_eq k q
  let diag_dual : ∀ k : κ, SignedDeltaAlgebraicallyDual r δ_det (G.K_W ∪ B_all)
      (G.discCInf k).core (G.dualCInf k).core := fun k =>
    let p₀ := (hdiag_ex k).choose
    let hp₀ := (hdiag_ex k).choose_spec.1
    let inv := (hdiag_ex k).choose_spec.2.choose
    let hinv := (hdiag_ex k).choose_spec.2.choose_spec
    { points := {q : ClosedD2 × SphereS2 | (G.discCInf k).core q.1 = (G.dualCInf k).core q.2}
      finite := G.disc_dual_finite k k
      eq_coincidence := rfl
      sign := diag_sign_fn k
      distinguished := p₀
      distinguished_pos := hp₀
      restInvolution := inv
      rest_involutive := hinv.1
      rest_no_fixed := hinv.2.1
      rest_opposite_sign := hinv.2.2
      rest_whitney := fun q => by
        rw [q.1.2, (inv q).1.2]
        exact exists_controlledWhitneyPairing_on_cinfSphere (G.dualCInf k) (hdual_disjB k)
          (G.dual_small k) q.1.1.2 (inv q).1.1.2 }
  -- 2. Build `off_diag_trivial k₁ k₂ hne`
  let off_sign_fn : ∀ k₁ k₂, {q : ClosedD2 × SphereS2 | (G.discCInf k₁).core q.1 = (G.dualCInf k₂).core q.2} → Bool :=
    fun k₁ k₂ q => decide (0 < manifoldTransverseSign4D G.orient (discCoreMap4D (G.discCInf k₁))
      (sphereLocalCoreMap4D (G.dualCInf k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2))
  have hoff_sign_eq : ∀ k₁ k₂ q,
      signToInt (off_sign_fn k₁ k₂ q) =
        manifoldTransverseSign4D G.orient (discCoreMap4D (G.discCInf k₁))
          (sphereLocalCoreMap4D (G.dualCInf k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2) := fun k₁ k₂ q =>
    signToInt_decide_pos_eq_of_pm_one
      (manifoldTransverseSign4D_eq_pm_one_of_ne_zero G.orient (G.disc_dual_trans k₁ k₂ q.1 q.2))
  have hoff_ex : ∀ k₁ k₂ (hne : k₁ ≠ k₂),
      ∃ inv : {q : ClosedD2 × SphereS2 | (G.discCInf k₁).core q.1 = (G.dualCInf k₂).core q.2} →
              {q : ClosedD2 × SphereS2 | (G.discCInf k₁).core q.1 = (G.dualCInf k₂).core q.2},
        Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
        (∀ q, off_sign_fn k₁ k₂ (inv q) = !(off_sign_fn k₁ k₂ q)) := fun k₁ k₂ hne => by
    let _ : Fintype {q : ClosedD2 × SphereS2 | (G.discCInf k₁).core q.1 = (G.dualCInf k₂).core q.2} :=
      (G.disc_dual_finite k₁ k₂).fintype
    refine exists_signReversing_involution_of_sum_zero (off_sign_fn k₁ k₂) ?_
    convert G.disc_dual_off_sum k₁ k₂ hne using 1
    exact Finset.sum_congr rfl fun q _ => hoff_sign_eq k₁ k₂ q
  let off_diag_trivial : ∀ k₁ k₂ : κ, k₁ ≠ k₂ →
      SignedDeltaAlgebraicallyTrivial r δ_det (G.K_W ∪ B_all)
        (G.discCInf k₁).core (G.dualCInf k₂).core := fun k₁ k₂ hne =>
    let inv := (hoff_ex k₁ k₂ hne).choose
    let hinv := (hoff_ex k₁ k₂ hne).choose_spec
    { points := {q : ClosedD2 × SphereS2 | (G.discCInf k₁).core q.1 = (G.dualCInf k₂).core q.2}
      finite := G.disc_dual_finite k₁ k₂
      eq_coincidence := rfl
      sign := off_sign_fn k₁ k₂
      pairInvolution := inv
      involutive := hinv.1
      no_fixed := hinv.2.1
      opposite_sign := hinv.2.2
      controlled_whitney := fun q => by
        rw [q.2, (inv q).2]
        exact exists_controlledWhitneyPairing_on_cinfSphere (G.dualCInf k₂) (hdual_disjB k₂)
          (G.dual_small k₂) q.1.2 (inv q).1.2 }
  -- 3. Build `dual_off_diag_trivial k₁ k₂ hne`
  let dual_off_sign_fn : ∀ k₁ k₂, {q : SphereS2 × SphereS2 | (G.dualCInf k₁).core q.1 = (G.dualCInf k₂).core q.2} → Bool :=
    fun k₁ k₂ q => decide (0 < manifoldTransverseSign4D G.orient (sphereLocalCoreMap4D (G.dualCInf k₁) q.1.1)
      (sphereLocalCoreMap4D (G.dualCInf k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))
  have hdual_off_sign_eq : ∀ k₁ k₂ (hne : k₁ ≠ k₂) q,
      signToInt (dual_off_sign_fn k₁ k₂ q) =
        manifoldTransverseSign4D G.orient (sphereLocalCoreMap4D (G.dualCInf k₁) q.1.1)
          (sphereLocalCoreMap4D (G.dualCInf k₂) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) := fun k₁ k₂ hne q =>
    signToInt_decide_pos_eq_of_pm_one
      (manifoldTransverseSign4D_eq_pm_one_of_ne_zero G.orient (G.dual_dual_trans k₁ k₂ hne q.1 q.2))
  have hdual_off_ex : ∀ k₁ k₂ (hne : k₁ ≠ k₂),
      ∃ inv : {q : SphereS2 × SphereS2 | (G.dualCInf k₁).core q.1 = (G.dualCInf k₂).core q.2} →
              {q : SphereS2 × SphereS2 | (G.dualCInf k₁).core q.1 = (G.dualCInf k₂).core q.2},
        Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
        (∀ q, dual_off_sign_fn k₁ k₂ (inv q) = !(dual_off_sign_fn k₁ k₂ q)) := fun k₁ k₂ hne => by
    let _ : Fintype {q : SphereS2 × SphereS2 | (G.dualCInf k₁).core q.1 = (G.dualCInf k₂).core q.2} :=
      (G.dual_dual_finite k₁ k₂ hne).fintype
    refine exists_signReversing_involution_of_sum_zero (dual_off_sign_fn k₁ k₂) ?_
    convert G.dual_dual_sum k₁ k₂ hne using 1
    exact Finset.sum_congr rfl fun q _ => hdual_off_sign_eq k₁ k₂ hne q
  let dual_off_diag_trivial : ∀ k₁ k₂ : κ, k₁ ≠ k₂ →
      SignedDeltaAlgebraicallyTrivial r δ_det (G.K_W ∪ B_all)
        (G.dualCInf k₁).core (G.dualCInf k₂).core := fun k₁ k₂ hne =>
    let inv := (hdual_off_ex k₁ k₂ hne).choose
    let hinv := (hdual_off_ex k₁ k₂ hne).choose_spec
    { points := {q : SphereS2 × SphereS2 | (G.dualCInf k₁).core q.1 = (G.dualCInf k₂).core q.2}
      finite := G.dual_dual_finite k₁ k₂ hne
      eq_coincidence := rfl
      sign := dual_off_sign_fn k₁ k₂
      pairInvolution := inv
      involutive := hinv.1
      no_fixed := hinv.2.1
      opposite_sign := hinv.2.2
      controlled_whitney := fun q =>
        exists_controlledWhitneyPairing_on_cinfSphere (G.dualCInf k₁) (hdual_disjB k₁)
          (G.dual_small k₁) q.1.1 (inv q).1.1 }
  -- 4. Build `dual_self_trivial k`
  let dual_self_sign_fn : ∀ k,
      {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.dualCInf k).core q.1 = (G.dualCInf k).core q.2} → Bool :=
    fun k q => decide (0 < manifoldTransverseSign4D G.orient (sphereLocalCoreMap4D (G.dualCInf k) q.1.1)
      (sphereLocalCoreMap4D (G.dualCInf k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))
  have hdual_self_sign_eq : ∀ k q,
      signToInt (dual_self_sign_fn k q) =
        manifoldTransverseSign4D G.orient (sphereLocalCoreMap4D (G.dualCInf k) q.1.1)
          (sphereLocalCoreMap4D (G.dualCInf k) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) := fun k q =>
    signToInt_decide_pos_eq_of_pm_one
      (manifoldTransverseSign4D_eq_pm_one_of_ne_zero G.orient (G.dual_self_trans k q.1 q.2.1 q.2.2))
  have hdual_self_ex : ∀ k : κ,
      ∃ inv : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.dualCInf k).core q.1 = (G.dualCInf k).core q.2} →
              {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.dualCInf k).core q.1 = (G.dualCInf k).core q.2},
        Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
        (∀ q, dual_self_sign_fn k (inv q) = !(dual_self_sign_fn k q)) := fun k => by
    let _ : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.dualCInf k).core q.1 = (G.dualCInf k).core q.2} :=
      (G.dual_self_finite k).fintype
    refine exists_signReversing_involution_of_sum_zero (dual_self_sign_fn k) ?_
    convert G.dual_self_sum k using 1
    exact Finset.sum_congr rfl fun q _ => hdual_self_sign_eq k q
  let dual_self_trivial : ∀ k : κ, SignedSelfIntersectionTrivial r δ_det (G.K_W ∪ B_all)
      (G.dualCInf k).core := fun k =>
    let inv := (hdual_self_ex k).choose
    let hinv := (hdual_self_ex k).choose_spec
    { finite_self := G.dual_self_finite k
      sign := dual_self_sign_fn k
      inv := inv
      involutive := hinv.1
      no_fixed := hinv.2.1
      opposite_sign := hinv.2.2
      controlled_whitney := fun q =>
        exists_controlledWhitneyPairing_on_cinfSphere (G.dualCInf k) (hdual_disjB k)
          (G.dual_small k) q.1.1 (inv q).1.1 }
  exact
    { continuous_r := G.continuous_r
      proper_r := G.proper_r
      orient := G.orient
      S_sys := G.S_sys
      hfill_M := G.hfill_M
      perm := G.perm
      p := G.p
      hp_in := G.hp_in
      pairX := G.pairX
      pairY := G.pairY
      K_W := G.K_W
      b_int := G.b_int
      col := G.col
      K_W_eq := G.K_W_eq
      col_range_eq := G.col_range_eq
      col_disj_p := G.col_disj_p
      col_A := G.col_A
      col_B := G.col_B
      col_otherA := G.col_otherA
      col_otherB := G.col_otherB
      excess_cover := G.excess_cover
      discCInf := G.discCInf
      disc_small := G.disc_small
      disc_bijective_fderiv := G.disc_bijective_fderiv
      disc_dp_open := G.disc_dp_open
      disc_finite_dp := G.disc_finite_dp
      disc_disjoint_bdy_ne := G.disc_disjoint_bdy_ne
      disc_int_disjoint_bdy := G.disc_int_disjoint_bdy
      dualCInf := G.dualCInf
      dual_small := G.dual_small
      dual_disjoint_bdy := G.dual_disjoint_bdy
      dual_bijective_fderiv := G.dual_bijective_fderiv
      locally_finite := G.locally_finite
      diag_dual := diag_dual
      off_diag_trivial := off_diag_trivial
      dual_off_diag_trivial := dual_off_diag_trivial
      dual_self_trivial := dual_self_trivial
      diag_sign_eq := hdiag_sign_eq
      off_diag_sign_eq := fun k₁ k₂ _ q => hoff_sign_eq k₁ k₂ q
      dual_off_diag_sign_eq := hdual_off_sign_eq
      dual_self_sign_eq := hdual_self_sign_eq
      diag_charts := fun k q =>
        (exists_smoothTransverseChart_on_union_bdy_disc_sphere G.continuous_r δ_det hKtot_closed
          (G.discCInf k) (G.dualCInf k) (hdual_disjB k)
          (hdisc_dual_int k k q.1.1 q.1.2 q.2) q.2
          (isManifoldTransverseAt_cinf_disc_sphere_of_sign_ne_zero G.orient (G.discCInf k) (G.dualCInf k)
            q.2 (G.disc_dual_trans k k q.1 q.2))).some
      off_diag_charts := fun k₁ k₂ _ q =>
        (exists_smoothTransverseChart_on_union_bdy_disc_sphere G.continuous_r δ_det hKtot_closed
          (G.discCInf k₁) (G.dualCInf k₂) (hdual_disjB k₂)
          (hdisc_dual_int k₁ k₂ q.1.1 q.1.2 q.2) q.2
          (isManifoldTransverseAt_cinf_disc_sphere_of_sign_ne_zero G.orient (G.discCInf k₁) (G.dualCInf k₂)
            q.2 (G.disc_dual_trans k₁ k₂ q.1 q.2))).some
      dual_off_diag_charts := fun k₁ k₂ hne q =>
        (exists_smoothTransverseChart_on_union_bdy_sphere_sphere G.continuous_r δ_det hKtot_closed
          (G.dualCInf k₁) (G.dualCInf k₂) (hdual_disjB k₁) q.2
          (isManifoldTransverseAt_cinf_sphere_sphere_of_sign_ne_zero G.orient (G.dualCInf k₁) (G.dualCInf k₂)
            q.2 (G.dual_dual_trans k₁ k₂ hne q.1 q.2))).some
      dual_self_charts := fun k q =>
        (exists_smoothTransverseChart_on_union_bdy_sphere_sphere G.continuous_r δ_det hKtot_closed
          (G.dualCInf k) (G.dualCInf k) (hdual_disjB k) q.2.2
          (isManifoldTransverseAt_cinf_sphere_sphere_of_sign_ne_zero G.orient (G.dualCInf k) (G.dualCInf k)
            q.2.2 (G.dual_self_trans k q.1 q.2.1 q.2.2))).some }

end Part1SignPairingAndCharts

/-! ## Part 2 — Parametric Arbitrarily-Thin Smooth Superellipsoid Linking 2-Sphere -/

section Part2ThinSuperEllipsoid4D

/-- Strictly positive smooth denominator polynomial on ALL of `Euc 3`:
`Q_m(w) := (w₀² + w₁²)ᵐ + (w₂²)ᵐ + (1 - (w₀² + w₁² + w₂²))²`.
On `SphereS2`, the third term vanishes identically so `Q_m(w) = (w₀² + w₁²)ᵐ + (w₂²)ᵐ`! -/
def superEllipsoidPoly (m : ℕ) (w : Euc 3) : ℝ :=
  (w 0 ^ 2 + w 1 ^ 2) ^ m + (w 2 ^ 2) ^ m + (1 - (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) ^ 2

lemma superEllipsoidPoly_pos (m : ℕ) (w : Euc 3) : 0 < superEllipsoidPoly m w := by
  unfold superEllipsoidPoly
  by_cases h : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ 1 / 2
  · have h3 : (1 / 4 : ℝ) ≤ (1 - (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) ^ 2 := by nlinarith
    have h1 : 0 ≤ (w 0 ^ 2 + w 1 ^ 2) ^ m := pow_nonneg (by positivity) m
    have h2 : 0 ≤ (w 2 ^ 2) ^ m := pow_nonneg (by positivity) m
    linarith
  · push Not at h
    have h3 : 0 ≤ (1 - (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) ^ 2 := sq_nonneg _
    by_cases h12 : 1 / 4 ≤ w 0 ^ 2 + w 1 ^ 2
    · have hp : 0 < (w 0 ^ 2 + w 1 ^ 2) ^ m := pow_pos (by linarith) m
      have h2 : 0 ≤ (w 2 ^ 2) ^ m := pow_nonneg (by positivity) m
      linarith
    · have h2ge : 1 / 4 < w 2 ^ 2 := by linarith
      have hp : 0 < (w 2 ^ 2) ^ m := pow_pos (by linarith) m
      have h1 : 0 ≤ (w 0 ^ 2 + w 1 ^ 2) ^ m := pow_nonneg (by positivity) m
      linarith

lemma contDiff_superEllipsoidPoly (m : ℕ) : ContDiff ℝ ∞ (superEllipsoidPoly m) := by
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ (fun w : Euc 3 => w j) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).contDiff
  have h01 : ContDiff ℝ ∞ (fun w : Euc 3 => w 0 ^ 2 + w 1 ^ 2) :=
    ((hc 0).pow 2).add ((hc 1).pow 2)
  have h2 : ContDiff ℝ ∞ (fun w : Euc 3 => w 2 ^ 2) := (hc 2).pow 2
  exact ((h01.pow m).add (h2.pow m)).add ((contDiff_const.sub (h01.add h2)).pow 2)

/-- Smooth positive radial superellipsoid gauge `D_m(w) := (superEllipsoidPoly m w) ^ (1 / (2 * m))`. -/
def superEllipsoidDenom (m : ℕ) (w : Euc 3) : ℝ :=
  (superEllipsoidPoly m w) ^ (1 / (2 * (m : ℝ)))

lemma superEllipsoidDenom_pos (m : ℕ) (w : Euc 3) : 0 < superEllipsoidDenom m w :=
  Real.rpow_pos_of_pos (superEllipsoidPoly_pos m w) _

lemma contDiff_superEllipsoidDenom (m : ℕ) : ContDiff ℝ ∞ (superEllipsoidDenom m) :=
  (contDiff_superEllipsoidPoly m).rpow_const_of_ne (fun w => (superEllipsoidPoly_pos m w).ne')

lemma superEllipsoidDenom_pow_two_mul {m : ℕ} (hm : 1 ≤ m) {w : Euc 3} (hw : w ∈ SphereS2) :
    (superEllipsoidDenom m w) ^ (2 * m) = (w 0 ^ 2 + w 1 ^ 2) ^ m + (w 2 ^ 2) ^ m := by
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hw)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hpoly : superEllipsoidPoly m w = (w 0 ^ 2 + w 1 ^ 2) ^ m + (w 2 ^ 2) ^ m := by
    unfold superEllipsoidPoly; rw [hw_sq]; ring
  have hpos : 0 < superEllipsoidPoly m w := superEllipsoidPoly_pos m w
  have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
  rw [superEllipsoidDenom, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  have hexp : (1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = 1 := by
    push_cast; field_simp [hm_ne]
  rw [hexp, Real.rpow_one, hpoly]

lemma superEllipsoid_unit_identity {m : ℕ} (hm : 1 ≤ m) {w : Euc 3} (hw : w ∈ SphereS2) :
    ((w 0 / superEllipsoidDenom m w) ^ 2 + (w 1 / superEllipsoidDenom m w) ^ 2) ^ m +
      ((w 2 / superEllipsoidDenom m w) ^ 2) ^ m = 1 := by
  have hD_pos : 0 < superEllipsoidDenom m w := superEllipsoidDenom_pos m w
  have hD_pow := superEllipsoidDenom_pow_two_mul hm hw
  have hD_sq_pow : (superEllipsoidDenom m w ^ 2) ^ m = superEllipsoidDenom m w ^ (2 * m) := by
    rw [← pow_mul]
  have hnum_pos : 0 < (w 0 ^ 2 + w 1 ^ 2) ^ m + (w 2 ^ 2) ^ m := by
    rw [← hD_pow]; exact pow_pos hD_pos _
  have h1 : (w 0 / superEllipsoidDenom m w) ^ 2 + (w 1 / superEllipsoidDenom m w) ^ 2 =
      (w 0 ^ 2 + w 1 ^ 2) / (superEllipsoidDenom m w ^ 2) := by
    rw [div_pow, div_pow, add_div]
  have h2 : (w 2 / superEllipsoidDenom m w) ^ 2 = (w 2 ^ 2) / (superEllipsoidDenom m w ^ 2) := by
    rw [div_pow]
  rw [h1, h2, div_pow, div_pow, ← add_div, hD_sq_pow, hD_pow, div_self hnum_pos.ne']

/-- **Parametric Arbitrarily-Thin Smooth Framed Superellipsoid Map (`thinSuperEllipsoidExt m η`)**:
For any `η ∈ (0, 1 / 16)` and `m ≥ 1`, maps `(w, v) ∈ Euc 3 × Euc 2` smoothly into `Euc4`:
- `x₀ = (η / 8) * v₀`,
- `x₁ = 37/16 - (11/16 + η/2) * (1 + (η/16) * v₁) * (w₂ / D_m(w))`,
- `x₂ = (1 + η/2) * (1 + (η/16) * v₁) * (w₀ / D_m(w))`,
- `x₃ = (1 + η/2) * (1 + (η/16) * v₁) * (w₁ / D_m(w))`. -/
def thinSuperEllipsoidExt (m : ℕ) (η : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  let D := superEllipsoidDenom m p.1
  let s := 1 + (η / 16) * p.2 1
  WithLp.toLp 2 ![
    (η / 8) * p.2 0,
    37 / 16 - (11 / 16 + η / 2) * s * (p.1 2 / D),
    (1 + η / 2) * s * (p.1 0 / D),
    (1 + η / 2) * s * (p.1 1 / D)]

lemma contDiff_thinSuperEllipsoidExt (m : ℕ) (η : ℝ) :
    ContDiff ℝ ∞ (thinSuperEllipsoidExt m η) := by
  have hw : ∀ j : Fin 3, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.1 j) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).contDiff.comp contDiff_fst)
  have hv : ∀ j : Fin 2, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.2 j) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).contDiff.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).contDiff.comp contDiff_snd)
  have hD : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => superEllipsoidDenom m p.1) :=
    (contDiff_superEllipsoidDenom m).comp contDiff_fst
  have hD_ne : ∀ p : Euc 3 × Euc 2, superEllipsoidDenom m p.1 ≠ 0 := fun p =>
    (superEllipsoidDenom_pos m p.1).ne'
  have hs : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => 1 + (η / 16) * p.2 1) :=
    contDiff_const.add (contDiff_const.mul (hv 1))
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => thinSuperEllipsoidExt m η p i) := by
    intro i; fin_cases i
    · exact contDiff_const.mul (hv 0)
    · exact contDiff_const.sub ((contDiff_const.mul hs).mul ((hw 2).div hD hD_ne))
    · exact (contDiff_const.mul hs).mul ((hw 0).div hD hD_ne)
    · exact (contDiff_const.mul hs).mul ((hw 1).div hD hD_ne)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr hc)

lemma thinSuperEllipsoidExt_injOn {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η) (hη_lt : η < 1 / 16) :
    Set.InjOn (thinSuperEllipsoidExt m η) (SphereS2 ×ˢ ClosedD2) := by
  rintro ⟨w₁, v₁⟩ ⟨hw₁, hv₁⟩ ⟨w₂, v₂⟩ ⟨hw₂, hv₂⟩ hEq
  have h0 := congrArg (fun x : Euc4 => x 0) hEq
  have h1 := congrArg (fun x : Euc4 => x 1) hEq
  have h2 := congrArg (fun x : Euc4 => x 2) hEq
  have h3 := congrArg (fun x : Euc4 => x 3) hEq
  simp only [thinSuperEllipsoidExt, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3
  set D₁ := superEllipsoidDenom m w₁
  set D₂ := superEllipsoidDenom m w₂
  set s₁ := 1 + (η / 16) * v₁ 1
  set s₂ := 1 + (η / 16) * v₂ 1
  have hD₁_pos : 0 < D₁ := superEllipsoidDenom_pos m w₁
  have hD₂_pos : 0 < D₂ := superEllipsoidDenom_pos m w₂
  have hv₁_le : |v₁ 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v₁ (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp hv₁)
  have hv₂_le : |v₂ 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v₂ (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp hv₂)
  have hs₁_pos : 0 < s₁ := by
    have hlo : -1 ≤ v₁ 1 := (abs_le.mp hv₁_le).1
    dsimp only [s₁]; nlinarith
  have hs₂_pos : 0 < s₂ := by
    have hlo : -1 ≤ v₂ 1 := (abs_le.mp hv₂_le).1
    dsimp only [s₂]; nlinarith
  have ha₁_pos : 0 < 11 / 16 + η / 2 := by linarith
  have hR₂_pos : 0 < 1 + η / 2 := by linarith
  have hX₁ : s₁ * (w₁ 0 / D₁) = s₂ * (w₂ 0 / D₂) := by
    have : (1 + η / 2) * (s₁ * (w₁ 0 / D₁)) = (1 + η / 2) * (s₂ * (w₂ 0 / D₂)) := by linarith
    exact mul_left_cancel₀ hR₂_pos.ne' this
  have hY₁ : s₁ * (w₁ 1 / D₁) = s₂ * (w₂ 1 / D₂) := by
    have : (1 + η / 2) * (s₁ * (w₁ 1 / D₁)) = (1 + η / 2) * (s₂ * (w₂ 1 / D₂)) := by linarith
    exact mul_left_cancel₀ hR₂_pos.ne' this
  have hZ₁ : s₁ * (w₁ 2 / D₁) = s₂ * (w₂ 2 / D₂) := by
    have : (11 / 16 + η / 2) * (s₁ * (w₁ 2 / D₁)) = (11 / 16 + η / 2) * (s₂ * (w₂ 2 / D₂)) := by linarith
    exact mul_left_cancel₀ ha₁_pos.ne' this
  have hid₁ := superEllipsoid_unit_identity hm hw₁
  have hid₂ := superEllipsoid_unit_identity hm hw₂
  have hs_pow : s₁ ^ (2 * m) = s₂ ^ (2 * m) := by
    have hlhs : ((s₁ * (w₁ 0 / D₁)) ^ 2 + (s₁ * (w₁ 1 / D₁)) ^ 2) ^ m +
        ((s₁ * (w₁ 2 / D₁)) ^ 2) ^ m = s₁ ^ (2 * m) := by
      have ha : (s₁ * (w₁ 0 / D₁)) ^ 2 + (s₁ * (w₁ 1 / D₁)) ^ 2 =
          s₁ ^ 2 * ((w₁ 0 / D₁) ^ 2 + (w₁ 1 / D₁) ^ 2) := by ring
      have hb : (s₁ * (w₁ 2 / D₁)) ^ 2 = s₁ ^ 2 * (w₁ 2 / D₁) ^ 2 := by ring
      rw [ha, hb, mul_pow, mul_pow, ← mul_add, hid₁, mul_one, ← pow_mul]
    have hrhs : ((s₂ * (w₂ 0 / D₂)) ^ 2 + (s₂ * (w₂ 1 / D₂)) ^ 2) ^ m +
        ((s₂ * (w₂ 2 / D₂)) ^ 2) ^ m = s₂ ^ (2 * m) := by
      have ha : (s₂ * (w₂ 0 / D₂)) ^ 2 + (s₂ * (w₂ 1 / D₂)) ^ 2 =
          s₂ ^ 2 * ((w₂ 0 / D₂) ^ 2 + (w₂ 1 / D₂) ^ 2) := by ring
      have hb : (s₂ * (w₂ 2 / D₂)) ^ 2 = s₂ ^ 2 * (w₂ 2 / D₂) ^ 2 := by ring
      rw [ha, hb, mul_pow, mul_pow, ← mul_add, hid₂, mul_one, ← pow_mul]
    rw [← hlhs, ← hrhs, hX₁, hY₁, hZ₁]
  have hs_eq : s₁ = s₂ := by
    have hne0 : 2 * m ≠ 0 := by omega
    exact (pow_left_inj₀ hs₁_pos.le hs₂_pos.le hne0).mp hs_pow
  have hv_eq : v₁ = v₂ := by
    ext i; fin_cases i
    · change v₁ 0 = v₂ 0
      have : (η / 8) * v₁ 0 = (η / 8) * v₂ 0 := h0
      exact mul_left_cancel₀ (by positivity) this
    · change v₁ 1 = v₂ 1
      have : (η / 16) * v₁ 1 = (η / 16) * v₂ 1 := by dsimp only [s₁, s₂] at hs_eq; linarith
      exact mul_left_cancel₀ (by positivity) this
  have hrat0 : w₁ 0 / D₁ = w₂ 0 / D₂ := mul_left_cancel₀ hs₁_pos.ne' (hs_eq ▸ hX₁)
  have hrat1 : w₁ 1 / D₁ = w₂ 1 / D₂ := mul_left_cancel₀ hs₁_pos.ne' (hs_eq ▸ hY₁)
  have hrat2 : w₁ 2 / D₁ = w₂ 2 / D₂ := mul_left_cancel₀ hs₁_pos.ne' (hs_eq ▸ hZ₁)
  have hw₁_sq : w₁ 0 ^ 2 + w₁ 1 ^ 2 + w₁ 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hw₁)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hw₂_sq : w₂ 0 ^ 2 + w₂ 1 ^ 2 + w₂ 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hw₂)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hD_sq_eq : 1 / D₁ ^ 2 = 1 / D₂ ^ 2 := by
    have hq1 : (w₁ 0 / D₁) ^ 2 + (w₁ 1 / D₁) ^ 2 + (w₁ 2 / D₁) ^ 2 = 1 / D₁ ^ 2 := by
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hw₁_sq]
    have hq2 : (w₂ 0 / D₂) ^ 2 + (w₂ 1 / D₂) ^ 2 + (w₂ 2 / D₂) ^ 2 = 1 / D₂ ^ 2 := by
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hw₂_sq]
    rw [← hq1, ← hq2, hrat0, hrat1, hrat2]
  have hD_eq : D₁ = D₂ := by
    have hsq : D₁ ^ 2 = D₂ ^ 2 := inv_injective (by simpa [one_div] using hD_sq_eq)
    exact (sq_eq_sq₀ hD₁_pos.le hD₂_pos.le).mp hsq
  have hw_eq : w₁ = w₂ := by
    ext i; fin_cases i
    · rw [hD_eq] at hrat0; exact (div_left_inj' hD₂_pos.ne').mp hrat0
    · rw [hD_eq] at hrat1; exact (div_left_inj' hD₂_pos.ne').mp hrat1
    · rw [hD_eq] at hrat2; exact (div_left_inj' hD₂_pos.ne').mp hrat2
  exact Prod.ext hw_eq hv_eq

/-- The canonical globally embedded arbitrarily-thin smooth framed superellipsoid 2-sphere in `ℝ⁴`. -/
def thinSuperEllipsoidSphere4D (m : ℕ) (η : ℝ) (hm : 1 ≤ m) (hη : 0 < η) (hη_lt : η < 1 / 16) :
    CInfFramedSphere Euc4 ∅ where
  framing := ⟨fun p => thinSuperEllipsoidExt m η (p.1.1, p.2.1),
    (contDiff_thinSuperEllipsoidExt m η).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))⟩
  disjoint_K := Set.disjoint_empty _
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun p _ q _ h => by
    have hp_mem : (p.1.1, p.2.1) ∈ SphereS2 ×ˢ ClosedD2 := ⟨p.1.2, p.2.2⟩
    have hq_mem : (q.1.1, q.2.1) ∈ SphereS2 ×ˢ ClosedD2 := ⟨q.1.2, q.2.2⟩
    have h' : thinSuperEllipsoidExt m η (p.1.1, p.2.1) = thinSuperEllipsoidExt m η (q.1.1, q.2.1) := h
    have hinj := thinSuperEllipsoidExt_injOn hm hη hη_lt hp_mem hq_mem h'
    exact Prod.ext (Subtype.ext (Prod.mk.inj hinj).1) (Subtype.ext (Prod.mk.inj hinj).2)⟩
  extMap := thinSuperEllipsoidExt m η
  contMDiff_extMap := (contDiff_thinSuperEllipsoidExt m η).contMDiff
  extMap_eq := fun _ _ => rfl

lemma thinSuperEllipsoidSphere4D_framing_inj {m : ℕ} {η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) (hη_lt : η < 1 / 16) :
    Function.Injective (thinSuperEllipsoidSphere4D m η hm hη hη_lt).framing := fun p q h => by
  have hp_mem : (p.1.1, p.2.1) ∈ SphereS2 ×ˢ ClosedD2 := ⟨p.1.2, p.2.2⟩
  have hq_mem : (q.1.1, q.2.1) ∈ SphereS2 ×ˢ ClosedD2 := ⟨q.1.2, q.2.2⟩
  have h' : thinSuperEllipsoidExt m η (p.1.1, p.2.1) = thinSuperEllipsoidExt m η (q.1.1, q.2.1) := h
  have hinj := thinSuperEllipsoidExt_injOn hm hη hη_lt hp_mem hq_mem h'
  exact Prod.ext (Subtype.ext (Prod.mk.inj hinj).1) (Subtype.ext (Prod.mk.inj hinj).2)

/-- The ENTIRE framed tube of `thinSuperEllipsoidSphere4D m η` lies inside the arbitrarily thin
open neighborhood `{|x₀| < η, 13/8 - η < x₁ < 3 + η, x₂² + x₃² < (1 + η)²}`! -/
theorem thinSuperEllipsoidSphere4D_subset_thinBox
    {m : ℕ} {η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) (hη_lt : η < 1 / 16) :
    Set.range (thinSuperEllipsoidSphere4D m η hm hη hη_lt).framing ⊆
      {x : Euc4 | |x 0| < η ∧ 13 / 8 - η < x 1 ∧ x 1 < 3 + η ∧ x 2 ^ 2 + x 3 ^ 2 < (1 + η) ^ 2} := by
  rintro _ ⟨⟨w, v⟩, rfl⟩
  simp only [thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt, ContinuousMap.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mem_ofPred_eq]
  set D := superEllipsoidDenom m w.1
  set s := 1 + (η / 16) * v.1 1
  have hid := superEllipsoid_unit_identity hm w.2
  have hv0 : |v.1 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
  have hv1 : |v.1 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
  have hs_lo : 1 - η / 16 ≤ s := by have := (abs_le.mp hv1).1; dsimp only [s]; nlinarith
  have hs_hi : s ≤ 1 + η / 16 := by have := (abs_le.mp hv1).2; dsimp only [s]; nlinarith
  have hs_pos : 0 < s := by linarith
  have hw2_le : |w.1 2 / D| ≤ 1 := by
    have hpow : ((w.1 2 / D) ^ 2) ^ m ≤ 1 := by
      have hnn : 0 ≤ ((w.1 0 / D) ^ 2 + (w.1 1 / D) ^ 2) ^ m := pow_nonneg (by positivity) m
      linarith
    have hsq : (w.1 2 / D) ^ 2 ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have : 1 < ((w.1 2 / D) ^ 2) ^ m := one_lt_pow₀ hgt (by omega)
      linarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hw01_le : (w.1 0 / D) ^ 2 + (w.1 1 / D) ^ 2 ≤ 1 := by
    have hpow : ((w.1 0 / D) ^ 2 + (w.1 1 / D) ^ 2) ^ m ≤ 1 := by
      have hnn : 0 ≤ ((w.1 2 / D) ^ 2) ^ m := pow_nonneg (by positivity) m
      linarith
    by_contra hgt
    push Not at hgt
    have : 1 < ((w.1 0 / D) ^ 2 + (w.1 1 / D) ^ 2) ^ m := one_lt_pow₀ hgt (by omega)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < η / 8)]; nlinarith
  · have hprod : (11 / 16 + η / 2) * s * (w.1 2 / D) < 11 / 16 + η := by
      have h1 : (11 / 16 + η / 2) * s ≤ (11 / 16 + η / 2) * (1 + η / 16) := by nlinarith
      have h2 : (11 / 16 + η / 2) * (1 + η / 16) < 11 / 16 + η := by nlinarith
      have h3 : (11 / 16 + η / 2) * s * (w.1 2 / D) ≤ (11 / 16 + η / 2) * s * 1 :=
        mul_le_mul_of_nonneg_left (abs_le.mp hw2_le).2 (by positivity)
      linarith
    linarith
  · have hprod : -(11 / 16 + η) < (11 / 16 + η / 2) * s * (w.1 2 / D) := by
      have h1 : (11 / 16 + η / 2) * s ≤ (11 / 16 + η / 2) * (1 + η / 16) := by nlinarith
      have h2 : (11 / 16 + η / 2) * (1 + η / 16) < 11 / 16 + η := by nlinarith
      have h3 : (11 / 16 + η / 2) * s * (-1) ≤ (11 / 16 + η / 2) * s * (w.1 2 / D) :=
        mul_le_mul_of_nonneg_left (abs_le.mp hw2_le).1 (by positivity)
      linarith
    linarith
  · have hfac : ((1 + η / 2) * s * (w.1 0 / D)) ^ 2 + ((1 + η / 2) * s * (w.1 1 / D)) ^ 2 =
        ((1 + η / 2) * s) ^ 2 * ((w.1 0 / D) ^ 2 + (w.1 1 / D) ^ 2) := by ring
    rw [hfac]
    have hprod_pos : 0 < (1 + η / 2) * s := mul_pos (by linarith) hs_pos
    have hprod_lt : (1 + η / 2) * s < 1 + η := by nlinarith
    have hsq_lt : ((1 + η / 2) * s) ^ 2 < (1 + η) ^ 2 := by nlinarith [hprod_pos, hprod_lt, hη]
    calc ((1 + η / 2) * s) ^ 2 * ((w.1 0 / D) ^ 2 + (w.1 1 / D) ^ 2)
        ≤ ((1 + η / 2) * s) ^ 2 * 1 := mul_le_mul_of_nonneg_left hw01_le (sq_nonneg _)
      _ < (1 + η) ^ 2 := by linarith

private lemma superEllipsoid_outerCollar_contradiction
    {a₁ h₁' R₂ s_lo q s x₁ x₂ x₃ : ℝ} {m : ℕ}
    (ha₁_pos : 0 < a₁) (hh₁'_nn : 0 ≤ h₁') (hR₂_pos : 0 < R₂) (hslo_pos : 0 < s_lo)
    (hs_ge : s_lo ≤ s)
    (hq₁ : h₁' / a₁ ≤ q * s_lo) (hq₂ : 1 / R₂ ≤ q * s_lo)
    (hqm_lt : q ^ (2 * m) < 1 / 2)
    (hdiff1 : |x₁ - 37 / 16| ≤ h₁') (hx23_le : x₂ ^ 2 + x₃ ^ 2 ≤ 1)
    (hEq_lhs : ((x₁ - 37 / 16) / a₁) ^ (2 * m) + ((x₂ ^ 2 + x₃ ^ 2) / R₂ ^ 2) ^ m = s ^ (2 * m)) :
    False := by
  have hterm1 : ((x₁ - 37 / 16) / a₁) ^ (2 * m) ≤ (h₁' / a₁) ^ (2 * m) := by
    have hsq_le : ((x₁ - 37 / 16) / a₁) ^ 2 ≤ (h₁' / a₁) ^ 2 := by
      rw [div_pow, div_pow]
      have h1 : (x₁ - 37 / 16) ^ 2 ≤ h₁' ^ 2 := by
        have h := abs_le.mp hdiff1
        nlinarith only [h.1, h.2, hh₁'_nn]
      exact div_le_div_of_nonneg_right h1 (sq_nonneg a₁)
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hsq_le m
  have hterm2 : ((x₂ ^ 2 + x₃ ^ 2) / R₂ ^ 2) ^ m ≤ (1 / R₂) ^ (2 * m) := by
    have hle : (x₂ ^ 2 + x₃ ^ 2) / R₂ ^ 2 ≤ (1 / R₂) ^ 2 := by
      rw [div_pow, one_pow]
      exact div_le_div_of_nonneg_right hx23_le (sq_nonneg R₂)
    rw [pow_mul]
    exact pow_le_pow_left₀ (div_nonneg (add_nonneg (sq_nonneg x₂) (sq_nonneg x₃)) (sq_nonneg R₂)) hle m
  have hslo_pow_pos : 0 < s_lo ^ (2 * m) := pow_pos hslo_pos (2 * m)
  have hq1_bound : (h₁' / a₁) ^ (2 * m) ≤ q ^ (2 * m) * s_lo ^ (2 * m) := by
    calc (h₁' / a₁) ^ (2 * m) ≤ (q * s_lo) ^ (2 * m) :=
          pow_le_pow_left₀ (div_nonneg hh₁'_nn ha₁_pos.le) hq₁ (2 * m)
      _ = q ^ (2 * m) * s_lo ^ (2 * m) := mul_pow q s_lo (2 * m)
  have hq2_bound : (1 / R₂) ^ (2 * m) ≤ q ^ (2 * m) * s_lo ^ (2 * m) := by
    calc (1 / R₂) ^ (2 * m) ≤ (q * s_lo) ^ (2 * m) :=
          pow_le_pow_left₀ (div_nonneg zero_le_one hR₂_pos.le) hq₂ (2 * m)
      _ = q ^ (2 * m) * s_lo ^ (2 * m) := mul_pow q s_lo (2 * m)
  have hs_pow_ge : s_lo ^ (2 * m) ≤ s ^ (2 * m) :=
    pow_le_pow_left₀ hslo_pos.le hs_ge (2 * m)
  have h2q : 2 * q ^ (2 * m) < 1 := by linarith only [hqm_lt]
  have h1 : (h₁' / a₁) ^ (2 * m) + (1 / R₂) ^ (2 * m) ≤ (2 * q ^ (2 * m)) * s_lo ^ (2 * m) := by
    linarith only [hq1_bound, hq2_bound]
  have h2 : (2 * q ^ (2 * m)) * s_lo ^ (2 * m) < 1 * s_lo ^ (2 * m) :=
    mul_lt_mul_of_pos_right h2q hslo_pow_pos
  linarith only [hEq_lhs, hterm1, hterm2, hs_pow_ge, h1, h2]

/-- **Disjointness of `thinSuperEllipsoidSphere4D` from `whitneyModelOuterCollar` AND `sheetB`**:
For EVERY `η ∈ (0, 1 / 16)`, there exists `m ≥ 1` such that the ENTIRE framed tube of
`thinSuperEllipsoidSphere4D m η` is 100% disjoint from BOTH `whitneyModelOuterCollar` and
`{x : Euc4 | x 1 = 1 ∧ x 2 = 0}`! -/
theorem exists_exp_thinSuperEllipsoid_disjoint_outerCollar
    {η : ℝ} (hη : 0 < η) (hη_lt : η < 1 / 16) :
    ∃ (m : ℕ) (hm : 1 ≤ m),
      Disjoint (Set.range (thinSuperEllipsoidSphere4D m η hm hη hη_lt).framing)
        whitneyModelOuterCollar ∧
      Disjoint (Set.range (thinSuperEllipsoidSphere4D m η hm hη hη_lt).framing)
        {x : Euc4 | x 1 = 1 ∧ x 2 = 0} := by
  let a₁ : ℝ := 11 / 16 + η / 2
  let h₁' : ℝ := 11 / 16 + η / 4
  let R₂ : ℝ := 1 + η / 2
  let s_lo : ℝ := 1 - η / 16
  have ha₁_pos : 0 < a₁ := by dsimp only [a₁]; linarith only [hη]
  have hh₁'_nn : 0 ≤ h₁' := by dsimp only [h₁']; linarith only [hη]
  have hR₂_pos : 0 < R₂ := by dsimp only [R₂]; linarith only [hη]
  have hslo_pos : 0 < s_lo := by dsimp only [s_lo]; linarith only [hη_lt]
  let q₁ : ℝ := (h₁' / a₁) / s_lo
  let q₂ : ℝ := (1 / R₂) / s_lo
  let q : ℝ := max q₁ q₂
  have hq₁_lt : q₁ < 1 := by
    dsimp only [q₁]
    rw [div_lt_one hslo_pos, div_lt_iff₀ ha₁_pos]
    dsimp only [h₁', a₁, s_lo]; nlinarith only [hη, hη_lt]
  have hq₂_lt : q₂ < 1 := by
    dsimp only [q₂]
    rw [div_lt_one hslo_pos, div_lt_iff₀ hR₂_pos]
    dsimp only [R₂, s_lo]; nlinarith only [hη, hη_lt]
  have hq_nn : 0 ≤ q := le_trans (div_nonneg (div_nonneg hh₁'_nn ha₁_pos.le) hslo_pos.le) (le_max_left _ _)
  have hq_lt : q < 1 := max_lt hq₁_lt hq₂_lt
  have htend : Tendsto (fun k : ℕ => q ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (1 / 2) (by norm_num)
  let m : ℕ := max 1 N
  have hm : 1 ≤ m := le_max_left 1 N
  have hqm_lt : q ^ (2 * m) < 1 / 2 := by
    have h1 : q ^ m < 1 / 2 := by
      have h := hN m (le_max_right 1 N)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nn m)] at h
      exact h
    have h2 : q ^ (2 * m) ≤ q ^ m := pow_le_pow_of_le_one hq_nn hq_lt.le (by omega)
    linarith only [h1, h2]
  have hq₁_le : h₁' / a₁ ≤ q * s_lo := by
    rw [← div_mul_cancel₀ (h₁' / a₁) hslo_pos.ne']
    exact mul_le_mul_of_nonneg_right (le_max_left q₁ q₂) hslo_pos.le
  have hq₂_le : 1 / R₂ ≤ q * s_lo := by
    rw [← div_mul_cancel₀ (1 / R₂) hslo_pos.ne']
    exact mul_le_mul_of_nonneg_right (le_max_right q₁ q₂) hslo_pos.le
  refine ⟨m, hm, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨w, v⟩, rfl⟩ ⟨⟨_, hx1_abs, hx23_le⟩, hx01_ge⟩
    have hbox := thinSuperEllipsoidSphere4D_subset_thinBox hm hη hη_lt ⟨⟨w, v⟩, rfl⟩
    simp only [thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt, ContinuousMap.coe_mk,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx1_abs hx23_le hx01_ge hbox
    set x₀ : ℝ := (η / 8) * v.1 0
    set D : ℝ := superEllipsoidDenom m w.1
    set s : ℝ := 1 + (η / 16) * v.1 1
    set x₁ : ℝ := 37 / 16 - a₁ * s * (w.1 2 / D)
    set x₂ : ℝ := R₂ * s * (w.1 0 / D)
    set x₃ : ℝ := R₂ * s * (w.1 1 / D)
    have hv0 : |v.1 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
    have hv1 : |v.1 1| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
    have hs_ge : s_lo ≤ s := by
      have h := (abs_le.mp hv1).1
      dsimp only [s, s_lo]; nlinarith only [h, hη]
    have hx₀_le : |x₀| ≤ η / 8 := by
      dsimp only [x₀]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < η / 8)]; nlinarith only [hv0, hη]
    have hx₁_ge : 13 / 8 - η / 4 ≤ x₁ := by
      by_contra hlt
      push Not at hlt
      have hx1_lo : 13 / 8 - η < x₁ := hbox.2.1
      have hgt_32 : 3 / 2 < x₁ := by linarith only [hx1_lo, hη_lt]
      have hsq0 : x₀ ^ 2 ≤ (η / 8) ^ 2 := by
        have h := abs_le.mp hx₀_le; nlinarith only [h.1, h.2]
      have hsq1 : (x₁ - 3 / 2) ^ 2 < (1 / 8 - η / 4) ^ 2 := by
        nlinarith only [hgt_32, hlt, hη_lt]
      have hsum_lt : x₀ ^ 2 + (x₁ - 3 / 2) ^ 2 < (1 / 8 : ℝ) ^ 2 := by
        nlinarith only [hsq0, hsq1, hη, hη_lt]
      have hge : (1 / 8 : ℝ) ^ 2 ≤ x₀ ^ 2 + (x₁ - 3 / 2) ^ 2 := hx01_ge
      linarith only [hsum_lt, hge]
    have hx₁_le3 : x₁ ≤ 3 := (abs_le.mp hx1_abs).2
    have hdiff1 : |x₁ - 37 / 16| ≤ h₁' := by
      rw [abs_le]; constructor <;> (dsimp only [h₁']; linarith only [hx₁_ge, hx₁_le3, hη])
    have hid := superEllipsoid_unit_identity hm w.2
    have hEq_lhs : ((x₁ - 37 / 16) / a₁) ^ (2 * m) + ((x₂ ^ 2 + x₃ ^ 2) / R₂ ^ 2) ^ m = s ^ (2 * m) := by
      have ha : ((x₁ - 37 / 16) / a₁) ^ 2 = s ^ 2 * (w.1 2 / D) ^ 2 := by
        have : (x₁ - 37 / 16) / a₁ = -(s * (w.1 2 / D)) := by
          dsimp only [x₁]; field_simp [ha₁_pos.ne']; ring
        rw [this]; ring
      have hb : (x₂ ^ 2 + x₃ ^ 2) / R₂ ^ 2 = s ^ 2 * ((w.1 0 / D) ^ 2 + (w.1 1 / D) ^ 2) := by
        dsimp only [x₂, x₃]; field_simp [hR₂_pos.ne']
      rw [pow_mul, ha, hb, mul_pow, mul_pow, ← mul_add, add_comm (((w.1 2 / D) ^ 2) ^ m), hid, mul_one, ← pow_mul]
    exact superEllipsoid_outerCollar_contradiction
      ha₁_pos hh₁'_nn hR₂_pos hslo_pos hs_ge hq₁_le hq₂_le hqm_lt hdiff1 hx23_le hEq_lhs
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨w, v⟩, rfl⟩ ⟨hx1, _⟩
    have hbox := thinSuperEllipsoidSphere4D_subset_thinBox hm hη hη_lt ⟨⟨w, v⟩, rfl⟩
    linarith only [hbox.2.1, hx1, hη_lt]

/-- **Unique Transverse Intersection of `thinSuperEllipsoidSphere4D` with the Inward Collar of `whitneyInnerParam`**:
Meets `whitneyInnerParam (u, 0)` in **EXACTLY ONE** interior point: `w = northPoleS2`,
`u = (0, 1 - 4 η) ∈ OpenD2`, at `(0, 13/8 - η/2, 0, 0)`! -/
theorem thinSuperEllipsoidSphere4D_inter_innerDisc_unique
    {m : ℕ} {η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) (hη_lt : η < 1 / 16)
    (w : SphereS2) (u : ClosedD2) :
    (thinSuperEllipsoidSphere4D m η hm hη hη_lt).core w =
        whitneyInnerParam (u, ⟨0, mem_closedBall_self zero_le_one⟩) ↔
      w = northPoleS2 ∧
      u = ⟨WithLp.toLp 2 ![0, 1 - 4 * η], by
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have h1 : (1 - 4 * η) ^ 2 ≤ 1 := by nlinarith
        have : Real.sqrt (0 ^ 2 + (1 - 4 * η) ^ 2) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (by linarith)
        simpa using this⟩ := by
  have hD_np : superEllipsoidDenom m northPoleS2.1 = 1 := by
    have hpow := superEllipsoidDenom_pow_two_mul hm northPoleS2.2
    have hnp_val : (northPoleS2.1 0 ^ 2 + northPoleS2.1 1 ^ 2) ^ m + (northPoleS2.1 2 ^ 2) ^ m = 1 := by
      simp [northPoleS2, zero_pow (by omega : m ≠ 0)]
    rw [hnp_val] at hpow
    have hpos := superEllipsoidDenom_pos m northPoleS2.1
    exact (pow_left_inj₀ hpos.le zero_le_one (by omega : 2 * m ≠ 0)).mp (by simpa using hpow)
  constructor
  · intro hEq
    have h0 := congrArg (fun x : Euc4 => x 0) hEq
    have h1 := congrArg (fun x : Euc4 => x 1) hEq
    have h2 := congrArg (fun x : Euc4 => x 2) hEq
    have h3 := congrArg (fun x : Euc4 => x 3) hEq
    simp only [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt,
      whitneyInnerParam, ContinuousMap.coe_mk, WithLp.ofLp_toLp, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, mul_one] at h0 h1 h2 h3
    have hR2_pos : 0 < 1 + η / 2 := by linarith
    have hD_pos : 0 < superEllipsoidDenom m w.1 := superEllipsoidDenom_pos m w.1
    have hw0 : w.1 0 = 0 := by
      have : w.1 0 / superEllipsoidDenom m w.1 = 0 := mul_left_cancel₀ hR2_pos.ne' (by linarith)
      exact (div_eq_zero_iff.mp this).resolve_right hD_pos.ne'
    have hw1 : w.1 1 = 0 := by
      have : w.1 1 / superEllipsoidDenom m w.1 = 0 := mul_left_cancel₀ hR2_pos.ne' (by linarith)
      exact (div_eq_zero_iff.mp this).resolve_right hD_pos.ne'
    have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hw2_sq : w.1 2 ^ 2 = 1 := by rw [hw0, hw1] at hw_sq; linarith
    have hw2_eq : w.1 2 = 1 := by
      rcases sq_eq_one_iff.mp hw2_sq with h | h
      · exact h
      · exfalso
        have hD_sp : superEllipsoidDenom m w.1 = 1 := by
          have hpow := superEllipsoidDenom_pow_two_mul hm w.2
          rw [hw0, hw1, h] at hpow
          simp [zero_pow (by omega : m ≠ 0)] at hpow
          exact (pow_left_inj₀ hD_pos.le zero_le_one (by omega : 2 * m ≠ 0)).mp (by simpa using hpow)
        rw [h, hD_sp] at h1
        have hu1_le : u.1 1 ≤ 1 := (abs_le.mp (by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp u.2))).2
        linarith
    have hw_np : w = northPoleS2 := by
      apply Subtype.ext; ext i; fin_cases i
      · exact hw0
      · exact hw1
      · exact hw2_eq
    refine ⟨hw_np, Subtype.ext ?_⟩
    rw [hw_np, hD_np] at h1
    simp only [northPoleS2, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1
    ext i; fin_cases i
    · change u.1 0 = 0; linarith
    · change u.1 1 = 1 - 4 * η; linarith
  · rintro ⟨rfl, rfl⟩
    ext i; fin_cases i
    · simp [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt,
        whitneyInnerParam, northPoleS2]
    · change 37 / 16 - (11 / 16 + η / 2) * (1 + (η / 16) * (0 : ℝ)) * (northPoleS2.1 2 / superEllipsoidDenom m northPoleS2.1) =
        3 / 2 + (1 / 8 : ℝ) * (1 - 4 * η)
      rw [hD_np]
      have hnp2 : northPoleS2.1 2 = 1 := by simp [northPoleS2]
      rw [hnp2]; ring
    · simp [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt,
        whitneyInnerParam, northPoleS2]
    · simp [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt,
        whitneyInnerParam, northPoleS2]

/-- **Exact Pair of Intersections of `thinSuperEllipsoidSphere4D` with the Extended Parabolic Arch**:
Meets `{x₁ = 2 - 2 x₀², x₃ = 0}` in EXACTLY TWO points `(0, 2, ±r_hit, 0)`, and whenever
`thinSuperEllipsoidSphere4D` is disjoint from `whitneyModelOuterCollar`, both points satisfy
`1 < r_hit < 1 + η` (strictly outside `whitneyModelOuterCollar` and strictly inside the thin box)! -/
theorem thinSuperEllipsoidSphere4D_inter_archSheet_exact
    {m : ℕ} {η : ℝ} (hm : 1 ≤ m) (hη : 0 < η) (hη_lt : η < 1 / 16)
    (hdisj : Disjoint (Set.range (thinSuperEllipsoidSphere4D m η hm hη hη_lt).framing)
      whitneyModelOuterCollar) :
    ∃ r_hit : ℝ, 1 < r_hit ∧ r_hit < 1 + η ∧
      ∀ (w : SphereS2) (s t : ℝ),
        (thinSuperEllipsoidSphere4D m η hm hη hη_lt).core w =
            WithLp.toLp 2 ![s, 2 - 2 * s ^ 2, t, (0 : ℝ)] →
          s = 0 ∧ (t = r_hit ∨ t = -r_hit) := by
  let a₁ : ℝ := 11 / 16 + η / 2
  let R₂ : ℝ := 1 + η / 2
  let z₀ : ℝ := (5 / 16) / a₁
  have ha₁_pos : 0 < a₁ := by dsimp only [a₁]; linarith
  have hR₂_pos : 0 < R₂ := by dsimp only [R₂]; linarith
  have hz₀_pos : 0 < z₀ := div_pos (by norm_num) ha₁_pos
  have hz₀_lt1 : z₀ < 1 := by dsimp only [z₀]; rw [div_lt_one ha₁_pos]; dsimp only [a₁]; linarith
  have hz_pow_lt : (z₀ ^ 2) ^ m < 1 := pow_lt_one₀ (sq_nonneg _) (by nlinarith) (by omega)
  let x_val : ℝ := (1 - (z₀ ^ 2) ^ m) ^ (1 / (2 * (m : ℝ)))
  have hx_val_pos : 0 < x_val := Real.rpow_pos_of_pos (by linarith) _
  let r_hit : ℝ := R₂ * x_val
  have hx_pow : x_val ^ (2 * m) = 1 - (z₀ ^ 2) ^ m := by
    dsimp only [x_val]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 1 - (z₀ ^ 2) ^ m)]
    have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
    have hexp : (1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = 1 := by push_cast; field_simp [hm_ne]
    rw [hexp, Real.rpow_one]
  -- Construct the positive hitting point `w_pos ∈ SphereS2`!
  let norm_v : ℝ := Real.sqrt (x_val ^ 2 + z₀ ^ 2)
  have hnorm_pos : 0 < norm_v := Real.sqrt_pos.mpr (by positivity)
  let w_pos : SphereS2 := ⟨WithLp.toLp 2 ![x_val / norm_v, 0, z₀ / norm_v], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    have hsum : (x_val / norm_v) ^ 2 + 0 ^ 2 + (z₀ / norm_v) ^ 2 = 1 := by
      have hsq : norm_v ^ 2 = x_val ^ 2 + z₀ ^ 2 := Real.sq_sqrt (by positivity)
      rw [div_pow, div_pow]; field_simp [hnorm_pos.ne']; linarith
    rw [hsum, Real.sqrt_one]⟩
  have hD_wpos : superEllipsoidDenom m w_pos.1 = 1 / norm_v := by
    have hpow := superEllipsoidDenom_pow_two_mul hm w_pos.2
    have h1 : (w_pos.1 0 ^ 2 + w_pos.1 1 ^ 2) ^ m + (w_pos.1 2 ^ 2) ^ m = (1 / norm_v) ^ (2 * m) := by
      have ha : ((x_val / norm_v) ^ 2) ^ m = x_val ^ (2 * m) / norm_v ^ (2 * m) := by
        rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
      have hb : ((z₀ / norm_v) ^ 2) ^ m = (z₀ ^ 2) ^ m / norm_v ^ (2 * m) := by
        rw [div_pow, div_pow, show (norm_v ^ 2) ^ m = norm_v ^ (2 * m) by rw [← pow_mul]]
      have hval : (w_pos.1 0 ^ 2 + w_pos.1 1 ^ 2) ^ m + (w_pos.1 2 ^ 2) ^ m =
          ((x_val / norm_v) ^ 2) ^ m + ((z₀ / norm_v) ^ 2) ^ m := by
        simp [w_pos]
      rw [hval, ha, hb, ← add_div, hx_pow, sub_add_cancel, div_pow, one_pow]
    rw [h1] at hpow
    exact (pow_left_inj₀ (superEllipsoidDenom_pos m w_pos.1).le (div_nonneg zero_le_one hnorm_pos.le)
      (by omega : 2 * m ≠ 0)).mp hpow
  have hhit_pos : (thinSuperEllipsoidSphere4D m η hm hη hη_lt).core w_pos =
      WithLp.toLp 2 ![(0 : ℝ), 2, r_hit, 0] := by
    ext i; fin_cases i
    · simp [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt]
    · simp only [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt,
        ContinuousMap.coe_mk, WithLp.ofLp_toLp, PiLp.zero_apply, mul_zero, add_zero, mul_one, hD_wpos]
      change 37 / 16 - a₁ * ((z₀ / norm_v) / (1 / norm_v)) = 2
      have : (z₀ / norm_v) / (1 / norm_v) = z₀ := by field_simp [hnorm_pos.ne']
      rw [this]; dsimp only [z₀]; field_simp [ha₁_pos.ne']; ring
    · simp only [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt,
        ContinuousMap.coe_mk, WithLp.ofLp_toLp, PiLp.zero_apply, mul_zero, add_zero, mul_one, hD_wpos]
      change R₂ * ((x_val / norm_v) / (1 / norm_v)) = r_hit
      have : (x_val / norm_v) / (1 / norm_v) = x_val := by field_simp [hnorm_pos.ne']
      rw [this]
    · simp [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt, w_pos]
  have hr_gt1 : 1 < r_hit := by
    by_contra hle
    push Not at hle
    have hmem_col : WithLp.toLp 2 ![(0 : ℝ), 2, r_hit, 0] ∈ whitneyModelOuterCollar := by
      refine ⟨⟨by norm_num, by norm_num, ?_⟩, by norm_num⟩
      change r_hit ^ 2 + 0 ^ 2 ≤ 1
      have hr_nn : 0 ≤ r_hit := mul_nonneg hR₂_pos.le hx_val_pos.le
      nlinarith only [hr_nn, hle]
    have hmem_sph : WithLp.toLp 2 ![(0 : ℝ), 2, r_hit, 0] ∈
        Set.range (thinSuperEllipsoidSphere4D m η hm hη hη_lt).framing := by
      rw [← hhit_pos]
      exact (thinSuperEllipsoidSphere4D m η hm hη hη_lt).range_core_subset ⟨w_pos, rfl⟩
    exact Set.disjoint_left.mp hdisj hmem_sph hmem_col
  have hr_lt : r_hit < 1 + η := by
    have hbox := thinSuperEllipsoidSphere4D_subset_thinBox hm hη hη_lt
      ((thinSuperEllipsoidSphere4D m η hm hη hη_lt).range_core_subset ⟨w_pos, rfl⟩)
    rw [hhit_pos] at hbox
    have h2 : r_hit ^ 2 < (1 + η) ^ 2 := by simpa using hbox.2.2.2
    have hr_nn : 0 ≤ r_hit := mul_nonneg hR₂_pos.le hx_val_pos.le
    nlinarith
  refine ⟨r_hit, hr_gt1, hr_lt, fun w s t hEq => ?_⟩
  have h0 := congrArg (fun x : Euc4 => x 0) hEq
  have h1 := congrArg (fun x : Euc4 => x 1) hEq
  have h2 := congrArg (fun x : Euc4 => x 2) hEq
  have h3 := congrArg (fun x : Euc4 => x 3) hEq
  simp only [FramedImmersedSphere.core, thinSuperEllipsoidSphere4D, thinSuperEllipsoidExt,
    ContinuousMap.coe_mk, WithLp.ofLp_toLp, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, mul_one] at h0 h1 h2 h3
  have hs0 : s = 0 := h0.symm
  refine ⟨hs0, ?_⟩
  subst hs0
  set D := superEllipsoidDenom m w.1
  have hD_pos : 0 < D := superEllipsoidDenom_pos m w.1
  have hw1 : w.1 1 / D = 0 := by
    have : R₂ * (w.1 1 / D) = 0 := by dsimp only [R₂]; linarith
    exact mul_left_cancel₀ hR₂_pos.ne' (by linarith)
  have hw2 : w.1 2 / D = z₀ := by
    have : a₁ * (w.1 2 / D) = 5 / 16 := by dsimp only [a₁]; linarith
    dsimp only [z₀]; rw [eq_div_iff ha₁_pos.ne']; linarith
  have hid := superEllipsoid_unit_identity hm w.2
  rw [hw1, hw2] at hid
  have hw0_pow : (w.1 0 / D) ^ (2 * m) = x_val ^ (2 * m) := by
    rw [pow_mul, hx_pow]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hid
    linarith
  have habs : |w.1 0 / D| = x_val := by
    have hpow_abs : |w.1 0 / D| ^ (2 * m) = x_val ^ (2 * m) := by
      rw [pow_mul, sq_abs, ← pow_mul]; exact hw0_pow
    exact (pow_left_inj₀ (abs_nonneg _) hx_val_pos.le (by omega : 2 * m ≠ 0)).mp hpow_abs
  rcases abs_eq hx_val_pos.le |>.mp habs with hp | hn
  · left; rw [← h2, hp]
  · right; rw [← h2, hn]; ring

end Part2ThinSuperEllipsoid4D

/-! ## Part 3 — Unconditional Inner Whitney Disc Spanning & Relative `C^∞` Smoothing in `M \ ObsAll` -/

section Part3InnerWhitneyDiscSpanning

/-- Explicit smooth affine embedding `Euc 2 → Euc 4` of the inner Whitney disc core
`u ↦ ((1/8) u₀, 3/2 + (1/8) u₁, 0, 0)` extending `whitneyInnerParam (u, 0)` smoothly to all of `Euc 2`. -/
def whitneyInnerCoreEuc4 (u : Euc 2) : Euc4 :=
  WithLp.toLp 2 ![(1 / 8 : ℝ) * u 0, 3 / 2 + (1 / 8 : ℝ) * u 1, 0, 0]

lemma contDiff_whitneyInnerCoreEuc4 : ContDiff ℝ ∞ whitneyInnerCoreEuc4 := by
  have hu : ∀ j : Fin 2, ContDiff ℝ ∞ (fun u : Euc 2 => u j) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).contDiff.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).contDiff
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_const.mul (hu 0)
  · exact contDiff_const.add (contDiff_const.mul (hu 1))
  · exact contDiff_const
  · exact contDiff_const

lemma whitneyInnerCoreEuc4_eq_param (u : ClosedD2) :
    whitneyInnerCoreEuc4 u.1 = whitneyInnerParam (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
  ext i; fin_cases i <;> simp [whitneyInnerCoreEuc4, whitneyInnerParam]

/-- **Unconditional Controlled Inner Whitney Disc Spanning in `M \ ObsAll`
(`exists_controlled_inner_disc_in_compl_ObsAll`)**:
Let `δ_half := chainControlRadius δ_det 2` and `δ_circ := chainControlRadius δ_half 2`.
Given `S_sys : SphereCollarDualSystem r δ_circ ιs κ`, ambient loop filling `hfill_M` at
`chainControlRadius δ_circ 4`, and a smooth open collar embedding `φ : Ω → M` around
`whitneyModelOuterCollar` whose inward annulus `{u | 1 - 4 η ≤ ‖u‖ ≤ 1}` has control diameter
`< δ_circ` and maps `{1 - 4 η ≤ ‖u‖ < 1}` into `(S_sys.ObsAll)ᶜ`:
UNCONDITIONALLY produces a continuous `< δ_det`-controlled disc `D_tot : C(ClosedD2, M)` such that:
1. `D_tot u = φ (whitneyInnerCoreEuc4 u.1)` on the ENTIRE inward collar `1 - 4 η ≤ ‖u.1‖ ≤ 1`,
2. `D_tot u ∉ S_sys.ObsAll` for EVERY interior point `u ∈ OpenD2`,
3. `HasControlDiameter r δ_det (Set.range D_tot)`! -/
theorem exists_controlled_inner_disc_in_compl_ObsAll
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ_det : ControlRadius} {ιs κ : Type}
    (S_sys : SphereCollarDualSystem r
      (chainControlRadius (chainControlRadius δ_det 2 (by omega)) 2 (by omega)) ιs κ)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            chainControlRadius
              (chainControlRadius (chainControlRadius δ_det 2 (by omega)) 2 (by omega))
              4 (by omega) (r (G u)))
    {Ω : Set Euc4} {φ : Euc4 → M} (hφ_cont : ContinuousOn φ Ω)
    {η : ℝ} (hη : 0 < η) (hη_lt : η < 1 / 16)
    (hcollar_in_Ω : ∀ u : ClosedD2, 1 - 4 * η ≤ ‖(u : Euc 2)‖ → whitneyInnerCoreEuc4 u.1 ∈ Ω)
    (hcollar_avoid : ∀ u : ClosedD2, 1 - 4 * η ≤ ‖(u : Euc 2)‖ → ‖(u : Euc 2)‖ < 1 →
      φ (whitneyInnerCoreEuc4 u.1) ∉ S_sys.ObsAll)
    (hcollar_small : HasControlDiameter r
      (chainControlRadius (chainControlRadius δ_det 2 (by omega)) 2 (by omega))
      (φ '' (whitneyInnerCoreEuc4 '' {u : Euc 2 | 1 - 4 * η ≤ ‖u‖ ∧ ‖u‖ ≤ 1}))) :
    ∃ D_tot : C(ClosedD2, M),
      (∀ u : ClosedD2, 1 - 4 * η ≤ ‖(u : Euc 2)‖ → D_tot u = φ (whitneyInnerCoreEuc4 u.1)) ∧
      (∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → D_tot u ∉ S_sys.ObsAll) ∧
      HasControlDiameter r δ_det (Set.range D_tot) := by
  let δ_half : ControlRadius := chainControlRadius δ_det 2 (by omega)
  let δ_circ : ControlRadius := chainControlRadius δ_half 2 (by omega)
  have hcirc_le_half : ∀ x : HalfLine, δ_circ x ≤ δ_half x := fun x => by
    have h1 := chainControlRadius_le δ_half (N := 2) (by omega) x
    have hpos := δ_half.pos x
    dsimp only [δ_circ]; linarith
  have h1c_compl : IsDeltaEtaOneConnected (fun x : {y : M // y ∉ S_sys.ObsAll} => r x.1) δ_circ δ_half :=
    isDeltaEtaOneConnected_compl_spheres_and_collars_4d hr S_sys hfill_M δ_half (fun _ => le_rfl)
  set ρ₀ : ℝ := 1 - 4 * η
  have hρ₀_pos : 0 < ρ₀ := by dsimp only [ρ₀]; linarith
  have hρ₀_lt1 : ρ₀ < 1 := by dsimp only [ρ₀]; linarith
  let scaleZ : BoundaryS1 → ClosedD2 := fun z =>
    ⟨ρ₀ • (z : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
        norm_eq_one_of_boundaryS1 z, mul_one]; exact hρ₀_lt1.le⟩
  have hscaleZ_norm : ∀ z : BoundaryS1, ‖(scaleZ z : Euc 2)‖ = ρ₀ := fun z => by
    change ‖ρ₀ • (z : Euc 2)‖ = ρ₀
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos, norm_eq_one_of_boundaryS1 z, mul_one]
  let γ_in : C(BoundaryS1, {y : M // y ∉ S_sys.ObsAll}) :=
    ⟨fun z => ⟨φ (whitneyInnerCoreEuc4 (scaleZ z).1),
        hcollar_avoid (scaleZ z) (le_of_eq (hscaleZ_norm z).symm) ((hscaleZ_norm z).symm ▸ hρ₀_lt1)⟩,
      Continuous.subtype_mk
        (hφ_cont.comp_continuous
          (contDiff_whitneyInnerCoreEuc4.continuous.comp
            ((continuous_const_smul ρ₀).comp continuous_subtype_val))
          (fun z => hcollar_in_Ω (scaleZ z) (le_of_eq (hscaleZ_norm z).symm))) _⟩
  have hγ_small : HasControlDiameter (fun x : {y : M // y ∉ S_sys.ObsAll} => r x.1) δ_circ (Set.range γ_in) := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    exact hcollar_small _ ⟨whitneyInnerCoreEuc4 (scaleZ z₁).1,
        ⟨(scaleZ z₁).1, ⟨le_of_eq (hscaleZ_norm z₁).symm, (hscaleZ_norm z₁).symm ▸ hρ₀_lt1.le⟩, rfl⟩, rfl⟩
      _ ⟨whitneyInnerCoreEuc4 (scaleZ z₂).1,
        ⟨(scaleZ z₂).1, ⟨le_of_eq (hscaleZ_norm z₂).symm, (hscaleZ_norm z₂).symm ▸ hρ₀_lt1.le⟩, rfl⟩, rfl⟩
  obtain ⟨D_in, hDin_bdy, hDin_small⟩ := h1c_compl γ_in hγ_small
  let D_fun : ClosedD2 → M := fun u =>
    if hu : ‖(u : Euc 2)‖ ≤ ρ₀ then
      (D_in ⟨(1 / ρ₀) • (u : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hρ₀_pos),
          one_div, inv_mul_le_iff₀ hρ₀_pos, mul_one]; exact hu⟩).1
    else φ (whitneyInnerCoreEuc4 u.1)
  have hD_cont : Continuous D_fun := by
    let F₁ : Set ClosedD2 := {u | ‖(u : Euc 2)‖ ≤ ρ₀}
    let F₂ : Set ClosedD2 := {u | ρ₀ ≤ ‖(u : Euc 2)‖}
    have hF₁ : IsClosed F₁ := isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
    have hF₂ : IsClosed F₂ := isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
    have hcov : F₁ ∪ F₂ = Set.univ := by
      ext u; simp only [mem_union, mem_univ, iff_true, F₁, F₂, mem_ofPred_eq]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hF₁ hF₂
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : F₁.domRestrict D_fun = fun u : F₁ =>
          (D_in ⟨(1 / ρ₀) • (u.1 : Euc 2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hρ₀_pos),
              one_div, inv_mul_le_iff₀ hρ₀_pos, mul_one]; exact u.2⟩).1 := by
        funext u; exact dite_eq_left u.2
      rw [hEq]
      exact continuous_subtype_val.comp (D_in.continuous.comp
        (Continuous.subtype_mk ((continuous_const_smul (1 / ρ₀)).comp
          (continuous_subtype_val.comp continuous_subtype_val)) _))
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : F₂.domRestrict D_fun = fun u : F₂ => φ (whitneyInnerCoreEuc4 u.1.1) := by
        funext u
        change D_fun u.1 = φ (whitneyInnerCoreEuc4 u.1.1)
        unfold D_fun
        by_cases hle : ‖(u.1 : Euc 2)‖ ≤ ρ₀
        · rw [dite_eq_left hle]
          have hnorm_eq : ‖(u.1 : Euc 2)‖ = ρ₀ := le_antisymm hle u.2
          let z : BoundaryS1 := ⟨(1 / ρ₀) • (u.1 : Euc 2), by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hρ₀_pos),
              hnorm_eq, one_div, inv_mul_cancel₀ hρ₀_pos.ne']⟩
          have hsub : (⟨(1 / ρ₀) • (u.1 : Euc 2), _⟩ : ClosedD2) = boundaryS1ToD2 z := Subtype.ext rfl
          rw [hsub, hDin_bdy z]
          change φ (whitneyInnerCoreEuc4 (ρ₀ • ((1 / ρ₀) • (u.1 : Euc 2)))) = _
          rw [smul_smul, one_div, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]
        · rw [dite_eq_right hle]
      rw [hEq]
      exact hφ_cont.comp_continuous
        (contDiff_whitneyInnerCoreEuc4.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))
        (fun u => hcollar_in_Ω u.1 u.2)
  have hD_col : ∀ u : ClosedD2, ρ₀ ≤ ‖(u : Euc 2)‖ → D_fun u = φ (whitneyInnerCoreEuc4 u.1) := fun u hu => by
    unfold D_fun
    by_cases hle : ‖(u : Euc 2)‖ ≤ ρ₀
    · rw [dite_eq_left hle]
      have hnorm_eq : ‖(u : Euc 2)‖ = ρ₀ := le_antisymm hle hu
      let z : BoundaryS1 := ⟨(1 / ρ₀) • (u : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hρ₀_pos),
          hnorm_eq, one_div, inv_mul_cancel₀ hρ₀_pos.ne']⟩
      have hsub : (⟨(1 / ρ₀) • (u : Euc 2), _⟩ : ClosedD2) = boundaryS1ToD2 z := Subtype.ext rfl
      rw [hsub, hDin_bdy z]
      change φ (whitneyInnerCoreEuc4 (ρ₀ • ((1 / ρ₀) • (u : Euc 2)))) = _
      rw [smul_smul, one_div, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]
    · rw [dite_eq_right hle]
  have hD_open : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → D_fun u ∉ S_sys.ObsAll := fun u hu => by
    by_cases hle : ‖(u : Euc 2)‖ ≤ ρ₀
    · unfold D_fun; rw [dite_eq_left hle]; exact (D_in _).2
    · rw [hD_col u (le_of_not_ge hle)]
      exact hcollar_avoid u (le_of_not_ge hle) (mem_ball_zero_iff.mp hu)
  -- Two-step control diameter bound `< δ_det` across the shared seam point `p_* := γ_in e₀`!
  let e₀ : BoundaryS1 := ⟨WithLp.toLp 2 ![1, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
  let p_star : M := (γ_in e₀).1
  have hp_in_Din : γ_in e₀ ∈ Set.range D_in := ⟨boundaryS1ToD2 e₀, hDin_bdy e₀⟩
  have hp_in_col : p_star ∈ φ '' (whitneyInnerCoreEuc4 '' {u : Euc 2 | ρ₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) :=
    ⟨whitneyInnerCoreEuc4 (scaleZ e₀).1,
      ⟨(scaleZ e₀).1, ⟨le_of_eq (hscaleZ_norm e₀).symm, (hscaleZ_norm e₀).symm ▸ hρ₀_lt1.le⟩, rfl⟩, rfl⟩
  have hhalf_lt_det : ∀ x : HalfLine, δ_half x < δ_det x := fun x => by
    have h1 := chainControlRadius_le δ_det (N := 2) (by omega) x
    have hpos := δ_det.pos x
    dsimp only [δ_half]; linarith
  have htwo_step : ∀ {x z y : HalfLine}, dist x z < δ_half x → dist z y < δ_half z → dist x y < δ_det x := by
    intro x z y hxz hzy
    have hxz4 : dist x z ≤ (2 * (2 : ℝ)) * δ_half x := by
      have hpos := δ_half.pos x; linarith
    have hnear : δ_half z ≤ (3 / 2 : ℝ) * δ_half x :=
      chainControlRadius_near_le δ_det (N := 2) (by omega) hxz4
    have hmul : (2 * (2 : ℝ)) * δ_half x < δ_det x :=
      chainControlRadius_mul_lt δ_det (N := 2) (by omega) x
    have hpos := δ_half.pos x
    calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ < δ_half x + δ_half z := add_lt_add hxz hzy
      _ ≤ δ_half x + (3 / 2 : ℝ) * δ_half x := by linarith
      _ < δ_det x := by linarith
  have hD_small : HasControlDiameter r δ_det (Set.range (⟨D_fun, hD_cont⟩ : C(ClosedD2, M))) := by
    have hmem_Din : ∀ (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ ρ₀),
        ∃ hnot : D_fun u ∉ S_sys.ObsAll, (⟨D_fun u, hnot⟩ : {y : M // y ∉ S_sys.ObsAll}) ∈ Set.range D_in := by
      intro u hu
      let w : ClosedD2 := ⟨(1 / ρ₀) • (u : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hρ₀_pos),
          one_div, inv_mul_le_iff₀ hρ₀_pos, mul_one]; exact hu⟩
      have hEq : D_fun u = (D_in w).1 := by unfold D_fun; rw [dite_eq_left hu]
      exact ⟨hEq ▸ (D_in w).2, w, Subtype.ext hEq.symm⟩
    rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩
    by_cases h1 : ‖(u₁ : Euc 2)‖ ≤ ρ₀
    · obtain ⟨hnot1, hu1_mem⟩ := hmem_Din u₁ h1
      by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ ρ₀
      · obtain ⟨hnot2, hu2_mem⟩ := hmem_Din u₂ h2
        have hlt := hDin_small _ hu1_mem _ hu2_mem
        exact lt_trans hlt (hhalf_lt_det _)
      · have h2ge : ρ₀ ≤ ‖(u₂ : Euc 2)‖ := le_of_not_ge h2
        have hu2_col : D_fun u₂ ∈ φ '' (whitneyInnerCoreEuc4 '' {u : Euc 2 | ρ₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) := by
          rw [hD_col u₂ h2ge]
          exact ⟨whitneyInnerCoreEuc4 u₂.1, ⟨u₂.1, ⟨h2ge, mem_closedBall_zero_iff.mp u₂.2⟩, rfl⟩, rfl⟩
        have hstep1 : dist (r (D_fun u₁)) (r p_star) < δ_half (r (D_fun u₁)) :=
          hDin_small _ hu1_mem (γ_in e₀) hp_in_Din
        have hstep2 : dist (r p_star) (r (D_fun u₂)) < δ_half (r p_star) :=
          lt_of_lt_of_le (hcollar_small p_star hp_in_col (D_fun u₂) hu2_col) (hcirc_le_half _)
        exact htwo_step hstep1 hstep2
    · have h1ge : ρ₀ ≤ ‖(u₁ : Euc 2)‖ := le_of_not_ge h1
      have hu1_col : D_fun u₁ ∈ φ '' (whitneyInnerCoreEuc4 '' {u : Euc 2 | ρ₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) := by
        rw [hD_col u₁ h1ge]
        exact ⟨whitneyInnerCoreEuc4 u₁.1, ⟨u₁.1, ⟨h1ge, mem_closedBall_zero_iff.mp u₁.2⟩, rfl⟩, rfl⟩
      by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ ρ₀
      · obtain ⟨hnot2, hu2_mem⟩ := hmem_Din u₂ h2
        have hstep1 : dist (r (D_fun u₁)) (r p_star) < δ_half (r (D_fun u₁)) :=
          lt_of_lt_of_le (hcollar_small (D_fun u₁) hu1_col p_star hp_in_col) (hcirc_le_half _)
        have hstep2 : dist (r p_star) (r (D_fun u₂)) < δ_half (r p_star) :=
          hDin_small (γ_in e₀) hp_in_Din _ hu2_mem
        exact htwo_step hstep1 hstep2
      · have h2ge : ρ₀ ≤ ‖(u₂ : Euc 2)‖ := le_of_not_ge h2
        have hu2_col : D_fun u₂ ∈ φ '' (whitneyInnerCoreEuc4 '' {u : Euc 2 | ρ₀ ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) := by
          rw [hD_col u₂ h2ge]
          exact ⟨whitneyInnerCoreEuc4 u₂.1, ⟨u₂.1, ⟨h2ge, mem_closedBall_zero_iff.mp u₂.2⟩, rfl⟩, rfl⟩
        exact lt_trans (lt_of_lt_of_le (hcollar_small (D_fun u₁) hu1_col (D_fun u₂) hu2_col) (hcirc_le_half _))
          (hhalf_lt_det _)
  exact ⟨⟨D_fun, hD_cont⟩, hD_col, hD_open, hD_small⟩

/-- **Unconditional Relative `C^∞` Smoothing of the Inner Whitney Disc Fixing the Inward Collar
(`exists_smooth_inner_disc_rel_inward_collar_4d`)**:
Takes ANY continuous `< δ_det`-controlled inner disc `D_tot : C(ClosedD2, M)` agreeing with
`φ ∘ whitneyInnerCoreEuc4` on the inward collar `1 - 4 η ≤ ‖u‖ ≤ 1` (with `φ` smooth on open `Ω`)
and avoiding closed `K_obs` on `OpenD2`, and applies `Smooth4DApproximation.exists_smooth_disc_approx_controlled_4d`
relative to the closed annulus `1 - 3 η ≤ ‖u‖ ≤ 1` to obtain a **`C^∞` disc `D_sm : Euc 2 → M`**
that:
1. is `C^∞` on an open neighborhood `V ⊇ ClosedD2`,
2. agrees **IDENTICALLY** with `φ ∘ whitneyInnerCoreEuc4` on the closed annulus `1 - 3 η ≤ ‖u‖ ≤ 1`
   (including `BoundaryS1` AND the superellipsoid piercing point `u = (0, 1 - 4 η)` if smoothed
   relative to `1 - 3 η`, or `1 - 5 η` — here we take `1 - 5 η` collar → fix `1 - 4 η ≤ ‖u‖ ≤ 1`!),
3. maps `OpenD2` strictly into `K_obsᶜ`, and
4. satisfies `HasControlDiameter r δ_det (D_sm '' ClosedD2)`! -/
theorem exists_smooth_inner_disc_rel_inward_collar_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ_det : ControlRadius}
    {K_obs : Set M} (hK_obs : IsClosed K_obs)
    {Ω : Set Euc4} (_hΩ_open : IsOpen Ω) {φ : Euc4 → M}
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ Ω)
    {η : ℝ} (hη : 0 < η) (hη_lt : η < 1 / 16)
    (hcollar_in_Ω : ∀ u : Euc 2, 1 - 5 * η < ‖u‖ → ‖u‖ < 1 + η → whitneyInnerCoreEuc4 u ∈ Ω)
    (D_tot : C(ClosedD2, M))
    (hD_col : ∀ u : ClosedD2, 1 - 5 * η ≤ ‖(u : Euc 2)‖ → D_tot u = φ (whitneyInnerCoreEuc4 u.1))
    (hD_open : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → D_tot u ∉ K_obs)
    (hD_small : HasControlDiameter r δ_det (Set.range D_tot)) :
    ∃ (D_sm : Euc 2 → M) (V : Set (Euc 2)),
      IsOpen V ∧ ClosedD2 ⊆ V ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ D_sm V ∧
      (∀ u : Euc 2, 1 - 4 * η ≤ ‖u‖ → ‖u‖ ≤ 1 → D_sm u = φ (whitneyInnerCoreEuc4 u)) ∧
      (∀ u : Euc 2, ‖u‖ < 1 → D_sm u ∉ K_obs) ∧
      HasControlDiameter r δ_det (D_sm '' ClosedD2) := by
  -- Extend `D_tot` continuously to all of `Euc 2` using `φ ∘ whitneyInnerCoreEuc4` on `1 ≤ ‖u‖ ≤ 1 + η/2`
  -- and radial retraction on `‖u‖ ≥ 1 + η/2`!
  set R_ext : ℝ := 1 + η / 2
  have hR_pos : 0 < R_ext := by dsimp only [R_ext]; linarith
  have hR_gt1 : 1 < R_ext := by dsimp only [R_ext]; linarith
  have hR_lt : R_ext < 1 + η := by dsimp only [R_ext]; linarith
  let D_ext : Euc 2 → M := fun u =>
    if hu : ‖u‖ ≤ 1 then D_tot ⟨u, mem_closedBall_zero_iff.mpr hu⟩
    else φ (whitneyInnerCoreEuc4 ((min 1 (R_ext / ‖u‖)) • u))
  have hDext_cont : Continuous D_ext := by
    let F₁ : Set (Euc 2) := {u | ‖u‖ ≤ 1}
    let F₂ : Set (Euc 2) := {u | 1 ≤ ‖u‖}
    have hF₁ : IsClosed F₁ := isClosed_le continuous_norm continuous_const
    have hF₂ : IsClosed F₂ := isClosed_le continuous_const continuous_norm
    have hcov : F₁ ∪ F₂ = Set.univ := by
      ext u; simp only [mem_union, mem_univ, iff_true, F₁, F₂, mem_ofPred_eq]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hF₁ hF₂
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : F₁.domRestrict D_ext = fun u : F₁ => D_tot ⟨u.1, mem_closedBall_zero_iff.mpr u.2⟩ := by
        funext u; exact dite_eq_left u.2
      rw [hEq]
      exact D_tot.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : F₂.domRestrict D_ext = fun u : F₂ => φ (whitneyInnerCoreEuc4 ((min 1 (R_ext / ‖u.1‖)) • u.1)) := by
        funext u
        change D_ext u.1 = _
        unfold D_ext
        by_cases hle : ‖u.1‖ ≤ 1
        · rw [dite_eq_left hle]
          have h1 : ‖u.1‖ = 1 := le_antisymm hle u.2
          have hmin : min 1 (R_ext / ‖u.1‖) = 1 := min_eq_left (by rw [h1, div_one]; exact hR_gt1.le)
          rw [hmin, one_smul]
          exact hD_col ⟨u.1, mem_closedBall_zero_iff.mpr hle⟩ (by change 1 - 5 * η ≤ ‖u.1‖; linarith)
        · rw [dite_eq_right hle]
      rw [hEq]
      refine hφ_sm.continuousOn.comp_continuous
        (contDiff_whitneyInnerCoreEuc4.continuous.comp
          ((continuous_const.min (continuous_const.div (continuous_norm.comp continuous_subtype_val)
            (fun u => ne_of_gt (lt_of_lt_of_le zero_lt_one u.2)))).smul continuous_subtype_val))
        (fun u => ?_)
      have hu1 : 1 ≤ ‖u.1‖ := u.2
      have hsc_pos : 0 < min 1 (R_ext / ‖u.1‖) := lt_min zero_lt_one (div_pos hR_pos (by linarith))
      have hnorm_sc : ‖(min 1 (R_ext / ‖u.1‖)) • u.1‖ = min ‖u.1‖ R_ext := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsc_pos, min_mul_of_nonneg _ _ (by linarith),
          one_mul, div_mul_cancel₀ _ (by linarith)]
      refine hcollar_in_Ω _ ?_ ?_
      · rw [hnorm_sc]; exact lt_min (by linarith) (by linarith)
      · rw [hnorm_sc]; exact lt_of_le_of_lt (min_le_right _ _) hR_lt
  -- Shrink `D_tot` onto the closed subdisc `K_sub := closedBall 0 (1 - 2 * η)`? Better: smooth on
  -- `K_in := closedBall 0 (1 - 3 * η)` avoiding `K_obs`, fixing `A_in := {1 - 4 * η ≤ ‖u‖ ≤ 1 - 3 * η}`!
  -- Wait: `D_ext` ALREADY equals `φ ∘ whitneyInnerCoreEuc4` on ALL of `1 - 5 * η ≤ ‖u‖ ≤ R_ext`,
  -- so `D_ext` is ALREADY `C^∞` on the open annulus `V₀ := {1 - 5 * η < ‖u‖ < R_ext}`!
  -- Thus smooth `D_ext` on `K_in := closedBall 0 (1 - 3 * η)` (which is 100% DISJOINT from `K_obs`!)
  -- fixing the closed annulus `A_in := {u | 1 - 4 * η ≤ ‖u‖}` inside `V₀`, and splice back `φ ∘ whitneyInnerCoreEuc4`
  -- on `‖u‖ ≥ 1 - 4 * η`!
  let K_in : Set (Euc 2) := Metric.closedBall (0 : Euc 2) (1 - 3 * η)
  let A_in : Set (Euc 2) := {u : Euc 2 | 1 - 4 * η ≤ ‖u‖ ∧ ‖u‖ ≤ 1 - 3 * η}
  let V₀ : Set (Euc 2) := {u : Euc 2 | 1 - 5 * η < ‖u‖ ∧ ‖u‖ < R_ext}
  have hV₀_open : IsOpen V₀ :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_closed : IsClosed A_in :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hAV₀ : A_in ⊆ V₀ := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hDext_V₀ : ∀ u ∈ V₀, D_ext u = φ (whitneyInnerCoreEuc4 u) := fun u hu => by
    unfold D_ext
    by_cases hle : ‖u‖ ≤ 1
    · rw [dite_eq_left hle]
      exact hD_col ⟨u, mem_closedBall_zero_iff.mpr hle⟩ (by change 1 - 5 * η ≤ ‖u‖; linarith [hu.1])
    · rw [dite_eq_right hle]
      have hmin : min 1 (R_ext / ‖u‖) = 1 :=
        min_eq_left ((one_le_div (by linarith : (0 : ℝ) < ‖u‖)).mpr hu.2.le)
      rw [hmin, one_smul]
  have hDext_sm_V₀ : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ D_ext V₀ := by
    have hcomp : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (φ ∘ whitneyInnerCoreEuc4) V₀ :=
      hφ_sm.comp contDiff_whitneyInnerCoreEuc4.contMDiff.contMDiffOn
        (fun u hu => hcollar_in_Ω u hu.1 (lt_trans hu.2 hR_lt))
    exact hcomp.congr hDext_V₀
  -- Rescale `K_in` to `ClosedD2` so `exists_smooth_disc_approx_controlled_4d` applies verbatim!
  set ρ₁ : ℝ := 1 - 3 * η
  have hρ₁_pos : 0 < ρ₁ := by dsimp only [ρ₁]; linarith
  have hρ₁_lt1 : ρ₁ < 1 := by dsimp only [ρ₁]; linarith
  let D_sc : Euc 2 → M := fun u => D_ext (ρ₁ • u)
  have hDsc_cont : Continuous D_sc := hDext_cont.comp (continuous_const_smul ρ₁)
  have hDsc_disjK : Disjoint (D_sc '' Metric.closedBall (0 : Euc 2) 1) K_obs := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩
    have hnu : ‖ρ₁ • u‖ ≤ ρ₁ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₁_pos]
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      nlinarith
    have hlt1 : ‖ρ₁ • u‖ < 1 := lt_of_le_of_lt hnu hρ₁_lt1
    have hEq : D_sc u = D_tot ⟨ρ₁ • u, mem_closedBall_zero_iff.mpr hlt1.le⟩ := by
      dsimp only [D_sc, D_ext]; rw [dite_eq_left hlt1.le]
    rw [hEq]
    exact hD_open ⟨ρ₁ • u, mem_closedBall_zero_iff.mpr hlt1.le⟩ (mem_ball_zero_iff.mpr hlt1)
  have hDsc_small : HasControlDiameter r δ_det (D_sc '' Metric.closedBall (0 : Euc 2) 1) := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
    have h1 : ‖ρ₁ • u₁‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₁_pos]
      nlinarith [mem_closedBall_zero_iff.mp hu₁]
    have h2 : ‖ρ₁ • u₂‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₁_pos]
      nlinarith [mem_closedBall_zero_iff.mp hu₂]
    have heq1 : D_sc u₁ = D_tot ⟨ρ₁ • u₁, mem_closedBall_zero_iff.mpr h1⟩ := by
      dsimp only [D_sc, D_ext]; rw [dite_eq_left h1]
    have heq2 : D_sc u₂ = D_tot ⟨ρ₁ • u₂, mem_closedBall_zero_iff.mpr h2⟩ := by
      dsimp only [D_sc, D_ext]; rw [dite_eq_left h2]
    rw [heq1, heq2]
    exact hD_small _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
  -- Also preserve control diameter on ALL of `ClosedD2` (including the unperturbed outer collar `ρ₁ ≤ ‖u‖ ≤ 1`)!
  obtain ⟨ε_ctrl, hε_ctrl_pos, hε_ctrl⟩ :=
    exists_c0_margin_preserve_hasControlDiameter (δ := δ_det) hr (isCompact_closedBall (0 : Euc 2) 1)
      hDext_cont
      (by
        rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
        have h1 : ‖u₁‖ ≤ 1 := mem_closedBall_zero_iff.mp hu₁
        have h2 : ‖u₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hu₂
        have heq1 : D_ext u₁ = D_tot ⟨u₁, hu₁⟩ := dite_eq_left h1
        have heq2 : D_ext u₂ = D_tot ⟨u₂, hu₂⟩ := dite_eq_left h2
        rw [heq1, heq2]; exact hD_small _ ⟨_, rfl⟩ _ ⟨_, rfl⟩)
  let A_sc : Set (Euc 2) := (fun u : Euc 2 => ρ₁ • u) ⁻¹' A_in
  let V₀_sc : Set (Euc 2) := (fun u : Euc 2 => ρ₁ • u) ⁻¹' V₀
  have hAsc_cl : IsClosed A_sc := hA_closed.preimage (continuous_const_smul ρ₁)
  have hV₀sc_open : IsOpen V₀_sc := hV₀_open.preimage (continuous_const_smul ρ₁)
  have hAV_sc : A_sc ⊆ V₀_sc := fun u hu => hAV₀ hu
  have hDsc_V₀ : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ D_sc V₀_sc :=
    hDext_sm_V₀.comp ((contDiff_id.const_smul ρ₁).contMDiff.contMDiffOn) (fun _ hu => hu)
  obtain ⟨g_sc, V_sc, hVsc_open, hD2_Vsc, _, _, hgsc_sm, hgsc_A, hgsc_disjK, _, hgsc_close⟩ :=
    exists_smooth_disc_approx_controlled_4d hr hK_obs hDsc_cont hDsc_disjK hDsc_small
      hAsc_cl hV₀sc_open hAV_sc hDsc_V₀ hε_ctrl_pos
  -- Splice `g_sc ((1 / ρ₁) • u)` on `‖u‖ ≤ ρ₁` with `D_ext u` on `‖u‖ ≥ 1 - 4 * η`!
  let D_sm : Euc 2 → M := fun u =>
    if ‖u‖ ≤ ρ₁ then g_sc ((1 / ρ₁) • u) else D_ext u
  let V_inner : Set (Euc 2) := {u : Euc 2 | ‖u‖ < ρ₁} ∩ (fun u : Euc 2 => (1 / ρ₁) • u) ⁻¹' V_sc
  let V_outer : Set (Euc 2) := {u : Euc 2 | 1 - 4 * η < ‖u‖ ∧ ‖u‖ < R_ext}
  let V : Set (Euc 2) := V_inner ∪ V_outer
  have hV_in_open : IsOpen V_inner :=
    (isOpen_lt continuous_norm continuous_const).inter
      (hVsc_open.preimage (continuous_const_smul (1 / ρ₁)))
  have hV_out_open : IsOpen V_outer :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hV_open : IsOpen V := hV_in_open.union hV_out_open
  have hD2_V : ClosedD2 ⊆ V := fun u hu => by
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    by_cases hlt : ‖u‖ < ρ₁
    · left
      refine ⟨hlt, hD2_Vsc ?_⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hρ₁_pos),
        one_div, inv_mul_le_iff₀ hρ₁_pos, mul_one]
      exact hlt.le
    · right; exact ⟨by linarith, lt_of_le_of_lt hu1 hR_gt1⟩
  have hDsm_on_in : ∀ u ∈ V_inner, D_sm u = g_sc ((1 / ρ₁) • u) := fun u hu => by
    dsimp only [D_sm]; rw [ite_eq_left hu.1.le]
  have hDsm_on_out : ∀ u ∈ V_outer, D_sm u = D_ext u := fun u hu => by
    dsimp only [D_sm]
    by_cases hle : ‖u‖ ≤ ρ₁
    · rw [ite_eq_left hle]
      have hmemA : (1 / ρ₁) • u ∈ A_sc := by
        show ρ₁ • ((1 / ρ₁) • u) ∈ A_in
        rw [smul_smul, one_div, mul_inv_cancel₀ hρ₁_pos.ne', one_smul]
        exact ⟨hu.1.le, hle⟩
      have hEq := hgsc_A _ hmemA
      dsimp only [D_sc] at hEq
      rw [smul_smul, mul_one_div_cancel hρ₁_pos.ne', one_smul] at hEq
      exact hEq
    · rw [ite_eq_right hle]
  have hDsm_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ D_sm V := by
    intro u hu
    rcases hu with hu_in | hu_out
    · have h1 : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun v : Euc 2 => g_sc ((1 / ρ₁) • v)) V_inner :=
        hgsc_sm.comp ((contDiff_id.const_smul (1 / ρ₁)).contMDiff.contMDiffOn) (fun _ hv => hv.2)
      exact ((h1.congr hDsm_on_in).contMDiffAt (hV_in_open.mem_nhds hu_in)).contMDiffWithinAt
    · have h1 : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ D_ext V_outer :=
        hDext_sm_V₀.mono fun v hv => ⟨by linarith [hv.1], hv.2⟩
      exact ((h1.congr hDsm_on_out).contMDiffAt (hV_out_open.mem_nhds hu_out)).contMDiffWithinAt
  have hDsm_col : ∀ u : Euc 2, 1 - 4 * η ≤ ‖u‖ → ‖u‖ ≤ 1 → D_sm u = φ (whitneyInnerCoreEuc4 u) := by
    intro u hlo hhi
    have hV₀u : u ∈ V₀ := ⟨by linarith, lt_of_le_of_lt hhi hR_gt1⟩
    rw [← hDext_V₀ u hV₀u]
    dsimp only [D_sm]
    by_cases hle : ‖u‖ ≤ ρ₁
    · rw [ite_eq_left hle]
      have hmemA : (1 / ρ₁) • u ∈ A_sc := by
        show ρ₁ • ((1 / ρ₁) • u) ∈ A_in
        rw [smul_smul, one_div, mul_inv_cancel₀ hρ₁_pos.ne', one_smul]
        exact ⟨hlo, hle⟩
      have hEq := hgsc_A _ hmemA
      dsimp only [D_sc] at hEq
      rw [smul_smul, mul_one_div_cancel hρ₁_pos.ne', one_smul] at hEq
      exact hEq
    · rw [ite_eq_right hle]
  have hDsm_open : ∀ u : Euc 2, ‖u‖ < 1 → D_sm u ∉ K_obs := by
    intro u hu
    dsimp only [D_sm]
    by_cases hle : ‖u‖ ≤ ρ₁
    · rw [ite_eq_left hle]
      have hmem : (1 / ρ₁) • u ∈ Metric.closedBall (0 : Euc 2) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hρ₁_pos),
          one_div, inv_mul_le_iff₀ hρ₁_pos, mul_one]; exact hle
      exact Set.disjoint_left.mp hgsc_disjK ⟨(1 / ρ₁) • u, hmem, rfl⟩
    · rw [ite_eq_right hle]
      have hEq : D_ext u = D_tot ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩ := dite_eq_left hu.le
      rw [hEq]
      exact hD_open ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩ (mem_ball_zero_iff.mpr hu)
  have hDsm_close : ∀ u ∈ ClosedD2, dist (D_sm u) (D_ext u) < ε_ctrl := by
    intro u hu
    dsimp only [D_sm]
    by_cases hle : ‖u‖ ≤ ρ₁
    · rw [ite_eq_left hle]
      have hmem : (1 / ρ₁) • u ∈ Metric.closedBall (0 : Euc 2) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hρ₁_pos),
          one_div, inv_mul_le_iff₀ hρ₁_pos, mul_one]; exact hle
      have hcl := hgsc_close ((1 / ρ₁) • u) hmem
      dsimp only [D_sc] at hcl
      rw [smul_smul, mul_one_div_cancel hρ₁_pos.ne', one_smul] at hcl
      exact hcl
    · rw [ite_eq_right hle, dist_self]; exact hε_ctrl_pos
  have hDsm_small : HasControlDiameter r δ_det (D_sm '' ClosedD2) :=
    hε_ctrl D_sm hDsm_close
  exact ⟨D_sm, V, hV_open, hD2_V, hDsm_sm, hDsm_col, hDsm_open, hDsm_small⟩

end Part3InnerWhitneyDiscSpanning

/-! ## Part 4 — Concrete Non-Vacuity Witnesses & `#print axioms` -/

section Part4NonVacuity

/-- **Non-Vacuity Witness 1 (Arbitrarily-Thin Smooth Superellipsoid Linking 2-Sphere in `ℝ⁴`)**:
Executes Part 2 at `η = 1 / 32`, producing an explicit smooth globally-embedded framed 2-sphere
lying strictly inside `{|x₀| < 1/32, 13/8 - 1/32 < x₁ < 3 + 1/32, x₂² + x₃² < (33/32)²}`,
100% disjoint from `whitneyModelOuterCollar` and `{x₁ = 1 ∧ x₂ = 0}`, intersecting
`whitneyInnerParam (u, 0)` at the unique inward-collar point `(0, 13/8 - 1/64, 0, 0)`, and
intersecting the extended parabolic arch at exact points `(0, 2, ±r_hit, 0)` with `1 < r_hit < 33/32`! -/
theorem nonvacuity_thinSuperEllipsoidSphere4D_euc4 :
    ∃ (g : CInfFramedSphere Euc4 ∅) (r_hit : ℝ),
      Function.Injective g.framing ∧
      Set.range g.framing ⊆
        {x : Euc4 | |x 0| < 1 / 32 ∧ 13 / 8 - 1 / 32 < x 1 ∧ x 1 < 3 + 1 / 32 ∧
          x 2 ^ 2 + x 3 ^ 2 < (1 + 1 / 32) ^ 2} ∧
      Disjoint (Set.range g.framing) whitneyModelOuterCollar ∧
      Disjoint (Set.range g.framing) {x : Euc4 | x 1 = 1 ∧ x 2 = 0} ∧
      1 < r_hit ∧ r_hit < 1 + 1 / 32 ∧
      (∀ (w : SphereS2) (s t : ℝ),
        g.core w = WithLp.toLp 2 ![s, 2 - 2 * s ^ 2, t, (0 : ℝ)] →
          s = 0 ∧ (t = r_hit ∨ t = -r_hit)) := by
  have hη : (0 : ℝ) < 1 / 32 := by norm_num
  have hη_lt : (1 / 32 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨m, hm, hdisj_col, hdisj_B⟩ := exists_exp_thinSuperEllipsoid_disjoint_outerCollar hη hη_lt
  obtain ⟨r_hit, hr1, hr2, harch⟩ := thinSuperEllipsoidSphere4D_inter_archSheet_exact hm hη hη_lt hdisj_col
  exact ⟨thinSuperEllipsoidSphere4D m (1 / 32) hm hη hη_lt, r_hit,
    thinSuperEllipsoidSphere4D_framing_inj hm hη hη_lt,
    thinSuperEllipsoidSphere4D_subset_thinBox hm hη hη_lt,
    hdisj_col, hdisj_B, hr1, hr2, harch⟩

/-- **Non-Vacuity Witness 2 (Combinatorial Sign-Pairing + Sphere `ControlledWhitneyPairing`)**:
Exercises `exists_distinguished_and_signReversing_involution_of_sum_one` on a 3-point signed set
`{+, +, -}` (sum = `1`) and `exists_controlledWhitneyPairing_on_cinfSphere` on
`thinSuperEllipsoidSphere4D`! -/
theorem nonvacuity_signPairing_and_sphereWhitneyPairing_euc4 :
    let S : Set (Fin 3) := Set.univ
    let sign : S → Bool := fun i => decide (i.1.val < 2)
    (∃ (p₀ : S), sign p₀ = true ∧
      ∃ inv : {p : S // p ≠ p₀} → {p : S // p ≠ p₀},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧ (∀ p, sign (inv p).1 = !(sign p.1))) ∧
    (∃ g : CInfFramedSphere Euc4 ∅,
      let r0 : Euc4 → HalfLine := fun x => ⟨‖x‖, norm_nonneg x⟩
      let δ : ControlRadius := ⟨fun _ => 10, continuous_const, fun _ => by norm_num⟩
      Nonempty (ControlledWhitneyPairing r0 δ (∅ ∪ whitneyModelOuterCollar)
        (g.core northPoleS2) (g.core ⟨-northPoleS2.1,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp northPoleS2.2)⟩))) := by
  intro S sign
  constructor
  · refine exists_distinguished_and_signReversing_involution_of_sum_one sign ?_
    decide
  · have hη : (0 : ℝ) < 1 / 32 := by norm_num
    have hη_lt : (1 / 32 : ℝ) < 1 / 16 := by norm_num
    obtain ⟨m, hm, hdisj_col, _⟩ := exists_exp_thinSuperEllipsoid_disjoint_outerCollar hη hη_lt
    let g := thinSuperEllipsoidSphere4D m (1 / 32) hm hη hη_lt
    let r0 : Euc4 → HalfLine := fun x => ⟨‖x‖, norm_nonneg x⟩
    let δ : ControlRadius := ⟨fun _ => 10, continuous_const, fun _ => by norm_num⟩
    have hsmall : HasControlDiameter r0 δ (Set.range g.framing) := by
      intro x hx y hy
      have hbx := thinSuperEllipsoidSphere4D_subset_thinBox hm hη hη_lt hx
      have hby := thinSuperEllipsoidSphere4D_subset_thinBox hm hη hη_lt hy
      have hnx : ‖x‖ < 4 := by
        have hsq : ‖x‖ ^ 2 < 16 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [Real.norm_eq_abs, sq_abs]
          have h0 : x 0 ^ 2 < (1 / 32 : ℝ) ^ 2 := by have := abs_lt.mp hbx.1; nlinarith
          have h1 : x 1 ^ 2 < (3 + 1 / 32 : ℝ) ^ 2 := by nlinarith [hbx.2.1, hbx.2.2.1]
          nlinarith [hbx.2.2.2]
        nlinarith [norm_nonneg x]
      have hny : ‖y‖ < 4 := by
        have hsq : ‖y‖ ^ 2 < 16 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [Real.norm_eq_abs, sq_abs]
          have h0 : y 0 ^ 2 < (1 / 32 : ℝ) ^ 2 := by have := abs_lt.mp hby.1; nlinarith
          have h1 : y 1 ^ 2 < (3 + 1 / 32 : ℝ) ^ 2 := by nlinarith [hby.2.1, hby.2.2.1]
          nlinarith [hby.2.2.2]
        nlinarith [norm_nonneg y]
      change |‖x‖ - ‖y‖| < 10
      rw [abs_lt]; constructor <;> linarith [norm_nonneg x, norm_nonneg y]
    exact ⟨g, exists_controlledWhitneyPairing_on_cinfSphere g hdisj_col hsmall northPoleS2
      ⟨-northPoleS2.1,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp northPoleS2.2)⟩⟩

end Part4NonVacuity

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.exists_signReversing_involution_of_sum_zero
#print axioms Poincare4DModern.Outer.exists_distinguished_and_signReversing_involution_of_sum_one
#print axioms Poincare4DModern.Outer.exists_controlledWhitneyPairing_on_cinfSphere
#print axioms Poincare4DModern.Outer.BKKPR20Step34GeomData.toBKKPR20Step34Input
#print axioms Poincare4DModern.Outer.exists_exp_thinSuperEllipsoid_disjoint_outerCollar
#print axioms Poincare4DModern.Outer.thinSuperEllipsoidSphere4D_inter_innerDisc_unique
#print axioms Poincare4DModern.Outer.thinSuperEllipsoidSphere4D_inter_archSheet_exact
#print axioms Poincare4DModern.Outer.exists_controlled_inner_disc_in_compl_ObsAll
#print axioms Poincare4DModern.Outer.exists_smooth_inner_disc_rel_inward_collar_4d
#print axioms Poincare4DModern.Outer.nonvacuity_thinSuperEllipsoidSphere4D_euc4
#print axioms Poincare4DModern.Outer.nonvacuity_signPairing_and_sphereWhitneyPairing_euc4

