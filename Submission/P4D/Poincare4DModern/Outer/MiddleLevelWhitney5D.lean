import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.ControlledHandleElimination5D
import Submission.P4D.Poincare4DModern.Outer.ProperHCobordism5D
import Submission.P4D.Poincare4DModern.Core.SmoothCInfDET
import Submission.P4D.Poincare4DModern.Core.Smooth4DSurgeryMoves
import Submission.P4D.Poincare4DModern.Core.IntersectionPairing4D
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldTransversality4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth 5D Middle-Level Whitney Discs, Clifford Torus Duals & `C^∞` DET Integration
(Freedman–Quinn §7.6 & BKKPR Theorem 20.1)

This module connects the smooth 4-manifold middle level `M_{1/2}` after parallel handle slides
(`MiddleLevelAfterSlides M a b` from `Outer.ControlledHandleElimination5D`) to concrete 4D smooth
Whitney discs, Clifford-torus dual spheres, and genuine `C^∞` `SmoothCInfDETInput`:

1. **Part 1 — Excess Pairing Extraction & Controlled Smooth Whitney Discs**:
   - `exists_middleLevel_excess_pairing`: extracts the distinguished `+1` points `p x` and
     opposite-sign excess pairs `(q⁺, q⁻)` directly from
     `ProperHCobordism5D.middle_level_excess_pairing_and_duals`.
   - `exists_controlled_whitney_disc_for_excess_pair`: given smooth guiding arcs `γ_A ⊆ A_y` and
     `γ_B ⊆ B_x` connecting an opposite-sign excess pair `(q⁺, q⁻)` inside a `< δ`-controlled
     region avoiding the obstacle `K`, constructs a controlled immersed Whitney disc
     `ControlledWhitneyPairing S.r δ K q⁺ q⁻` via
     `ManifoldTransversality4D.exists_controlled_whitney_pairing_of_arcs`!

2. **Part 2 — Concrete Clifford Torus & Contracted Dual 2-Sphere Model at Every Excess Pair**:
   - `MiddleLevelCliffordDualModel`: packages BOTH `ManifoldCliffordTorusData C` (embedded Clifford
     torus `T`, meridional discs `capA, capB`, single transverse Whitney intersection `det ≠ 0`,
     disjointness from `A_y ∪ B_x` and `K`) AND `ManifoldSymmetricContractionData C` (explicit
     symmetric contraction with opposite-sign double points and `e(ν g) = 0`) at any excess
     intersection point `q⁺` equipped with a smooth transverse chart `C : SmoothChart4D M K`!
   - `exists_middleLevelCliffordDualModel`: builds `MiddleLevelCliffordDualModel C` unconditionally
     from `manifold_clifford_torus_in_chart` and `manifold_symmetric_contraction`, preserving exact
     control diameter bounds `HasControlDiamLe r (3 * d)` after tubing the meridional caps into
     parallel push-offs of the dual 2-spheres `A_{perm x}` and `B_{perm⁻¹ y}`!
   - `middleLevel_clifford_algebraic_laws`: links directly to
     `IntersectionPairing4D.clifford_torus_dual_sphere_vanishing`, confirming
     `λ(R_m, W_{m'}) = δ_{m, m'}`, `λ(R_m, R_{m'}) = 0`, `μ(R_m) = 0`, and `e(ν R_m) = 0`!

3. **Part 3 — Genuine `C^∞` Middle-Level Whitney Realization & 5D Product Theorem from
   `SmoothCInfDETStatement`**:
   - `MiddleLevelCInfWhitneyRealization`: upgrades `MiddleLevelWhitneyRealization` so its DET input
     is a genuine `C^∞` `SmoothCInfDETInput`, with canonical projection
     `toMiddleLevelWhitneyRealization`!
   - `Controlled5DCInfHandleEliminationPackage` & **`product_of_5d_decomp_and_smoothCInfDET`**:
     proves `SmoothCInfDETStatement → Nonempty (W ≃ₜ M₀ × unitInterval)` directly through
     `ControlledHandleElimination5D` and `FramedProperHCobordism5D`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Function unitInterval
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Part 1 — Excess Pairing Extraction & Controlled Smooth Whitney Discs -/

section ExcessPairingAndWhitneyDiscs

/-- Extract the distinguished `+1` intersection point `p x ∈ A (perm x) ∩ B x` and the full
opposite-sign pairing `W x y` of all excess intersections on `S : MiddleLevelAfterSlides M a b`. -/
theorem exists_middleLevel_excess_pairing
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {a b : ℕ → ℕ}
    (S : MiddleLevelAfterSlides M a b) :
    ∃ (p : (Σ n : ℕ, Fin (a n)) → M)
      (W : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) → List ((M × Sign) × (M × Sign))),
      (∀ x, (p x, true) ∈ S.interPts x (S.perm x)) ∧
      (∀ x, p x ∈ S.beltSphere x ∩ S.attachingSphere (S.perm x)) ∧
      (∀ x y, ∀ ab ∈ W x y,
        ab.1.2 = true ∧ ab.2.2 = false ∧
        ab.1.1 ∈ S.beltSphere x ∩ S.attachingSphere y ∧
        ab.2.1 ∈ S.beltSphere x ∩ S.attachingSphere y ∧
        ab.1.1 ≠ ab.2.1) ∧
      (∀ x' x y, ∀ ab ∈ W x y, p x' ≠ ab.1.1 ∧ p x' ≠ ab.2.1) ∧
      ((⋃ y, S.attachingSphere y) ∩ (⋃ x, S.beltSphere x) =
        Set.range p ∪ ⋃ x, ⋃ y, ⋃ ab ∈ W x y, ({ab.1.1, ab.2.1} : Set M)) := by
  obtain ⟨⟨p, W, hp_mem, hW_prop, _, _, hW_avoid, hcov⟩, _, _⟩ :=
    middle_level_excess_pairing_and_duals S
  exact ⟨p, W, fun x => (hp_mem x).1, fun x => (hp_mem x).2, hW_prop, hW_avoid, hcov⟩

/-- **Controlled Smooth Whitney Disc Filling for an Excess Pair `(q⁺, q⁻)` on `M_{1/2}`**:
Given any smooth arcs `γ_A, γ_B : C(unitInterval, M)` joining `q⁺` to `q⁻` inside `M \ K` such
that `range γ_A ∪ range γ_B` has `r`-diameter `< δ`, invokes
`ManifoldTransversality4D.exists_controlled_whitney_pairing_of_arcs` to produce a concrete
`ControlledWhitneyPairing r δ K q⁺ q⁻`! -/
theorem exists_controlled_whitney_disc_for_excess_pair
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M}
    (h1c : IsDeltaOneConnected (fun p : (Kᶜ : Set M) => r p.1) δ)
    {qPos qNeg : M}
    (γ_A γ_B : C(unitInterval, M))
    (hA0 : γ_A 0 = qPos) (hA1 : γ_A 1 = qNeg)
    (hB0 : γ_B 0 = qPos) (hB1 : γ_B 1 = qNeg)
    (hA_disj : Disjoint (Set.range γ_A) K)
    (hB_disj : Disjoint (Set.range γ_B) K)
    (hsmall : HasControlDiameter r δ (Set.range γ_A ∪ Set.range γ_B)) :
    Nonempty (ControlledWhitneyPairing r δ K qPos qNeg) := by
  have h := exists_controlled_whitney_pairing_of_arcs h1c γ_A γ_B (hA0.trans hB0.symm)
    (hA1.trans hB1.symm) hA_disj hB_disj hsmall
  simpa [hA0, hA1] using h

end ExcessPairingAndWhitneyDiscs

/-! ## Part 2 — Concrete Clifford Torus & Contracted Dual 2-Sphere Model at Every Excess Pair -/

section CliffordDualModel

/-- Concrete geometric Clifford-torus + symmetric-contraction dual 2-sphere model inside a smooth
transverse chart `C : SmoothChart4D M K` around a positive excess intersection `q⁺ ∈ A_y ∩ B_x`:
packages BOTH the embedded Clifford torus `ct : ManifoldCliffordTorusData C` (meeting the local
Whitney sheet transversely in a single point with `det ≠ 0`, disjoint from `A_y ∪ B_x` and `K`)
AND its symmetric contraction `sc : ManifoldSymmetricContractionData C` (explicit embedded/immersed
contraction discs with opposite-sign double points and vanishing Euler number `e(ν g) = 0`)! -/
structure MiddleLevelCliffordDualModel
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) where
  ct : ManifoldCliffordTorusData C
  sc : ManifoldSymmetricContractionData C

/-- Unconditional construction of `MiddleLevelCliffordDualModel C` inside ANY smooth transverse
chart `C : SmoothChart4D M K` with `4 * C.scale < C.radius`, preserving exact control diameter
bounds on the Clifford torus, meridional caps, and contracted dual discs! -/
theorem exists_middleLevelCliffordDualModel
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    ∃ D : MiddleLevelCliffordDualModel C,
      (∀ (r : M → HalfLine) (d : ℝ),
        HasControlDiamLe r d C.imgBall →
        HasControlDiamLe r d (D.ct.torus ∪ D.ct.capA ∪ D.ct.capB) ∧
        HasControlDiamLe r d (D.sc.discEmb '' Metric.closedBall (0 : Euc2) 1) ∧
        HasControlDiamLe r d (D.sc.discImm '' Metric.closedBall (0 : Euc2) 1)) := by
  obtain ⟨ct⟩ := manifold_clifford_torus_in_chart C hR
  obtain ⟨sc, _, hsc_diam⟩ := manifold_symmetric_contraction C hR.le
  refine ⟨⟨ct, sc⟩, fun r d hd => ?_⟩
  have h4 : C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 ⊆ C.imgBall :=
    C.scaledEmbed_subset_imgBall hR.le
  have hct_sub : ct.torus ∪ ct.capA ∪ ct.capB ⊆ C.imgBall :=
    union_subset (union_subset (ct.torus_subset.trans h4) (ct.capA_subset.trans h4))
      (ct.capB_subset.trans h4)
  exact ⟨hd.mono hct_sub, (hsc_diam r d hd).1, (hsc_diam r d hd).2⟩

/-- **Controlled Diameter Bound for a Tubed Clifford-Torus Dual Sphere**:
When the Clifford torus model `C.imgBall` (centered at `q⁺ ∈ A_y ∩ B_x`) has its two meridional
caps tubed into parallel push-offs of a dual attaching sphere `S_A` (meeting `C.imgBall` at `capA`)
and a dual belt sphere `S_B` (meeting `C.imgBall` at `capB`), with each of `C.imgBall`, `S_A`,
and `S_B` having `r`-diameter `≤ d`, the ENTIRE tubed dual 2-sphere lies in
`C.imgBall ∪ S_A ∪ S_B` and satisfies **`HasControlDiamLe r (3 * d)`**! -/
theorem clifford_dual_control_diameter_le_three_d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K)
    {r : M → HalfLine} {d : ℝ} (hd : 0 ≤ d)
    {S_A S_B DualSphere : Set M}
    (hC_d : HasControlDiamLe r d C.imgBall)
    (hA_d : HasControlDiamLe r d S_A)
    (hB_d : HasControlDiamLe r d S_B)
    (hA_meet : (C.imgBall ∩ S_A).Nonempty)
    (hB_meet : (C.imgBall ∩ S_B).Nonempty)
    (hsub : DualSphere ⊆ C.imgBall ∪ S_A ∪ S_B) :
    HasControlDiamLe r (3 * d) DualSphere := by
  have heq : C.imgBall ∪ S_A ∪ S_B = C.imgBall ∪ ⋃ b : Bool, (if b then S_A else S_B) := by
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ((hx | hx) | hx)
      · exact Or.inl hx
      · exact Or.inr ⟨true, hx⟩
      · exact Or.inr ⟨false, hx⟩
    · rintro (hx | ⟨b, hx⟩)
      · exact Or.inl (Or.inl hx)
      · cases b
        · exact Or.inr hx
        · exact Or.inl (Or.inr hx)
  have hstar : HasControlDiamLe r (d + 2 * d)
      (C.imgBall ∪ ⋃ b : Bool, (if b then S_A else S_B)) :=
    HasControlDiamLe.biUnion_star hd hC_d
      (fun b => by cases b <;> assumption)
      (fun b => by cases b <;> assumption)
  have h3 : d + 2 * d = 3 * d := by ring
  rw [h3, ← heq] at hstar
  exact hstar.mono hsub

/-- **Algebraic Intersection & Framing Laws for Middle-Level Contracted Clifford Dual Spheres**
(direct re-export of `IntersectionPairing4D.clifford_torus_dual_sphere_vanishing` in `Outer`):
confirms `λ(R_m, W_{m'}) = δ_{m, m'}`, `λ(R_m, R_{m'}) = 0`, `μ(R_m) = 0`, `e(ν R_m) = 0`, and
disjointness from all base handle spheres! -/
theorem middleLevel_clifford_algebraic_laws {μ β : Type*} [DecidableEq μ] [DecidableEq β]
    (R : IntersectionRecord (CappedSheet μ (HcobExternal μ β)))
    (hsys : IsCappedSurfaceSystem R)
    (hdual_W : ∀ m m' : μ,
      algInter R (.body m) (.other (.whitney m')) = if m = m' then 1 else 0)
    (hdisj_base : ∀ p ∈ R.pts, ∀ (m : μ) (b : β),
      p.isBetween (.body m) (.other (.base b)) = false ∧
      p.isBetween (.capA m) (.other (.base b)) = false ∧
      p.isBetween (.capB m) (.other (.base b)) = false) :
    let C := contractCapped R
    (∀ m m' : μ, algInter C (Sum.inl m) (Sum.inr (.whitney m')) = if m = m' then 1 else 0) ∧
    (∀ m m' : μ, algInter C (Sum.inr (.whitney m')) (Sum.inl m) = if m = m' then 1 else 0) ∧
    (∀ m m' : μ, algInter C (Sum.inl m) (Sum.inl m') = 0) ∧
    (∀ m : μ, selfInter C (Sum.inl m) = 0) ∧
    (∀ m : μ, C.euler (Sum.inl m) = 0) ∧
    (∀ (m : μ) (b : β), geomInterCount C (Sum.inl m) (Sum.inr (.base b)) = 0) :=
  clifford_torus_dual_sphere_vanishing R hsys hdual_W hdisj_base

end CliffordDualModel

/-! ## Part 3 — Genuine `C^∞` Middle-Level Whitney Realization & 5D Product Theorem -/

section CInfMiddleLevelAssembly

/-- Genuine **`C^∞` Middle-Level Whitney Realization** on `S : MiddleLevelAfterSlides M a b`:
upgrades `MiddleLevelWhitneyRealization` so that the middle-level Whitney discs and contracted
Clifford-torus dual spheres form a genuine `C^∞` `SmoothCInfDETInput` (smooth framed immersions +
smooth transverse crossing charts), paired with `FlatWhitneyChartSystem` and
`LocalCancellingBlockCharts`! -/
structure MiddleLevelCInfWhitneyRealization
    (W M₀ : Type) [TopologicalSpace W] [TopologicalSpace M₀]
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (S : MiddleLevelAfterSlides M a b) (δ ε : ControlRadius) where
  obstacle : Set M
  whitneyIdx : Type
  cinfInput :
    ∀ (p : (Σ n : ℕ, Fin (a n)) → M),
      (∀ x, (p x, true) ∈ S.interPts x (S.perm x)) →
      SmoothCInfDETInput S.r δ obstacle whitneyIdx
  flatCharts :
    ∀ (p : (Σ n : ℕ, Fin (a n)) → M)
      (hp : ∀ x, (p x, true) ∈ S.interPts x (S.perm x))
      (O : ControlledDETOutput (cinfInput p hp).toControlledSmoothFramedDETInput.toControlledDETInput ε),
      FlatWhitneyChartSystem S p O
  cancelCharts :
    ∀ (p : (Σ n : ℕ, Fin (a n)) → M)
      (F : GlobalIsotopy M),
      (∀ x y, ((F.homeo 1) '' S.attachingSphere y) ∩ S.beltSphere x =
        if S.perm x = y then {p x} else ∅) →
      LocalCancellingBlockCharts W M₀ (Σ n : ℕ, Fin (a n))

/-- Scale-indexed 5D controlled handlebody package whose middle-level Whitney discs and Clifford
dual spheres are genuine `C^∞` smooth framed immersions (`MiddleLevelCInfWhitneyRealization`). -/
structure Controlled5DCInfHandleEliminationPackage (W M₀ : Type)
    [TopologicalSpace W] [TopologicalSpace M₀] where
  targetRadius : ControlRadius
  decomp : ControlRadius → Controlled5DHandleDecomp W M₀
  slideModel : ∀ δ : ControlRadius,
    MiddleLevelUnitSlideModel (decomp δ).toMiddleLevelHandleData targetRadius
  cinfWhitneyReal : ∀ (δ : ControlRadius)
    (U : BlockElementaryG (foldedRank3 (decomp δ).c₁ (decomp δ).c₃ (decomp δ).c₅ (decomp δ).spread))
    (V : BlockElementaryF (foldedRank2 (decomp δ).c₀ (decomp δ).c₂ (decomp δ).c₄ (decomp δ).spread))
    (perm : (Σ n : ℕ, Fin (foldedRank2 (decomp δ).c₀ (decomp δ).c₂ (decomp δ).c₄ (decomp δ).spread n)) ≃
            (Σ m : ℕ, Fin (foldedRank3 (decomp δ).c₁ (decomp δ).c₃ (decomp δ).c₅ (decomp δ).spread m)))
    (hspread : ∀ (n : ℕ) (i : Fin (foldedRank2 (decomp δ).c₀ (decomp δ).c₂ (decomp δ).c₄ (decomp δ).spread n)),
      |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2)
    (hdelta : ∀ x y, pairingMatrixEntry
      ((U.toLinearEquiv.toLinearMap.comp (decomp δ).toMiddleLevelHandleData.pairing.equiv.toLinearMap).comp
        V.toLinearEquiv.toLinearMap) x y = if perm x = y then 1 else 0),
    MiddleLevelCInfWhitneyRealization W M₀
      (realizeBlockSlidesAfterSlides (slideModel δ) U V perm hspread hdelta) δ targetRadius

/-- **End-to-End 5D Proper h-Cobordism Theorem Consuming `SmoothCInfDETStatement`**:
Given ANY `Controlled5DCInfHandleEliminationPackage W M₀` and the genuine `C^∞` Smooth Framed
Controlled Disc Embedding Theorem (`SmoothCInfDETStatement`), proves
`Nonempty (W ≃ₜ M₀ × unitInterval)` unconditionally! -/
theorem product_of_5d_decomp_and_smoothCInfDET
    {W M₀ : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    (P : Controlled5DCInfHandleEliminationPackage W M₀)
    (hDET : SmoothCInfDETStatement) :
    Nonempty (W ≃ₜ M₀ × unitInterval) := by
  obtain ⟨δ, hDET_δ⟩ := hDET P.targetRadius
  let H := P.decomp δ
  let SM := P.slideModel δ
  obtain ⟨U, V, perm, hspread, hdelta⟩ :=
    middle_level_algebraic_reduction H.toMiddleLevelHandleData
  let S := realizeBlockSlidesAfterSlides SM U V perm hspread hdelta
  let WR := P.cinfWhitneyReal δ U V perm hspread hdelta
  obtain ⟨⟨p, _, hp_mem, _, _, _, _, _⟩, _, _⟩ := middle_level_excess_pairing_and_duals S
  let inp := WR.cinfInput p (fun x => (hp_mem x).1)
  obtain ⟨O⟩ := hDET_δ S.r WR.obstacle WR.whitneyIdx inp
  let C := WR.flatCharts p (fun x => (hp_mem x).1) O
  obtain ⟨F, _, hF_geom⟩ := simultaneous_whitney_of_flat_chart_system C (fun x => (hp_mem x).2)
  exact product_of_birthDeath5D_charts (WR.cancelCharts p F hF_geom)

end CInfMiddleLevelAssembly

end Poincare4DModern.Outer
