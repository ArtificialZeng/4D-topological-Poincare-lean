import I4CStatements
import I4CTriple
import H1HandleReduceR21

/-!
# §10 H1 Improvement 4 — compiled reduction `i4GeometryWR21_of_leaves` (`I4CReduction`)

Proves:
- `i4FiniteGenH2_of_leaves` (I4a finite generation from collar excision, triple commensurability,
  and compact `H_1`/`H_0` finite generation)
- `inv4_of_batch_zero` (I4c `Inv4` from subtraction excision, vanishing trace `H_1`, and zero map)
- `i4GeometryWR21_of_leaves` (full T2 reduction of frozen `i4GeometryWR21 R` to the frozen leaves)
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- `minusBoundary n A` equals the exact set used in frozen `Inv4 n A`. -/
lemma minusBoundary_eq_inv4Set (n : ℕ) (A : Set (W U)) :
    minusBoundary n A =
      {x : A | x.val ∈ frontier A ∪
        (A ∩ (if n % 2 = 1 then range (top (U : Set P)) else range (bottom (U : Set P))))} := by
  unfold minusBoundary minusSide
  split_ifs <;> rfl

/-- `Inv4 n A` restated in terms of `minusBoundary n A`. -/
lemma inv4_iff_minusBoundary (n : ℕ) (A : Set (W U)) :
    Inv4 n A ↔ Subsingleton (integralRelativeHomology 2 (minusBoundary n A)) := by
  unfold Inv4
  rw [minusBoundary_eq_inv4Set]

/-- Compactness of `K_X = closure Xᶜ` whenever `X` contains `{R.inputs.level h ≤ R.function}`. -/
lemma isCompact_compactCompl_of_deep (R : OriginalRealization U) {h : ℕ} {X : Set (W U)}
    (hdeep : {x | R.inputs.level h ≤ R.function x} ⊆ X) :
    IsCompact (compactCompl X) := by
  have hsub : compactCompl X ⊆ (R.exhaustion h : Set (W U)) := by
    refine closure_minimal ?_ (R.exhaustion.isCompact h).isClosed
    intro x hx
    rw [R.exhaustion_eq h]
    change R.function x ≤ R.inputs.level h
    by_contra hle
    exact hx (hdeep (le_of_lt (not_le.mp hle)))
  exact (R.exhaustion.isCompact h).of_isClosed_subset isClosed_closure hsub

/-- Compactness of `frontier Y` when `Y \ band R m b = X \ band R m b` and `h ≤ b`. -/
lemma isCompact_frontier_of_outside_band (R : OriginalRealization U) {m h b : ℕ}
    (hb : h ≤ b) {X Y : Set (W U)}
    (hdeep : {x | R.inputs.level h ≤ R.function x} ⊆ X)
    (hout : Y \ band R m b = X \ band R m b) :
    IsCompact (frontier Y) := by
  have hdeepY : {x | R.inputs.level b ≤ R.function x} ⊆ Y := by
    intro x hx
    have hnb : x ∉ band R m b := fun hband => not_lt_of_ge hx hband.2
    have hmono : R.inputs.level h ≤ R.inputs.level b :=
      (strictMono_nat_of_lt_succ fun k => (R.inputs.lower k).trans (R.inputs.upper k)).monotone hb
    have hxX : x ∈ X \ band R m b := ⟨hdeep (hmono.trans hx), hnb⟩
    rw [← hout] at hxX
    exact hxX.1
  have hcY : IsCompact (compactCompl Y) := isCompact_compactCompl_of_deep R hdeepY
  exact hcY.of_isClosed_subset isClosed_frontier (by
    rw [frontier_eq_closure_inter_closure]
    exact inter_subset_right)

/-- Exact-sequence closure of `Module.Finite ℤ` with arbitrary `Module ℤ` instances. -/
private lemma module_finite_of_exact_mod {M N P : Type*}
    [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N] [AddCommGroup P] [Module ℤ P]
    (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P) (hex : Function.Exact f g)
    (hM : Module.Finite ℤ M) (hP : Module.Finite ℤ P) : Module.Finite ℤ N := by
  rw [Module.finite_def]
  apply Submodule.fg_of_fg_map_of_fg_inf_ker g
  · have : IsNoetherian ℤ P := isNoetherian_of_isNoetherianRing_of_finite ℤ P
    exact IsNoetherian.noetherian _
  · rw [top_inf_eq, LinearMap.exact_iff.mp hex, ← Submodule.map_top]
    exact (Module.finite_def.mp hM).map f

/-- Bijective-map transfer of `Module.Finite ℤ` with arbitrary `Module ℤ` instances. -/
private lemma module_finite_iff_of_bij_mod {M N : Type*}
    [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    (f : M →ₗ[ℤ] N) (hf : Function.Bijective f) :
    Module.Finite ℤ M ↔ Module.Finite ℤ N := by
  let e : M ≃ₗ[ℤ] N := LinearEquiv.ofBijective f hf
  exact ⟨fun _ => Module.Finite.equiv e, fun _ => Module.Finite.equiv e.symm⟩

/-- I4a assembly: finite generation of `H_2(X, ∂⁻_n X; ℤ)` from the five I4a leaves. -/
theorem i4FiniteGenH2_of_leaves (R : OriginalRealization U)
    (hCE1 : I4CollarExcisionTail U)
    (hCE2 : I4CollarExcisionCompact U)
    (hTR : I4TripleCommensurability R)
    (hH1 : I4CompactH1FG U)
    (hH0 : I4CompactSideH0FG U) :
    I4FiniteGenH2 R := by
  intro n X N hK
  have h1 : Module.Finite ℤ (integralSingularHomology 1 (compactCompl X)) := hH1 X N hK
  have h0 : Module.Finite ℤ (integralSingularHomology 0 (compactMinusSide n X)) := hH0 n X N hK
  have hrel1 : Module.Finite ℤ (integralRelativeHomology 1 (compactMinusSide n X)) :=
    module_finite_of_exact_mod
      (integralAbsoluteToRelative 1 (compactMinusSide n X))
      (integralRelativeConnecting 0 (compactMinusSide n X))
      (integralRelative_exact_relative 0 (compactMinusSide n X)) h1 h0
  have hcompl1 : Module.Finite ℤ (integralRelativeHomology 1 (complMinusSide n X)) :=
    (module_finite_iff_of_bij_mod _ (hCE2 n 1 X N hK)).mp hrel1
  obtain ⟨eTR⟩ := hTR n 1 X N hK
  have hamb2 : Module.Finite ℤ (integralRelativeHomology 2 (complMinus n X)) :=
    Module.Finite.equiv eTR.symm
  exact (module_finite_iff_of_bij_mod _ (hCE1 n 2 X N hK)).mpr hamb2

/-- I4c assembly: killing `H_2(X, ∂⁻_n X) → H_2(X, trace ∪ ∂⁻_n X)` plus vanishing trace `H_1`
and subtraction excision yields `Inv4 n Res.tail`. -/
theorem inv4_of_batch_zero {n : ℕ} {X Y : Set (W U)}
    (NX : NeatFrontier U X) (NY : NeatFrontier U Y) (hYX : Y ⊆ X)
    (hfrY : IsCompact (frontier Y))
    (hExc : I4SubtractionExcision U)
    (hTrH1 : Subsingleton (integralRelativeHomology 1 (traceMinusSub n X Y)))
    (hzero : integralRelativeHomologyMap 2 (ContinuousMap.id X)
      (subset_minusBoundary_traceMinus n hYX) = 0) :
    Inv4 n Y := by
  rw [inv4_iff_minusBoundary]
  have hsubEq : subOfSubset (minusBoundary n X) (traceMinus n X Y) = traceMinusSub n X Y := rfl
  have hsub1 : Subsingleton (integralRelativeHomology 1
      (subOfSubset (minusBoundary n X) (traceMinus n X Y))) := by
    rw [hsubEq]
    exact hTrH1
  have hsubTrace : Subsingleton (integralRelativeHomology 2 (traceMinus n X Y)) :=
    integralTriple_subsingleton_of_zero_and_subsingleton
      (minusBoundary n X) (traceMinus n X Y) (subset_minusBoundary_traceMinus n hYX) 1 hzero hsub1
  have hbij := hExc n 2 X Y NX NY hYX hfrY
  refine ⟨fun a b => hbij.1 (hsubTrace.allEq _ _)⟩

/-- Helper: `InvUpTo 4 n Y` from `InvUpTo 3 n Y` and `Inv4 n Y`. -/
lemma invUpTo_four_of_three_and_four {n : ℕ} {Y : Set (W U)}
    (h3 : InvUpTo 3 n Y) (h4 : Inv4 n Y) : InvUpTo 4 n Y := by
  refine ⟨fun _ => h3.1 (by omega), fun _ => h3.2.1 (by omega),
    fun _ => h3.2.2.1 (by omega), fun _ => h4, fun h5 => absurd h5 (by omega)⟩

/-- T2 COMPILED REDUCTION: frozen `i4GeometryWR21 R` follows from the frozen I4 leaves. -/
theorem i4GeometryWR21_of_leaves (R : OriginalRealization U)
    (hCE1 : I4CollarExcisionTail U)
    (hCE2 : I4CollarExcisionCompact U)
    (hTR : I4TripleCommensurability R)
    (hH1 : I4CompactH1FG U)
    (hH0 : I4CompactSideH0FG U)
    (hSubExc : I4SubtractionExcision U)
    (hTraceH1 : I4TraceH1Zero U)
    (hBatch : I4GeneratorBatch R)
    (hInv123 : I4PreservesInv123 R) :
    i4GeometryWR21 R := by
  have hFG : I4FiniteGenH2 R := i4FiniteGenH2_of_leaves R hCE1 hCE2 hTR hH1 hH0
  obtain ⟨d, hBatch⟩ := hBatch
  refine ⟨d, ?_⟩
  intro m n hn X N hX hInv3 hQ4 habove h hdeep
  have hK : IsCompact (compactCompl X) := isCompact_compactCompl_of_deep R hdeep
  obtain ⟨b, hb, j, S, hk, hdisj, O, hO, hSO, hOB, hResZero⟩ :=
    hBatch m n hn X N hX hInv3 hQ4 habove h hdeep (hFG n X N hK)
  refine ⟨b, hb, 1, ?_⟩
  refine ⟨.subtract, j, S, fun i => ⟨rfl, hk i⟩, hdisj, O, hO, hSO, hOB, ?_⟩
  intro Res
  have hInv3Y : InvUpTo 3 n Res.tail :=
    hInv123 m n b hn X N hX hInv3 j S hk hdisj O hO hOB Res
  have hout : Res.tail \ band R m b = X \ band R m b :=
    diff_eq_of_diff_eq Res.outside hOB
  have hfrY : IsCompact (frontier Res.tail) :=
    isCompact_frontier_of_outside_band R hb hdeep hout
  have hInv4Y : Inv4 n Res.tail :=
    inv4_of_batch_zero N Res.neat Res.nested hfrY hSubExc
      (hTraceH1 n X N j S hk hdisj O Res) (hResZero Res)
  exact invUpTo_four_of_three_and_four hInv3Y hInv4Y

end Poincare4D.H1.Handle.I4C
