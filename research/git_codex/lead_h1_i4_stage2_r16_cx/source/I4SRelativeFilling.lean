import I4SDiskClass
import I4CH2ToFrontierH1

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C
open Poincare4D.CircleHomologyWinding.HurewiczCompat
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def sideInMinus (n : ℕ) (X : Set (W U)) : C(tailMinusSide n X,minusBoundary n X) :=
  ⟨fun w => ⟨w.val,Or.inr ⟨w.val.property,w.property⟩⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- A side homology class that vanishes in the tail also vanishes in the
full minus boundary. This follows from the earlier zero relative map. -/
theorem side_h1_kernel_vanishes_in_minus (R : OriginalRealization U) (n : ℕ)
    {X : Set (W U)} (N : NeatFrontier U X) (hK : IsCompact (compactCompl X))
    (a : integralSingularHomology 1 (tailMinusSide n X))
    (ha : integralSingularHomologyMap 1 (singularSubspaceInclusion (tailMinusSide n X)) a = 0) :
    integralSingularHomologyMap 1 (sideInMinus n X) a = 0 := by
  obtain ⟨u,hu⟩ := (integralRelative_exact_subspace 1 (tailMinusSide n X) a).mp ha
  let H : MapsTo (ContinuousMap.id X) (tailMinusSide n X) (minusBoundary n X) :=
    fun w hw => Or.inr ⟨w.property,hw⟩
  have hNat := LinearMap.congr_fun (integralRelativeConnecting_natural 1 (ContinuousMap.id X) H) u
  simp only [LinearMap.comp_apply] at hNat
  change integralSingularHomologyMap 1 (sideInMinus n X)
    (integralRelativeConnecting 1 (tailMinusSide n X) u) =
      integralRelativeConnecting 1 (minusBoundary n X)
        (integralRelativeHomologyMap 2 (ContinuousMap.id X) H u) at hNat
  have hZero : integralRelativeHomologyMap 2 (ContinuousMap.id X) H = 0 :=
    h2_side_to_minusBoundary_eq_zero R n N hK
  rw [hu,hZero,LinearMap.zero_apply,map_zero] at hNat
  exact hNat

/-- A representative of the connecting class by a loop in the full minus
boundary can be corrected by a side loop, to be null in the tail. This is a
global existence theorem and allows a physical-side portion of the loop. -/
theorem minusBoundary_class_has_relative_null_loop (R : OriginalRealization U) (n : ℕ)
    {X : Set (W U)} (N : NeatFrontier U X) (hK : IsCompact (compactCompl X))
    [PathConnectedSpace (minusBoundary n X)] (hInv : InvUpTo 3 n X)
    (p : tailMinusSide n X) (a : integralRelativeHomology 2 (minusBoundary n X)) :
    ∃ γ : Path (sideInMinus n X p) (sideInMinus n X p),
      integralLoopHomologyClass γ = integralRelativeConnecting 1 (minusBoundary n X) a ∧
      (γ.map (singularSubspaceInclusion (minusBoundary n X)).continuous).Homotopic
        (Path.refl p.val) := by
  let A := minusBoundary n X
  let S := tailMinusSide n X
  let x := sideInMinus n X p
  let i : C(A,X) := singularSubspaceInclusion A
  let j : C(S,X) := singularSubspaceInclusion S
  let z := integralRelativeConnecting 1 A a
  obtain ⟨g,hg⟩ := hurewiczOne_surjective x (Multiplicative.ofAdd z)
  obtain ⟨γ,hγ⟩ := Quotient.exists_rep g.toPath
  have hγclass : integralLoopHomologyClass γ = z := by
    have he : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) :=
      congrArg FundamentalGroup.fromPath hγ.symm
    have hh := congrArg Multiplicative.toAdd hg
    rwa [he,hurewiczOne_apply] at hh
  let s := minusSide n
  let t : (X ∩ sideSet U s : Set (W U)) := ⟨p.val.val,p.val.property,p.property⟩
  have hRel : RelativePi1Zero (X ∩ sideSet U s) X inter_subset_left := by
    have h := hInv.2.2.1 le_rfl
    cases s
    · exact h.1
    · exact h.2
  let γX : Path p.val p.val := γ.map i.continuous
  obtain ⟨δ,hδ⟩ := hRel t t γX
  let k : C((X ∩ sideSet U s : Set (W U)),S) :=
    ⟨fun w => ⟨⟨w.val,w.property.1⟩,w.property.2⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let τ : Path p p := δ.map k.continuous
  have hτX : γX.Homotopic (τ.map j.continuous) := hδ
  have hAbs : integralSingularHomologyMap 1 i z = 0 :=
    (integralRelative_exact_subspace 1 A z).mpr ⟨a,rfl⟩
  have hτ : integralSingularHomologyMap 1 j (integralLoopHomologyClass τ) = 0 := by
    rw [integralLoopHomologyClass_map, ← integralLoopHomologyClass_eq_of_homotopic hτX]
    change integralLoopHomologyClass (γ.map i.continuous) = 0
    rw [← integralLoopHomologyClass_map, hγclass]
    exact hAbs
  let τA := τ.map (sideInMinus n X).continuous
  have hτA : integralLoopHomologyClass τA = 0 := by
    change integralLoopHomologyClass (τ.map (sideInMinus n X).continuous) = 0
    rw [← integralLoopHomologyClass_map]
    exact side_h1_kernel_vanishes_in_minus R n N hK _ hτ
  have hτrev : integralLoopHomologyClass τA.symm = 0 := by
    have h0 := integralLoopHomologyClass_eq_of_homotopic (Path.Homotopic.trans_symm τA)
    rw [integralLoopHomologyClass_trans,hτA,zero_add,integralLoopHomologyClass_refl] at h0
    exact h0
  refine ⟨γ.trans τA.symm, ?_, ?_⟩
  · rw [integralLoopHomologyClass_trans,hγclass,hτrev,add_zero]
  · change ((γ.trans τA.symm).map i.continuous).Homotopic (Path.refl p.val)
    rw [Path.map_trans]
    exact (hτX.hcomp (Path.Homotopic.refl (τ.map j.continuous).symm)).trans
      (Path.Homotopic.trans_symm (τ.map j.continuous))

end Poincare4D.H1.Handle.I4S
