import I4CStatementsR23
import I4CDiskH1
import I4CClopenH1
import Poincare4D.HurewiczNaturality

/-!
# Low-degree homology tools for Hurewicz-free Stage 2 (`I4CH0Injective`)

Proves UNCONDITIONALLY (zero open hypotheses, zero degree-2 Hurewicz):
1. `h2_side_to_minusBoundary_eq_zero`: `H₂(Y, Y ∩ V_s; ℤ) → H₂(Y, ∂⁻_n Y; ℤ)` is identically `0`.
2. `h0_injective_of_ccMap_injective`: if `A, B` are locally path-connected, `Finite (ConnectedComponents A)`,
   and `ccMap f` is injective, then `H₀(f) : H₀(A; ℤ) →ₗ[ℤ] H₀(B; ℤ)` is injective!
3. `h1_side_tail_subsingleton`: `InvUpTo 3 n Y` + `PathConnectedSpace Y` ⇒ `H₁(Y, Y ∩ V_s; ℤ) = 0`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap CategoryTheory
open scoped Manifold ContDiff unitInterval Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open Poincare4D.CircleHomologyWinding.HurewiczCompat

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Side subset inside `Y`: `{y : Y | y.val ∈ sideSet U (minusSide n)}`. -/
def tailMinusSide (n : ℕ) (Y : Set (W U)) : Set Y := {y : Y | y.val ∈ sideSet U (minusSide n)}

/-- Corner subset inside `frontier Y`: `{x : frontier Y | x.val ∈ sideSet U s}`. -/
def frontierSideSub (s : Side) (Y : Set (W U)) : Set (frontier Y) := {x : frontier Y | x.val ∈ sideSet U s}

/-- `H₂(Y, Y ∩ V_s; ℤ) → H₂(Y, ∂⁻_n Y; ℤ)` vanishes identically (factors through `H₂(W U, V_s) = 0`). -/
theorem h2_side_to_minusBoundary_eq_zero (R : OriginalRealization U) (n : ℕ)
    {Y : Set (W U)} (NY : NeatFrontier U Y) (hK : IsCompact (compactCompl Y)) :
    integralRelativeHomologyMap 2 (ContinuousMap.id Y)
      (show tailMinusSide n Y ⊆ minusBoundary n Y from fun y hy => Or.inr ⟨y.property, hy⟩) = 0 := by
  let s := minusSide n
  let incY : C(Y, W U) := singularSubspaceInclusion Y
  have hm1 : MapsTo incY (tailMinusSide n Y) (sideSet U s) := fun _ hy => hy
  have hm2 : MapsTo (ContinuousMap.id (W U)) (sideSet U s) (complMinus n Y) := fun _ hy => Or.inr hy
  have hsub : Subsingleton (integralRelativeHomology 2 (sideSet U s)) :=
    integralRelativeHomology_subsingleton_of_homotopyEquiv (sideSet U s) (sideSet_homotopyEquiv R s) 2
  have hbij := i4CollarExcisionTail_holds n 2 Y NY hK
  have hsub_tb : MapsTo (ContinuousMap.id Y) (tailMinusSide n Y) (minusBoundary n Y) := fun y hy => Or.inr ⟨y.property, hy⟩
  ext a; apply hbij.1; rw [LinearMap.zero_apply, map_zero]
  have hcomm : (integralRelativeHomologyMap 2 incY (mapsTo_minusBoundary_complMinus n Y)).comp
      (integralRelativeHomologyMap 2 (ContinuousMap.id Y) hsub_tb) =
      (integralRelativeHomologyMap 2 (ContinuousMap.id (W U)) hm2).comp
      (integralRelativeHomologyMap 2 incY hm1) := by
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]; rfl
  change ((integralRelativeHomologyMap 2 incY (mapsTo_minusBoundary_complMinus n Y)).comp
    (integralRelativeHomologyMap 2 (ContinuousMap.id Y) hsub_tb)) a = 0
  rw [hcomm]; change integralRelativeHomologyMap 2 (ContinuousMap.id (W U)) hm2 (integralRelativeHomologyMap 2 incY hm1 a) = 0
  rw [hsub.allEq (integralRelativeHomologyMap 2 incY hm1 a) 0, map_zero]

private lemma h0_subsingleton_of_isEmpty {A : Type} [TopologicalSpace A] [IsEmpty A] :
    Subsingleton (integralSingularHomology 0 A) := by
  have hze : IsEmpty (ZerothHomotopy A) := ⟨fun q => Quotient.inductionOn q isEmptyElim⟩
  let e1 := TopCat.singularHomology₀Iso (TopCat.of A) integralSingularCoefficients.{0}
  let e2 := ModuleCat.coprodIsoDirectSum (fun _ : ZerothHomotopy A => integralSingularCoefficients.{0})
  let e : integralSingularHomology 0 A ≃ₗ[ℤ] DirectSum (ZerothHomotopy A) (fun _ => ULift.{0} ℤ) :=
    (e1 ≪≫ e2).toLinearEquiv
  have : Subsingleton (DirectSum (ZerothHomotopy A) (fun _ => ULift.{0} ℤ)) :=
    ⟨fun x y => DirectSum.ext fun i => isEmptyElim i⟩
  exact e.injective.subsingleton

private lemma clopen_absToRel_h0_bijective {A : Type} [TopologicalSpace A] {C : Set A} (hC : IsClopen C) :
    Bijective ((integralAbsoluteToRelative 0 (Cᶜ : Set A)).comp
      (integralSingularHomologyMap 0 (singularSubspaceInclusion C))) := by
  have hexc : Bijective (integralRelativeHomologyMap 0 (singularSubspaceInclusion C)
      (subspaceIntersection_mapsTo (Cᶜ : Set A) C)) := by
    let E := integralRelativeOpenExcisionIso 0 (Cᶜ : Set A) C hC.isClosed.isOpen_compl hC.isOpen (compl_union_self C)
    exact ⟨(ModuleCat.mono_iff_injective E.hom).mp inferInstance, (ModuleCat.epi_iff_surjective E.hom).mp inferInstance⟩
  have hinter : subspaceIntersection (Cᶜ : Set A) C = (∅ : Set C) := by
    ext x; exact ⟨fun hx => hx x.property, False.elim⟩
  have hempty : Bijective (integralAbsoluteToRelative 0 (subspaceIntersection (Cᶜ : Set A) C)) := by
    rw [hinter]; exact (integralAbsoluteToRelativeEmptyEquiv 0 C).bijective
  have hnat := integralAbsoluteToRelative_natural 0 (singularSubspaceInclusion C)
    (subspaceIntersection_mapsTo (Cᶜ : Set A) C)
  rw [hnat]; exact hexc.comp hempty

/-- If `A, B` are locally path-connected, `Finite (ConnectedComponents A)`, and `ccMap f` is injective,
then `integralSingularHomologyMap 0 f : H₀(A; ℤ) →ₗ[ℤ] H₀(B; ℤ)` is INJECTIVE! -/
theorem h0_injective_of_ccMap_injective :
    ∀ (k : ℕ) {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
      [LocallyPathConnectedSpace A] [LocallyPathConnectedSpace B]
      [Finite (ConnectedComponents A)],
      Nat.card (ConnectedComponents A) ≤ k →
      ∀ (f : C(A, B)), Injective (ccMap f) → Injective (integralSingularHomologyMap 0 f) := by
  intro k
  induction k with
  | zero =>
    intro A B _ _ _ _ hfin hle f _
    have h0 : Nat.card (ConnectedComponents A) = 0 := Nat.eq_zero_of_le_zero hle
    have : IsEmpty (ConnectedComponents A) := by
      rw [Nat.card_eq_zero] at h0; exact h0.resolve_right (not_infinite_iff_finite.mpr hfin)
    have : IsEmpty A := ⟨fun a => isEmptyElim (ConnectedComponents.mk a)⟩
    have hsub := h0_subsingleton_of_isEmpty (A := A)
    exact fun x y _ => hsub.allEq x y
  | succ k ih =>
    intro A B _ _ _ _ hfin hle f hinj
    by_cases hne : Nonempty A
    · obtain ⟨a₀⟩ := hne
      let C₁ : Set A := connectedComponent a₀
      let D₁ : Set B := connectedComponent (f a₀)
      have hC₁ : IsClopen C₁ := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
      have hD₁ : IsClopen D₁ := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
      have hCD (a : A) : a ∈ C₁ ↔ f a ∈ D₁ := by
        constructor
        · intro ha; exact f.continuous.mapsTo_connectedComponent a₀ ha
        · intro hfa
          have heq : ccMap f (ConnectedComponents.mk a) = ccMap f (ConnectedComponents.mk a₀) :=
            ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (show f a ∈ connectedComponent (f a₀) from hfa)).symm
          change a ∈ connectedComponent a₀
          rw [← ConnectedComponents.coe_eq_coe.mp (hinj heq)]; exact mem_connectedComponent
      let f₁ : C(C₁, D₁) := ⟨fun a => ⟨f a.val, (hCD a.val).mp a.property⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
      let f₂ : C((C₁ᶜ : Set A), (D₁ᶜ : Set B)) :=
        ⟨fun a => ⟨f a.val, fun hf => a.property ((hCD a.val).mpr hf)⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
      let : LocallyPathConnectedSpace C₁ := hC₁.isOpen.locallyPathConnectedSpace
      let : ConnectedSpace C₁ := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
      let : PathConnectedSpace C₁ := PathConnectedSpace.of_locallyPathConnectedSpace
      let : LocallyPathConnectedSpace D₁ := hD₁.isOpen.locallyPathConnectedSpace
      let : ConnectedSpace D₁ := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
      let : PathConnectedSpace D₁ := PathConnectedSpace.of_locallyPathConnectedSpace
      have hf₁_inj : Injective (integralSingularHomologyMap 0 f₁) := (integralSingularHomologyZeroMapEquiv f₁).injective
      let : LocallyPathConnectedSpace (C₁ᶜ : Set A) := hC₁.isClosed.isOpen_compl.locallyPathConnectedSpace
      let : LocallyPathConnectedSpace (D₁ᶜ : Set B) := hD₁.isClosed.isOpen_compl.locallyPathConnectedSpace
      have hinc2_inj : Injective (ccMap (singularSubspaceInclusion (C₁ᶜ : Set A))) := fun c1 c2 hc => by
        obtain ⟨x, rfl⟩ := cc_exists_mk c1; obtain ⟨y, rfl⟩ := cc_exists_mk c2
        have hcc := ConnectedComponents.coe_eq_coe.mp hc
        obtain ⟨p⟩ := (connectedComponent_eq_iff_joined x.val y.val).mp hcc
        have hp : ∀ t, p t ∈ C₁ᶜ := clopen_continuous_mem hC₁.compl p.continuous (by rw [p.source]; exact x.property)
        exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (pathComponent_subset_component x
          ⟨⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk hp⟩, Subtype.ext p.source, Subtype.ext p.target⟩⟩))
      have : Finite (ConnectedComponents (C₁ᶜ : Set A)) := Finite.of_injective _ hinc2_inj
      have hcard_lt : Nat.card (ConnectedComponents (C₁ᶜ : Set A)) < Nat.card (ConnectedComponents A) := by
        have : Fintype (ConnectedComponents A) := Fintype.ofFinite _
        have : Fintype (ConnectedComponents (C₁ᶜ : Set A)) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        refine lt_of_le_of_ne (Fintype.card_le_of_injective _ hinc2_inj) fun heq => ?_
        obtain ⟨c, hc⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinc2_inj, heq⟩).2 (ConnectedComponents.mk a₀)
        obtain ⟨x, rfl⟩ := cc_exists_mk c
        exact x.property (show x.val ∈ connectedComponent a₀ by rw [← ConnectedComponents.coe_eq_coe.mp hc]; exact mem_connectedComponent)
      have hf₂_cc_inj : Injective (ccMap f₂) := fun c1 c2 h => by
        apply hinc2_inj; apply hinj
        have hcomm : ccMap f ∘ ccMap (singularSubspaceInclusion (C₁ᶜ : Set A)) =
            ccMap (singularSubspaceInclusion (D₁ᶜ : Set B)) ∘ ccMap f₂ := by
          funext c; obtain ⟨x, rfl⟩ := cc_exists_mk c; rfl
        have := congrArg (ccMap (singularSubspaceInclusion (D₁ᶜ : Set B))) h
        simpa only [Function.comp_apply] using (congrFun hcomm c1).trans (this.trans (congrFun hcomm c2).symm)
      have hf₂_inj : Injective (integralSingularHomologyMap 0 f₂) := ih (by omega) f₂ hf₂_cc_inj
      refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
      have hmapC1c : MapsTo f (C₁ᶜ : Set A) (D₁ᶜ : Set B) := fun a ha hfa => ha ((hCD a).mpr hfa)
      have hC1_bij := clopen_absToRel_h0_bijective hC₁
      have hD1_bij := clopen_absToRel_h0_bijective hD₁
      obtain ⟨u, hu⟩ := hC1_bij.2 (integralAbsoluteToRelative 0 (C₁ᶜ : Set A) x)
      have hfu0 : integralSingularHomologyMap 0 f₁ u = 0 := by
        apply hD1_bij.1; rw [map_zero]
        have h1 : (integralAbsoluteToRelative 0 (D₁ᶜ : Set B)).comp (integralSingularHomologyMap 0 (singularSubspaceInclusion D₁))
            (integralSingularHomologyMap 0 f₁ u) =
            integralRelativeHomologyMap 0 f hmapC1c (integralAbsoluteToRelative 0 (C₁ᶜ : Set A) x) := by
          rw [← hu]; change _ = (integralRelativeHomologyMap 0 f hmapC1c).comp
            ((integralAbsoluteToRelative 0 (C₁ᶜ : Set A)).comp (integralSingularHomologyMap 0 (singularSubspaceInclusion C₁))) u
          rw [← LinearMap.comp_assoc, ← integralAbsoluteToRelative_natural 0 f hmapC1c, LinearMap.comp_assoc,
            ← integralSingularHomologyMap_comp]
          change integralAbsoluteToRelative 0 D₁ᶜ (((integralSingularHomologyMap 0 (singularSubspaceInclusion D₁)).comp
            (integralSingularHomologyMap 0 f₁)) u) = _
          rw [← integralSingularHomologyMap_comp]; rfl
        rw [h1, ← LinearMap.comp_apply, ← integralAbsoluteToRelative_natural 0 f hmapC1c, LinearMap.comp_apply, hx, map_zero]
      have hu0 : u = 0 := hf₁_inj (by rw [hfu0, map_zero])
      have habs0 : integralAbsoluteToRelative 0 (C₁ᶜ : Set A) x = 0 := by rw [← hu, hu0, map_zero]
      obtain ⟨y, hy⟩ := (integralRelative_exact_absolute 0 (C₁ᶜ : Set A) x).mp habs0
      have hD1c_bij := clopen_absToRel_h0_bijective hD₁.compl
      have hfy0 : integralSingularHomologyMap 0 f₂ y = 0 := by
        apply hD1c_bij.1; rw [map_zero]
        have hcomp : (singularSubspaceInclusion (D₁ᶜ : Set B)).comp f₂ = f.comp (singularSubspaceInclusion (C₁ᶜ : Set A)) := rfl
        have h2 : integralSingularHomologyMap 0 (singularSubspaceInclusion (D₁ᶜ : Set B)) (integralSingularHomologyMap 0 f₂ y) = 0 := by
          rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, hcomp, integralSingularHomologyMap_comp,
            LinearMap.comp_apply, hy, hx]
        change integralAbsoluteToRelative 0 ((D₁ᶜ : Set B)ᶜ) (integralSingularHomologyMap 0 (singularSubspaceInclusion (D₁ᶜ : Set B))
          (integralSingularHomologyMap 0 f₂ y)) = 0
        rw [h2, map_zero]
      have hy0 : y = 0 := hf₂_inj (by rw [hfy0, map_zero])
      rw [← hy, hy0, map_zero]
    · have : IsEmpty A := not_nonempty_iff.mp hne
      have hsub := h0_subsingleton_of_isEmpty (A := A)
      exact fun x y _ => hsub.allEq x y

/-- `InvUpTo 3 n Y` + `PathConnectedSpace Y` implies `H₁(Y, Y ∩ V_s; ℤ) = 0` (uses ONLY degree-1 Hurewicz!). -/
theorem h1_side_tail_subsingleton (n : ℕ) {Y : Set (W U)} [PathConnectedSpace Y]
    (hInv : InvUpTo 3 n Y) : Subsingleton (integralRelativeHomology 1 (tailMinusSide n Y)) := by
  let s := minusSide n
  have h2 : EndComponents (sideSet U s) Y := by
    cases s with | bottom => exact (hInv.2.1 (by decide)).1 | top => exact (hInv.2.1 (by decide)).2
  have h3 : RelativePi1Zero (Y ∩ sideSet U s) Y inter_subset_left := by
    cases s with | bottom => exact (hInv.2.2.1 (by decide)).1 | top => exact (hInv.2.2.1 (by decide)).2
  obtain ⟨y0⟩ := (inferInstance : Nonempty Y)
  obtain ⟨x0, -⟩ := h2.1 y0
  have : PathConnectedSpace (tailMinusSide n Y) :=
    ⟨⟨x0⟩, fun a b => h2.2 a b (PathConnectedSpace.joined a.val b.val)⟩
  let i : C(tailMinusSide n Y, Y) := singularSubspaceInclusion (tailMinusSide n Y)
  have h0_inj : Injective (integralSingularHomologyMap 0 i) := (integralSingularHomologyZeroMapEquiv i).injective
  have h1_surj : Surjective (integralSingularHomologyMap 1 i) := fun z => by
    obtain ⟨g, hg⟩ := hurewiczOne_surjective x0.val (Multiplicative.ofAdd z)
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep g.toPath
    have hz : z = integralLoopHomologyClass γ := by
      have h1 := congrArg Multiplicative.toAdd hg.symm
      rw [show g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) from
        congrArg FundamentalGroup.fromPath hγ.symm, hurewiczOne_apply] at h1
      exact h1
    let x0' : (Y ∩ sideSet U s : Set (W U)) := ⟨x0.val.val, x0.val.property, x0.property⟩
    obtain ⟨δ, hδ⟩ := h3 x0' x0' γ
    let eS : (Y ∩ sideSet U s : Set (W U)) ≃ₜ tailMinusSide n Y :=
      { toFun := fun w => ⟨⟨w.val, w.property.1⟩, w.property.2⟩
        invFun := fun w => ⟨w.val.val, w.val.property, w.property⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    let δ' : Path x0 x0 := δ.map eS.continuous
    refine ⟨integralLoopHomologyClass δ', ?_⟩
    rw [integralLoopHomologyClass_map i δ', hz]
    exact integralLoopHomologyClass_eq_of_homotopic hδ.symm
  refine ⟨fun a b => ?_⟩
  have hz (w : integralRelativeHomology 1 (tailMinusSide n Y)) : w = 0 := by
    have hδ : integralRelativeConnecting 0 (tailMinusSide n Y) w = 0 := by
      apply h0_inj; rw [map_zero]; exact (integralRelative_exact_subspace 0 _ _).mpr ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := (integralRelative_exact_relative 0 (tailMinusSide n Y) w).mp hδ
    obtain ⟨v, rfl⟩ := h1_surj u
    rw [← hu]; exact (integralRelative_exact_absolute 1 _ _).mpr ⟨v, rfl⟩
  exact (hz a).trans (hz b).symm

end Poincare4D.H1.Handle.I4C