import SignedWhitneyFillings
import PositiveEndpointEnumeration
import SimultaneousOriginalSheets

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped BigOperators

namespace Poincare4D.SignedWhitneyFillings
universe u
open CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle

/-- Final: DS204 produces the actual signed matching; the positive endpoint
enumeration feeds CLI4's genuine original-sheet simultaneous arc supplier.
The SAME network arcs are filled using actual canonical label equality. Thus
the whole family of original Circle boundary ranges is pairwise disjoint.
No disjointness is asserted for the interiors of the continuous disks. -/
theorem signedWhitneyFillingsFinalTarget_holds : signedWhitneyFillingsFinalTarget.{u} := by
  intro V _ _ f g hf hg hfinite W sign hsign hzero
  classical
  let _ : Fintype (ActualIntersection f g) := hfinite.fintype
  obtain ⟨σ,hi,hfixed,hlabel,hreverse⟩ :=
    GroupRingSignPairing.exists_label_preserving_opposite_pairing
      (actualIntersectionLabel W) sign hsign hzero
  have hrep := positive_representatives_unique σ hi sign hsign hreverse
  have hbij := positiveEndpoints_bijective σ hi sign hsign hreverse
  let _ : Fintype (PositiveIndex sign) := Fintype.ofFinite (PositiveIndex sign)
  let e : PositiveIndex sign ⊕ PositiveIndex sign → V :=
    fun z => (positiveEndpoints σ sign z).val
  have he : Injective e := Subtype.val_injective.comp hbij.injective
  have hcover : range e = range f ∩ range g := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact (positiveEndpoints σ sign i).property
    · intro hz
      obtain ⟨i,hi'⟩ := hbij.surjective ⟨z,hz⟩
      exact ⟨i,congrArg Subtype.val hi'⟩
  obtain ⟨A,hA,hdisjoint⟩ :=
    SimultaneousSphereArcs.original_sheets_of_endpoint_enumeration f g hf hg e he hcover
  have hdisk : ∀ p : PositiveIndex sign, ∃ D : C(ClosedDisk,V),
      IsClosedEmbedding (circleMap (A p)) ∧ ∀ z : Circle,
        D ⟨z.val,sphere_subset_closedBall z.property⟩ = circleMap (A p) z := by
    intro p
    exact fill_chosen_actual_arcs f g hf hg W p.val (σ p.val)
      (hlabel p.val).symm (A p) (hA p)
  choose D hD using hdisk
  have hfamily : SignedFamilyGeometry f g σ sign A D :=
    fun p => ⟨hA p,(hD p).1,(hD p).2⟩
  have hcircles : Pairwise (fun p q =>
      Disjoint (range (circleMap (A p))) (range (circleMap (A q)))) := by
    intro p q hpq
    rw [circleMap_range,circleMap_range]
    exact hdisjoint hpq
  exact ⟨σ,hi,hfixed,hlabel,hreverse,hrep,A,D,hfamily,hcircles⟩

section Native
open ProperCobordism ActualRegularMiddleLevelBoundary ActualDETLevelComponent

/-- Original-type Final on the SAME original working component. The raw
sign/actual group-ring-zero inputs produce mutually disjoint whole Circle
boundaries, retaining their original-sheet traces and exact disk boundaries. -/
theorem native_signed_whitney_final {P : Type} [TopologicalSpace P] [T2Space P]
    (U : TopologicalSpace.Opens P) (g : CappedCylinder (U : Set P) → ℝ) (c : ℝ)
    (v₀ : FullLevel U g c)
    (f h : C(SphereTwo,LevelComponent U g c v₀)) (hf : Injective f) (hh : Injective h)
    (hfinite : (range f ∩ range h).Finite) (W : SheetWhiskers f h)
    (sign : ActualIntersection f h → ℤ) (hsign : ∀ x, sign x = 1 ∨ sign x = -1)
    (hzero : let _ := hfinite.fintype
      ∑ x : ActualIntersection f h, Finsupp.single (actualIntersectionLabel W x) (sign x) =
        (0 : FundamentalGroup (LevelComponent U g c v₀) W.base →₀ ℤ)) :
    ∃ σ : ActualIntersection f h ≃ ActualIntersection f h,
      Involutive σ ∧ (∀ x, σ x ≠ x) ∧
      (∀ x, actualIntersectionLabel W (σ x) = actualIntersectionLabel W x) ∧
      (∀ x, sign (σ x) = -sign x) ∧
      (∀ x, ∃! p : PositiveIndex sign, x = p.val ∨ x = σ p.val) ∧
      ∃ (A : PositiveIndex sign → CleanArcPair (LevelComponent U g c v₀))
        (D : PositiveIndex sign → C(ClosedDisk,LevelComponent U g c v₀)),
        SignedFamilyGeometry f h σ sign A D ∧
          Pairwise (fun p q => Disjoint (range (circleMap (A p))) (range (circleMap (A q)))) :=
  signedWhitneyFillingsFinalTarget_holds _ f h hf hh hfinite W sign hsign hzero

end Native
end Poincare4D.SignedWhitneyFillings
