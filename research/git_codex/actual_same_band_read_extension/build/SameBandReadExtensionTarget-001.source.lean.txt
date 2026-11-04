import NativeAttachingGapFlowTarget
import ReusedStrongSublevelRetraction
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSameBandReadExtension
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport
open RegularLevelSmoothTransport ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ActualNativeStageInclusionPi1 ActualOriginalTwoHandleCollapse
open NativeFlow NativeBoundaryFlow NativeRegularSlabProduct OrderedInteriorSlabs
open ActualNativeRegularSlabProducts
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {lo hi : ℝ} {R : RegularBand U g lo hi}

/-- The genuine deep subset of each literal sublevel. The level ambient space
changes, while every underlying physical point and the deep inequality stay fixed. -/
def bandDeepSubset (level d : ℝ) : Set (SublevelSpace g level) :=
  {x | g x.val≤d}

/-- An actual strong retraction must be made from the SAME chosen B. Its full
source, every intermediate time, both ends, exact rate and BOTH level inverse
formulas are outputs. The old unrelated independently extracted flow is absent. -/
def sameBandRetractionSpecification
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (α β : ℝ) (hα : α∈Icc lo hi) (hβ : β∈Icc lo hi) (hαβ : α≤β)
    (B : SmoothTransportFamily U g hg lo hi R)
    (S : StrongSublevelRetraction g α β hαβ) : Prop :=
  let _ := bandLevelChartedSpace R hg α hα
  let _ := bandLevelChartedSpace R hg β hβ
  (∀x : SublevelSpace g β, (S.retract x).val=
    B.dynamics.flow x.val (max 0 (g x.val-α))) ∧
  (∀s : unitInterval,∀x : SublevelSpace g β, (S.deformation (s,x)).val=
    B.dynamics.flow x.val ((s:ℝ)*max 0 (g x.val-α))) ∧
  (∀s : unitInterval,∀x : SublevelSpace g β,
    g (S.deformation (s,x)).val=g x.val-(s:ℝ)*max 0 (g x.val-α)) ∧
  (∀x : SublevelSpace g β, g (S.retract x).val=min (g x.val) α) ∧
  (∀s : unitInterval,∀x : SublevelSpace g α,
    S.deformation (s,sublevelInclusion hαβ x)=sublevelInclusion hαβ x) ∧
  (∀x : SublevelSpace g α,S.retract (sublevelInclusion hαβ x)=x) ∧
  (∀s : unitInterval,∀x : SublevelSpace g β,
    ((S.deformation (s,x)).val∈range (bottom (U:Set P)) ↔ x.val∈range (bottom (U:Set P))) ∧
    ((S.deformation (s,x)).val∈range (top (U:Set P)) ↔ x.val∈range (top (U:Set P)))) ∧
  (∀x : SublevelSpace g β,
    ((S.retract x).val∈range (bottom (U:Set P)) ↔ x.val∈range (bottom (U:Set P))) ∧
    ((S.retract x).val∈range (top (U:Set P)) ↔ x.val∈range (top (U:Set P)))) ∧
  (∀x : FullLevel U g α,
    S.retract ⟨(B.maps α hα β hβ x).val,(B.maps α hα β hβ x).property.le⟩=
      ⟨x.val,x.property.le⟩) ∧
  (∀x : FullLevel U g β,
    S.retract ⟨x.val,x.property.le⟩=
      ⟨((B.maps α hα β hβ).symm x).val,((B.maps α hα β hβ).symm x).property.le⟩)

/-- SAME-B actual strong deformation on the ENTIRE literal sublevel. Real
band endpoints may coincide; no desired retraction or global rate is a premise. -/
def sameBandSublevelRetractionTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (lo hi : ℝ) (R : RegularBand U g lo hi)
    (α β : ℝ) (hα : α∈Icc lo hi) (hβ : β∈Icc lo hi) (hαβ : α≤β)
    (B : SmoothTransportFamily U g hg lo hi R),
    ∃S : StrongSublevelRetraction g α β hαβ,
      sameBandRetractionSpecification hg α β hα hβ hαβ B S

/-- Extend the SAME actual earlier read, not an isomorphic substitute. The
true identity-ambient pair inclusion, all-n relative bijectivity and actual
read-map square are explicit outputs of the SAME-B strong pair deformation. -/
def sameBandReadExtensionProperty
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (α β : ℝ) (hα : α∈Icc lo hi) (hβ : β∈Icc lo hi) (hαβ : α≤β)
    (B : SmoothTransportFamily U g hg lo hi R) (d : ℝ)
    (readα : C(SublevelSpace g α,OnePoint OpenCore)) : Prop :=
  let _ := bandLevelChartedSpace R hg α hα
  let _ := bandLevelChartedSpace R hg β hβ
  ∃S : StrongSublevelRetraction g α β hαβ,
    sameBandRetractionSpecification hg α β hα hβ hαβ B S ∧
    ∃readβ : C(SublevelSpace g β,OnePoint OpenCore),
      readβ=readα.comp S.retract ∧
      (∀x : SublevelSpace g α,readβ (sublevelInclusion hαβ x)=readα x) ∧
      (∀x : FullLevel U g α,
        readβ ⟨(B.maps α hα β hβ x).val,(B.maps α hα β hβ x).property.le⟩=
          readα ⟨x.val,x.property.le⟩) ∧
      (∀x : SublevelSpace g β,g x.val≤d → readβ x=OnePoint.infty) ∧
      ∃hinc : MapsTo (sublevelInclusion hαβ)
        (bandDeepSubset (g:=g) α d) (bandDeepSubset (g:=g) β d),
      ∃hreadα : MapsTo readα (bandDeepSubset (g:=g) α d)
        ({OnePoint.infty}:Set (OnePoint OpenCore)),
      ∃hreadβ : MapsTo readβ (bandDeepSubset (g:=g) β d)
        ({OnePoint.infty}:Set (OnePoint OpenCore)),
        (∀n : ℕ,Bijective (integralRelativeHomologyMap n (sublevelInclusion hαβ) hinc)) ∧
        ∀n : ℕ,
          (integralRelativeHomologyMap n readβ hreadβ).comp
            (integralRelativeHomologyMap n (sublevelInclusion hαβ) hinc)=
            integralRelativeHomologyMap n readα hreadα

/-- Generic two-raw package: the actual continuous old read and its genuine
deep-infinity property are consumer inputs. An ORIGINAL-only application must
later supply exactly that old read internally from the full original tuple. -/
def sameBandReadExtensionTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (lo hi : ℝ) (R : RegularBand U g lo hi)
    (α β : ℝ) (hα : α∈Icc lo hi) (hβ : β∈Icc lo hi) (hαβ : α≤β)
    (B : SmoothTransportFamily U g hg lo hi R) (d : ℝ) (_hd : d≤α)
    (readα : C(SublevelSpace g α,OnePoint OpenCore))
    (_hreadDeep : ∀x : SublevelSpace g α,g x.val≤d → readα x=OnePoint.infty),
    sameBandReadExtensionProperty hg α β hα hβ hαβ B d readα

#print axioms bandDeepSubset
#print axioms sameBandRetractionSpecification
#print axioms sameBandSublevelRetractionTarget
#print axioms sameBandReadExtensionProperty
#print axioms sameBandReadExtensionTarget
end Poincare4D.ActualSameBandReadExtension
