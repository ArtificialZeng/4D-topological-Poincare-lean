import SameBandReadHomology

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

/-- Exact whole-source SAME-B strong deformation target, including zero gap. -/
theorem actual_same_band_sublevel_retraction : sameBandSublevelRetractionTarget := by
  intro P _ _ _ _ U g hg lo hi R α β hα hβ hαβ B
  exact ⟨actualSameBandRetraction hg α β hα hβ hαβ B,
    actualSameBandRetraction_specification hg α β hα hβ hαβ B⟩

/-- Exact actual-read/ALLn-relative-inclusion/commuting-square target. -/
theorem actual_same_band_read_extension : sameBandReadExtensionTarget := by
  intro P _ _ _ _ U g hg lo hi R α β hα hβ hαβ B d hd readα hreadDeep
  exact sameBandReadExtensionProperty_holds hg α β hα hβ hαβ B d hd readα hreadDeep

/-- Fully expanded literal whole-source physical strong-deformation consumer. -/
theorem actual_same_band_sublevel_retraction_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (lo hi : ℝ) (R : RegularBand U g lo hi)
    (α β : ℝ) (hα : α∈Icc lo hi) (hβ : β∈Icc lo hi) (hαβ : α≤β)
    (B : SmoothTransportFamily U g hg lo hi R),
    ∃S : StrongSublevelRetraction g α β hαβ,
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
            ⟨((B.maps α hα β hβ).symm x).val,((B.maps α hα β hβ).symm x).property.le⟩) := by
  exact actual_same_band_sublevel_retraction

/-- Fully expanded actual-read/pair inclusion/ALLn commuting-square consumer. -/
theorem actual_same_band_read_extension_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (lo hi : ℝ) (R : RegularBand U g lo hi)
    (α β : ℝ) (hα : α∈Icc lo hi) (hβ : β∈Icc lo hi) (hαβ : α≤β)
    (B : SmoothTransportFamily U g hg lo hi R) (d : ℝ) (_hd : d≤α)
    (readα : C(SublevelSpace g α,OnePoint OpenCore))
    (_hreadDeep : ∀x : SublevelSpace g α,g x.val≤d → readα x=OnePoint.infty),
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
                integralRelativeHomologyMap n readα hreadα := by
  exact actual_same_band_read_extension

#print axioms actual_same_band_sublevel_retraction
#print axioms actual_same_band_read_extension
#print axioms actual_same_band_sublevel_retraction_literal
#print axioms actual_same_band_read_extension_literal
end Poincare4D.ActualSameBandReadExtension
