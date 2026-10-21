import ActualFramedBandTransport
import ShrunkActualMorseChart

/-!
# CL-W11-ACTUAL-COMMON-LEVEL frozen target (CP1, CP2)

Contract `0158acbfb`. The inputs are ORIGINAL data only:
- `OriginalMorseData U g f₀ f₁`;
- two adjacent original actual Morse charts `D₂ : MorseChart 5 2 … c₂ fiveModel g` and
  `D₃ : MorseChart 5 3 … c₃ fiveModel g`;
- the raw gap hypotheses `AdjacentGap`: `c₂ < c₃`, no native critical point of `g`, and no critical point of either
  original end function, with value in `Ioo c₂ c₃`. These are normalization outputs still to be supplied globally.

No shrunk chart, band, flow, sphere, rank, frame or tube is an input.

* **CP1.** Shrunk actual charts `gapChart D₂`, `gapChart D₃` (the existing `RegularMorseSphereLevels.shrink` API). They
  keep the SAME centre and coordinate map, have explicit radii `gapRadius D (c₃ − c₂)`, and are never enlarged. They
  carry the original map and the real normal form on the smaller balls. The actual source energies
  `c₂ + handleRadius(D₂')²/2` and `c₃ − handleHeight(D₃')` lie strictly inside the gap, on opposite sides of
  `m = (c₂+c₃)/2`. The closed band `[a, b]` runs between these two energies inside `Ioo c₂ c₃`.
* **CP2.** Three-stratum regularity of that closed band, derived from the raw gap. ONE actual band transport `B` from
  the existing supplier `FramedSphereTransport.exists_original_morse_framed_band_transport` serves both literal shrunk
  charts at the SAME level `m`. It gives the exact supplier properties (smooth closed-embedded `S²`, quotient normal
  frame, whole normal-tube diffeomorphism, zero section), plus each tube's apply, physical-end and
  original-coordinate inverse identities.

This is a bounded geometric placement producer for the stated adjacent pair. It is NOT the compatibility with
`CommonCrossing.homeo`/cell copies, NOT M3, and NOT actual cancellation.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCommonLevelPair
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment DifferentialGeometry.Topology.Morse.CellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open OriginalSmoothSphereTubes CountableMorseSupplier FramedSphereTransport RegularMorseSphereLevels

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The raw ORIGINAL adjacent-gap hypotheses: no native critical point of `g`, and no critical point of either
original end function, with value in the open gap `Ioo c₂ c₃`. These are substantive normalization outputs still to be
supplied globally; they are stated here, not hidden. -/
structure AdjacentGap (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ) (c₂ c₃ : ℝ) : Prop where
  lt : c₂ < c₃
  native : ∀ x, g x ∈ Ioo c₂ c₃ → ¬IsCriticalPointAt nativeModel g x
  bottomEnd : ∀ x : P, f₀ x ∈ Ioo c₂ c₃ → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x
  topEnd : ∀ x : U, f₁ x ∈ Ioo c₂ c₃ → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x

/-- CP1: shrunk actual charts around the SAME original centres and coordinate maps, explicit gap-controlled radii,
real normal form on the smaller balls, strictly separated actual source energies and a closed band inside the gap. -/
def cp1Target (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) : Prop :=
  ∀ {c₂ c₃ : ℝ} (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g) (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (hlt : c₂ < c₃),
  ∃ (D₂' : MorseChart 5 2 two_le_five c₂ fiveModel g) (D₃' : MorseChart 5 3 three_le_five c₃ fiveModel g) (a b : ℝ),
    D₂' = gapChart D₂ (sub_pos.2 hlt) ∧ D₃' = gapChart D₃ (sub_pos.2 hlt) ∧
    (D₂'.χ = D₂.χ ∧ D₂'.p = D₂.p) ∧ (D₃'.χ = D₃.χ ∧ D₃'.p = D₃.p) ∧
    (D₂'.R = gapRadius D₂ (c₃-c₂) ∧ D₂'.smoothRadius = gapRadius D₂ (c₃-c₂) ∧
      D₂'.ε = (gapRadius D₂ (c₃-c₂))^2/4) ∧
    (D₃'.R = gapRadius D₃ (c₃-c₂) ∧ D₃'.smoothRadius = gapRadius D₃ (c₃-c₂) ∧
      D₃'.ε = (gapRadius D₃ (c₃-c₂))^2/4) ∧
    (0 < D₂'.R ∧ D₂'.R ≤ D₂.R ∧ D₂'.smoothRadius ≤ D₂.smoothRadius ∧ D₂'.R ≤ 1 ∧ D₂'.R ≤ c₃-c₂) ∧
    (0 < D₃'.R ∧ D₃'.R ≤ D₃.R ∧ D₃'.smoothRadius ≤ D₃.smoothRadius ∧ D₃'.R ≤ 1 ∧ D₃'.R ≤ c₃-c₂) ∧
    (∀ y : MorseModel 5, morseNorm 5 y ≤ D₂'.R →
      morseNorm 5 y ≤ D₂.R ∧ D₂'.χ y = D₂.χ y ∧ y ∈ D₂.χ.source ∧ g (D₂.χ y) = morseNormalForm two_le_five c₂ y) ∧
    (∀ y : MorseModel 5, morseNorm 5 y ≤ D₃'.R →
      morseNorm 5 y ≤ D₃.R ∧ D₃'.χ y = D₃.χ y ∧ y ∈ D₃.χ.source ∧ g (D₃.χ y) = morseNormalForm three_le_five c₃ y) ∧
    handleRadius D₂' = gapRadius D₂ (c₃-c₂)/4 ∧ handleHeight D₃' = (gapRadius D₃ (c₃-c₂))^2/16 ∧
    (c₂ < c₂+(handleRadius D₂')^2/2 ∧ c₂+(handleRadius D₂')^2/2 < (c₂+c₃)/2 ∧
      (c₂+c₃)/2 < c₃-handleHeight D₃' ∧ c₃-handleHeight D₃' < c₃) ∧
    a = c₂+(handleRadius D₂')^2/2 ∧ b = c₃-handleHeight D₃' ∧ Icc a b ⊆ Ioo c₂ c₃ ∧ (c₂+c₃)/2 ∈ Ioo a b

/-- CP2: the closed band's three-stratum regularity from the raw gap, and ONE actual band transport serving BOTH
literal shrunk charts at the SAME level `m = (c₂+c₃)/2`. -/
def cp2Target (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ) : Prop :=
  ∀ (A : OriginalMorseData U g f₀ f₁) {c₂ c₃ : ℝ}
    (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g) (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (G : AdjacentGap U g f₀ f₁ c₂ c₃),
  let D₂' := gapChart D₂ (sub_pos.2 G.lt)
  let D₃' := gapChart D₃ (sub_pos.2 G.lt)
  let m := (c₂+c₃)/2
  ∃ (a b : ℝ) (hs₂ : c₂+(handleRadius D₂')^2/2 ∈ Icc a b) (hs₃ : c₃-handleHeight D₃' ∈ Icc a b) (hm : m ∈ Icc a b),
    a = c₂+(handleRadius D₂')^2/2 ∧ b = c₃-handleHeight D₃' ∧ Icc a b ⊆ Ioo c₂ c₃ ∧
    (∀ x, g x ∈ Icc a b → ¬IsCriticalPointAt nativeModel g x) ∧
    (∀ p : P, g (bottom (U:Set P) p) ∈ Icc a b →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U:Set P) x)) p) ∧
    (∀ p : U, g (top (U:Set P) p) ∈ Icc a b →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U:Set P) x)) p) ∧
    ∃ (R : RegularBand U g a b) (B : SmoothTransportFamily U g A.smooth a b R),
      HasBandBeltFramedTransport B D₂' hs₂ m hm ∧
      HasBandAttachingFramedTransport B D₃' hs₃ m hm ∧
      (let _ := bandLevelChartedSpace R A.smooth (c₂+(handleRadius D₂')^2/2) hs₂
       let _ := bandLevelChartedSpace R A.smooth m hm
       ∀ z : NormalSphereProduct (handleRadius D₂'),
        (bandBeltTube D₂' hs₂ B m hm z).val = B.maps _ hs₂ m hm (beltTubeMap D₂' z) ∧
        ((bandBeltTube D₂' hs₂ B m hm z).val.val ∈ range (bottom (U:Set P)) ↔
          (beltTubeMap D₂' z).val ∈ range (bottom (U:Set P))) ∧
        ((bandBeltTube D₂' hs₂ B m hm z).val.val ∈ range (top (U:Set P)) ↔
          (beltTubeMap D₂' z).val ∈ range (top (U:Set P)))) ∧
      (let _ := bandLevelChartedSpace R A.smooth (c₂+(handleRadius D₂')^2/2) hs₂
       let _ := bandLevelChartedSpace R A.smooth m hm
       ∀ y : transportedTubeOpen (B.maps _ hs₂ m hm) (beltTubeOpen U g D₂'),
        ∃ h : (B.maps _ hs₂ m hm).symm y.val ∈ beltTubeOpen U g D₂',
          (bandBeltTube D₂' hs₂ B m hm).symm y = beltTubeInverseOnOpen U g D₂' ⟨(B.maps _ hs₂ m hm).symm y.val, h⟩) ∧
      (let _ := bandLevelChartedSpace R A.smooth (c₃-handleHeight D₃') hs₃
       let _ := bandLevelChartedSpace R A.smooth m hm
       ∀ z : NormalSphereProduct (handleRadius D₃'),
        (bandAttachingTube D₃' hs₃ B m hm z).val = B.maps _ hs₃ m hm (attachingTubeMap D₃' z) ∧
        ((bandAttachingTube D₃' hs₃ B m hm z).val.val ∈ range (bottom (U:Set P)) ↔
          (attachingTubeMap D₃' z).val ∈ range (bottom (U:Set P))) ∧
        ((bandAttachingTube D₃' hs₃ B m hm z).val.val ∈ range (top (U:Set P)) ↔
          (attachingTubeMap D₃' z).val ∈ range (top (U:Set P)))) ∧
      (let _ := bandLevelChartedSpace R A.smooth (c₃-handleHeight D₃') hs₃
       let _ := bandLevelChartedSpace R A.smooth m hm
       ∀ y : transportedTubeOpen (B.maps _ hs₃ m hm) (attachingTubeOpen U g D₃'),
        ∃ h : (B.maps _ hs₃ m hm).symm y.val ∈ attachingTubeOpen U g D₃',
          (bandAttachingTube D₃' hs₃ B m hm).symm y =
            attachingTubeInverseOnOpen U g D₃' ⟨(B.maps _ hs₃ m hm).symm y.val, h⟩)

end Poincare4D.ActualCommonLevelPair

#print Poincare4D.ActualCommonLevelPair.cp1Target
#print Poincare4D.ActualCommonLevelPair.cp2Target
