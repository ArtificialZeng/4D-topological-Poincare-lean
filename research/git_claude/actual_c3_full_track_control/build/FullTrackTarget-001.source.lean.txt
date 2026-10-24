import PairedCapTarget

/-! # CL-ACTUAL-C3-FULL-TRACK-CONTROL: frozen targets

Freedman 1982, printed pp. 385 and 388 (Lemma 4.2, Theorem 4.1): the ORIGINAL extended third-stage core. The paired
cap ledger (`e68dc8c79`) controls the child disk and the track up to `t ≤ 1/4`. The first uncontrolled original piece
is the SAME track for `1/4 ≤ t ≤ 1`.

**Stage 1: `tailAvoidingAnnulusTarget`.** There is an actual annulus radius `r` such that every point of the marked chart
`c` on the `r`-annulus avoids the WHOLE original tail `{1/4 ≤ t ≤ 1}`. The equality is taken in the ORIGINAL
`BlockUnion T`, and the endpoint `t = 1` is INCLUDED; it is not lifted into `ieSet`. No avoidance or separation premise
is assumed.

**Stage 2: `originalC3FullTrackTarget`.** This is my `originalC3PairedCapLedgerTarget` (freeze `132a82f2a`), copied
verbatim with every SAME witness and every conclusion. One clause (6) is inserted inside the SAME `let S`: every
NON-CAP point of the sphere avoids the whole tail.

NOT claimed: cap avoidance or cap genericity, finite counts, other ramified cores, the oriented surface or seam,
framing, Whitney disks, DET. The original theorem is OPEN. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3FullTrackControl
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage
open ActualPhaseLiftCompression ActualThirdCoreTrack
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualTruncatedThirdCoreIncidence (TruncatedC3Source truncC3Map t₁)
open ActualOriginalC3TransverseAssembly (originalHit chartedC3 nativeIntersectionMatrix nativeIntersectionCoefficient)

/-- **Frozen Stage 1.** Exact original tail avoidance, with the endpoint `t = 1` in the ORIGINAL `BlockUnion T`. -/
def tailAvoidingAnnulusTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
    ∃ r : ℝ, 0 < r ∧ r < TorusNeighborhood.collarWidth/2 ∧
      ∀ z : ℂ × ℂ, z ∈ NativeImmersedCap.annulus r →
        z ∈ c.source ∧
        ∀ (t : I) (ζ : ActualTruncatedThirdCoreIncidence.ThirdCircle T w), (1/4 : ℝ) ≤ (t : ℝ) →
          fVal T (T.children 1 w).1 (c.toPartialEquiv z) ≠
            ActualThirdCoreTrack.thirdCoreTrack T w t ζ

theorem tailAvoidingAnnulusExactRaw (h : tailAvoidingAnnulusTarget) : tailAvoidingAnnulusTarget := h

/-- **Frozen Stage 2.** -/
def originalC3FullTrackTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
    let u := (crossingAngles negative).1
    let β := -(crossingAngles negative).2
    let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
    ∀ (δ ρ : ℝ), 0<δ → δ<Real.pi/4 → 0<ρ →
    ∃ χ : OpenPartialHomeomorph (ℝ × ℝ) (TruncatedC3Source T w t₁),
      (1/8,7/36)∈χ.source ∧ χ (1/8,7/36)=originalHit T w ∧
      (∀ x∈χ.source, 0<x.1 ∧ x.1<1/4 ∧ 1/8<x.2 ∧ x.2<1/4 ∧
        ∃ (h0 : x.1∈I) (h1 : ((⟨x.1,h0⟩:I):ℝ)≤t₁),
          χ x=Sum.inr ⟨(⟨x.1,h0⟩,radialSource (T.kinkCount 2 w) negative x.2),h1⟩) ∧
      (chartedC3 T w χ =ᶠ[𝓝 nativeCrossing] nativeTrack c negative) ∧
      MDifferentiableAt 𝓘(ℝ,E2) JFour (chartedC3 T w χ) nativeCrossing ∧
      OriginalSingleTorusIncidence c u β (truncC3Map T w) (originalHit T w) ∧
      ∃ (d : ℂ→ieSet T (T.children 1 w).1) (ε a b : ℝ) (θ ell : ℝ→ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ ε<ρ ∧
        0<a ∧ a<b ∧ b<1/2 ∧ ContMDiff IPlane JFour ∞ d ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞ (twoLiftCompressionMap c d ε β θ ell) ∧
        (∀ p,Injective (mfderiv 𝓘(ℝ,E2) JFour (twoLiftCompressionMap c d ε β θ ell) p)) ∧
        (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty ∧
        -- (1) the actual cap disk: rank on the closed unit disk, original full collar agreement
        (∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour d z)) ∧
        (∀ z:ℂ,|‖z‖-1|<ε → d z=c.toPartialEquiv (z,(β:ℂ))) ∧
        (let S := twoLiftCompressionMap c d ε β θ ell
         (∀ q,q∈lowerCore ε → SignedPair S q) ∧
         -- (2) both exact joint-cap formulas of THIS sphere
         (∀ q:CellBoundary 3,CompressionSphere.sh q≤-b → S q=jointCap c d ε β (δ,CompressionSphere.capCoord q)) ∧
         (∀ q:CellBoundary 3,b≤CompressionSphere.sh q → S q=jointCap c d ε β (-δ,CompressionSphere.capCoord q)) ∧
         -- (3) every path joining reflected cap points is null in the SAME ambient space
         (∃ hS : Continuous S,CapPairPathsNull ⟨S,hS⟩ ε) ∧
         -- (4) the reflection is a genuine pairing of the caps
         (∀ q,q∈lowerCore ε ↔ capReflect q∈upperCore ε) ∧
         (∀ q,q∈lowerCore ε ∪ upperCore ε → capReflect q≠q) ∧ Function.Involutive capReflect ∧
         -- (5) the paired cap incidences with the literal truncC3Map, BOTH source parameters kept
         (∃ H : ↥(capIncidences (lowerCore ε) S (truncC3Map T w)) ≃ₜ
             ↥(capIncidences (upperCore ε) S (truncC3Map T w)),
           ∀ x,(H x).val=(capReflect x.val.1,x.val.2) ∧ S (H x).val.1=S x.val.1) ∧
         -- (6) NEW: the non-cap sphere avoids the WHOLE remaining original track 1/4 ≤ t ≤ 1, in the ORIGINAL BlockUnion
         (∀ (q : CellBoundary 3) (t : I) (ζ : ActualTruncatedThirdCoreIncidence.ThirdCircle T w),
           q∉lowerCore ε ∪ upperCore ε → (1/4 : ℝ)≤(t : ℝ) →
           fVal T (T.children 1 w).1 (S q)≠thirdCoreTrack T w t ζ) ∧
         ∃ p : CellBoundary 3,p∉lowerCore ε ∪ upperCore ε ∧ S p=truncC3Map T w (originalHit T w) ∧
           NativeNormalTransverse S (originalRadialDisk c u β) p ∧
           NativeSheetTransverse 𝓘(ℝ,E2) 𝓘(ℝ,E2) S (chartedC3 T w χ) p nativeCrossing ∧
           (nativeIntersectionMatrix S (chartedC3 T w χ) p nativeCrossing).det ≠ 0 ∧
           (nativeIntersectionCoefficient S (chartedC3 T w χ) p nativeCrossing = 1 ∨
            nativeIntersectionCoefficient S (chartedC3 T w χ) p nativeCrossing = -1) ∧
           ∀ (q : CellBoundary 3) (y : TruncatedC3Source T w t₁),
             (S q=truncC3Map T w y ∧ q∉lowerCore ε ∪ upperCore ε ↔
               q=p ∧ y=originalHit T w))

theorem originalC3FullTrackExactRaw (h : originalC3FullTrackTarget) : originalC3FullTrackTarget := h

end Poincare4D.ActualC3FullTrackControl
#print axioms Poincare4D.ActualC3FullTrackControl.tailAvoidingAnnulusTarget
#print axioms Poincare4D.ActualC3FullTrackControl.originalC3FullTrackTarget
