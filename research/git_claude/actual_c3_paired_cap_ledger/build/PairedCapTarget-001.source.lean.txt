import RetainedUnitTarget
import CapPairingIncidence
import TwoLiftWhitneyLoopTarget

/-! # CL-ACTUAL-C3-PAIRED-CAP-LEDGER: frozen target

Freedman 1982, printed p. 388, Lemma 4.2: the extra intersections of the compressed sphere with the opposing
immersed surface come in opposite pairs, with null Whitney loops.

The body below is root's `originalC3NativeUnitTarget` (freeze `2f0cf4d50`, proof `8f2e2d618`), copied verbatim. It
keeps every witness — the SAME `χ, d, ε, a, b, θ, ell, S, p` — and every previous conclusion. INSIDE those witnesses it
adds:
1. the actual cap-disk rank on `closedBall 0 1` and the original full collar agreement (`actualTwoLiftCompressionTarget`);
2. BOTH exact `jointCap` formulas of this `S`: lower (`sh ≤ -b`, lift `δ`) and upper (`b ≤ sh`, lift `-δ`);
3. `∃ hS : Continuous S, CapPairPathsNull ⟨S, hS⟩ ε`;
4. the reflection facts needed for a true pairing: the lower/upper exchange, no fixed point on the caps, involution;
5. a homeomorphism `H` from the lower to the upper cap incidences of `S` with the literal `truncC3Map T w`. Both source
   parameters are kept (`capIncidences`), `(H x).val = (capReflect x.val.1, x.val.2)`, and the ambient image is the same.

`SignedPair` is retained with its actual outward-positive frames and its universal opposite-sign formula.

NOT claimed: that the incidence spaces are nonempty or empty; cap finiteness or transversality; genericity; avoidance;
the original track remainder `t₁ < t < 1`; the global oriented surface or seam; prescribed orientation; Whitney disks;
DET. The original theorem is OPEN. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3PairedCapLedger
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

/-- **The frozen target.** -/
def originalC3PairedCapLedgerTarget : Prop :=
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
         ∃ p : CellBoundary 3,p∉lowerCore ε ∪ upperCore ε ∧ S p=truncC3Map T w (originalHit T w) ∧
           NativeNormalTransverse S (originalRadialDisk c u β) p ∧
           NativeSheetTransverse 𝓘(ℝ,E2) 𝓘(ℝ,E2) S (chartedC3 T w χ) p nativeCrossing ∧
           (nativeIntersectionMatrix S (chartedC3 T w χ) p nativeCrossing).det ≠ 0 ∧
           (nativeIntersectionCoefficient S (chartedC3 T w χ) p nativeCrossing = 1 ∨
            nativeIntersectionCoefficient S (chartedC3 T w χ) p nativeCrossing = -1) ∧
           ∀ (q : CellBoundary 3) (y : TruncatedC3Source T w t₁),
             (S q=truncC3Map T w y ∧ q∉lowerCore ε ∪ upperCore ε ↔
               q=p ∧ y=originalHit T w))

theorem originalC3PairedCapLedgerExactRaw (h : originalC3PairedCapLedgerTarget) :
    originalC3PairedCapLedgerTarget := h

end Poincare4D.ActualC3PairedCapLedger
#print axioms Poincare4D.ActualC3PairedCapLedger.originalC3PairedCapLedgerTarget
