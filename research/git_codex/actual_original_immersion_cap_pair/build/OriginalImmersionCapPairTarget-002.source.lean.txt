import OriginalCapPairProbe

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalImmersionCapPair
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualThirdCoreTrack ActualPhaseLiftCompression
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalTorusCompactIncidence (unitTorus)
open ManifoldRelativeImmersion (IPlane JFour)


open ManifoldRelativeImmersion (RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualTruncatedThirdCoreIncidence (betaPt)
/-- Literal original full witness, with only the two existential maps exposed.
No homotopy, torus, source-chart or native transversality clause is dropped. -/
def OriginalImmersionWitness (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (F d : ℂ → ieSet T (T.children 1 w).1) : Prop :=
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let z0 := (originalDiskGluing T w (originalHit T w) : ℂ)
    let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
    let neg := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
    let E := c.toPartialEquiv '' unitTorus
    Continuous F ∧
    (∀ y, F (originalDiskGluing T w y) = truncC3Map T w y) ∧
    range F = range (truncC3Map T w) ∧
    ContMDiff IPlane JFour ∞ d ∧
    (∀ z ∈ (OriginalExpandedDisk T w : Set ℂ), Injective (mfderiv IPlane JFour d z)) ∧
    (∀ z, JFour.IsInteriorPoint (d z)) ∧ Continuous d ∧
    ∃ r : ℝ, 0<r ∧ closedBall z0 r ⊆ ball 0 R ∧
      (d =ᶠ[𝓝 z0] F) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ ball 0 (3*R) ∧
        (∀ z, z∉C → d =ᶠ[𝓝 z] F) ∧
        ∃ H : ContinuousMap (unitInterval × ℂ) (ieSet T (T.children 1 w).1),
          (∀ z, H (0,z)=F z ∧ H (1,z)=d z) ∧
          (∀ t z, z∈closedBall z0 r → H (t,z)=F z) ∧
          (∀ t z, z∉ball 0 (3*R) → H (t,z)=F z) ∧
          (∀ t z, z∈(OriginalExpandedDisk T w : Set ℂ) → (H (t,z)∈E ↔ z=z0)) ∧
          (∀ t, OriginalSingleTorusIncidence c (crossingAngles neg).1
            (-(crossingAngles neg).2)
            (fun y : OriginalExpandedDisk T w => H (t,(y:ℂ)))
            (originalDiskGluing T w (originalHit T w))) ∧
          OriginalSingleTorusIncidence c (crossingAngles neg).1
            (-(crossingAngles neg).2)
            (fun y : OriginalExpandedDisk T w => d (y:ℂ))
            (originalDiskGluing T w (originalHit T w)) ∧
          ∃ ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w),
            (1/8,7/36)∈ψ.source ∧
            ψ (1/8,7/36)=originalDiskGluing T w (originalHit T w) ∧
            (∀ x∈ψ.source, 0<x.1 ∧ x.1<1/4 ∧ 1/8<x.2 ∧ x.2<1/4 ∧
              (ψ x:ℂ)=originalSourceCollar (T.kinkCount 2 w) neg x) ∧
            0 < sourcePlaneDet
              (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (1,0))
              (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (0,1)) ∧
            (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => d y) ψ
              =ᶠ[𝓝 nativeCrossing] nativeTrack c neg) ∧
            MDifferentiableAt 𝓘(ℝ,E2) JFour
              (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => d y) ψ) nativeCrossing ∧
            NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
              (originalTorusPatch c (crossingAngles neg).1 (-(crossingAngles neg).2))
              (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => d y) ψ) 0 nativeCrossing

/-- Same-cap geometry required before mixed transversality and signed-pair construction.
The cap has the original pointwise attaching circle; both actual source coordinates
form a finite set, and the whole opposing disk boundary is avoided. -/
def OriginalCapReady (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g : ℂ → ieSet T (T.children 1 w).1) : Prop :=
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let β := betaPt (T.sign 1 v j)
  ∃ (d0 cap : ℂ → ieSet T v) (a : ℝ),
    0 < a ∧ a < TorusNeighborhood.collarWidth/2 ∧ a < 1 ∧
    ContMDiff IPlane JFour ∞ d0 ∧
    (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour d0 z)) ∧
    ContMDiff IPlane JFour ∞ cap ∧
    (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour cap z)) ∧
    (∀ z:ℂ, JFour.IsInteriorPoint (cap z)) ∧
    NativeSelfTransverse cap (closedBall (0:ℂ) 1) ∧
    selfTriples cap (closedBall (0:ℂ) 1)=∅ ∧
    (selfPairs cap (closedBall (0:ℂ) 1)).Finite ∧
    ActualPairInvolution cap (closedBall (0:ℂ) 1) ∧
    (doublePointImages cap (closedBall (0:ℂ) 1)).Finite ∧
    RelativeReplacement d0 cap (ball (0:ℂ) (1-a/2)) ∧
    (∀ z:ℂ, |‖z‖-1|<a/2 →
      d0 z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ)) ∧
      cap z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
    InjOn cap (compactSourceCollar (a/4)) ∧
    (∀ z:Circle, fVal T v (cap (z:ℂ)) =
      TorusNeighborhood.innerTorPoint T v j (z,β)) ∧
    (∀ z:ℂ, |‖z‖-1|<a/2 → ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ)) ∧
    (∀ z:ℂ, 1-a≤‖z‖ → ‖z‖≤1 → ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ)) ∧
    Disjoint (cap '' closedBall (0:ℂ) 1)
      (g '' sphere (0:ℂ) ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w))) ∧
    {z:ℂ | z∈closedBall (0:ℂ) 1 ∧ cap z∈g '' (OriginalExpandedDisk T w : Set ℂ)}.Finite ∧
    {p : ℂ × ℂ | p.1∈closedBall (0:ℂ) 1 ∧ p.2∈(OriginalExpandedDisk T w : Set ℂ) ∧
      cap p.1 = g p.2}.Finite

/-- ANY original opposing immersion satisfying the actual original torus incidence. -/
def originalCapReadyTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ g : ℂ → ieSet T (T.children 1 w).1,
      ContMDiff IPlane JFour ∞ g →
      (∀ z∈(OriginalExpandedDisk T w : Set ℂ), Injective (mfderiv IPlane JFour g z)) →
      (∀ z, JFour.IsInteriorPoint (g z)) →
      OriginalSingleTorusIncidence (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2)
        (crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).1
        (betaPt (T.sign 1 (T.children 1 w).1 (T.children 1 w).2))
        (fun y : OriginalExpandedDisk T w => g (y:ℂ))
        (originalDiskGluing T w (originalHit T w)) → OriginalCapReady T hT w g

/-- End-to-end: only ORIGINAL tree inputs. The cap is prepared against the SAME
opposing g carrying the ENTIRE original homotopy and native-chart witness. -/
def originalImmersionCapPairTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    ∃ F g : ℂ → ieSet T (T.children 1 w).1,
      OriginalImmersionWitness T hT w F g ∧ OriginalCapReady T hT w g

/-- Kernel-checked definitional identity with the full preceding frozen contract. -/
theorem originalWitness_contract_iff :
    (∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
      ∃ F g : ℂ → ieSet T (T.children 1 w).1, OriginalImmersionWitness T hT w F g) ↔
      ActualOriginalControlledImmersion.originalNativeControlledImmersionTarget := Iff.rfl

end Poincare4D.ActualOriginalImmersionCapPair
#print axioms Poincare4D.ActualOriginalImmersionCapPair.originalWitness_contract_iff
