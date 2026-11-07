import OriginalQtCapFingerSphereQtWindowTransport
import OriginalRelativeLensGeometryCore
import OriginalQtCapFingerCurrentMatchedWindowAmbientAux
import OriginalQtCapFingerSphereQtWindowTarget
import NativeWhitneyPipingWholeArcTubeTarget
import OriginalRelativeLensGeometryTarget
import OriginalQtCapFingerPuncturedRoomTarget
import OriginalQtCapFingerFullWitnessTarget
import OriginalQtProtectedCapFingerTarget
import OriginalQtSafeMatchedWindowTarget
import NativeWhitneyCapFingerSignedDoublesTarget
import ManifoldArcWholeMove
import CompactChartAmbientTarget
import ManifoldArcEuclideanCoordinates
import OriginalImmersionCapPairTarget
import OriginalMarkedTorusSphereTarget
import NativeWhitneySelectedCapFingerTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalQtCapFingerSphereQtWindow
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualThirdCoreTrack (nativeCrossing)
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualFixedSheetTransverseStep (SphereModel)
open CleanArcRealization (axis)
open ActualImmersionSelfPairs (selfPairs tangentTransport doublePointImages NativeSelfTransverse)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualNativeChartMixedCoefficient (nativeChartPlaneCoefficient complexSheetMatrix)
open ActualFiniteTripleExclusion (selfTriples)
open CoreReembedding

open ManifoldArcRealization (ArcModel ArcParameters arcSplit)
open RegularEmbeddedArcTube (ClosedArcTubeDomain)
open ActualNativeWhitneyPipingWholeArcTube (nativeWholeArcTubeRead)
open ActualCollarImmersionBridge (planeCoordinates)
open WholeWhitneyCollar (upper)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)

/-- A real same-F relative lens detour on the once-selected sphere-safe arc. -/
theorem sphere_qt_tail_of_enhanced_arc :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let K := closedBall (0 : ℂ) R
    let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
    let Qt := (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus
    ∀ (F g : ℂ → ieSet T v) (ι : Type) (S : CellBoundary 3 → ieSet T v)
      (s₀ : CellBoundary 3) (E : ι ≃ expandedSphereHits S g R) (iPair jPair : ι)
      (D : ProtectedOriginalSignedBoundaryData S g R E iPair jPair)
      (C : CorrectedOriginalWhitneyData D) (β βc : ℂ → ieSet T v)
      (G : ℝ → ℂ → ieSet T v) (Pmove Ocur : Set ℂ) (p y pNext yNext : ℂ)
      (t₀ : ℝ) (γNext : ℝ → ℂ),
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    let EnhancedArcRead := fun (βa : ℂ → ieSet T v) (pa ya : ℂ) (obstacles : Set ℂ) (γa : ℝ → ℂ) =>
      pipingArcAvoidanceRead D βa pa ya t₀ obstacles γa
    let TerminalTransport := fun (βc f : ℂ → ieSet T v) (G B₂ : ℝ → ℂ → ieSet T v)
      (Qw W : Set (ieSet T v)) (pNext yNext : ℂ) (Fs : Set ℂ) (γNext : ℝ → ℂ) =>
      let β₂ := B₂ 1
      let Γ₂ := β₂ ∘ γNext
      EnhancedArcRead β₂ pNext yNext Fs γNext ∧
      (∀ z ∈ complexLens, JFour.IsInteriorPoint (β₂ z)) ∧
      Γ₂ '' Icc (0 : ℝ) 1 ⊆ W ∩ (range S)ᶜ ∩ Qtᶜ ∧
      g '' K ⊆ f '' K ∪ Qw ∧
      (∀ t z x, x ∈ g '' K → (B₂ t z = x ↔ βc z = x)) ∧
      (∀ t z, βc z ∈ g '' K → (B₂ t) =ᶠ[𝓝 z] βc) ∧
      (∀ z, β₂ z ∈ W ↔ βc z ∈ W) ∧
      β₂ '' frontier complexLens ⊆ W ∧
      complexLens ∩ β₂ ⁻¹' W = complexLens \ {p} ∧
      (β₂ '' complexLens) ∩ W = β₂ '' complexLens \ {β₂ p} ∧
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₂ q.1 = f q.2} =
        {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = g q.2} \ {(p,y)} ∧
      β₂ pNext = f yNext ∧ β₂ (γNext 0) = f yNext ∧ β₂ (γNext 1) = f (D.Δ t₀) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, β₂ (γNext t) ∈ f '' K ↔ t = 0 ∨ t = 1) ∧
      (Γ₂ '' Icc (0 : ℝ) 1) ∩ (f '' K) = {f yNext,f (D.Δ t₀)} ∧
      K ∩ f ⁻¹' {β₂ (γNext 0)} = {yNext} ∧ K ∩ f ⁻¹' {β₂ (γNext 1)} = {D.Δ t₀} ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, f x = β₂ (γNext t) ↔ g x = β₂ (γNext t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ,
        g x = β₂ (γNext t) → ∀ s : ℝ, (G s) =ᶠ[𝓝 x] g) ∧
      (∀ h : f yNext = β₂ pNext,
        IsCompl (mfderiv IPlane JFour β₂ pNext).range
          (((tangentTransport h).toContinuousLinearMap.comp
            (mfderiv IPlane JFour f yNext)).range))
    let SphereQtTail := fun (βc f : ℂ → ieSet T v) (G : ℝ → ℂ → ieSet T v)
      (Pmove O₁ : Set ℂ) (W : Set (ieSet T v)) (pNext yNext : ℂ) (γNext : ℝ → ℂ) =>
      let Sfeet := {z : ℂ | z ∈ interior complexLens ∧ βc z ∈ range S}
      let Fs := {p} ∪ Sfeet
      let Qw := g '' Pmove ∪ f '' Pmove
      let Qstar := Qw ∪ range S
      let Γ := βc ∘ γNext
      Sfeet = {z : ℂ | z ∈ interior complexLens ∧ β z ∈ range S} ∧ Fs.Finite ∧
      EnhancedArcRead βc pNext yNext Fs γNext ∧
      Disjoint (Γ '' Icc (0 : ℝ) 1) (range S) ∧
      IsCompact Qstar ∧ Qstarᶜ = W ∩ (range S)ᶜ ∧ Disjoint Qstar (Γ '' Icc (0 : ℝ) 1) ∧
      ∃ (Tarc : PartialDiffeomorph ArcModel JFour ArcParameters (ieSet T v) ∞) (rArc : ℝ),
        nativeWholeArcTubeRead Γ Qstar Tarc rArc ∧
        ∃ As : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞,
          let Araw := arcSplit.toPartialDiffeomorph.trans Tarc
          (As : (ℂ × ℂ) → ieSet T v) = Araw ∧ (As.symm : ieSet T v → (ℂ × ℂ)) = Araw.symm ∧
          As.source = Araw.source ∩ Araw ⁻¹' Qstarᶜ ∧ As.target = Araw.target ∩ Qstarᶜ ∧
          As.target ⊆ Qstarᶜ ∧ As.target ⊆ W ∩ (range S)ᶜ ∧
          (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ As.source ∧ As (axis t) = Γ t ∧
            Γ t ∈ As.target ∧ As.symm (Γ t) = axis t) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, (fun u : ℝ => As (axis u)) =ᶠ[𝓝 t] Γ) ∧
          OriginalImmersionWitness T hT w F f ∧
          Qt ∩ (f '' K) = {f z₀} ∧ Qt ∩ (f '' K) ⊆ range S ∧
          ∃ qT₂ : CellBoundary 3 → ieSet T v,
            ContMDiff SphereModel JFour ∞ qT₂ ∧ range qT₂ = Qt ∧
            ∃ a₂ b₂ δ₂ : ℝ, 0 < a₂ ∧ a₂ < b₂ ∧ b₂ < 1 ∧ 0 < δ₂ ∧
              Disjoint ((βc ∘ γNext) '' (Icc 0 a₂ ∪ Icc b₂ 1)) Qt ∧
              cthickening δ₂ (axis '' Icc a₂ b₂) ⊆
                As.source ∩ As ⁻¹' ((f '' K ∪ βc '' frontier complexLens)ᶜ) ∧
              IsCompact (As '' cthickening δ₂ (axis '' Icc a₂ b₂)) ∧
              Disjoint (As '' cthickening δ₂ (axis '' Icc a₂ b₂))
                (f '' K ∪ βc '' frontier complexLens ∪ Qstar ∪ range S) ∧
              ∃ (P₂ : Set (ℂ × ℂ)) (Φ₂ : ℝ → ((ℂ × ℂ) ≃ₘ[ℝ] (ℂ × ℂ)))
                (H₂ : ℝ → Diffeomorph JFour JFour (ieSet T v) (ieSet T v) ∞),
                IsCompact P₂ ∧ P₂ ⊆ cthickening δ₂ (axis '' Icc a₂ b₂) ∧
                Disjoint P₂ (axis '' (Icc 0 a₂ ∪ Icc b₂ 1)) ∧
                ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => Φ₂ q.1 q.2) ∧
                ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => (Φ₂ q.1).symm q.2) ∧
                Φ₂ 0 = Diffeomorph.refl 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ) ∞ ∧
                (∀ t x, x ∉ P₂ → Φ₂ t x = x ∧ (Φ₂ t).symm x = x) ∧
                (∀ t, MapsTo (Φ₂ t) As.source As.source ∧ MapsTo (Φ₂ t).symm As.source As.source) ∧
                (∀ t x, (ManifoldArcRealization.arcSplitLinear (Φ₂ t x)).1 =
                  (ManifoldArcRealization.arcSplitLinear x).1) ∧
                ContMDiff ((𝓘(ℝ,ℝ)).prod JFour) JFour ∞ (fun q : ℝ × ieSet T v => H₂ q.1 q.2) ∧
                ContMDiff ((𝓘(ℝ,ℝ)).prod JFour) JFour ∞ (fun q : ℝ × ieSet T v => (H₂ q.1).symm q.2) ∧
                H₂ 0 = Diffeomorph.refl JFour (ieSet T v) ∞ ∧
                (∀ t x, H₂ t x = OpenPartialHomeomorph.extendById As.symm.toOpenPartialHomeomorph (Φ₂ t) x) ∧
                (∀ t x, (H₂ t).symm x = OpenPartialHomeomorph.extendById As.symm.toOpenPartialHomeomorph (Φ₂ t).symm x) ∧
                (∀ t x, x ∈ As.source → H₂ t (As x) = As (Φ₂ t x) ∧ (H₂ t).symm (As x) = As ((Φ₂ t).symm x)) ∧
                IsCompact (As '' P₂) ∧ As '' P₂ ⊆ W ∩ (range S)ᶜ ∧
                Disjoint (As '' P₂) (f '' K ∪ βc '' frontier complexLens ∪ Qstar ∪ range S) ∧
                (∀ t x, x ∉ As '' P₂ → H₂ t x = x ∧ (H₂ t).symm x = x) ∧
                (∀ t x, x ∈ f '' K ∪ βc '' frontier complexLens ∪ Qstar ∪ range S →
                  (fun y => H₂ t y) =ᶠ[𝓝 x] id ∧ (fun y => (H₂ t).symm y) =ᶠ[𝓝 x] id) ∧
                (∀ t s, s ∈ Icc 0 a₂ ∪ Icc b₂ 1 → H₂ t (βc (γNext s)) = βc (γNext s) ∧
                  (H₂ t).symm (βc (γNext s)) = βc (γNext s)) ∧
                (∀ s ∈ Icc (0 : ℝ) 1, H₂ 1 (βc (γNext s)) ∉ Qt) ∧
                ∃ (Csrc₂ : Set ℂ) (B₂ : ℝ → ℂ → ieSet T v),
                  Csrc₂ = complexLens ∩ βc ⁻¹' (As '' P₂) ∧
                  IsCompact Csrc₂ ∧ Csrc₂ ⊆ interior complexLens ∧
                  Continuous (fun q : ℝ × ℂ => B₂ q.1 q.2) ∧
                  (ContMDiff IPlane JFour ∞ βc →
                    ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => B₂ q.1 q.2)) ∧
                  ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => B₂ q.1 q.2) ∧
                  B₂ 0 = βc ∧
                  (∀ t z, z ∈ complexLens → B₂ t z = H₂ t (βc z)) ∧
                  (∀ t z, z ∉ Csrc₂ → B₂ t z = βc z) ∧
                  (∀ t z, z ∉ complexLens → B₂ t z = βc z) ∧
                  (∀ t z y, y ∈ f '' K ∪ Qstar ∪ range S → (B₂ t z = y ↔ βc z = y)) ∧
                  (∀ t z, βc z ∈ f '' K ∪ Qstar ∪ range S → (B₂ t) =ᶠ[𝓝 z] βc) ∧
                  (∀ t s, s ∈ Icc 0 a₂ ∪ Icc b₂ 1 → B₂ t (γNext s) = βc (γNext s)) ∧
                  (∀ t s, s ∈ Icc (0 : ℝ) 1 → B₂ t (γNext s) = H₂ t (βc (γNext s))) ∧
                  (∀ s ∈ Icc (0 : ℝ) 1, B₂ 1 (γNext s) ∉ Qt) ∧
                  IsCompact Qt ∧
                  ∃ hOpen₂ : IsOpen (Qstar ∪ Qt)ᶜ,
                    let Apost := As.trans (H₂ 1).toPartialDiffeomorph
                    ∃ A₂ : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞,
                      A₂ = ManifoldArcRealization.manifoldAmbientWindow Apost (Qstar ∪ Qt)ᶜ hOpen₂ ∧
                      Apost.source = As.source ∧
                      A₂.source = Apost.source ∩ Apost ⁻¹' (Qstar ∪ Qt)ᶜ ∧
                      A₂.target = Apost.target ∩ (Qstar ∪ Qt)ᶜ ∧
                      (∀ x, A₂ x = H₂ 1 (As x)) ∧
                      (∀ y, A₂.symm y = As.symm ((H₂ 1).symm y)) ∧
                      A₂.target ⊆ (Qstar ∪ Qt)ᶜ ∧ A₂.target ⊆ W ∩ (range S)ᶜ ∩ Qtᶜ ∧
                      (∀ s ∈ Icc (0 : ℝ) 1,
                        axis s ∈ A₂.source ∧ A₂ (axis s) = B₂ 1 (γNext s) ∧
                        B₂ 1 (γNext s) ∈ A₂.target ∧ A₂.symm (B₂ 1 (γNext s)) = axis s) ∧
                      ContMDiff IPlane JFour ∞ (B₂ 1) ∧
                      (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour (B₂ 1) z)) ∧
                      (∃ U₂ : Set ℂ, IsOpen U₂ ∧ Csrc₂ ⊆ U₂ ∧ IsCompact (closure U₂) ∧
                        closure U₂ ⊆ interior complexLens ∧
                        let O₂ := O₁ ∪ U₂
                        IsOpen O₂ ∧ IsCompact (closure O₂) ∧ closure O₂ ⊆ interior complexLens ∧
                          EqOn (B₂ 1) d (closure O₂)ᶜ) ∧
                      (∀ z ∈ frontier complexLens, (B₂ 1) =ᶠ[𝓝 z] βc) ∧
                      selfPairs (B₂ 1) complexLens = selfPairs βc complexLens ∧
                      {z : ℂ × ℂ | z.1 ∈ interior complexLens ∧ z.2 ∈ K ∧ B₂ 1 z.1 = f z.2} =
                        {z : ℂ × ℂ | z.1 ∈ interior complexLens ∧ z.2 ∈ K ∧ βc z.1 = f z.2} ∧
                      (∀ y ∈ Qstar ∪ range S, (B₂ 1) ⁻¹' {y} = βc ⁻¹' {y}) ∧
                      (∀ z, βc z ∈ f '' K → (B₂ 1) =ᶠ[𝓝 z] βc) ∧
                      TerminalTransport βc f G B₂ Qw W pNext yNext Fs γNext
    let Qw := g '' Pmove ∪ (G 1) '' Pmove
    let W := Qwᶜ
    let Sfeet := {z : ℂ | z ∈ interior complexLens ∧ βc z ∈ range S}
    let Fs := {p} ∪ Sfeet
    OriginalImmersionWitness T hT w F (G 1) →
    Continuous g → Continuous S → IsCompact Pmove → S s₀ = G 1 z₀ →
    IsOpen Ocur → IsCompact (closure Ocur) → closure Ocur ⊆ interior complexLens →
    EqOn βc d (closure Ocur)ᶜ → ContMDiff IPlane JFour ∞ βc →
    (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour βc z)) →
    (∀ z ∈ complexLens, JFour.IsInteriorPoint (βc z)) →
    p ∈ complexLens → yNext ∈ K → D.Δ t₀ ∈ K →
    Sfeet = {z : ℂ | z ∈ interior complexLens ∧ β z ∈ range S} → Fs.Finite →
    pipingArcAvoidanceRead D βc pNext yNext t₀ Fs γNext →
    Disjoint ((βc ∘ γNext) '' Icc (0 : ℝ) 1) (range S) →
    ((βc ∘ γNext) '' Icc (0 : ℝ) 1) ⊆ W →
    βc (γNext 0) = G 1 yNext → βc (γNext 1) = G 1 (D.Δ t₀) →
    (∀ t ∈ Icc (0 : ℝ) 1, βc (γNext t) ∈ (G 1) '' K ↔ t = 0 ∨ t = 1) →
    K ∩ (G 1) ⁻¹' {βc (γNext 0)} = {yNext} →
    K ∩ (G 1) ⁻¹' {βc (γNext 1)} = {D.Δ t₀} →
    (∀ h : G 1 yNext = βc pNext,
      IsCompl (mfderiv IPlane JFour βc pNext).range
        (((tangentTransport h).toContinuousLinearMap.comp
          (mfderiv IPlane JFour (G 1) yNext)).range)) →
    βc '' frontier complexLens ⊆ W →
    complexLens ∩ βc ⁻¹' W = complexLens \ {p} →
    {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ βc q.1 = G 1 q.2} =
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = g q.2} \ {(p,y)} →
    (∀ q ∈ W, ∀ x : ℂ, G 1 x = q ↔ g x = q) →
    (∀ q ∈ W, ∀ x : ℂ, g x = q → ∀ t : ℝ, G t =ᶠ[𝓝 x] g) →
    SphereQtTail βc (G 1) G Pmove Ocur W pNext yNext γNext := by
  classical
  intro T hT w
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  let K := closedBall (0 : ℂ) R
  dsimp only
  intro F g ι S s₀ E iPair jPair D C β βc G Pmove Ocur p y pNext yNext t₀ γNext
    hWitness hgCont hSCont hPCompact hUnit hOpen hCompact hSupport hOff hSmooth hRank hInterior
    hpLens hyNext hExit hFeetEq hFsFinite hArc hSphereDisj hTraceW hStart hEnd hCapIff
    hStartFibre hExitFibre hCurrentCompl hFrontW hSourceW hOldDeletion hWFibre hWGerm
  let Qw := g '' Pmove ∪ (G 1) '' Pmove
  let W := Qwᶜ
  let Sfeet := {z : ℂ | z ∈ interior complexLens ∧ βc z ∈ range S}
  let Fs := {p} ∪ Sfeet
  let Qstar := Qw ∪ range S
  have hfSmooth : ContMDiff IPlane JFour ∞ (G 1) := hWitness.2.2.2.1
  have hQCompact : IsCompact Qstar :=
    ((hPCompact.image hgCont).union (hPCompact.image hfSmooth.continuous)).union (isCompact_range hSCont)
  have hQComplement : Qstarᶜ = W ∩ (range S)ᶜ := by
    exact compl_union Qw (range S)
  have hQDisj : Disjoint Qstar ((βc ∘ γNext) '' Icc (0 : ℝ) 1) := by
    apply disjoint_left.mpr
    intro x hx htrace
    rcases hx with hx | hx
    · exact hTraceW htrace hx
    · exact disjoint_left.mp hSphereDisj htrace hx
  obtain ⟨Tarc,rArc,hTube,As,hAs,hAsI,hAsSource,hAsTarget,hAsSafe,hAsAxis,hAsGerm⟩ :=
    ActualOriginalQtCapFingerCurrentMatchedWindow.ambient_window_of_fresh_piping_arc
      (ieSet T v) ι S g R E iPair jPair D βc pNext yNext t₀ Fs γNext hArc hInterior
      Qstar hQCompact hQDisj
  have hAsWSafe : As.target ⊆ W ∩ (range S)ᶜ := by
    rw [← hQComplement]
    exact hAsSafe
  refine ⟨hFeetEq,hFsFinite,hArc,hSphereDisj,hQCompact,hQComplement,hQDisj,
    Tarc,rArc,hTube,As,hAs,hAsI,hAsSource,hAsTarget,hAsSafe,hAsWSafe,hAsAxis,hAsGerm,?_⟩
  have hArcFields := hArc
  obtain ⟨_,_,_,hγSmooth,_,hγInterior,_,_,_,_,_,hWholeFibre,_⟩ := hArcFields
  have hγCont : Continuous γNext := hγSmooth.continuous
  have hγInteriorOpen : ∀ t ∈ Ioo (0 : ℝ) 1, γNext t ∈ interior complexLens :=
    fun t ht => hγInterior t ⟨ht.1.le,ht.2⟩
  obtain ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,hNext⟩ :=
    ActualOriginalRelativeLensGeometry.originalRelativeLensGeometryTarget_holds
      T hT w F (G 1) hWitness S s₀ βc (lowerTwistActualDisk D.β C.Ψ C.δ C.m) Ocur γNext Qstar As
      hOpen hCompact hSupport hOff hSmooth hRank hQCompact hUnit hSmooth.continuous hγCont
      subset_union_right hAsSafe (fun t ht => ⟨(hAsAxis t ht).1,(hAsAxis t ht).2.1⟩)
      hγInteriorOpen hWholeFibre hCapIff
  refine ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,?_⟩
  obtain ⟨a,b,δ,ha,hab,hb,hδ,hEnds,hRoom,hRoomC,hRoomD,hNext⟩ := hNext
  refine ⟨a,b,δ,ha,hab,hb,hδ,hEnds,hRoom,hRoomC,hRoomD,?_⟩
  obtain ⟨P,Φ,H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,hH,hHI,hH0,hFormula,hIFormula,
    hConjugate,hPhysicalC,hPhysicalD,hOutside,hGerms,hEndFixed,hFinal,hNext⟩ := hNext
  have hPhysicalSafe : As '' P ⊆ W ∩ (range S)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩
    exact hAsWSafe (As.map_source (hRoom (hPRoom hx)).1)
  refine ⟨P,Φ,H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,hH,hHI,hH0,hFormula,hIFormula,
    hConjugate,hPhysicalC,hPhysicalSafe,hPhysicalD,hOutside,hGerms,hEndFixed,hFinal,?_⟩
  obtain ⟨Csrc,B,hCDef,hC,hCInt,hB,hBS,hB0,hBOn,hBOff,hBOutside,hBFibre,hBGerm,hBEnds,hBArc,hBQt,hQtC,hNext⟩ := hNext
  refine ⟨Csrc,B,hCDef,hC,hCInt,hB,hBS,hBS hSmooth,hB0,hBOn,hBOff,hBOutside,hBFibre,hBGerm,hBEnds,hBArc,hBQt,hQtC,?_⟩
  obtain ⟨hOpen₂,AQt,hAQt,hA₁Source,hAQSource,hAQTarget,hAQ,hAQInv,hAQSafe,hAQAxis,hB₁S,hB₁Rank,
    hO₂,hFront,hSelf,hMixedEq,hProtected,hCapGerm⟩ := hNext
  have hSafeFinal : AQt.target ⊆ W ∩ (range S)ᶜ ∩
      ((ieMarkedChart T v hT j).toPartialEquiv '' unitTorus)ᶜ := by
    intro x hx
    have hh := hAQSafe hx
    exact ⟨hQComplement ▸ (fun hq => hh (Or.inl hq)), fun hqt => hh (Or.inr hqt)⟩
  have hTraceSafe : ((B 1) ∘ γNext) '' Icc (0 : ℝ) 1 ⊆ W ∩ (range S)ᶜ ∩
      ((ieMarkedChart T v hT j).toPartialEquiv '' unitTorus)ᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    exact hSafeFinal (hAQAxis t ht).2.2.1
  refine ⟨hOpen₂,AQt,hAQt,hA₁Source,hAQSource,hAQTarget,hAQ,hAQInv,hAQSafe,hSafeFinal,
    hAQAxis,hB₁S,hB₁Rank,hO₂,hFront,hSelf,hMixedEq,hProtected,hCapGerm,?_⟩
  exact terminal_transport_of_protected_detour (ieSet T v) ι S g R E iPair jPair D
    β βc (G 1) G B Qw ((ieMarkedChart T v hT j).toPartialEquiv '' unitTorus)
    p y pNext yNext t₀ Fs γNext (H 1) hArc hB₁S hInterior (hBOn 1) (hBArc 1)
    hBFibre hBGerm hTraceSafe hpLens hFrontW hSourceW hOldDeletion hWFibre hWGerm
    hyNext hExit hStart hEnd hCapIff hStartFibre hExitFibre hCurrentCompl

end Poincare4D.ActualOriginalQtCapFingerSphereQtWindow

#print axioms Poincare4D.ActualOriginalQtCapFingerSphereQtWindow.sphere_qt_tail_of_enhanced_arc
