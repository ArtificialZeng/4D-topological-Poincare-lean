import OriginalAccumulatedCapFingerStepTarget

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalAccumulatedCapFingerStep
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualFixedSheetTransverseStep (SphereModel)
open CleanArcRealization (axis)
open ActualImmersionSelfPairs (selfPairs tangentTransport)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualNativeWhitneyPipingWholeArcTube (nativeWholeArcTubeRead)
open ManifoldArcRealization (ArcModel ArcParameters arcSplit)
open RegularEmbeddedArcTube (ClosedArcTubeDomain)
open ActualCollarImmersionBridge (planeCoordinates)
open WholeWhitneyCollar (upper)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)

open ActualImmersionSelfPairs (doublePointImages NativeSelfTransverse)
open ActualFiniteTripleExclusion (selfTriples)
open ActualNativeChartMixedCoefficient (nativeChartPlaneCoefficient)
open CoreReembedding

def originalAccumulatedCapFingerStepFullLiteralTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let K := closedBall (0 : ℂ) R
    let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
    let Qt := (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus
    ∀ (F g : ℂ → ieSet T v), OriginalImmersionWitness T hT w F g →
    ∀ (ι : Type) (S : CellBoundary 3 → ieSet T v) (s₀ : CellBoundary 3)
      (E : ι ≃ expandedSphereHits S g R) (i j : ι)
      (D : ProtectedOriginalSignedBoundaryData S g R E i j)
      (C : CorrectedOriginalWhitneyData D) (β₀ : ℂ → ieSet T v) (t₀ : ℝ),
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    Continuous S → S s₀ = g z₀ →
    (
  let K := closedBall (0 : ℂ) R
  let M₀ := {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ β₀ a.1 = g a.2}
  (∀ z ∈ frontier complexLens, ∀ x ∈ complexLens, β₀ z = β₀ x → z = x) ∧
  (selfPairs β₀ complexLens).Finite ∧ M₀.Finite ∧
  (∀ z ∈ interior complexLens, ∀ x ∈ K, β₀ z = g x →
    x ∈ ball (0 : ℂ) R ∧
    (∀ x' ∈ K, g x' = g x → x' = x) ∧
    (∀ z' ∈ complexLens, β₀ z' = β₀ z → z' = z)) ∧
  (∀ z ∈ interior complexLens, ∀ x ∈ K, ∀ h : g x = β₀ z,
    IsCompl (mfderiv IPlane JFour β₀ z).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g x)).range)) ∧
  {z : ℂ | z ∈ interior complexLens ∧ β₀ z ∈ range S}.Finite ∧
  Disjoint (β₀ '' interior complexLens) (range S ∩ (g '' K))
    ) →
    t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) →
    D.Δ t₀ ∈ ball (0 : ℂ) R →
    (∀ x ∈ K, g x = g (D.Δ t₀) → x = D.Δ t₀) →
    ∀ (s : CapFingerState (ieSet T v)),
    (let s := s;
  let K := closedBall (0 : ℂ) R
  let M₀ := {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ β₀ a.1 = g a.2}
  let Mcur := {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ s.β a.1 = s.f a.2}
  let Wacc := (g '' s.Pacc ∪ s.f '' s.Pacc)ᶜ
  OriginalImmersionWitness T hT w F s.f ∧ IsOpen s.O ∧ IsCompact (closure s.O) ∧
  closure s.O ⊆ interior complexLens ∧ EqOn s.β d (closure s.O)ᶜ ∧
  ContMDiff IPlane JFour ∞ s.β ∧
  (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour s.β z)) ∧
  (∀ z ∈ complexLens, JFour.IsInteriorPoint (s.β z)) ∧
  (∀ z ∈ complexLens, ∀ x ∈ complexLens, s.β z = s.β x ↔ β₀ z = β₀ x) ∧
  (∀ z q, q ∈ g '' K ∪ range S → (s.β z = q ↔ β₀ z = q)) ∧
  (∀ z, β₀ z ∈ g '' K → s.β =ᶠ[𝓝 z] β₀) ∧
  (∀ z, β₀ z ∈ range S → s.β =ᶠ[𝓝 z] β₀) ∧
  (∀ z ∈ frontier complexLens, s.β =ᶠ[𝓝 z] β₀) ∧
  IsCompact s.Pacc ∧ s.Pacc ⊆ ball (0 : ℂ) R ∧ EqOn s.f g s.Paccᶜ ∧
  s.Removed ⊆ M₀ ∧ s.Removed.Finite ∧ Mcur = M₀ \ s.Removed ∧
  complexLens ∩ s.β ⁻¹' Wacc = complexLens \ (Prod.fst '' s.Removed) ∧
  (∀ x q, q ∈ range S ∪ Qt → (s.f x = q ↔ g x = q)) ∧
  s.addedPairs.Finite ∧ s.addedImages.Finite ∧
  selfPairs s.f K = selfPairs g K ∪ s.addedPairs ∧
  doublePointImages s.f K = doublePointImages g K ∪ s.addedImages ∧
  Disjoint s.addedPairs (selfPairs g K) ∧
  Disjoint s.addedImages (doublePointImages g K) ∧
  s.addedImages ⊆ s.f '' s.Pacc ∧
  selfTriples s.f K = selfTriples g K ∧
  (NativeSelfTransverse g K → NativeSelfTransverse s.f K)
      ) →
    ∀ p y : ℂ, (p,y) ∈ {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ s.β q.1 = s.f q.2} →
    ∃ s' : CapFingerState (ieSet T v),
      (let s := s';
  let K := closedBall (0 : ℂ) R
  let M₀ := {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ β₀ a.1 = g a.2}
  let Mcur := {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ s.β a.1 = s.f a.2}
  let Wacc := (g '' s.Pacc ∪ s.f '' s.Pacc)ᶜ
  OriginalImmersionWitness T hT w F s.f ∧ IsOpen s.O ∧ IsCompact (closure s.O) ∧
  closure s.O ⊆ interior complexLens ∧ EqOn s.β d (closure s.O)ᶜ ∧
  ContMDiff IPlane JFour ∞ s.β ∧
  (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour s.β z)) ∧
  (∀ z ∈ complexLens, JFour.IsInteriorPoint (s.β z)) ∧
  (∀ z ∈ complexLens, ∀ x ∈ complexLens, s.β z = s.β x ↔ β₀ z = β₀ x) ∧
  (∀ z q, q ∈ g '' K ∪ range S → (s.β z = q ↔ β₀ z = q)) ∧
  (∀ z, β₀ z ∈ g '' K → s.β =ᶠ[𝓝 z] β₀) ∧
  (∀ z, β₀ z ∈ range S → s.β =ᶠ[𝓝 z] β₀) ∧
  (∀ z ∈ frontier complexLens, s.β =ᶠ[𝓝 z] β₀) ∧
  IsCompact s.Pacc ∧ s.Pacc ⊆ ball (0 : ℂ) R ∧ EqOn s.f g s.Paccᶜ ∧
  s.Removed ⊆ M₀ ∧ s.Removed.Finite ∧ Mcur = M₀ \ s.Removed ∧
  complexLens ∩ s.β ⁻¹' Wacc = complexLens \ (Prod.fst '' s.Removed) ∧
  (∀ x q, q ∈ range S ∪ Qt → (s.f x = q ↔ g x = q)) ∧
  s.addedPairs.Finite ∧ s.addedImages.Finite ∧
  selfPairs s.f K = selfPairs g K ∪ s.addedPairs ∧
  doublePointImages s.f K = doublePointImages g K ∪ s.addedImages ∧
  Disjoint s.addedPairs (selfPairs g K) ∧
  Disjoint s.addedImages (doublePointImages g K) ∧
  s.addedImages ⊆ s.f '' s.Pacc ∧
  selfTriples s.f K = selfTriples g K ∧
  (NativeSelfTransverse g K → NativeSelfTransverse s.f K)
      ) ∧
      (let X := ieSet T v; let before := s; let after := s';
       let exitLens := planeCoordinates.symm (upper t₀); let exitCap := D.Δ t₀;
  let K := closedBall (0 : ℂ) R
  let Bacc := g '' before.Pacc ∪ before.f '' before.Pacc
  let Qsafe := (Bacc ∪ range S) ∪ Qt
  ∃ (γ : ℝ → ℂ) (U : Set ℂ)
    (Hβ : ℝ → Diffeomorph JFour JFour X X ∞) (B : ℝ → ℂ → X)
    (A₂ Ewin : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞)
    (a b : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
    (Rsrc r : ℝ) (hr : 0 < r) (Pnew : Set ℂ) (G : ℝ → ℂ → X),
    γ 0 = p ∧ γ 1 = exitLens ∧ Injective γ ∧ ContDiff ℝ ∞ γ ∧
    (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ interior complexLens) ∧
    IsOpen U ∧ IsCompact (closure U) ∧ closure U ⊆ interior complexLens ∧
    after.O = before.O ∪ U ∧ after.β = B 1 ∧ B 0 = before.β ∧
    ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => B q.1 q.2) ∧
    Hβ 0 = Diffeomorph.refl JFour X ∞ ∧
    (∀ t z, z ∈ complexLens → B t z = Hβ t (before.β z)) ∧
    (∀ t z, z ∉ complexLens → B t z = before.β z) ∧
    (∀ t z q, q ∈ before.f '' K ∪ Bacc ∪ range S → (B t z = q ↔ before.β z = q)) ∧
    (∀ t z, before.β z ∈ before.f '' K ∪ Bacc ∪ range S → B t =ᶠ[𝓝 z] before.β) ∧
    A₂.target ⊆ Qsafeᶜ ∧ Ewin.target ⊆ A₂.target ∧
    (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ A₂.source ∧ A₂ (axis t) = after.β (γ t) ∧
      after.β (γ t) ∈ A₂.target ∧ A₂.symm (after.β (γ t)) = axis t) ∧
    (0 : ℂ) ∈ a.target ∧ (0 : ℂ) ∈ b.target ∧ a.symm 0 = y ∧ b.symm 0 = exitCap ∧
    a.source ⊆ ball (0 : ℂ) R ∧ b.source ⊆ ball (0 : ℂ) R ∧ Disjoint a.source b.source ∧
    Disjoint a.source (before.f ⁻¹' (after.β '' frontier complexLens)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ Ewin.source ∧ Ewin (axis t) = after.β (γ t) ∧
      after.β (γ t) ∈ Ewin.target ∧ Ewin.symm (after.β (γ t)) = axis t) ∧
    K ∩ before.f ⁻¹' Ewin.target ⊆ a.source ∪ b.source ∧
    (∀ x ∈ a.source, startAxis (a x) ∈ Ewin.source ∧ before.f x = Ewin (startAxis (a x))) ∧
    (∀ x ∈ b.source, exitAxis (b x) ∈ Ewin.source ∧ before.f x = Ewin (exitAxis (b x))) ∧
    (∀ z ∈ complexLens, after.β z ∈ Ewin.target →
      ∃ v : ℂ, (v,0) ∈ Ewin.source ∧ v.re ≤ 1 ∧ after.β z = Ewin (v,0)) ∧
    (∀ z ∈ interior complexLens, ∀ x ∈ a.source ∩ K,
      after.β z = before.f x → z = p ∧ x = y) ∧
    0 < Rsrc ∧ 4*r < Rsrc ∧ r < 1 ∧
    closedBall (0 : ℂ) Rsrc ⊆ a.target ∩ b.target ∧
    (∀ s ∈ Icc (0 : ℝ) (1+r^2), ∀ w : ℂ, ‖w‖ ≤ 4*r → ((s : ℂ),w) ∈ Ewin.source) ∧
    Pnew = a.symm '' closedBall (0 : ℂ) (4*r) ∧ IsCompact Pnew ∧ Pnew ⊆ a.source ∧
    y ∈ Pnew ∧ Disjoint Pnew before.Pacc ∧
    after.Pacc = before.Pacc ∪ Pnew ∧ after.Removed = insert (p,y) before.Removed ∧
    (p,y) ∉ before.Removed ∧ after.f = G 1 ∧ G 0 = before.f ∧
    ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => G q.1 q.2) ∧
    (∀ t, EqOn (G t) before.f Pnewᶜ) ∧ (∀ t, EqOn (G t) g after.Paccᶜ) ∧
    EqOn after.f before.f before.Pacc ∧ EqOn before.f g Pnew ∧
    (∀ t x, x ∈ K → Injective (mfderiv IPlane JFour (G t) x) ∧ JFour.IsInteriorPoint (G t x)) ∧
    (∀ t x, x ∈ a.source →
      StraightArcCassonMove.move r hr t (a x) ∈ Ewin.source ∧
      G t x = Ewin (StraightArcCassonMove.move r hr t (a x))) ∧
    (∀ t, Disjoint ((G t) '' Pnew) Qsafe) ∧
    (∀ t x q, q ∈ Qsafe → (G t x = q ↔ before.f x = q)) ∧
    (∀ t x, before.f x ∈ Qsafe → G t =ᶠ[𝓝 x] before.f) ∧
    (∀ x ∈ K, ∀ z ∈ complexLens, after.f x = after.β z ↔ x ∉ a.source ∧ before.f x = after.β z) ∧
    {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ after.β q.1 = after.f q.2} =
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ before.β q.1 = before.f q.2} \ {(p,y)} ∧
    let uPlus := a.symm (r : ℂ)
    let uMinus := a.symm ((-r : ℝ) : ℂ)
    let vPlus := b.symm ((r : ℂ) * Complex.I)
    let vMinus := b.symm (((-r : ℝ) : ℂ) * Complex.I)
    let qPlus := Ewin (1, (r : ℂ))
    let qMinus := Ewin (1, ((-r : ℝ) : ℂ))
    let newPairs : Set (ℂ × ℂ) := {(uPlus,vPlus), (vPlus,uPlus), (uMinus,vMinus), (vMinus,uMinus)}
    let newImages : Set X := {qPlus,qMinus}
    uPlus ∈ K ∧ uMinus ∈ K ∧ vPlus ∈ K ∧ vMinus ∈ K ∧
    uPlus ≠ uMinus ∧ uPlus ≠ vPlus ∧ uPlus ≠ vMinus ∧
    uMinus ≠ vPlus ∧ uMinus ≠ vMinus ∧ vPlus ≠ vMinus ∧ qPlus ≠ qMinus ∧
    after.f uPlus = qPlus ∧ after.f vPlus = qPlus ∧ after.f uMinus = qMinus ∧ after.f vMinus = qMinus ∧
    K ∩ after.f ⁻¹' {qPlus} = {uPlus,vPlus} ∧ K ∩ after.f ⁻¹' {qMinus} = {uMinus,vMinus} ∧
    after.addedPairs = before.addedPairs ∪ newPairs ∧
    after.addedImages = before.addedImages ∪ newImages ∧
    selfPairs after.f K = selfPairs before.f K ∪ newPairs ∧
    doublePointImages after.f K = doublePointImages before.f K ∪ newImages ∧
    Disjoint newPairs (selfPairs before.f K) ∧
    Disjoint newImages (doublePointImages before.f K ∪ (Qsafe ∪ after.β '' complexLens)) ∧
    selfTriples after.f K = selfTriples before.f K ∧
    (NativeSelfTransverse before.f K → NativeSelfTransverse after.f K) ∧
    (∀ x y : ℂ, (x,y) ∈ newPairs → ∀ h : after.f x = after.f y,
      IsCompl (mfderiv IPlane JFour after.f x).range
        (((tangentTransport h.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour after.f y)).range)) ∧
    ∃ (hPlus : after.f uPlus = after.f vPlus) (hMinus : after.f uMinus = after.f vMinus),
      let c := Ewin.symm
      let sigmaPlus := nativeChartPlaneCoefficient c after.f after.f uPlus vPlus hPlus
      let sigmaMinus := nativeChartPlaneCoefficient c after.f after.f uMinus vMinus hMinus
      (sigmaPlus = 1 ∨ sigmaPlus = -1) ∧ sigmaMinus = -sigmaPlus ∧
      nativeChartPlaneCoefficient c after.f after.f vPlus uPlus hPlus.symm = sigmaPlus ∧
      nativeChartPlaneCoefficient c after.f after.f vMinus uMinus hMinus.symm = sigmaMinus
      ) ∧
      ({q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ s'.β q.1 = s'.f q.2}).ncard + 1 = ({q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ s.β q.1 = s.f q.2}).ncard

theorem originalAccumulatedCapFingerStep_full_literal_iff :
    originalAccumulatedCapFingerStepTarget ↔ originalAccumulatedCapFingerStepFullLiteralTarget := Iff.rfl

end Poincare4D.ActualOriginalAccumulatedCapFingerStep
