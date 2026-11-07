import OriginalAccumulatedSphereQtMatchedWindowTarget
import AccumulatedSphereSafeArcTarget
import AccumulatedSuppliedMatchTarget
import OriginalRelativeLensGeometryTarget
import NativeWhitneyPipingWholeArcTubeTarget

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow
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

def originalAccumulatedSphereQtMatchedWindowFullLiteralTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let K := closedBall (0 : ℂ) R
    let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
    let Qt := (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus
    ∀ (F g f : ℂ → ieSet T v), OriginalImmersionWitness T hT w F g →
    OriginalImmersionWitness T hT w F f →
    ∀ (ι : Type) (S : CellBoundary 3 → ieSet T v) (s₀ : CellBoundary 3)
      (E : ι ≃ expandedSphereHits S g R) (i j : ι)
      (D : ProtectedOriginalSignedBoundaryData S g R E i j)
      (C : CorrectedOriginalWhitneyData D)
      (β₀ βcur : ℂ → ieSet T v) (Ocur Pacc : Set ℂ)
      (Removed : Set (ℂ × ℂ)) (p y : ℂ) (t₀ : ℝ),
    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    let M₀ := {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ β₀ a.1 = g a.2}
    let Mcur := {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ βcur a.1 = f a.2}
    let Z := Prod.fst '' Removed
    let Bacc := g '' Pacc ∪ f '' Pacc
    let Wacc := Baccᶜ
    let Sfeet := {z : ℂ | z ∈ interior complexLens ∧ βcur z ∈ range S}
    let Fs := Z ∪ Sfeet
    let Qstar := Bacc ∪ range S
    let Qsafe := Qstar ∪ Qt
    let Wsafe := Wacc ∩ (range S)ᶜ ∩ Qtᶜ
    let yₑ := D.Δ t₀
    let TransportTail := fun (B : ℝ → ℂ → ieSet T v) (γ : ℝ → ℂ) =>
      let β₂ := B 1
      let Γ₂ := β₂ ∘ γ
      (let q := planeCoordinates.symm (upper t₀)
       let cap := g '' closedBall (0 : ℂ) R
       γ 0 = p ∧ γ 1 = q ∧ Injective γ ∧ ContDiff ℝ ∞ γ ∧
       (∀ t : ℝ, deriv γ t ≠ 0) ∧
       (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ interior complexLens) ∧
       deriv (pipingUpperHeight ∘ γ) 1 =
         (planeCoordinates (deriv γ 1)).2 - (1-2*t₀)*(planeCoordinates (deriv γ 1)).1 ∧
       0 < deriv (pipingUpperHeight ∘ γ) 1 ∧
       ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (β₂ ∘ γ) ∧
       (∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour (β₂ ∘ γ) t (1 : ℝ) ≠ 0) ∧
       IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 => β₂ (γ t.val)) ∧
       (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ complexLens, β₂ w = β₂ (γ t) → w = γ t) ∧
       β₂ (γ 0) = g y ∧ β₂ (γ 1) = g (D.Δ t₀) ∧
       (∀ t ∈ Icc (0 : ℝ) 1, β₂ (γ t) ∈ cap ↔ t = 0 ∨ t = 1) ∧
       (β₂ ∘ γ) '' Icc (0 : ℝ) 1 ∩ cap = {g y,g (D.Δ t₀)} ∧
       (∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ Fs)) ∧
      (∀ z ∈ complexLens, JFour.IsInteriorPoint (β₂ z)) ∧
      Γ₂ '' Icc (0 : ℝ) 1 ⊆ Wsafe ∧
      (∀ t z q, q ∈ g '' K ∪ range S → (B t z = q ↔ β₀ z = q)) ∧
      (∀ t z, β₀ z ∈ g '' K ∪ range S → (B t) =ᶠ[𝓝 z] β₀) ∧
      (∀ z ∈ frontier complexLens, β₂ =ᶠ[𝓝 z] β₀) ∧
      (∀ t, EqOn (B t) β₀ Z) ∧ β₂ '' Z = β₀ '' Z ∧
      (∀ z, β₂ z ∈ Wacc ↔ βcur z ∈ Wacc) ∧
      β₂ '' frontier complexLens ⊆ Wacc ∧
      complexLens ∩ β₂ ⁻¹' Wacc = complexLens \ Z ∧
      (β₂ '' complexLens) ∩ Wacc = (β₂ '' complexLens) \ (β₂ '' Z) ∧
      (∀ z ∈ complexLens, ∀ x ∈ complexLens, β₂ z = β₂ x ↔ β₀ z = β₀ x) ∧
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₂ q.1 = f q.2} = M₀ \ Removed ∧
      β₂ p = f y ∧ β₂ (γ 0) = f y ∧ β₂ (γ 1) = f yₑ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, β₂ (γ t) ∈ f '' K ↔ t = 0 ∨ t = 1) ∧
      (Γ₂ '' Icc (0 : ℝ) 1) ∩ (f '' K) = {f y, f yₑ} ∧
      K ∩ f ⁻¹' {β₂ (γ 0)} = {y} ∧ K ∩ f ⁻¹' {β₂ (γ 1)} = {yₑ} ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, f x = β₂ (γ t) ↔ g x = β₂ (γ t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, g x = β₂ (γ t) → f =ᶠ[𝓝 x] g) ∧
      (∀ h : f y = β₂ p, IsCompl (mfderiv IPlane JFour β₂ p).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).range))
    let MatchTail := fun (β₂ : ℂ → ieSet T v) (γ : ℝ → ℂ)
      (A₂ : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞) =>
      let Γ := β₂ ∘ γ
      ∃ (c : ℝ) (σ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞) (V : Set ℂ)
        (dLens : OpenPartialHomeomorph complexLens {z : ℂ // z.re ≤ 1}),
        c ≠ 0 ∧ ContDiff ℝ ∞ (σ : ℂ → ℂ) ∧
        IsOpen V ∧ V ⊆ σ.source ∧ Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ V ∧
        (∀ t : ℝ, σ (t : ℂ) = γ t) ∧
        ((fun u : ℝ => σ (1 + (u : ℂ) * Complex.I)) =ᶠ[𝓝 0]
          fun u => planeCoordinates.symm (upper (t₀ + c*u))) ∧
        (∀ z ∈ V, σ z ∈ complexLens ↔ z.re ≤ 1) ∧
        dLens.source = Subtype.val ⁻¹' (σ '' V) ∧ dLens.target = Subtype.val ⁻¹' V ∧
        (∀ x ∈ dLens.source, (dLens x).val = σ.symm x.val ∧ σ (dLens x).val = x.val) ∧
        (∀ z ∈ dLens.target, (dLens.symm z).val = σ z.val ∧ σ.symm (dLens.symm z).val = z.val) ∧
        let ψ : ℂ → ℂ := fun z => D.Δ (t₀ + c*z.re) + z.im • (Complex.I * deriv D.Δ t₀)
        let βs := β₂ ∘ σ
        let f₀ := fun z : ℂ => f (y + z)
        let f₁ := f ∘ ψ
        ∃ Ψ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞,
          (0 : ℂ) ∈ Ψ.source ∧ Ψ 0 = yₑ ∧ Ψ.symm yₑ = 0 ∧
          Ψ.target ⊆ D.WD ∩ (ball (0 : ℂ) R ∩ Paccᶜ) ∧ EqOn Ψ ψ Ψ.source ∧
          EqOn (f ∘ ψ) (g ∘ ψ) Ψ.source ∧ ContMDiffOn IPlane JFour ∞ f₁ Ψ.source ∧
          (∀ x ∈ Ψ.target, f₁ (Ψ.symm x) = f x) ∧ f₁ 0 = βs 1 ∧
          f₁ =ᶠ[𝓝 0] (g ∘ ψ) ∧ mfderiv IPlane JFour f₁ 0 = mfderiv IPlane JFour (g ∘ ψ) 0 ∧
          (∀ᶠ u : ℝ in 𝓝 0, f₁ (u : ℂ) = βs (1 + (u : ℂ)*Complex.I)) ∧
          mfderiv IPlane JFour f₁ 0 Complex.I ∉ (mfderiv IPlane JFour βs 1).toLinearMap.range ∧
          ∃ (L : ℂ ≃L[ℝ] ℂ) (M : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞) (δM : ℝ),
            0 < δM ∧ M.target ⊆ A₂.target ∧
            ((fun z : ℂ => M (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] βs) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ M.source ∧ M (axis t) = Γ t ∧
              Γ t ∈ M.target ∧ M.symm (Γ t) = axis t) ∧
            cthickening δM (axis '' Icc (0 : ℝ) 1) ⊆ M.source ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, ∀ w : ℂ,
              max |u| ‖w‖ ≤ δM → ((⟨t,u⟩ : ℂ),w) ∈ M.source) ∧
            (∀ᶠ w : ℂ in 𝓝 0, startAxis w ∈ M.source ∧ M (startAxis w) = f₀ (L w)) ∧
            (∀ᶠ z : ℂ in 𝓝 0, exitAxis z ∈ M.source ∧ M (exitAxis z) = f₁ z) ∧
            ∃ (a b : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
              (Ewin : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞),
              Ewin.source ⊆ M.source ∧ Ewin.target ⊆ M.target ∧ Ewin.target ⊆ Qsafeᶜ ∧
              (Ewin : (ℂ × ℂ) → (ieSet T v)) = M ∧ (Ewin.symm : (ieSet T v) → (ℂ × ℂ)) = M.symm ∧
              (0 : ℂ) ∈ a.target ∧ (0 : ℂ) ∈ b.target ∧ a.symm 0 = y ∧ b.symm 0 = yₑ ∧
              a.source ⊆ ball (0 : ℂ) R ∧ b.source ⊆ ball (0 : ℂ) R ∧ Disjoint a.source b.source ∧
              Disjoint a.source (f ⁻¹' (β₂ '' frontier complexLens)) ∧
              (∀ x ∈ a.source, a x = L.symm (x - y)) ∧
              (∀ z : ℂ, a.symm z = y + L z) ∧
              (∀ x ∈ b.source, b x = Ψ.symm x) ∧ (∀ z : ℂ, b.symm z = Ψ z) ∧
              (∀ z ∈ interior complexLens, ∀ x ∈ a.source ∩ K, β₂ z = f x → z = p ∧ x = y) ∧
              (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ Ewin.source ∧ Ewin (axis t) = Γ t ∧
                Γ t ∈ Ewin.target ∧ Ewin.symm (Γ t) = axis t) ∧
              K ∩ f ⁻¹' Ewin.target ⊆ a.source ∪ b.source ∧
              (∀ x ∈ a.source, startAxis (a x) ∈ Ewin.source ∧ f x = Ewin (startAxis (a x))) ∧
              (∀ x ∈ b.source, exitAxis (b x) ∈ Ewin.source ∧ f x = Ewin (exitAxis (b x))) ∧
              ((fun z : ℂ => Ewin (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] βs) ∧
              ∀ z ∈ complexLens, β₂ z ∈ Ewin.target →
                z ∈ σ '' V ∧ ∃ v ∈ V, v.re ≤ 1 ∧ σ v = z ∧
                  (v,0) ∈ Ewin.source ∧ β₂ z = Ewin (v,0)
    closure Ocur ⊆ interior complexLens → EqOn βcur d (closure Ocur)ᶜ →
    ContMDiff IPlane JFour ∞ βcur →
    (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour βcur z)) →
    (∀ z ∈ complexLens, ∀ x ∈ complexLens, βcur z = βcur x ↔ β₀ z = β₀ x) →
    (∀ z ∈ frontier complexLens, ∀ x ∈ complexLens, β₀ z = β₀ x → z = x) →
    (selfPairs β₀ complexLens).Finite → M₀.Finite →
    (∀ z ∈ interior complexLens, ∀ x ∈ K, β₀ z = g x →
      x ∈ ball (0 : ℂ) R ∧
      (∀ x' ∈ K, g x' = g x → x' = x) ∧
      (∀ z' ∈ complexLens, β₀ z' = β₀ z → z' = z)) →
    (∀ z ∈ interior complexLens, ∀ x ∈ K, ∀ h : g x = β₀ z,
      IsCompl (mfderiv IPlane JFour β₀ z).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g x)).range)) →
    {z : ℂ | z ∈ interior complexLens ∧ β₀ z ∈ range S}.Finite →
    Disjoint (β₀ '' interior complexLens) (range S ∩ (g '' K)) →
    (∀ z q, q ∈ g '' K ∪ range S → (βcur z = q ↔ β₀ z = q)) →
    (∀ z, β₀ z ∈ g '' K → βcur =ᶠ[𝓝 z] β₀) →
    IsCompact Pacc → EqOn f g Paccᶜ →
    Removed ⊆ M₀ → Removed.Finite → Mcur = M₀ \ Removed → (p,y) ∈ Mcur →
    complexLens ∩ βcur ⁻¹' Wacc = complexLens \ Z →
    t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) →
    D.Δ t₀ ∈ ball (0 : ℂ) R →
    (∀ x ∈ K, g x = g (D.Δ t₀) → x = D.Δ t₀) →
    Continuous S → S s₀ = g z₀ →
    (∀ x q, q ∈ range S ∪ Qt → (f x = q ↔ g x = q)) →
    IsOpen Ocur → IsCompact (closure Ocur) →
    (∀ z ∈ complexLens, JFour.IsInteriorPoint (βcur z)) →
    (∀ z ∈ frontier complexLens, βcur =ᶠ[𝓝 z] β₀) →
    (∀ z, β₀ z ∈ range S → βcur =ᶠ[𝓝 z] β₀) →
    y ∈ ball (0 : ℂ) R ∧ y ≠ D.Δ t₀ ∧ y ∉ Pacc ∧ D.Δ t₀ ∉ Pacc ∧
    Z ⊆ interior complexLens ∧
    Sfeet = {z : ℂ | z ∈ interior complexLens ∧ β₀ z ∈ range S} ∧ Fs.Finite ∧
    p ∉ Fs ∧ planeCoordinates.symm (upper t₀) ∉ Fs ∧
    {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ βcur a.1 = g a.2} = M₀ ∧
    g '' K ⊆ f '' K ∪ Bacc ∧
    (∀ q ∈ Wacc, ∀ x : ℂ, f x = q ↔ g x = q) ∧
    (∀ q ∈ Wacc, ∀ x : ℂ, g x = q → f =ᶠ[𝓝 x] g) ∧
    ∃ γ : ℝ → ℂ,
      let Γ := βcur ∘ γ
      (let q := planeCoordinates.symm (upper t₀)
       let cap := g '' closedBall (0 : ℂ) R
       γ 0 = p ∧ γ 1 = q ∧ Injective γ ∧ ContDiff ℝ ∞ γ ∧
       (∀ t : ℝ, deriv γ t ≠ 0) ∧
       (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ interior complexLens) ∧
       deriv (pipingUpperHeight ∘ γ) 1 =
         (planeCoordinates (deriv γ 1)).2 - (1-2*t₀)*(planeCoordinates (deriv γ 1)).1 ∧
       0 < deriv (pipingUpperHeight ∘ γ) 1 ∧
       ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (βcur ∘ γ) ∧
       (∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour (βcur ∘ γ) t (1 : ℝ) ≠ 0) ∧
       IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 => βcur (γ t.val)) ∧
       (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ complexLens, βcur w = βcur (γ t) → w = γ t) ∧
       βcur (γ 0) = g y ∧ βcur (γ 1) = g (D.Δ t₀) ∧
       (∀ t ∈ Icc (0 : ℝ) 1, βcur (γ t) ∈ cap ↔ t = 0 ∨ t = 1) ∧
       (βcur ∘ γ) '' Icc (0 : ℝ) 1 ∩ cap = {g y,g (D.Δ t₀)} ∧
       (∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ Fs)) ∧
      Γ '' Icc (0 : ℝ) 1 ⊆ Wacc ∧ Disjoint (Γ '' Icc (0 : ℝ) 1) (range S) ∧
      βcur (γ 0) = f y ∧ βcur (γ 1) = f (D.Δ t₀) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, βcur (γ t) ∈ f '' K ↔ t = 0 ∨ t = 1) ∧
      (Γ '' Icc (0 : ℝ) 1) ∩ (f '' K) = {f y, f (D.Δ t₀)} ∧
      K ∩ f ⁻¹' {βcur (γ 0)} = {y} ∧ K ∩ f ⁻¹' {βcur (γ 1)} = {D.Δ t₀} ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, f x = βcur (γ t) ↔ g x = βcur (γ t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, g x = βcur (γ t) → f =ᶠ[𝓝 x] g) ∧
      (∀ h : f y = βcur p, IsCompl (mfderiv IPlane JFour βcur p).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).range)) ∧
      IsCompact Qstar ∧ Qstarᶜ = Wacc ∩ (range S)ᶜ ∧ Qsafeᶜ = Wsafe ∧
      Disjoint Qstar (Γ '' Icc (0 : ℝ) 1) ∧
      ∃ (Tarc : PartialDiffeomorph ArcModel JFour ArcParameters (ieSet T v) ∞) (rArc : ℝ),
        (0 < rArc ∧
            (∀ t ∈ Icc (0 : ℝ) 1, Tarc (t,0) = Γ t) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, (fun s : ℝ => Tarc (s,0)) =ᶠ[𝓝 t] Γ) ∧
            (∀ q : ClosedArcTubeDomain rArc, (q.1.val,q.2.val) ∈ Tarc.source) ∧
            IsClosedEmbedding (fun q : ClosedArcTubeDomain rArc => Tarc (q.1.val,q.2.val)) ∧
            (∀ q : ClosedArcTubeDomain rArc, Tarc (q.1.val,q.2.val) ∉ Qstar) ∧
            (∀ z ∈ Tarc.source, JFour.IsInteriorPoint (Tarc z))) ∧
        ∃ As : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞,
          let Araw := arcSplit.toPartialDiffeomorph.trans Tarc
          (As : (ℂ × ℂ) → ieSet T v) = Araw ∧ (As.symm : ieSet T v → (ℂ × ℂ)) = Araw.symm ∧
          As.source = Araw.source ∩ Araw ⁻¹' Qstarᶜ ∧ As.target = Araw.target ∩ Qstarᶜ ∧
          As.target ⊆ Qstarᶜ ∧ As.target ⊆ Wacc ∩ (range S)ᶜ ∧
          (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ As.source ∧ As (axis t) = Γ t ∧
            Γ t ∈ As.target ∧ As.symm (Γ t) = axis t) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, (fun s : ℝ => As (axis s)) =ᶠ[𝓝 t] Γ) ∧
          OriginalImmersionWitness T hT w F f ∧
          Qt ∩ (f '' K) = {f z₀} ∧ Qt ∩ (f '' K) ⊆ range S ∧
          ∃ qT : CellBoundary 3 → ieSet T v,
            ContMDiff SphereModel JFour ∞ qT ∧ range qT = Qt ∧
            ∃ τlo τhi δ : ℝ, 0 < τlo ∧ τlo < τhi ∧ τhi < 1 ∧ 0 < δ ∧
              Disjoint ((βcur ∘ γ) '' (Icc 0 τlo ∪ Icc τhi 1)) Qt ∧
              cthickening δ (axis '' Icc τlo τhi) ⊆
                As.source ∩ As ⁻¹' ((f '' K ∪ βcur '' frontier complexLens)ᶜ) ∧
              IsCompact (As '' cthickening δ (axis '' Icc τlo τhi)) ∧
              Disjoint (As '' cthickening δ (axis '' Icc τlo τhi))
                (f '' K ∪ βcur '' frontier complexLens ∪ Qstar ∪ range S) ∧
              ∃ (P : Set (ℂ × ℂ)) (Φ : ℝ → ((ℂ × ℂ) ≃ₘ[ℝ] (ℂ × ℂ)))
                (H : ℝ → Diffeomorph JFour JFour (ieSet T v) (ieSet T v) ∞),
                IsCompact P ∧ P ⊆ cthickening δ (axis '' Icc τlo τhi) ∧
                Disjoint P (axis '' (Icc 0 τlo ∪ Icc τhi 1)) ∧
                ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => Φ q.1 q.2) ∧
                ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => (Φ q.1).symm q.2) ∧
                Φ 0 = Diffeomorph.refl 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ) ∞ ∧
                (∀ t x, x ∉ P → Φ t x = x ∧ (Φ t).symm x = x) ∧
                (∀ t, MapsTo (Φ t) As.source As.source ∧ MapsTo (Φ t).symm As.source As.source) ∧
                (∀ t x, (ManifoldArcRealization.arcSplitLinear (Φ t x)).1 =
                  (ManifoldArcRealization.arcSplitLinear x).1) ∧
                ContMDiff ((𝓘(ℝ,ℝ)).prod JFour) JFour ∞ (fun q : ℝ × ieSet T v => H q.1 q.2) ∧
                ContMDiff ((𝓘(ℝ,ℝ)).prod JFour) JFour ∞ (fun q : ℝ × ieSet T v => (H q.1).symm q.2) ∧
                H 0 = Diffeomorph.refl JFour (ieSet T v) ∞ ∧
                (∀ t x, H t x = OpenPartialHomeomorph.extendById As.symm.toOpenPartialHomeomorph (Φ t) x) ∧
                (∀ t x, (H t).symm x = OpenPartialHomeomorph.extendById As.symm.toOpenPartialHomeomorph (Φ t).symm x) ∧
                (∀ t x, x ∈ As.source → H t (As x) = As (Φ t x) ∧ (H t).symm (As x) = As ((Φ t).symm x)) ∧
                IsCompact (As '' P) ∧
                Disjoint (As '' P) (f '' K ∪ βcur '' frontier complexLens ∪ Qstar ∪ range S) ∧
                (∀ t x, x ∉ As '' P → H t x = x ∧ (H t).symm x = x) ∧
                (∀ t x, x ∈ f '' K ∪ βcur '' frontier complexLens ∪ Qstar ∪ range S →
                  (fun y => H t y) =ᶠ[𝓝 x] id ∧ (fun y => (H t).symm y) =ᶠ[𝓝 x] id) ∧
                (∀ t s, s ∈ Icc 0 τlo ∪ Icc τhi 1 → H t (βcur (γ s)) = βcur (γ s) ∧
                  (H t).symm (βcur (γ s)) = βcur (γ s)) ∧
                (∀ s ∈ Icc (0 : ℝ) 1, H 1 (βcur (γ s)) ∉ Qt) ∧
                ∃ (Csrc : Set ℂ) (B : ℝ → ℂ → ieSet T v),
                  Csrc = complexLens ∩ βcur ⁻¹' (As '' P) ∧
                  IsCompact Csrc ∧ Csrc ⊆ interior complexLens ∧
                  Continuous (fun q : ℝ × ℂ => B q.1 q.2) ∧
                  (ContMDiff IPlane JFour ∞ βcur →
                    ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => B q.1 q.2)) ∧
                  B 0 = βcur ∧
                  (∀ t z, z ∈ complexLens → B t z = H t (βcur z)) ∧
                  (∀ t z, z ∉ Csrc → B t z = βcur z) ∧
                  (∀ t z, z ∉ complexLens → B t z = βcur z) ∧
                  (∀ t z y, y ∈ f '' K ∪ Qstar ∪ range S → (B t z = y ↔ βcur z = y)) ∧
                  (∀ t z, βcur z ∈ f '' K ∪ Qstar ∪ range S → (B t) =ᶠ[𝓝 z] βcur) ∧
                  (∀ t s, s ∈ Icc 0 τlo ∪ Icc τhi 1 → B t (γ s) = βcur (γ s)) ∧
                  (∀ t s, s ∈ Icc (0 : ℝ) 1 → B t (γ s) = H t (βcur (γ s))) ∧
                  (∀ s ∈ Icc (0 : ℝ) 1, B 1 (γ s) ∉ Qt) ∧
                  IsCompact Qt ∧
                  ∃ hOpen : IsOpen Qsafeᶜ,
                    let Apost := As.trans (H 1).toPartialDiffeomorph
                    ∃ A₂ : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞,
                      A₂ = ManifoldArcRealization.manifoldAmbientWindow Apost Qsafeᶜ hOpen ∧
                      Apost.source = As.source ∧
                      A₂.source = Apost.source ∩ Apost ⁻¹' Qsafeᶜ ∧
                      A₂.target = Apost.target ∩ Qsafeᶜ ∧
                      (∀ x, A₂ x = H 1 (As x)) ∧
                      (∀ y, A₂.symm y = As.symm ((H 1).symm y)) ∧
                      A₂.target ⊆ Qsafeᶜ ∧ A₂.target ⊆ Wsafe ∧
                      (∀ s ∈ Icc (0 : ℝ) 1,
                        axis s ∈ A₂.source ∧ A₂ (axis s) = B 1 (γ s) ∧
                        B 1 (γ s) ∈ A₂.target ∧ A₂.symm (B 1 (γ s)) = axis s) ∧
                      ContMDiff IPlane JFour ∞ (B 1) ∧
                      (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour (B 1) z)) ∧
                      ∃ U : Set ℂ, IsOpen U ∧ Csrc ⊆ U ∧ IsCompact (closure U) ∧
                        closure U ⊆ interior complexLens ∧
                        let O₂ := Ocur ∪ U
                        IsOpen O₂ ∧ IsCompact (closure O₂) ∧ closure O₂ ⊆ interior complexLens ∧
                          EqOn (B 1) d (closure O₂)ᶜ ∧
                        (∀ z ∈ frontier complexLens, (B 1) =ᶠ[𝓝 z] βcur) ∧
                        selfPairs (B 1) complexLens = selfPairs βcur complexLens ∧
                        {z : ℂ × ℂ | z.1 ∈ interior complexLens ∧ z.2 ∈ K ∧ B 1 z.1 = f z.2} =
                          {z : ℂ × ℂ | z.1 ∈ interior complexLens ∧ z.2 ∈ K ∧ βcur z.1 = f z.2} ∧
                        (∀ y ∈ Qstar ∪ range S, (B 1) ⁻¹' {y} = βcur ⁻¹' {y}) ∧
                        (∀ z, βcur z ∈ f '' K → (B 1) =ᶠ[𝓝 z] βcur) ∧
                        TransportTail B γ ∧ MatchTail (B 1) γ A₂

theorem originalAccumulatedSphereQtMatchedWindow_full_literal_iff :
  originalAccumulatedSphereQtMatchedWindowTarget ↔ originalAccumulatedSphereQtMatchedWindowFullLiteralTarget := Iff.rfl

end Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow

#print axioms Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow.originalAccumulatedSphereQtMatchedWindow_full_literal_iff
