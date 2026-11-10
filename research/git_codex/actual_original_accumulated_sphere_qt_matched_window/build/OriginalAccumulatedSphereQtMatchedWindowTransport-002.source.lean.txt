import OriginalAccumulatedSphereQtMatchedWindowTarget
import NativePipingRelativeArcTransportCore
import OriginalQtProtectedCapFingerComplementary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualNativePipingRelativeArcTransport (nativePipingRelativeArcTransportTarget_holds)
open ActualOriginalQtProtectedCapFinger (complementary_of_cap_hit_germ)
open ActualImmersionSelfPairs (tangentTransport)

/--
The bounded cumulative terminal transport interface. The original consumer supplies all inputs from the
original state, the chosen B1 arc, and the chosen relative lens detour. The output is the
entire frozen TransportTail on the same B and γ.
-/
def accumulatedTerminalTransportContract : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (_C : CorrectedOriginalWhitneyData D)
    (β₀ βcur f : ℂ → X) (Pacc : Set ℂ) (Removed : Set (ℂ × ℂ)) (Qt : Set X)
    (p y : ℂ) (t₀ : ℝ) (Fs : Set ℂ) (γ : ℝ → ℂ)
    (H : ℝ → Diffeomorph JFour JFour X X ∞) (B : ℝ → ℂ → X)
    (A₂ : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞),
    let K := closedBall (0 : ℂ) R
    let yₑ := D.Δ t₀
    let M := fun (β cap : ℂ → X) =>
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = cap q.2}
    let Z := Prod.fst '' Removed
    let Bacc := g '' Pacc ∪ f '' Pacc
    let Wacc := Baccᶜ
    let Qstar := Bacc ∪ range S
    let Wsafe := Wacc ∩ (range S)ᶜ ∩ Qtᶜ
    let β₂ := B 1
    let Γ₂ := β₂ ∘ γ
    -- Original current state and selected source data.
    Removed ⊆ M β₀ g →
    M βcur f = M β₀ g \ Removed →
    complexLens ∩ βcur ⁻¹' Wacc = complexLens \ Z →
    (∀ z ∈ complexLens, ∀ x ∈ complexLens, βcur z = βcur x ↔ β₀ z = β₀ x) →
    (∀ z q, q ∈ g '' K ∪ range S → (βcur z = q ↔ β₀ z = q)) →
    (∀ z, β₀ z ∈ g '' K → βcur =ᶠ[𝓝 z] β₀) →
    (∀ z, β₀ z ∈ range S → βcur =ᶠ[𝓝 z] β₀) →
    (∀ z ∈ frontier complexLens, βcur =ᶠ[𝓝 z] β₀) →
    (∀ z ∈ complexLens, JFour.IsInteriorPoint (βcur z)) →
    y ∈ K → yₑ ∈ K →
    -- Same actual selected B1 arc and its current cap reads.
    pipingArcAvoidanceRead D βcur p y t₀ Fs γ →
    g '' K ⊆ f '' K ∪ Bacc →
    (∀ q ∈ Wacc, ∀ x : ℂ, f x = q ↔ g x = q) →
    (∀ q ∈ Wacc, ∀ x : ℂ, g x = q → f =ᶠ[𝓝 x] g) →
    βcur (γ 0) = f y → βcur (γ 1) = f yₑ →
    (∀ t ∈ Icc (0 : ℝ) 1, βcur (γ t) ∈ f '' K ↔ t = 0 ∨ t = 1) →
    K ∩ f ⁻¹' {βcur (γ 0)} = {y} → K ∩ f ⁻¹' {βcur (γ 1)} = {yₑ} →
    (∀ h : f y = βcur p, IsCompl (mfderiv IPlane JFour βcur p).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).range)) →
    -- Literal projections of the same actual RelativeLensGeometry output.
    ContMDiff IPlane JFour ∞ β₂ →
    (∀ t z, z ∈ complexLens → B t z = H t (βcur z)) →
    (∀ t s, s ∈ Icc (0 : ℝ) 1 → B t (γ s) = H t (βcur (γ s))) →
    (∀ t z q, q ∈ f '' K ∪ Qstar ∪ range S → (B t z = q ↔ βcur z = q)) →
    (∀ t z, βcur z ∈ f '' K ∪ Qstar ∪ range S → B t =ᶠ[𝓝 z] βcur) →
    (∀ z ∈ frontier complexLens, β₂ =ᶠ[𝓝 z] βcur) →
    M β₂ f = M βcur f →
    A₂.target ⊆ Wsafe →
    (∀ s ∈ Icc (0 : ℝ) 1, β₂ (γ s) ∈ A₂.target) →
    -- Exact frozen TransportTail, with only the literal mixed-set abbreviation M.
    pipingArcAvoidanceRead D β₂ p y t₀ Fs γ ∧
    (∀ z ∈ complexLens, JFour.IsInteriorPoint (β₂ z)) ∧
    Γ₂ '' Icc (0 : ℝ) 1 ⊆ Wsafe ∧
    (∀ t z q, q ∈ g '' K ∪ range S → (B t z = q ↔ β₀ z = q)) ∧
    (∀ t z, β₀ z ∈ g '' K ∪ range S → B t =ᶠ[𝓝 z] β₀) ∧
    (∀ z ∈ frontier complexLens, β₂ =ᶠ[𝓝 z] β₀) ∧
    (∀ t, EqOn (B t) β₀ Z) ∧ β₂ '' Z = β₀ '' Z ∧
    (∀ z, β₂ z ∈ Wacc ↔ βcur z ∈ Wacc) ∧
    β₂ '' frontier complexLens ⊆ Wacc ∧
    complexLens ∩ β₂ ⁻¹' Wacc = complexLens \ Z ∧
    (β₂ '' complexLens) ∩ Wacc = (β₂ '' complexLens) \ (β₂ '' Z) ∧
    (∀ z ∈ complexLens, ∀ x ∈ complexLens, β₂ z = β₂ x ↔ β₀ z = β₀ x) ∧
    M β₂ f = M β₀ g \ Removed ∧
    β₂ p = f y ∧ β₂ (γ 0) = f y ∧ β₂ (γ 1) = f yₑ ∧
    (∀ t ∈ Icc (0 : ℝ) 1, β₂ (γ t) ∈ f '' K ↔ t = 0 ∨ t = 1) ∧
    (Γ₂ '' Icc (0 : ℝ) 1) ∩ (f '' K) = {f y, f yₑ} ∧
    K ∩ f ⁻¹' {β₂ (γ 0)} = {y} ∧ K ∩ f ⁻¹' {β₂ (γ 1)} = {yₑ} ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, f x = β₂ (γ t) ↔ g x = β₂ (γ t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, g x = β₂ (γ t) → f =ᶠ[𝓝 x] g) ∧
    (∀ h : f y = β₂ p, IsCompl (mfderiv IPlane JFour β₂ p).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).range))

/-- Transport the exact chosen arc and all its cap reads through the actual cumulative detour. -/
theorem accumulated_terminal_transport_of_protected_detour : accumulatedTerminalTransportContract := by
  classical
  intro X ι _ _ _ _ S g R E i j D _C β₀ βcur f Pacc Removed Qt p y t₀ Fs γ H B A₂
    K yₑ M Z Bacc Wacc Qstar Wsafe β₂ Γ₂
    hRmSub hLedger hSourceW hCollision hValues hGermCap hGermSphere hGermFront hCurInt hyK hyExitK
    hArc hBridge hWFibre hWGerm hCurrentStart hCurrentExit hCapIff hStartFibre hExitFibre hCurrentCompl
    hβ₂Smooth hBOn hBArc hProtect hProtectGerm hBFront hMixed₂ hA₂WSafe hA₂AxisTarget
  let protectedSet := f '' K ∪ Qstar ∪ range S
  have hfProtected : f '' K ⊆ protectedSet := fun _ hx => Or.inl (Or.inl hx)
  have hBaccProtected : Bacc ⊆ protectedSet := fun _ hx => Or.inl (Or.inr (Or.inl hx))
  have hgProtected : g '' K ⊆ protectedSet := by
    intro x hx
    rcases hBridge hx with hx | hx
    · exact hfProtected hx
    · exact hBaccProtected hx
  have hHistoryProtected : g '' K ∪ range S ⊆ protectedSet := by
    rintro q (hq | hq)
    · exact hgProtected hq
    · exact Or.inr hq
  have hCurCapValue (z : ℂ) (q : X) (hq : q ∈ g '' K) : β₂ z = q ↔ βcur z = q :=
    hProtect 1 z q (hgProtected hq)
  have hCurCapGerm (z : ℂ) (hz : βcur z ∈ g '' K) : β₂ =ᶠ[𝓝 z] βcur :=
    hProtectGerm 1 z (hgProtected hz)
  have hArc₂ := nativePipingRelativeArcTransportTarget_holds X ι S g R E i j D
    βcur β₂ p y t₀ Fs γ (H 1) hArc hβ₂Smooth (hBOn 1) (hBArc 1) hCurCapValue hCurCapGerm
  have hInterior₂ (z : ℂ) (hz : z ∈ complexLens) : JFour.IsInteriorPoint (β₂ z) := by
    change JFour.IsInteriorPoint (B 1 z)
    rw [hBOn 1 z hz]
    exact (((H 1).isLocalDiffeomorph (βcur z)).isInteriorPoint_iff (by simp)).mp (hCurInt z hz)
  have hTraceSafe : Γ₂ '' Icc (0 : ℝ) 1 ⊆ Wsafe := by
    rintro q ⟨s,hs,rfl⟩
    exact hA₂WSafe (hA₂AxisTarget s hs)
  have hHistoryValue (t : ℝ) (z : ℂ) (q : X) (hq : q ∈ g '' K ∪ range S) :
      B t z = q ↔ β₀ z = q :=
    (hProtect t z q (hHistoryProtected hq)).trans (hValues z q hq)
  have hHistoryGerm (t : ℝ) (z : ℂ) (hz : β₀ z ∈ g '' K ∪ range S) :
      B t =ᶠ[𝓝 z] β₀ := by
    have he : βcur z = β₀ z := (hValues z (β₀ z) hz).mpr rfl
    have hzCur : βcur z ∈ protectedSet := by
      rw [he]
      exact hHistoryProtected hz
    refine (hProtectGerm t z hzCur).trans ?_
    rcases hz with hz | hz
    · exact hGermCap z hz
    · exact hGermSphere z hz
  have hHistoryFront (z : ℂ) (hz : z ∈ frontier complexLens) : β₂ =ᶠ[𝓝 z] β₀ :=
    (hBFront z hz).trans (hGermFront z hz)
  have hZInterior : Z ⊆ interior complexLens := by
    rintro z ⟨q,hq,rfl⟩
    exact (hRmSub hq).1
  have hZFixed (t : ℝ) : EqOn (B t) β₀ Z := by
    rintro z ⟨q,hq,hqz⟩
    have hOld := hRmSub hq
    have hzOld : β₀ z ∈ g '' K :=
      ⟨q.2,hOld.2.1,hOld.2.2.symm.trans (congrArg β₀ hqz)⟩
    exact (hHistoryValue t z (β₀ z) (Or.inl hzOld)).mpr rfl
  have hZImage : β₂ '' Z = β₀ '' Z := image_congr (hZFixed 1)
  have hWRead (z : ℂ) : β₂ z ∈ Wacc ↔ βcur z ∈ Wacc := by
    change (¬ B 1 z ∈ Bacc) ↔ (¬ βcur z ∈ Bacc)
    apply not_congr
    constructor
    · intro hz
      have he := (hProtect 1 z (B 1 z) (hBaccProtected hz)).1 rfl
      rwa [he]
    · intro hz
      have he := (hProtect 1 z (βcur z) (hBaccProtected hz)).2 rfl
      rwa [he]
  have hSource₂ : complexLens ∩ β₂ ⁻¹' Wacc = complexLens \ Z := by
    calc
      complexLens ∩ β₂ ⁻¹' Wacc = complexLens ∩ βcur ⁻¹' Wacc := by
        ext z
        exact and_congr Iff.rfl (hWRead z)
      _ = _ := hSourceW
  have hFront₂ : β₂ '' frontier complexLens ⊆ Wacc := by
    rintro q ⟨z,hz,rfl⟩
    have hzLens : z ∈ complexLens :=
      ActualOriginalDiskIsolation.compact_complexLens.isClosed.frontier_subset hz
    have hSource : z ∈ complexLens ∩ β₂ ⁻¹' Wacc := by
      rw [hSource₂]
      exact ⟨hzLens,fun hzZ => hz.2 (hZInterior hzZ)⟩
    exact hSource.2
  have hImage₂ : (β₂ '' complexLens) ∩ Wacc = (β₂ '' complexLens) \ (β₂ '' Z) := by
    ext q
    constructor
    · rintro ⟨hq,hqW⟩
      refine ⟨hq,?_⟩
      rintro ⟨z,hz,he⟩
      have hzW : β₂ z ∈ Wacc := by rw [he]; exact hqW
      have hSource : z ∈ complexLens ∩ β₂ ⁻¹' Wacc := ⟨interior_subset (hZInterior hz),hzW⟩
      rw [hSource₂] at hSource
      exact hSource.2 hz
    · rintro ⟨⟨z,hz,rfl⟩,hNot⟩
      have hSource : z ∈ complexLens ∩ β₂ ⁻¹' Wacc := by
        rw [hSource₂]
        exact ⟨hz,fun hzZ => hNot ⟨z,hzZ,rfl⟩⟩
      exact ⟨⟨z,hz,rfl⟩,hSource.2⟩
  have hCollision₂ (z : ℂ) (hz : z ∈ complexLens) (x : ℂ) (hx : x ∈ complexLens) :
      β₂ z = β₂ x ↔ β₀ z = β₀ x := by
    change B 1 z = B 1 x ↔ _
    rw [hBOn 1 z hz,hBOn 1 x hx]
    exact ⟨fun he => (hCollision z hz x hx).mp ((H 1).injective he),
      fun he => congrArg (H 1) ((hCollision z hz x hx).mpr he)⟩
  have hDeletion₂ : M β₂ f = M β₀ g \ Removed := hMixed₂.trans hLedger
  have hCapProtected (z x : ℂ) (hx : x ∈ K) : β₂ z = f x ↔ βcur z = f x :=
    hProtect 1 z (f x) (hfProtected ⟨x,hx,rfl⟩)
  have hγ₀ : γ 0 = p := hArc.1
  have hStart₂ : β₂ (γ 0) = f y := (hCapProtected (γ 0) y hyK).2 hCurrentStart
  have hExit₂ : β₂ (γ 1) = f (yₑ) := (hCapProtected (γ 1) (yₑ) hyExitK).2 hCurrentExit
  have hStartAt₂ : β₂ p = f y := hγ₀ ▸ hStart₂
  have hCapPoint (z : ℂ) : β₂ z ∈ f '' K ↔ βcur z ∈ f '' K := by
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,((hCapProtected z x hx).1 he.symm).symm⟩
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,((hCapProtected z x hx).2 he.symm).symm⟩
  have hCapIff₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      β₂ (γ t) ∈ f '' K ↔ t = 0 ∨ t = 1 :=
    (hCapPoint (γ t)).trans (hCapIff t ht)
  have hCapImage₂ : (Γ₂ '' Icc (0 : ℝ) 1) ∩ (f '' K) = {f y,f (yₑ)} := by
    ext x
    constructor
    · rintro ⟨⟨t,ht,he⟩,hx⟩
      change β₂ (γ t) = x at he
      have hxt : β₂ (γ t) ∈ f '' K := by rwa [he]
      simp only [mem_insert_iff,mem_singleton_iff]
      rcases (hCapIff₂ t ht).1 hxt with rfl | rfl
      · exact Or.inl (he.symm.trans hStart₂)
      · exact Or.inr (he.symm.trans hExit₂)
    · intro hx
      simp only [mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨⟨0,⟨le_rfl,zero_le_one⟩,hStart₂⟩,⟨y,hyK,rfl⟩⟩
      · exact ⟨⟨1,⟨zero_le_one,le_rfl⟩,hExit₂⟩,⟨yₑ,hyExitK,rfl⟩⟩
  have hStartFibre₂ : K ∩ f ⁻¹' {β₂ (γ 0)} = {y} := by
    rw [hStart₂,← hCurrentStart]
    exact hStartFibre
  have hExitFibre₂ : K ∩ f ⁻¹' {β₂ (γ 1)} = {yₑ} := by
    rw [hExit₂,← hCurrentExit]
    exact hExitFibre
  have hTraceW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : β₂ (γ t) ∈ Wacc :=
    (hTraceSafe ⟨t,ht,rfl⟩).1.1
  have hStartGerm₂ : β₂ =ᶠ[𝓝 p] βcur := by
    apply hProtectGerm 1 p
    apply hfProtected
    have hCurrentAt : βcur p = f y := hγ₀ ▸ hCurrentStart
    exact ⟨y,hyK,hCurrentAt.symm⟩
  refine ⟨hArc₂,hInterior₂,hTraceSafe,hHistoryValue,hHistoryGerm,hHistoryFront,hZFixed,hZImage,
    hWRead,hFront₂,hSource₂,hImage₂,hCollision₂,hDeletion₂,hStartAt₂,hStart₂,hExit₂,
    hCapIff₂,hCapImage₂,hStartFibre₂,hExitFibre₂,?_,?_,?_⟩
  · intro t ht x
    exact hWFibre _ (hTraceW t ht) x
  · intro t ht x hx
    exact hWGerm _ (hTraceW t ht) x hx
  · exact complementary_of_cap_hit_germ hStartGerm₂ hCurrentCompl

end Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow

#print axioms Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow.accumulated_terminal_transport_of_protected_detour
