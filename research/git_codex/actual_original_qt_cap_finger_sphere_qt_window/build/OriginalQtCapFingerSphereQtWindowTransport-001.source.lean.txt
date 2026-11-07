import OriginalQtCapFingerSphereQtWindowTarget
import NativePipingRelativeArcTransportCore
import OriginalQtProtectedCapFingerComplementary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalQtCapFingerSphereQtWindow
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualNativePipingRelativeArcTransport (nativePipingRelativeArcTransportTarget_holds)
open ActualOriginalQtProtectedCapFinger (complementary_of_cap_hit_germ)
open ActualImmersionSelfPairs (tangentTransport)

/-- Transport the same historical arc and its current cap data through the actual protected second detour. -/
theorem terminal_transport_of_protected_detour
    (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (β βc f : ℂ → X) (G B₂ : ℝ → ℂ → X) (Qw Qt : Set X)
    (p y pNext yNext : ℂ) (t₀ : ℝ) (Fs : Set ℂ) (γNext : ℝ → ℂ)
    (H : Diffeomorph JFour JFour X X ∞)
    (hArc : pipingArcAvoidanceRead D βc pNext yNext t₀ Fs γNext)
    (hβ₂Smooth : ContMDiff IPlane JFour ∞ (B₂ 1))
    (hβcInterior : ∀ z ∈ complexLens, JFour.IsInteriorPoint (βc z))
    (hHOn : ∀ z ∈ complexLens, B₂ 1 z = H (βc z))
    (hHArc : ∀ t ∈ Icc (0 : ℝ) 1, B₂ 1 (γNext t) = H (βc (γNext t)))
    (hProtect : ∀ (t : ℝ) (z : ℂ) (x : X), x ∈ f '' closedBall (0 : ℂ) R ∪ (Qw ∪ range S) ∪ range S →
      (B₂ t z = x ↔ βc z = x))
    (hProtectGerm : ∀ (t : ℝ) (z : ℂ), βc z ∈ f '' closedBall (0 : ℂ) R ∪ (Qw ∪ range S) ∪ range S →
      (B₂ t) =ᶠ[𝓝 z] βc)
    (hTraceSafe : ((B₂ 1) ∘ γNext) '' Icc (0 : ℝ) 1 ⊆ Qwᶜ ∩ (range S)ᶜ ∩ Qtᶜ)
    (hpLens : p ∈ complexLens)
    (hFrontW : βc '' frontier complexLens ⊆ Qwᶜ)
    (hSourceW : complexLens ∩ βc ⁻¹' Qwᶜ = complexLens \ {p})
    (hOldDeletion :
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ closedBall (0 : ℂ) R ∧ βc q.1 = f q.2} =
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ closedBall (0 : ℂ) R ∧ β q.1 = g q.2} \ {(p,y)})
    (hWFibre : ∀ q ∈ Qwᶜ, ∀ x : ℂ, f x = q ↔ g x = q)
    (hWGerm : ∀ q ∈ Qwᶜ, ∀ x : ℂ, g x = q → ∀ t : ℝ, (G t) =ᶠ[𝓝 x] g)
    (hyNextK : yNext ∈ closedBall (0 : ℂ) R)
    (hyExitK : D.Δ t₀ ∈ closedBall (0 : ℂ) R)
    (hCurrentStart : βc (γNext 0) = f yNext)
    (hCurrentExit : βc (γNext 1) = f (D.Δ t₀))
    (hCapIff : ∀ t ∈ Icc (0 : ℝ) 1, βc (γNext t) ∈ f '' closedBall (0 : ℂ) R ↔ t = 0 ∨ t = 1)
    (hStartFibre : closedBall (0 : ℂ) R ∩ f ⁻¹' {βc (γNext 0)} = {yNext})
    (hExitFibre : closedBall (0 : ℂ) R ∩ f ⁻¹' {βc (γNext 1)} = {D.Δ t₀})
    (hCurrentCompl : ∀ h : f yNext = βc pNext,
      IsCompl (mfderiv IPlane JFour βc pNext).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour f yNext)).range)) :
    let K := closedBall (0 : ℂ) R
    let W := Qwᶜ
    let β₂ := B₂ 1
    let Γ₂ := β₂ ∘ γNext
    pipingArcAvoidanceRead D β₂ pNext yNext t₀ Fs γNext ∧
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
          (mfderiv IPlane JFour f yNext)).range)) := by
  classical
  intro K W β₂ Γ₂
  let protectedSet := f '' K ∪ (Qw ∪ range S) ∪ range S
  have hBridge : g '' K ⊆ f '' K ∪ Qw := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases hw : g x ∈ W
    · exact Or.inl ⟨x,hx,(hWFibre (g x) hw x).2 rfl⟩
    · exact Or.inr (not_not.mp hw)
  have hfProtected : f '' K ⊆ protectedSet := fun _ hx => Or.inl (Or.inl hx)
  have hQwProtected : Qw ⊆ protectedSet := fun _ hx => Or.inl (Or.inr (Or.inl hx))
  have hgProtected : g '' K ⊆ protectedSet := by
    intro x hx
    rcases hBridge hx with h | h
    · exact hfProtected h
    · exact hQwProtected h
  have hOldFibre (t : ℝ) (z : ℂ) (x : X) (hx : x ∈ g '' K) : B₂ t z = x ↔ βc z = x :=
    hProtect t z x (hgProtected hx)
  have hOldGerm (t : ℝ) (z : ℂ) (hz : βc z ∈ g '' K) : B₂ t =ᶠ[𝓝 z] βc :=
    hProtectGerm t z (hgProtected hz)
  have hArc₂ := nativePipingRelativeArcTransportTarget_holds X ι S g R E i j D
    βc β₂ pNext yNext t₀ Fs γNext H hArc hβ₂Smooth hHOn hHArc (hOldFibre 1) (hOldGerm 1)
  have hInterior₂ (z : ℂ) (hz : z ∈ complexLens) : JFour.IsInteriorPoint (β₂ z) := by
    change JFour.IsInteriorPoint (B₂ 1 z)
    rw [hHOn z hz]
    exact ((H.isLocalDiffeomorph (βc z)).isInteriorPoint_iff (by simp)).mp (hβcInterior z hz)
  have hWRead (z : ℂ) : β₂ z ∈ W ↔ βc z ∈ W := by
    change (¬ B₂ 1 z ∈ Qw) ↔ (¬ βc z ∈ Qw)
    apply not_congr
    constructor
    · intro hz
      have he := (hProtect 1 z (B₂ 1 z) (hQwProtected hz)).1 rfl
      rwa [he]
    · intro hz
      have he := (hProtect 1 z (βc z) (hQwProtected hz)).2 rfl
      rwa [he]
  have hFront₂ : β₂ '' frontier complexLens ⊆ W := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hWRead z).2 (hFrontW ⟨z,hz,rfl⟩)
  have hSource₂ : complexLens ∩ β₂ ⁻¹' W = complexLens \ {p} := by
    calc
      complexLens ∩ β₂ ⁻¹' W = complexLens ∩ βc ⁻¹' W := by
        ext z
        exact and_congr Iff.rfl (hWRead z)
      _ = _ := hSourceW
  have hpOutside : β₂ p ∉ W := by
    intro hpW
    have hp : p ∈ complexLens ∩ β₂ ⁻¹' W := ⟨hpLens,hpW⟩
    rw [hSource₂] at hp
    exact hp.2 (mem_singleton p)
  have hImage₂ : (β₂ '' complexLens) ∩ W = β₂ '' complexLens \ {β₂ p} := by
    ext x
    constructor
    · intro hx
      refine ⟨hx.1,?_⟩
      intro h
      have he : x = β₂ p := mem_singleton_iff.mp h
      exact hpOutside (he ▸ hx.2)
    · rintro ⟨⟨z,hz,he⟩,hx⟩
      have hzNe : z ∉ ({p} : Set ℂ) := by
        intro hpz
        exact hx (mem_singleton_iff.mpr (he.symm.trans (congrArg β₂ (mem_singleton_iff.mp hpz))))
      have hzW : z ∈ complexLens ∩ β₂ ⁻¹' W := by
        rw [hSource₂]
        exact ⟨hz,hzNe⟩
      refine ⟨⟨z,hz,he⟩,?_⟩
      rw [← he]
      exact hzW.2
  have hCapProtected (z x : ℂ) (hx : x ∈ K) : β₂ z = f x ↔ βc z = f x :=
    hProtect 1 z (f x) (hfProtected ⟨x,hx,rfl⟩)
  have hDeletion₂ :
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₂ q.1 = f q.2} =
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = g q.2} \ {(p,y)} := by
    calc
      _ = {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ βc q.1 = f q.2} := by
        ext q
        constructor
        · rintro ⟨hz,hx,he⟩
          exact ⟨hz,hx,(hCapProtected q.1 q.2 hx).1 he⟩
        · rintro ⟨hz,hx,he⟩
          exact ⟨hz,hx,(hCapProtected q.1 q.2 hx).2 he⟩
      _ = _ := hOldDeletion
  have hγ₀ : γNext 0 = pNext := hArc.1
  have hStart₂ : β₂ (γNext 0) = f yNext := (hCapProtected (γNext 0) yNext hyNextK).2 hCurrentStart
  have hExit₂ : β₂ (γNext 1) = f (D.Δ t₀) := (hCapProtected (γNext 1) (D.Δ t₀) hyExitK).2 hCurrentExit
  have hStartAt₂ : β₂ pNext = f yNext := hγ₀ ▸ hStart₂
  have hCapPoint (z : ℂ) : β₂ z ∈ f '' K ↔ βc z ∈ f '' K := by
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,((hCapProtected z x hx).1 he.symm).symm⟩
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,((hCapProtected z x hx).2 he.symm).symm⟩
  have hCapIff₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      β₂ (γNext t) ∈ f '' K ↔ t = 0 ∨ t = 1 :=
    (hCapPoint (γNext t)).trans (hCapIff t ht)
  have hCapImage₂ : (Γ₂ '' Icc (0 : ℝ) 1) ∩ (f '' K) = {f yNext,f (D.Δ t₀)} := by
    ext x
    constructor
    · rintro ⟨⟨t,ht,he⟩,hx⟩
      change β₂ (γNext t) = x at he
      have hxt : β₂ (γNext t) ∈ f '' K := by rwa [he]
      simp only [mem_insert_iff,mem_singleton_iff]
      rcases (hCapIff₂ t ht).1 hxt with rfl | rfl
      · exact Or.inl (he.symm.trans hStart₂)
      · exact Or.inr (he.symm.trans hExit₂)
    · intro hx
      simp only [mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨⟨0,⟨le_rfl,zero_le_one⟩,hStart₂⟩,⟨yNext,hyNextK,rfl⟩⟩
      · exact ⟨⟨1,⟨zero_le_one,le_rfl⟩,hExit₂⟩,⟨D.Δ t₀,hyExitK,rfl⟩⟩
  have hStartFibre₂ : K ∩ f ⁻¹' {β₂ (γNext 0)} = {yNext} := by
    rw [hStart₂,← hCurrentStart]
    exact hStartFibre
  have hExitFibre₂ : K ∩ f ⁻¹' {β₂ (γNext 1)} = {D.Δ t₀} := by
    rw [hExit₂,← hCurrentExit]
    exact hExitFibre
  have hTraceW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : β₂ (γNext t) ∈ W :=
    (hTraceSafe ⟨t,ht,rfl⟩).1.1
  have hStartGerm₂ : β₂ =ᶠ[𝓝 pNext] βc := by
    apply hProtectGerm 1 pNext
    apply hfProtected
    have hCurrentAt : βc pNext = f yNext := hγ₀ ▸ hCurrentStart
    exact ⟨yNext,hyNextK,hCurrentAt.symm⟩
  refine ⟨hArc₂,hInterior₂,hTraceSafe,hBridge,hOldFibre,hOldGerm,hWRead,hFront₂,hSource₂,hImage₂,
    hDeletion₂,hStartAt₂,hStart₂,hExit₂,hCapIff₂,hCapImage₂,hStartFibre₂,hExitFibre₂,?_,?_,?_⟩
  · intro t ht x
    exact hWFibre _ (hTraceW t ht) x
  · intro t ht x hx s
    exact hWGerm _ (hTraceW t ht) x hx s
  · exact complementary_of_cap_hit_germ hStartGerm₂ hCurrentCompl

end Poincare4D.ActualOriginalQtCapFingerSphereQtWindow

#print axioms Poincare4D.ActualOriginalQtCapFingerSphereQtWindow.terminal_transport_of_protected_detour
