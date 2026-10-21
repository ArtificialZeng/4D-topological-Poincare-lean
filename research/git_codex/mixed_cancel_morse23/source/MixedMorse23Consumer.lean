import MixedMorse23Final

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap
namespace Poincare4D.NativeRelativeCriticalSwap.MixedMorse23Consumer
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles ControlledMorseLevels
open NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier CountableBufferedAttachments
open NativeFiniteDisjointCancelTargets NativeNegativeDualFlow MixedCancelTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] [Nonempty P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

theorem exact_raw_preservation :
    mixedPreservationTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  MixedCancelAssembly.mixedPreservationTarget_holds

theorem exact_raw_conditional_morse23 :
    mixedMorse23Target (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  MixedMorse23Final.mixedMorse23Target_holds

/-- Both index sets may be EMPTY. Every low/high geometric field is an
ORIGINAL raw input, written out; scheduling and coverage are explicit. -/
theorem expanded_original_mixed_consumer
    (L R : Type) [Countable L] [Countable R]
    (D₀ : OriginalMorseData U g f₀ f₁) (a b : L⊕R→ℝ) (hab : ∀ i,a i<b i)
    (pL qL : L→CappedCylinder (U:Set P))
    (DL : ∀ i, GradientLikeStrip fiveModel g (a (.inl i)) (b (.inl i)) {pL i,qL i})
    (FL : ∀ i, RelativeGradientFlow (DL i))
    (hpL : ∀ i,pL i∈({pL i,qL i}:Finset (CappedCylinder (U:Set P))))
    (hqL : ∀ i,qL i∈({pL i,qL i}:Finset (CappedCylinder (U:Set P))))
    (εL : L→ℝ) (hεL : ∀ i,0<εL i)
    (goodL : ∀ i,(FL i).nativeGoodPairAt (εL i) (pL i) (qL i) (hpL i) (hqL i))
    (chartL : ∀ i r hr,((DL i).chart r hr).r₀^2<2*εL i ∧ 8*εL i<(DL i).rm r hr^2)
    (gapL : ∀ i,g (pL i)+2*εL i<g (qL i))
    (pR qR : R→CappedCylinder (U:Set P))
    (hM : ∀ i, MorseStrip fiveModel g (a (.inr i)) (b (.inr i)))
    (DR : ∀ i, GradientLikeStrip fiveModel g (a (.inr i)) (b (.inr i)) {pR i,qR i})
    (FR : ∀ i, RelativeGradientFlow (DR i))
    (hpR : ∀ i,pR i∈({pR i,qR i}:Finset (CappedCylinder (U:Set P))))
    (hqR : ∀ i,qR i∈({pR i,qR i}:Finset (CappedCylinder (U:Set P))))
    (hp5 : ∀ i,((DR i).chart (pR i) (hpR i)).k=5)
    (hq4 : ∀ i,((DR i).chart (qR i) (hqR i)).k=4)
    (εR : R→ℝ) (hεR : ∀ i,0<εR i)
    (goodR : ∀ i,(reversedFlow (hM i) (DR i) (FR i)).nativeGoodPairAt
      (εR i) (pR i) (qR i) (hpR i) (hqR i))
    (chartR : ∀ i r hr,((DR i).chart r hr).r₀^2<2*εR i ∧ 8*εR i<(DR i).rm r hr^2)
    (gapR : ∀ i,-g (pR i)+2*εR i< -g (qR i))
    (hd : Pairwise (fun i j=>Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hlf : LocallyFinite (fun i=>Icc (a i) (b i)))
    (coverage : ∀ x, IsCriticalPointAt nativeModel g x →
      (morseIndex nativeModel g x=2 ∨ morseIndex nativeModel g x=3) ∨
      ∃ i, g x∈Ioo (a i) (b i)) :
    ∃ h : CappedCylinder (U:Set P)→ℝ,
      (ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ h ∧
      EqOn h g (g ⁻¹' (⋃ i, Ioo (a i) (b i)))ᶜ ∧
      (∀ i,h ⁻¹' Ioo (a i) (b i)=g ⁻¹' Ioo (a i) (b i) ∧
        h ⁻¹' Icc (a i) (b i)=g ⁻¹' Icc (a i) (b i)) ∧
      (∀ i,MorseStrip fiveModel h (a i) (b i)) ∧
      ∀ x,h x∈(⋃ i,Ioo (a i) (b i)) → ¬IsCriticalPointAt fiveModel h x) ∧
      ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ h ∧ IsProperMap h ∧
      (∀ c : ℝ,IsCompact {x | h x≤c}) ∧ Nonempty (OriginalMorseData U h f₀ f₁) ∧
      (∀ x,IsCriticalPointAt nativeModel h x ↔
        IsCriticalPointAt nativeModel g x ∧ ∀ i,g x∉Ioo (a i) (b i)) ∧
      (∀ x,IsCriticalPointAt nativeModel h x → h=ᶠ[𝓝 x] g) ∧
      (∀ x,IsCriticalPointAt nativeModel h x → morseIndex nativeModel h x=morseIndex nativeModel g x) ∧
      (∃ O : Set (CappedCylinder (U:Set P)),IsOpen O ∧
        range (bottom (U:Set P))∪range (top (U:Set P))⊆O ∧ EqOn h g O) ∧
      (IsEmpty (L⊕R) → h=g) ∧
      ∀ x,IsCriticalPointAt nativeModel h x → morseIndex nativeModel h x=2 ∨ morseIndex nativeModel h x=3 := by
  let data : ∀ i,RawMixedPair (U:=U) g (a i) (b i) := fun i=>match i with
    | .inl j => .inl
      { p := pL j
        q := qL j
        D := DL j
        F := FL j
        hp := hpL j
        hq := hqL j
        ε := εL j
        hε := hεL j
        good := goodL j
        chart := chartL j
        gap := gapL j }
    | .inr j => .inr
      { p := pR j
        q := qR j
        strip := hM j
        D := DR j
        F := FR j
        hp := hpR j
        hq := hqR j
        hp5 := hp5 j
        hq4 := hq4 j
        ε := εR j
        hε := hεR j
        good := goodR j
        chart := chartR j
        gap := gapR j }
  obtain ⟨h,H,hi⟩ := exact_raw_conditional_morse23 (L⊕R) D₀ a b hab data hd hlf coverage
  exact ⟨h,H.batch,H.smooth,H.proper,H.sublevels,H.original,H.critical,H.germ,H.index,H.openEnds,H.empty_eq,hi⟩

/-- Exact original countable Morse-input supplier, with ORIGINAL H/J/K
controls explicitly retained. No thick-handle presentation is asserted. -/
theorem actual_countable_morse_inputs
    (I : Type) [Countable I] (D₀ : OriginalMorseData U g f₀ f₁) (a b : I→ℝ)
    (hab : ∀ i,a i<b i) (data : ∀ i,RawMixedPair (U:=U) g (a i) (b i))
    (hd : Pairwise (fun i j=>Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hlf : LocallyFinite (fun i=>Icc (a i) (b i)))
    (coverage : OriginalCriticalCoverage (g:=g) a b)
    (H J : C(unitInterval × CappedCylinder (U:Set P),CappedCylinder (U:Set P)))
    (K : CompactExhaustion (CappedCylinder (U:Set P)))
    (hK : ∀ n,ProperEndExhaustion.StepControl (bottom (U:Set P)) (top (U:Set P)) H J (K n) (K (n+1))) :
    ∃ h, MixedPreservation (g:=g) (f₀:=f₀) (f₁:=f₁) a b h ∧
      (∀ x,IsCriticalPointAt nativeModel h x → morseIndex nativeModel h x=2 ∨ morseIndex nativeModel h x=3) ∧
      ∃ D : OriginalMorseData U h f₀ f₁, ∃ A : MorseInputs U h f₀ f₁,
        A.neighborhood=D.neighborhood ∧
        ∃ Q : CompactExhaustion (CappedCylinder (U:Set P)),
          (∀ n,Q n={x | h x≤A.level n}) ∧ (∀ n,K n⊆interior (Q n)) ∧
          ∀ n,ProperEndExhaustion.StepControl (bottom (U:Set P)) (top (U:Set P)) H J (Q n) (Q (n+1)) := by
  obtain ⟨h,Hh,hi⟩ := exact_raw_conditional_morse23 I D₀ a b hab data hd hlf coverage
  obtain ⟨D⟩ := Hh.original
  obtain ⟨A,hA,Q,hQ,hKQ,hctrl⟩ := exists_actual_morse_inputs D H J K hK
  exact ⟨h,Hh,hi,D,A,hA,Q,hQ,hKQ,hctrl⟩

end Poincare4D.NativeRelativeCriticalSwap.MixedMorse23Consumer
