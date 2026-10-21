import CancelOriginalMorseTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse

/-- A continuous function with compact sublevels is bounded below as soon as
one actual point is available. No lower bound is supplied as a hypothesis. -/
theorem lower_bound_of_compact_sublevels {X : Type*} [TopologicalSpace X]
    {g : X→ℝ} (hg : Continuous g)
    (hsub : ∀ c : ℝ, IsCompact {x | g x≤c}) (x₀ : X) :
    ∃ L : ℝ, ∀ x, L≤g x := by
  obtain ⟨z,hz,hmin⟩ := (hsub (g x₀)).exists_isMinOn (f:=g)
    ⟨x₀,by change g x₀≤g x₀; exact le_rfl⟩ hg.continuousOn
  refine ⟨g z,fun x => ?_⟩
  by_cases hx : g x≤g x₀
  · exact hmin hx
  · exact hz.trans (le_of_lt (lt_of_not_ge hx))

/-- Window-controlled modifications preserve compact sublevels, a stronger
property than properness. The interval uses max L c, so c<L and empty new
sublevels are handled without adding a bounded-below assumption on h. -/
theorem compact_sublevels_of_window_control {X : Type*} [TopologicalSpace X]
    {g h : X→ℝ} {a b : ℕ→ℝ} (hg : Continuous g) (hh : Continuous h)
    (hsub : ∀ c : ℝ, IsCompact {x | g x≤c}) (x₀ : X)
    (hlf : LocallyFinite (fun i => Icc (a i) (b i)))
    (hoff : EqOn h g (g ⁻¹' (⋃ i, Ioo (a i) (b i)))ᶜ)
    (hclosed : ∀ i, h ⁻¹' Icc (a i) (b i)=g ⁻¹' Icc (a i) (b i)) :
    ∀ c : ℝ, IsCompact {x | h x≤c} := by
  obtain ⟨L,hL⟩ := lower_bound_of_compact_sublevels hg hsub x₀
  intro c
  let J : Set ℕ := {i | (Icc (a i) (b i) ∩ Icc L (max L c)).Nonempty}
  have hJ : J.Finite := hlf.finite_nonempty_inter_compact isCompact_Icc
  have hcompact : IsCompact ({c} ∪ ⋃ i∈J, Icc (a i) (b i)) :=
    isCompact_singleton.union (hJ.isCompact_biUnion fun i _ => isCompact_Icc)
  obtain ⟨d,hd⟩ := hcompact.bddAbove
  have hcd : c≤d := hd (Or.inl (mem_singleton c))
  apply (hsub d).of_isClosed_subset (isClosed_le hh continuous_const)
  intro x hx
  by_cases hxc : g x≤c
  · exact hxc.trans hcd
  · have hin : ∃ i, g x∈Ioo (a i) (b i) := by
      by_contra hnot
      have heq : h x=g x := hoff (by
        intro h
        obtain ⟨i,hi⟩ := mem_iUnion.1 h
        exact hnot ⟨i,hi⟩)
      exact hxc (by rwa [← heq])
    obtain ⟨i,hi⟩ := hin
    have hhi : h x∈Icc (a i) (b i) := by
      change x∈h ⁻¹' Icc (a i) (b i)
      rw [hclosed i]
      exact Ioo_subset_Icc_self hi
    have hmax : max L c∈Icc (a i) (b i) :=
      ⟨hhi.1.trans (hx.trans (le_max_right L c)),
       (max_le (hL x) (le_of_lt (lt_of_not_ge hxc))).trans hi.2.le⟩
    have hiJ : i∈J := ⟨max L c,hmax,le_max_left L c,le_rfl⟩
    exact hd (Or.inr (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨hiJ,Ioo_subset_Icc_self hi⟩⟩))

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFiniteDisjointCancelTargets NativeLocallyFiniteCancelCore
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

theorem smooth_five {h : CappedCylinder (U:Set P)→ℝ}
    (hh : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ h) : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ h :=
  (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
    (I:=nativeModel) fiveCoordinates).mpr hh

theorem smooth_native {h : CappedCylinder (U:Set P)→ℝ}
    (hh : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ h) : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ h :=
  (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
    (I:=nativeModel) fiveCoordinates).mp hh

/-- Actual unconditional per-pair construction, not successful local inputs. -/
theorem exists_local_outputs (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (a b : ℕ→ℝ) (data : ∀ i, RawCancelPair (U:=U) g (a i) (b i)) :
    ∃ f, LocalOutputs g a b f := by
  have single : ∀ i, ∃ h : CappedCylinder (U:Set P)→ℝ,
      ModifiedWithin g (a i) (b i) h ∧ MorseStrip fiveModel h (a i) (b i) ∧
      ∀ x, h x∈Ioo (a i) (b i) → ¬IsCriticalPointAt fiveModel h x := by
    intro i
    obtain ⟨h,hm,hs,_,_,hno⟩ := NativeCancelPairStripFinal.nativeCancelPairStripTarget_holds
      (data i).D (data i).F hg (data i).hp (data i).hq (data i).hε
      (data i).good (data i).chart (data i).gap
    exact ⟨h,hm,hs,hno⟩
  choose f hm hs hn using single
  exact ⟨f,hm,hs,hn⟩

theorem assembled_sublevels (D₀ : OriginalMorseData U g f₀ f₁)
    {a b : ℕ→ℝ} (data : ∀ i, RawCancelPair (U:=U) g (a i) (b i))
    (hlf : LocallyFinite (fun i => Icc (a i) (b i)))
    {f : ℕ→CappedCylinder (U:Set P)→ℝ}
    (H : BatchConclusion (g:=g) a b (assemble g f)) :
    ∀ c : ℝ, IsCompact {x | assemble g f x≤c} :=
  compact_sublevels_of_window_control D₀.smooth.continuous H.1.continuous D₀.sublevels
    (data 0).p hlf H.2.1 (fun i => (H.2.2.1 i).2)

theorem cancelSublevelsTarget_holds : cancelSublevelsTarget (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ a b data hd hlf
  obtain ⟨f,hf⟩ := exists_local_outputs (smooth_five D₀.smooth) a b data
  have H := assemble_conclusion (smooth_five D₀.smooth) hd hlf hf.1 hf.2.1 hf.2.2
  exact ⟨f,hf,H,NativeLocallyFiniteCancelProper.batchConclusion_proper hlf H D₀.proper,
    assembled_sublevels D₀ data hlf H⟩

end Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse

#print axioms Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse.cancelSublevelsTarget_holds
