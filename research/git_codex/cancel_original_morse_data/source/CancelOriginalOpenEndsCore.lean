import CancelOriginalAmbient

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse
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

/-- Locally finite closed bad sets, not an infinite intersection of open sets,
produce one genuinely OPEN neighbourhood on which the entire sum fixes g. -/
theorem assembled_open_fixed {a b : ℕ→ℝ} {f : ℕ→CappedCylinder (U:Set P)→ℝ}
    (hg : Continuous g) (hlf : LocallyFinite (fun i => Icc (a i) (b i)))
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (S : Set (CappedCylinder (U:Set P)))
    (O : ℕ→Set (CappedCylinder (U:Set P))) (hO : ∀ i, IsOpen (O i))
    (hS : ∀ i, S⊆O i) (heq : ∀ i, EqOn (f i) g (O i)) :
    ∃ N : Set (CappedCylinder (U:Set P)), IsOpen N ∧ S⊆N ∧ EqOn (assemble g f) g N := by
  let bad : ℕ→Set (CappedCylinder (U:Set P)) := fun i => (g ⁻¹' Icc (a i) (b i)) ∩ (O i)ᶜ
  have hlfbad : LocallyFinite bad :=
    (hlf.preimage_continuous hg).subset fun _ => inter_subset_left
  have hclosed : IsClosed (⋃ i, bad i) := hlfbad.isClosed_iUnion fun i =>
    (isClosed_Icc.preimage hg).inter (hO i).isClosed_compl
  refine ⟨(⋃ i, bad i)ᶜ,hclosed.isOpen_compl,?_,?_⟩
  · intro x hx hbad
    obtain ⟨i,hi⟩ := mem_iUnion.1 hbad
    exact hi.2 (hS i hx)
  · apply assemble_fixed
    intro i x hx
    by_cases ho : x∈O i
    · exact heq i ho
    · apply (hm i).eqOn
      intro hi
      exact hx (mem_iUnion.2 ⟨i,⟨Ioo_subset_Icc_self hi,ho⟩⟩)

/-- Construct the EXISTING literal OriginalMorseData with unchanged end
functions. All three old open neighbourhoods are shrunk by the new open N. -/
def originalMorseData_of_ambient_open {a b : ℕ→ℝ} {h : CappedCylinder (U:Set P)→ℝ}
    (D₀ : OriginalMorseData U g f₀ f₁) (A : AmbientPreserved g h a b)
    (N : Set (CappedCylinder (U:Set P))) (hN : IsOpen N)
    (hends : range (bottom (U:Set P)) ∪ range (top (U:Set P)) ⊆ N)
    (heq : EqOn h g N) : OriginalMorseData U h f₀ f₁ where
  smooth := A.smooth
  proper := A.proper
  sublevels := A.sublevels
  morse := A.morse
  finite := A.finite
  bottom_smooth := D₀.bottom_smooth
  bottom_proper := D₀.bottom_proper
  bottom_morse := D₀.bottom_morse
  top_smooth := D₀.top_smooth
  top_proper := D₀.top_proper
  top_morse := D₀.top_morse
  neighborhood := D₀.neighborhood ∩ N
  neighborhood_open := D₀.neighborhood_open.inter hN
  boundary_in := by
    intro x hx
    refine ⟨D₀.boundary_in hx,hends ?_⟩
    exact (CappedBoundary.boundary_eq_ends (E:=Euclidean4) U) ▸ hx
  noncritical := by
    intro x hx hc
    have hev : h=ᶠ[𝓝 x] g := eventuallyEq_of_mem (hN.mem_nhds hx.2) fun y hy => heq hy
    exact D₀.noncritical x hx.1
      ((MonotoneShift.isCriticalPointAt_congr_nhds (I:=nativeModel) hev).mp hc)
  bottom_neighborhood := D₀.bottom_neighborhood ∩ N
  top_neighborhood := D₀.top_neighborhood ∩ N
  bottom_open := D₀.bottom_open.inter hN
  top_open := D₀.top_open.inter hN
  bottom_in := fun x hx => ⟨D₀.bottom_in hx,hends (Or.inl hx)⟩
  top_in := fun x hx => ⟨D₀.top_in hx,hends (Or.inr hx)⟩
  bottom_form := fun x hx => (heq hx.2).trans (D₀.bottom_form hx.1)
  top_form := fun x hx => (heq hx.2).trans (D₀.top_form hx.1)

/-- Checkpoint3 Core. The exact missing root Prop remains explicit here until
an actual supplier is imported in a separate Final. -/
theorem cancelOriginalMorseCoreTarget_holds :
    cancelOriginalMorseCoreTarget (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro Hopen D₀ a b data hd hlf
  have singles := fun i => Hopen (a i) (b i) (data i) (smooth_five D₀.smooth)
  choose f hm hs hn O hO hS heq using singles
  have hf : LocalOutputs g a b f := ⟨hm,hs,hn⟩
  have H := assemble_conclusion (smooth_five D₀.smooth) hd hlf hm hs hn
  have A := ambient_of_local_outputs D₀ data hd hlf hf
  obtain ⟨N,hN,hends,hEq⟩ := assembled_open_fixed D₀.smooth.continuous hlf hm
    (range (bottom (U:Set P)) ∪ range (top (U:Set P))) O hO hS heq
  exact ⟨f,hf,H,A,⟨originalMorseData_of_ambient_open D₀ A N hN hends hEq⟩,
    N,hN,hends,hEq⟩

end Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse

#print axioms Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse.cancelOriginalMorseCoreTarget_holds
