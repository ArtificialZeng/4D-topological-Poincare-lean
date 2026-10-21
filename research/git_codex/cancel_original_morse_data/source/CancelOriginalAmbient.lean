import CancelOriginalSublevels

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
variable {a b : ℕ→ℝ} {f : ℕ→CappedCylinder (U:Set P)→ℝ}

/-- Exact derivative-based model transport, valid on W with its boundary. -/
theorem critical_five_iff_native (h : CappedCylinder (U:Set P)→ℝ)
    (x : CappedCylinder (U:Set P)) :
    IsCriticalPointAt fiveModel h x ↔ IsCriticalPointAt nativeModel h x :=
  isCriticalPointAt_transContinuousLinearEquiv_iff nativeModel fiveCoordinates h x

/-- Original endpoint regularity comes from the actual original gradient data,
not from an assumed successful modification. -/
theorem original_endpoint_regular (data : ∀ i, RawCancelPair (U:=U) g (a i) (b i))
    (i : ℕ) (hab : a i<b i) (x : CappedCylinder (U:Set P))
    (hx : g x=a i ∨ g x=b i) : ¬IsCriticalPointAt fiveModel g x := by
  have hxC : g x∈Icc (a i) (b i) := by
    rcases hx with h | h
    · rw [h]; exact ⟨le_rfl,hab.le⟩
    · rw [h]; exact ⟨hab.le,le_rfl⟩
  have hnot : x∉({(data i).p,(data i).q}:Finset (CappedCylinder (U:Set P))) := by
    intro hc
    have hi := (data i).D.inStrip x hc ((data i).D.chart x hc).p_mem_image_ball
    rcases hx with h | h
    · exact (lt_irrefl _ (h ▸ hi.1))
    · exact (lt_irrefl _ (h ▸ hi.2))
  have hneg := (data i).D.neg x hxC hnot
  intro hc
  change mfderiv fiveModel 𝓘(ℝ,ℝ) g x=0 at hc
  rw [hc] at hneg
  simpa using hneg

/-- Avoiding every closed window gives genuine simultaneous neighbourhood
equality to original g, using numerical local finiteness. -/
theorem assembled_germ_off_closed (hg : Continuous g)
    (hlf : LocallyFinite (fun i => Icc (a i) (b i)))
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (x : CappedCylinder (U:Set P)) (hoff : ∀ i, g x∉Icc (a i) (b i)) :
    assemble g f=ᶠ[𝓝 x] g := by
  have hn := (hlf.preimage_continuous hg).iInter_compl_mem_nhds
    (fun i => isClosed_Icc.preimage hg) x
  filter_upwards [hn] with y hy
  apply assemble_eq_off hm y
  intro i hi
  exact (mem_iInter₂.mp hy i (hoff i)) (Ioo_subset_Icc_self hi)

theorem assembled_not_critical_closed (hg : Continuous g)
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hlf : LocallyFinite (fun i => Icc (a i) (b i)))
    (hf : LocalOutputs g a b f) (i : ℕ) (x : CappedCylinder (U:Set P))
    (hx : g x∈Icc (a i) (b i)) : ¬IsCriticalPointAt nativeModel (assemble g f) x := by
  have hev := assemble_eventually_eq_on_closed hg hd hlf hf.1 i x hx
  intro hc
  have hc5 := (critical_five_iff_native (assemble g f) x).mpr hc
  have hci := (MonotoneShift.isCriticalPointAt_congr_nhds (I:=fiveModel) hev).mp hc5
  by_cases ho : g x∈Ioo (a i) (b i)
  · exact hf.2.2 i x ((hf.1 i).mapsTo ho) hci
  · have he : g x=a i ∨ g x=b i := by
      rcases hx with ⟨h1,h2⟩
      rcases h1.eq_or_lt with h | h
      · exact Or.inl h.symm
      rcases h2.eq_or_lt with h' | h'
      · exact Or.inr h'
      exact (ho ⟨h,h'⟩).elim
    exact (hf.2.1 i).regular x (by rwa [(hf.1 i).eqOn ho]) hci

theorem old_critical_off_closed (data : ∀ i, RawCancelPair (U:=U) g (a i) (b i))
    (hf : LocalOutputs g a b f) (x : CappedCylinder (U:Set P))
    (hc : IsCriticalPointAt nativeModel g x) (hoff : ∀ i, g x∉Ioo (a i) (b i)) :
    ∀ i, g x∉Icc (a i) (b i) := by
  intro i hi
  have he : g x=a i ∨ g x=b i := by
    rcases hi with ⟨h1,h2⟩
    rcases h1.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases h2.eq_or_lt with h' | h'
    · exact Or.inr h'
    exact (hoff i ⟨h,h'⟩).elim
  exact original_endpoint_regular data i (hf.2.1 i).lt x he
    ((critical_five_iff_native g x).mpr hc)

/-- Exact surviving critical locus and germs, with the original open windows.
Endpoint cases are proved regular for both old and new functions. -/
theorem assembled_critical_data (hg : Continuous g)
    (data : ∀ i, RawCancelPair (U:=U) g (a i) (b i))
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hlf : LocallyFinite (fun i => Icc (a i) (b i))) (hf : LocalOutputs g a b f) :
    (∀ x, IsCriticalPointAt nativeModel (assemble g f) x ↔
      IsCriticalPointAt nativeModel g x ∧ ∀ i, g x∉Ioo (a i) (b i)) ∧
    (∀ x, IsCriticalPointAt nativeModel (assemble g f) x → assemble g f=ᶠ[𝓝 x] g) := by
  have off : ∀ x, IsCriticalPointAt nativeModel (assemble g f) x →
      ∀ i, g x∉Icc (a i) (b i) := by
    intro x hc i hi
    exact assembled_not_critical_closed hg hd hlf hf i x hi hc
  have germ : ∀ x, IsCriticalPointAt nativeModel (assemble g f) x →
      assemble g f=ᶠ[𝓝 x] g := fun x hc => assembled_germ_off_closed hg hlf hf.1 x (off x hc)
  refine ⟨?_,germ⟩
  intro x
  constructor
  · intro hc
    exact ⟨(MonotoneShift.isCriticalPointAt_congr_nhds (I:=nativeModel) (germ x hc)).mp hc,
      fun i hi => off x hc i (Ioo_subset_Icc_self hi)⟩
  · rintro ⟨hc,hoff⟩
    have hev := assembled_germ_off_closed hg hlf hf.1 x (old_critical_off_closed data hf x hc hoff)
    exact (MonotoneShift.isCriticalPointAt_congr_nhds (I:=nativeModel) hev).mpr hc

theorem ambient_of_local_outputs (D₀ : OriginalMorseData U g f₀ f₁)
    (data : ∀ i, RawCancelPair (U:=U) g (a i) (b i))
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hlf : LocallyFinite (fun i => Icc (a i) (b i))) (hf : LocalOutputs g a b f) :
    AmbientPreserved g (assemble g f) a b := by
  have H := assemble_conclusion (smooth_five D₀.smooth) hd hlf hf.1 hf.2.1 hf.2.2
  have HC := assembled_critical_data D₀.smooth.continuous data hd hlf hf
  refine ⟨smooth_native H.1,
    NativeLocallyFiniteCancelProper.batchConclusion_proper hlf H D₀.proper,
    assembled_sublevels D₀ data hlf H,HC.1,HC.2,?_,?_⟩
  · intro x hc
    exact (MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds
      (I:=nativeModel) (HC.2 x hc)).mpr (D₀.morse x ((HC.1 x).mp hc).1)
  · intro K hK
    exact (D₀.finite K hK).subset fun x hx => ⟨hx.1,((HC.1 x).mp hx.2).1⟩

theorem remaining_index_eq (D₀ : OriginalMorseData U g f₀ f₁)
    (data : ∀ i, RawCancelPair (U:=U) g (a i) (b i))
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hlf : LocallyFinite (fun i => Icc (a i) (b i))) (hf : LocalOutputs g a b f)
    (x : CappedCylinder (U:Set P)) (hc : IsCriticalPointAt nativeModel (assemble g f) x) :
    morseIndex nativeModel (assemble g f) x=morseIndex nativeModel g x :=
  MonotoneShift.morseIndex_congr_nhds (I:=nativeModel)
    ((ambient_of_local_outputs D₀ data hd hlf hf).germ x hc)

theorem cancelAmbientTarget_holds : cancelAmbientTarget (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ a b data hd hlf
  obtain ⟨f,hf,H,_,_⟩ := cancelSublevelsTarget_holds D₀ a b data hd hlf
  exact ⟨f,hf,H,ambient_of_local_outputs D₀ data hd hlf hf⟩

end Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse

#print axioms Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse.cancelAmbientTarget_holds
