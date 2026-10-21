import MixedCancelLocal
import MixedWindowEncoding

/-! This is index/consumer adaptation to CLI4's proved Nat machinery.
No topology, local flow or cancellation producer is rebuilt. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.MixedCancelAssembly
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFiniteDisjointCancelTargets NativeHighPairTargets MixedCancelTargets MixedWindowEncoding
open NativeLocallyFiniteCancelCore
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] [Nonempty P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {I : Type} [Encodable I] {a b : I→ℝ}

/-- CLI4's SAME locally finite correction sum, faithfully reindexed. -/
def mixedAssemble (g : CappedCylinder (U:Set P)→ℝ)
    (f : I→CappedCylinder (U:Set P)→ℝ) : CappedCylinder (U:Set P)→ℝ :=
  assemble g (pad g f)

theorem preservation_of_local_windows (D₀ : OriginalMorseData U g f₀ f₁)
    (hM : ∀ i, MorseStrip fiveModel g (a i) (b i))
    (f : I→CappedCylinder (U:Set P)→ℝ) (H : ∀ i, WindowResult g (f i) (a i) (b i))
    (hd : Pairwise (fun i j=>Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hlf : LocallyFinite (fun i=>Icc (a i) (b i))) :
    MixedPreservation (g:=g) (f₀:=f₀) (f₁:=f₁) a b (mixedAssemble g f) := by
  let aN := pad 1 a
  let bN := pad 0 b
  let fN := pad g f
  let h := assemble g fN
  have hdN := pad_disjoint hd
  have hlfN := pad_locallyFinite hlf
  have hmN : ∀ n, ModifiedWithin g (aN n) (bN n) (fN n) := by
    intro n
    cases hn : Encodable.decode₂ I n with
    | none => simpa only [aN,bN,fN,pad,hn] using ModifiedWithin.refl g 1 0
    | some i => simpa only [aN,bN,fN,pad,hn] using (H i).modified
  have hsN : ∀ n, ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ (fN n) := by
    intro n
    cases hn : Encodable.decode₂ I n with
    | none => simpa only [fN,pad,hn] using CancelOriginalMorse.smooth_five D₀.smooth
    | some i => simpa only [fN,pad,hn] using (H i).strip.smooth
  have hsm := assemble_smooth (CancelOriginalMorse.smooth_five D₀.smooth) hlfN hmN hsN
  have hpre := assemble_preimages hdN hmN
  have hoff : EqOn h g (g ⁻¹' (⋃ n, Ioo (aN n) (bN n)))ᶜ := by
    intro x hx
    exact assemble_eq_off hmN x (fun n hn=>hx (mem_iUnion.mpr ⟨n,hn⟩))
  have hclosed_germ (i : I) (x : CappedCylinder (U:Set P)) (hx : g x∈Icc (a i) (b i)) :
      h=ᶠ[𝓝 x] f i := by
    simpa only [fN,pad_encode] using assemble_eventually_eq_on_closed D₀.smooth.continuous
      hdN hlfN hmN (Encodable.encode i) x (by simpa only [pad_encode] using hx)
  have hnot (i : I) (x : CappedCylinder (U:Set P)) (hx : g x∈Icc (a i) (b i)) :
      ¬IsCriticalPointAt nativeModel h x := by
    intro hc
    exact NativeHighPairPreservation.no_critical_closed (H i) x hx
      ((MonotoneShift.isCriticalPointAt_congr_nhds (I:=nativeModel) (hclosed_germ i x hx)).mp hc)
  have hoffClosed (x : CappedCylinder (U:Set P)) (hc : IsCriticalPointAt nativeModel h x) :
      ∀ n, g x∉Icc (aN n) (bN n) := by
    intro n
    cases hn : Encodable.decode₂ I n with
    | none => norm_num [aN,bN,pad,hn]
    | some i => simpa only [aN,bN,pad,hn] using (fun hx=>hnot i x hx hc)
  have germ : ∀ x, IsCriticalPointAt nativeModel h x → h=ᶠ[𝓝 x] g :=
    fun x hc=>CancelOriginalMorse.assembled_germ_off_closed D₀.smooth.continuous
      hlfN hmN x (hoffClosed x hc)
  have crit : ∀ x, IsCriticalPointAt nativeModel h x ↔
      IsCriticalPointAt nativeModel g x ∧ ∀ n, g x∉Ioo (aN n) (bN n) := by
    intro x
    constructor
    · intro hc
      exact ⟨(MonotoneShift.isCriticalPointAt_congr_nhds (I:=nativeModel) (germ x hc)).mp hc,
        fun n hn=>hoffClosed x hc n (Ioo_subset_Icc_self hn)⟩
    · rintro ⟨hc,ho⟩
      have hclosed : ∀ n, g x∉Icc (aN n) (bN n) := by
        intro n
        cases hn : Encodable.decode₂ I n with
        | none => norm_num [aN,bN,pad,hn]
        | some i =>
          have hi := NativeHighPairPreservation.old_critical_off_closed (hM i) x hc
            ((forall_not_open_pad a b (g x)).mp ho i)
          simpa only [aN,bN,pad,hn] using hi
      exact (MonotoneShift.isCriticalPointAt_congr_nhds (I:=nativeModel)
        (CancelOriginalMorse.assembled_germ_off_closed D₀.smooth.continuous hlfN hmN x hclosed)).mpr hc
  have hproper : IsProperMap h := NativeLocallyFiniteCancelProper.isProperMap_of_window_control
    D₀.proper hsm.continuous hlfN hoff (fun n=>(hpre n).2)
  have hsub : ∀ c : ℝ, IsCompact {x | h x≤c} :=
    CancelOriginalMorse.compact_sublevels_of_window_control D₀.smooth.continuous hsm.continuous
      D₀.sublevels (bottom (U:Set P) (Classical.choice (inferInstance : Nonempty P)))
      hlfN hoff (fun n=>(hpre n).2)
  have ambient : CancelOriginalMorse.AmbientPreserved g h aN bN := by
    refine ⟨CancelOriginalMorse.smooth_native hsm,hproper,hsub,crit,germ,?_,?_⟩
    · intro x hc
      exact (MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds (I:=nativeModel) (germ x hc)).mpr
        (D₀.morse x ((crit x).mp hc).1)
    · intro K hK
      exact (D₀.finite K hK).subset (fun x hx=>⟨hx.1,((crit x).mp hx.2).1⟩)
  choose O hO hE heq using (fun i=>(H i).openEnds)
  have hopenN : ∀ n, IsOpen (pad (univ : Set (CappedCylinder (U:Set P))) O n) := by
    intro n
    cases hn : Encodable.decode₂ I n with
    | none => simpa only [pad,hn] using isOpen_univ
    | some i => simpa only [pad,hn] using hO i
  have hendsN : ∀ n, range (bottom (U:Set P))∪range (top (U:Set P)) ⊆ pad univ O n := by
    intro n
    cases hn : Encodable.decode₂ I n with
    | none => simp [pad,hn]
    | some i => simpa only [pad,hn] using hE i
  have heqN : ∀ n, EqOn (fN n) g (pad univ O n) := by
    intro n
    cases hn : Encodable.decode₂ I n with
    | none => simp [fN,pad,hn,EqOn]
    | some i => simpa only [fN,pad,hn] using heq i
  obtain ⟨N,hN,hEN,hEq⟩ := CancelOriginalMorse.assembled_open_fixed D₀.smooth.continuous
    hlfN hmN (range (bottom (U:Set P))∪range (top (U:Set P)))
    (pad univ O) hopenN hendsN heqN
  have batch : BatchConclusion (g:=g) a b h := by
    refine ⟨hsm,?_,?_,?_,?_⟩
    · intro x hx
      apply assemble_eq_off hmN x
      exact (forall_not_open_pad a b (g x)).mpr (fun i hi=>hx (mem_iUnion.mpr ⟨i,hi⟩))
    · intro i
      simpa only [pad_encode] using hpre (Encodable.encode i)
    · intro i
      have hpi := (hpre (Encodable.encode i)).2
      simp only [pad_encode] at hpi
      refine ⟨hsm,(H i).strip.lt,?_,?_,?_⟩
      · rw [hpi]
        rw [←(H i).modified.preimage_Icc]
        exact (H i).strip.compact
      · intro x hx hc
        have hv : h x∈Icc (a i) (b i) := by
          rcases hx with hx|hx
          · rw [hx]; exact ⟨le_rfl,(H i).strip.lt.le⟩
          · rw [hx]; exact ⟨(H i).strip.lt.le,le_rfl⟩
        have ho : g x∈Icc (a i) (b i) := by change x∈g ⁻¹' Icc (a i) (b i); rw [←hpi]; exact hv
        exact hnot i x ho ((CancelOriginalMorse.critical_five_iff_native h x).mp hc)
      · intro x hx hc
        have hi := (hpre (Encodable.encode i)).1
        simp only [pad_encode] at hi
        have ho : g x∈Ioo (a i) (b i) := by change x∈g ⁻¹' Ioo (a i) (b i); rw [←hi]; exact hx
        exact (hnot i x (Ioo_subset_Icc_self ho)
          ((CancelOriginalMorse.critical_five_iff_native h x).mp hc)).elim
    · intro x hx hc
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have hp := (hpre (Encodable.encode i)).1
      simp only [pad_encode] at hp
      have ho : g x∈Ioo (a i) (b i) := by change x∈g ⁻¹' Ioo (a i) (b i); rw [←hp]; exact hi
      exact hnot i x (Ioo_subset_Icc_self ho) ((CancelOriginalMorse.critical_five_iff_native h x).mp hc)
  refine ⟨batch,ambient.smooth,hproper,hsub,
    ⟨CancelOriginalMorse.originalMorseData_of_ambient_open D₀ ambient N hN hEN hEq⟩,
    ?_,germ,?_,⟨N,hN,hEN,hEq⟩,?_⟩
  · intro x
    exact (crit x).trans (and_congr_right (fun _=>forall_not_open_pad a b (g x)))
  · intro x hc
    exact MonotoneShift.morseIndex_congr_nhds (I:=nativeModel) (germ x hc)
  · intro hI
    change assemble g (pad g f)=g
    rw [empty_pad g f hI]
    funext x
    simp [assemble]

/-- CONDITIONAL on an actual original selected family and numerical schedule.
Both local suppliers are INTERNAL; an empty family is accepted. -/
theorem mixedPreservationTarget_holds :
    mixedPreservationTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro I _ D₀ a b hab data hd hlf
  let : Encodable I := Encodable.ofCountable I
  have locals := fun i=>MixedCancelLocal.mixedLocalTarget_holds D₀ (a i) (b i) (hab i) (data i)
  choose f H using (fun i=>(locals i).2)
  exact ⟨mixedAssemble g f,preservation_of_local_windows D₀ (fun i=>(locals i).1) f H hd hlf⟩

end Poincare4D.NativeRelativeCriticalSwap.MixedCancelAssembly
