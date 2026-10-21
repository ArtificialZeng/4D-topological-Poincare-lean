import NativeHighPairCancel
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeHighPairPreservation
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport
open NativeNegativeDualStrip NativeNegativeDualFlow
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeHighPairTargets NativeHighPairCancel
variable {h : CappedCylinder (U:Set P)→ℝ}

/-- A single original closed window has an open complement; thus the actual
ModifiedWithin equality gives genuine germ equality off that closed window. -/
theorem off_closed_germ (hg : Continuous g) (H : WindowResult g h a b)
    (x : CappedCylinder (U:Set P)) (hx : g x∉Icc a b) : h=ᶠ[𝓝 x] g := by
  have ho : IsOpen (g ⁻¹' Icc a b)ᶜ := (isClosed_Icc.preimage hg).isOpen_compl
  exact eventuallyEq_of_mem (ho.mem_nhds hx) fun y hy =>
    H.modified.eqOn (fun hi => hy (Ioo_subset_Icc_self hi))

/-- Endpoint cases use the ACTUAL new MorseStrip regularity, not pointwise
function equality as a substitute for derivative equality. -/
theorem no_critical_closed (H : WindowResult g h a b)
    (x : CappedCylinder (U:Set P)) (hx : g x∈Icc a b) :
    ¬IsCriticalPointAt nativeModel h x := by
  intro hc
  have hc5 := (CancelOriginalMorse.critical_five_iff_native h x).mpr hc
  by_cases ho : g x∈Ioo a b
  · exact H.noCritical x (H.modified.mapsTo ho) hc5
  · have he : g x=a ∨ g x=b := by
      rcases hx with ⟨h1,h2⟩
      rcases h1.eq_or_lt with h1 | h1
      · exact Or.inl h1.symm
      rcases h2.eq_or_lt with h2 | h2
      · exact Or.inr h2
      exact (ho ⟨h1,h2⟩).elim
    have heh : h x=a ∨ h x=b := by rwa [H.modified.eqOn ho]
    exact H.strip.regular x heh hc5

/-- Original endpoint regularity is read directly from the ORIGINAL strip. -/
theorem old_critical_off_closed (hM : MorseStrip fiveModel g a b)
    (x : CappedCylinder (U:Set P)) (hc : IsCriticalPointAt nativeModel g x)
    (ho : g x∉Ioo a b) : g x∉Icc a b := by
  intro hx
  have he : g x=a ∨ g x=b := by
    rcases hx with ⟨h1,h2⟩
    rcases h1.eq_or_lt with h1 | h1
    · exact Or.inl h1.symm
    rcases h2.eq_or_lt with h2 | h2
    · exact Or.inr h2
    exact (ho ⟨h1,h2⟩).elim
  exact hM.regular x he ((CancelOriginalMorse.critical_five_iff_native g x).mpr hc)

/-- Compact sublevels are inherited from OLD g. The old sublevel at max(c,b)
contains every new sublevel at c, without any assumption on sublevels of -g. -/
theorem sublevel_containment (H : WindowResult g h a b) (c : ℝ) :
    {x | h x≤c}⊆{x | g x≤max c b} := by
  intro x hx
  by_cases ho : g x∈Ioo a b
  · exact ho.2.le.trans (le_max_right c b)
  · change h x≤c at hx
    rw [H.modified.eqOn ho] at hx
    exact hx.trans (le_max_left c b)

/-- A one-window preservation bridge for the actual produced h. -/
theorem survivorResult_of_window (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hM : MorseStrip fiveModel g a b) (H : WindowResult g h a b) :
    SurvivorResult g h a b := by
  have off : ∀ x,IsCriticalPointAt nativeModel h x→g x∉Icc a b := by
    intro x hc hx
    exact no_critical_closed H x hx hc
  have germ : ∀ x,IsCriticalPointAt nativeModel h x→h=ᶠ[𝓝 x] g :=
    fun x hc => off_closed_germ hg.continuous H x (off x hc)
  refine ⟨CancelOriginalMorse.smooth_native H.strip.smooth,?_,germ,
    off_closed_germ hg.continuous H,?_,sublevel_containment H,?_⟩
  · intro x
    constructor
    · intro hc
      exact ⟨(MonotoneShift.isCriticalPointAt_congr_nhds (I:=nativeModel) (germ x hc)).mp hc,
        fun hi => off x hc (Ioo_subset_Icc_self hi)⟩
    · rintro ⟨hc,ho⟩
      have hev := off_closed_germ hg.continuous H x (old_critical_off_closed hM x hc ho)
      exact (MonotoneShift.isCriticalPointAt_congr_nhds (I:=nativeModel) hev).mpr hc
  · intro x hc
    exact MonotoneShift.morseIndex_congr_nhds (I:=nativeModel) (germ x hc)
  · intro hsub c
    exact (hsub (max c b)).of_isClosed_subset
      (isClosed_le H.strip.smooth.continuous continuous_const) (sublevel_containment H c)

/-- Checkpoint2 uses the SAME h constructed by the real cancellation proof. -/
theorem nativeHighPairSurvivorTarget_holds :
    nativeHighPairSurvivorTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro hg hab hM p q D F hp hq hp5 hq4 ε hε good hchart gap
  obtain ⟨h,H⟩ := nativeHighPairCancelTarget_holds hg hab hM D F hp hq hp5 hq4 hε good hchart gap
  exact ⟨h,H,survivorResult_of_window hg hM H⟩

/-- For continuous real-valued h, compact sublevels alone give properness.
This is applied only AFTER sublevel inheritance from old g. -/
theorem proper_of_compact_sublevels {X : Type*} [TopologicalSpace X]
    {h : X→ℝ} (hh : Continuous h) (hsub : ∀ c : ℝ,IsCompact {x | h x≤c}) : IsProperMap h := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hh,?_⟩
  intro K hK
  obtain ⟨c,hc⟩ := hK.bddAbove
  exact (hsub c).of_isClosed_subset (hK.isClosed.preimage hh) (fun x hx => hc hx)

/-- Local bridge to CLI4's existing literal record helper. Constant windows
here are only type parameters of AmbientPreserved; no countable patch,
locally-finite schedule, or successful local-output family is asserted. -/
def originalData_of_window (D₀ : OriginalMorseData U g f₀ f₁)
    (H : WindowResult g h a b) (S : SurvivorResult g h a b)
    (O : Set (CappedCylinder (U:Set P))) (hO : IsOpen O)
    (hends : range (bottom (U:Set P)) ∪ range (top (U:Set P)) ⊆ O)
    (heq : EqOn h g O) : OriginalMorseData U h f₀ f₁ := by
  have A : CancelOriginalMorse.AmbientPreserved g h (fun _ : ℕ=>a) (fun _ : ℕ=>b) := by
    refine ⟨S.smooth,proper_of_compact_sublevels S.smooth.continuous (S.sublevels D₀.sublevels),
      S.sublevels D₀.sublevels,?_,S.germ,?_,?_⟩
    · intro x
      constructor
      · intro hc
        exact ⟨((S.critical x).mp hc).1,fun _=>((S.critical x).mp hc).2⟩
      · rintro ⟨hc,ho⟩
        exact (S.critical x).mpr ⟨hc,ho 0⟩
    · intro x hc
      exact (MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds
        (I:=nativeModel) (S.germ x hc)).mpr (D₀.morse x ((S.critical x).mp hc).1)
    · intro K hK
      exact (D₀.finite K hK).subset fun x hx=>⟨hx.1,((S.critical x).mp hx.2).1⟩
  exact CancelOriginalMorse.originalMorseData_of_ambient_open D₀ A O hO hends heq

/-- Full selected-high-pair Final, retaining literal OriginalMorseData and
unchanged f₀/f₁ via genuinely open end-neighbourhood shrinking. -/
theorem nativeHighPairOriginalMorseTarget_holds :
    nativeHighPairOriginalMorseTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ hg hab hM p q D F hp hq hp5 hq4 ε hε good hchart gap
  obtain ⟨h,H,S⟩ := nativeHighPairSurvivorTarget_holds hg hab hM D F hp hq hp5 hq4 hε good hchart gap
  obtain ⟨O,hO,hends,heq⟩ := H.openEnds
  exact ⟨h,H,S,⟨originalData_of_window D₀ H S O hO hends heq⟩⟩

#print axioms nativeHighPairSurvivorTarget_holds
#print axioms nativeHighPairOriginalMorseTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeHighPairPreservation
