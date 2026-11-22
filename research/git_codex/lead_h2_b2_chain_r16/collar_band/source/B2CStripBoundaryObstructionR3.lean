import B2CBandFlowR3
import B2CSanityR2

noncomputable section
set_option autoImplicit false
open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

section PhysicalMark

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U} {D : BoundaryData Z}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

/-- A relatively open patch of a physical end that is a horizontal mark
already obstructs whole-collar alignment. The complete native strip
trajectory stays on the physical end, while the prescribed height is
constant along that patch and has strict descent under the state field. -/
theorem native_full_alignment_impossible_at_physical_markR3
    (hA : AdmissibleInput Z D) (S : MorseState D)
    {a b : ℝ} {crit : Finset (W U)}
    {G : GradientLikeStrip fiveModel S.f a b crit} (F : RelativeGradientFlow G)
    {E : Set (W U)} {x : W U} {c : ℝ}
    (hxE : x ∈ E) (hxP : x ∈ nativeModel.boundary (W U))
    (hE : E ∈ 𝓝[nativeModel.boundary (W U)] x)
    (hMarked : E ⊆ D.N ∩ Z.carrier) (hConst : ∀ y ∈ E, D.base y = c) :
    ¬ (∀ y ∈ D.N, G.V y = S.V y) := by
  intro hfix
  have hX := hMarked hxE
  have hxc : ¬ IsCriticalPointAt nativeModel S.f x := fun h =>
    disjoint_left.mp (critical_disjoint_closed_collarR2 hA S) ⟨hX.2,h⟩ (subset_closure hX.1)
  have hPres (t : ℝ) : F.flow t x ∈ nativeModel.boundary (W U) := by
    by_contra h
    exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp
      ((F.flow_interior_iff x t).mp
        ((nativeModel.isInteriorPoint_iff_not_isBoundaryPoint _).mpr h)) hxP
  have hCont : Tendsto (fun t => F.flow t x) (𝓝 0) (𝓝[nativeModel.boundary (W U)] x) := by
    rw [nhdsWithin, tendsto_inf]
    refine ⟨?_,tendsto_principal.mpr (Filter.Eventually.of_forall hPres)⟩
    have h : Tendsto (fun t => F.flow t x) (𝓝 0) (𝓝 (F.flow 0 x)) :=
      (F.integral x).continuous.continuousAt
    simpa only [F.initial] using h
  have hVisit : ∀ᶠ t in 𝓝 (0 : ℝ), F.flow t x ∈ E := hCont hE
  have hl : ∀ᶠ t in 𝓝 (0 : ℝ), S.f (F.flow t x) = c :=
    hVisit.mono (fun t ht => (S.fixed (hMarked ht).1).trans (hConst _ ht))
  have hc : S.f (F.flow 0 x) = c := hl.self_of_nhds
  have hmin : IsLocalMin (fun t => S.f (F.flow t x)) 0 :=
    hl.mono (fun t ht => hc.trans_le ht.symm.le)
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have hd := F.hasDerivAt_f_flow hf x 0
  rw [F.initial] at hd
  have he : dfV fiveModel S.f G.V x = dfV fiveModel S.f S.V x :=
    congrArg (fun v => NormedSpace.fromTangentSpace (S.f x)
      ((mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x) v)) (hfix x hX.1)
  exact (ne_of_lt (S.negative x hX.2 hxc))
    (he.symm.trans (hd.deriv.symm.trans hmin.deriv_eq_zero))

end PhysicalMark

private abbrev PW := W productCapR2
private local instance : IsManifold fiveModel ∞ PW := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ PW
  infer_instance

/-- The full product is a valid marked input. Its state field is transverse
at the physical bottom, so it cannot agree there with a complete native
strip field. This uses the actual bottom value of the same state. -/
theorem product_full_fixed_strip_impossibleR3 (S : MorseState productBoundaryR2)
    {a b : ℝ} {crit : Finset PW}
    {G : GradientLikeStrip fiveModel S.f a b crit} (F : RelativeGradientFlow G) :
    ¬ (∀ x ∈ productBoundaryR2.N, G.V x = S.V x) := by
  intro hfix
  obtain ⟨x,hx⟩ := productLower_nonempty
  have hN : x ∈ productBoundaryR2.N := productBoundaryR2.faces_in (Or.inl hx)
  have hX : x ∈ productTriadR2.carrier := mem_univ _
  have hxc : ¬ IsCriticalPointAt nativeModel S.f x := fun h =>
    disjoint_left.mp (critical_disjoint_closed_collarR2 productAdmissibleR2 S)
      ⟨hX,h⟩ (subset_closure hN)
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have hzero : S.f x = 0 := (S.fixed hN).trans (productBoundaryR2.lower x hx)
  have hMd := F.hasDerivAt_f_flow hf x 0
  rw [F.initial] at hMd
  have hmin : IsLocalMin (fun t => S.f (F.flow t x)) 0 := by
    apply IsMinOn.isLocalMin (s := univ) _ Filter.univ_mem
    intro t _
    change S.f (F.flow 0 x) ≤ S.f (F.flow t x)
    rw [F.initial,hzero]
    exact (S.range _ (mem_univ _)).1
  have he : dfV fiveModel S.f G.V x = dfV fiveModel S.f S.V x :=
    congrArg (fun v => NormedSpace.fromTangentSpace (S.f x)
      ((mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x) v)) (hfix x hN)
  exact (ne_of_lt (S.negative x hX hxc)) (he.symm.trans (hMd.deriv.symm.trans hmin.deriv_eq_zero))

theorem product_literal_cutoff_emptyR3 {A : AdmissibleInputR3 productBoundaryR2}
    (S : AdmissibleState A) (p q : PW) : IsEmpty (B2CBandCutoff A S p q) :=
  ⟨fun C => product_full_fixed_strip_impossibleR3 S.val C.flow C.band.fixed⟩

theorem product_literal_crossing_band_emptyR3 {A : AdmissibleInputR3 productBoundaryR2}
    (S : AdmissibleState A) (C : NativePair S.val) : ¬ B2CStripBand A S.val C.strip :=
  fun B => product_full_fixed_strip_impossibleR3 S.val C.flow B.fixed

/-- A path from above the collar lip to below it must take the lip height.
In particular the exact below-lip old-sweep path in the review cannot
stay below the lip if the fixed height on that lip is the product height. -/
theorem product_below_lip_path_obstructionR3 {δ : ℝ} {f : PW → ℝ}
    (hfixed : ∀ x, productHeightR2 x = δ → f x = δ)
    {γ : ℝ → PW} {T : ℝ} (hγ : ContinuousOn γ (uIcc 0 T))
    (h₀ : δ ≤ productHeightR2 (γ 0)) (hT : productHeightR2 (γ T) < δ) :
    ¬ (∀ t ∈ uIcc 0 T, f (γ t) < δ) := by
  intro h
  have hc := productBoundaryR2.smooth.continuous.comp_continuousOn hγ
  have hδ : δ ∈ uIcc (productHeightR2 (γ 0)) (productHeightR2 (γ T)) :=
    mem_uIcc_of_ge hT.le h₀
  obtain ⟨s,hs,he⟩ := intermediate_value_uIcc hc hδ
  exact (ne_of_lt (h s hs)) (hfixed _ he)

end Poincare4D.B2S
