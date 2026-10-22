import CompositionTarget
import IncomingMarking
import PointwiseCrossing

/-!
# CL-ACTUAL-TWO-CRITICAL-MARKED-COMPOSITION: proof of N3

1. **N1** (`pointwiseMarkedCrossingTarget_holds`, width `η₂`): `C₂`, `S₂`, its OWN band `B₂`, `ψ₂`, the trace `H₂`
   onto `{g ≤ s}`, and `Θ₂`.
2. **N2** (`indexThreeIncomingTarget_holds`, width ceiling `min η₃ (c₃ − s)`): `C₃`, `S₃`, `Θ₃`. Since `b₃ ≤ c₃ − s`,
   we get `s < c₃ − b₃/4 = C₃.lowerCut` and `s ≤ c₃ − b₃`.
3. **The NEW band** `B₃` on `[(c₂ + s)/2, c₃ − b₃/8] ⊆ (c₂, c₃)`, separately chosen (`radialBandTarget_holds`, used
   only as a regular-band transport of the SAME `g`), and its collar `ψ₃ = collarHomeo B₃ : {g ≤ s} ≃ₜ {g ≤ c₃ − δ₃}`.
   `B₂` and `B₃` are composed as homeomorphisms; no vector field or flow is identified.
4. `L = ψ₃ ∘ H₂ : C₂.adjunction ≃ₜ C₃.lowerSet`. The iterated adjunction is
   `AdjunctionSpace C₃.inclusion (L.symm ∘ C₃.attaching)`, with the WHOLE `C₃` cut family. Then
   `Φ = C₃.homeo ∘ adjunctionHomeoOfLowerEquiv`, whose cell and lower values are definitional.
5. **Markings.**
   - N1's intertwining and `collarLift_ell` give marking 1.
   - N2's readout, the adjunction relation, `collarDrop_s` and N2's homeo law give marking 2.
   - N2's corner law gives the caution.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTwoCriticalComposition
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualSmoothMorseNormalProducts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualCommonLevelPair RelativeMarkedTrace ActualTubeCorrection
open FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing ActualIndexThreeIncomingMarking
open ActualFreeFaceLevelIsotopy

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **N3 PROVED.** The actual two-critical-level iterated adjunction with BOTH pointwise markings. -/
theorem twoCriticalMarkedCompositionTarget_holds :
    twoCriticalMarkedCompositionTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  set D₂ := indexTwoChart F p₂ hk2 with hD₂
  set s := c₂+(handleRadius D₂)^2/2 with hsdef
  have hr := beltNormalRadius_pos D₂
  have hc₂s : c₂ < s := by rw [hsdef]; have := sq_pos_of_pos hr; linarith
  -- N1: the SAME outgoing crossing, its OWN band `B₂` and trace `H₂`
  obtain ⟨C₂, S₂, hcomp₂, -, -, -, -, -, -, -, -, hκ₂, hκr₂, -, -, -, -, hℓs, lo₂, hi₂, R₂, B₂, ε₂, hs, hℓ, hhi,
    hε₂, hlo₂, hshi₂, hsub₂, -, -, -, ψ₂, H₂, hCL, hHψ, hHdeep, hHends, -, hlev, -, -, hPI, -⟩ :=
    pointwiseMarkedCrossingTarget_holds A₀ F hends c₂ hc₂ G p₂ hk2 hdome η₂ hη₂
  have hH₂ : ∀ z, (H₂ z).val = B₂.dynamics.flow (C₂.homeo z).val (g (C₂.homeo z).val -
      collarLift (c₂ + C₂.scales.b/4) ε₂ s (g (C₂.homeo z).val)) :=
    fun z => (hHψ z).trans (hCL.1 (C₂.homeo z))
  -- N2: the SAME incoming crossing at the width ceiling `min η₃ (c₃ − s)`
  have hη₃' : 0 < min η₃ (c₃ - s) := lt_min hη₃ (by linarith)
  obtain ⟨C₃, S₃, hcomp₃, -, hρη₃, hbη₃, hδ₃, -, -, -, -, -, -, -, -, hlow₃, hglue₃, hhomeo₃, hcorner₃, hPar₃⟩ :=
    indexThreeIncomingTarget_holds A₀ F hends c₃ hc₃ G p₃ hk3 _ hη₃'
  have hb₂ := C₂.scales.positive
  have hb₃ := C₃.scales.positive
  have hb₃s : C₃.scales.b ≤ c₃ - s := hbη₃.trans (min_le_right _ _)
  have hsl : s < c₃ - C₃.scales.cut.δ := by rw [hδ₃]; linarith
  -- the NEW band `B₃`, separately chosen in the SAME gap
  have hsub₃ : Icc ((c₂ + s)/2) (c₃ - C₃.scales.b/8) ⊆ Ioo c₂ c₃ :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hreg₃ : ∀ x, g x ∈ Icc ((c₂ + s)/2) (c₃ - C₃.scales.b/8) →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g x :=
    fun x hx => G.native x (hsub₃ hx)
  have hB₃ : ∀ x : P, f₀ x ∈ Icc ((c₂ + s)/2) (c₃ - C₃.scales.b/8) →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x :=
    fun x hx => G.bottomEnd x (hsub₃ hx)
  have hT₃ : ∀ x : U, f₁ x ∈ Icc ((c₂ + s)/2) (c₃ - C₃.scales.b/8) →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x :=
    fun x hx => G.topEnd x (hsub₃ hx)
  obtain ⟨B₃, -⟩ := radialBandTarget_holds A₀ F c₂ p₂ hk2 ((c₂ + s)/2) (c₃ - C₃.scales.b/8) s _
    hreg₃ hB₃ hT₃ (by linarith) (by linarith) le_rfl (by linarith) hκ₂ hκr₂
  have hε₃ : (0:ℝ) < (s - c₂)/4 := by linarith
  have hlo₃ : (c₂ + s)/2 < s - (s - c₂)/4 := by linarith
  have hshi₃ : c₃ - C₃.scales.cut.δ < c₃ - C₃.scales.b/8 := by rw [hδ₃]; linarith
  let ψ₃ := collarHomeo B₃ hε₃ hlo₃ hsl hshi₃
  -- `L`: the explicit composition of `H₂` with the `B₃` collar
  let L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet := H₂.trans ψ₃
  have hLval : ∀ z, (L z).val = B₃.dynamics.flow (H₂ z).val (g (H₂ z).val -
      collarLift s ((s - c₂)/4) (c₃ - C₃.scales.cut.δ) (g (H₂ z).val)) := fun _ => rfl
  have hLsymm : ∀ y : C₃.scales.cut.lowerSet, (H₂ (L.symm y)).val = B₃.dynamics.flow y.val (g y.val -
      collarDrop s ((s - c₂)/4) (c₃ - C₃.scales.cut.δ) (g y.val)) := by
    intro y
    show (H₂ (H₂.symm (ψ₃.symm y))).val = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  have hLid : ∀ z, g (H₂ z).val ≤ s - (s - c₂)/4 → (L z).val = (H₂ z).val := by
    intro z hz
    rw [hLval z, collarLift_of_le hz, sub_self, B₃.dynamics.zero]
  have hLdeep : ∀ x : C₂.scales.cut.lowerSet, g x.val ≤ c₂ - C₂.scales.b →
      (L (C₂.scales.cut.lowerCopy x)).val = x.val := by
    intro x hx
    have h1 := hHdeep x hx
    rw [hLid _ (by rw [h1]; linarith), h1]
  have hLends : ∀ z, ((L z).val ∈ range (bottom (U:Set P)) ↔ (C₂.homeo z).val ∈ range (bottom (U:Set P))) ∧
      ((L z).val ∈ range (top (U:Set P)) ↔ (C₂.homeo z).val ∈ range (top (U:Set P))) := by
    intro z
    rw [hLval z]
    exact ⟨(B₃.dynamics.ends (H₂ z).val _).1.trans (hHends z).1,
      (B₃.dynamics.ends (H₂ z).val _).2.trans (hHends z).2⟩
  -- `Φ`: the iterated adjunction onto `{g ≤ C₃.upperCut}`
  let Φ := (adjunctionHomeoOfLowerEquiv C₃.scales.cut.inclusion C₃.scales.cut.attaching L.symm).trans C₃.homeo
  have hΦlower : ∀ z : C₂.scales.cut.adjunction, Φ (adjunctionLower (i := C₃.scales.cut.inclusion)
      (⇑L.symm ∘ C₃.scales.cut.attaching) z) = C₃.homeo (C₃.scales.cut.lowerCopy (L z)) := by
    intro z
    show C₃.homeo (adjunctionLower C₃.scales.cut.attaching (L.symm.symm z)) = _
    rfl
  have hΦlow : ∀ z : C₂.scales.cut.adjunction, g (H₂ z).val ≤ s - (s - c₂)/4 →
      (Φ (adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching) z)).val =
        (H₂ z).val := by
    intro z hz
    have hz3 : g (H₂ z).val ≤ c₃ - C₃.scales.cut.δ := by linarith
    have hL : L z = ⟨(H₂ z).val, hz3⟩ := Subtype.ext (hLid z hz)
    rw [hΦlower, hL]
    exact C₃.deep ⟨(H₂ z).val, hz3⟩ (by linarith)
  have hΦdeep : ∀ x : C₂.scales.cut.lowerSet, g x.val ≤ c₂ - C₂.scales.b →
      (Φ (adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching)
        (C₂.scales.cut.lowerCopy x))).val = x.val := by
    intro x hx
    have h1 := hHdeep x hx
    rw [hΦlow _ (by rw [h1]; linarith), h1]
  obtain ⟨Θ₂, hΘ2f, hΘ2i, hΘ2int⟩ := hPI
  obtain ⟨Θ₃, hΘ3f, hΘ3i, hread₃, -⟩ := hPar₃
  refine ⟨C₂, S₂, C₃, S₃, lo₂, hi₂, R₂, B₂, ε₂, H₂, (c₂ + s)/2, c₃ - C₃.scales.b/8, _, B₃, (s - c₂)/4, L, Φ,
    Θ₂, Θ₃, hρη₃.trans (min_le_left _ _), hb₃s, ?_, by linarith, hcomp₂, hsub₂, hε₂, hH₂, hHdeep, hcomp₃,
    hsub₃, hε₃, hlo₃, hshi₃, hLval, hLsymm, hLid, hLdeep, hLends, fun _ => rfl, hΦlower, hΦdeep, hΦlow,
    hΘ2f, hΘ2i, ?_, hΘ3f, hΘ3i, ?_, ?_⟩
  · show s < c₃ - C₃.scales.b/4
    linarith
  · -- MARKING 1
    intro q w hw1 hw2
    have hH := hΘ2int q w hw1 hw2
    have hl := hlev q.val q.property
    refine ⟨hH, ?_, ?_, hΦlower _⟩
    · rw [hLval, hl, collarLift_ell hε₃, hH]
    · show g (ψ₃ (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, q.val⟩))).val = c₃ - C₃.scales.b/4
      rw [collarHomeo_apply, flow_lift_value B₃ hε₃ hlo₃ hsl hshi₃ _ (H₂ _).property, hl, collarLift_ell hε₃,
        hδ₃]
  · -- MARKING 2
    intro q
    refine ⟨hread₃ q, hlow₃ q.val q.property, fun h => ⟨?_, ?_, ?_, hhomeo₃ q.val q.property h⟩⟩
    · exact Quot.sound ⟨⟨⟨.inl p₃, q.val⟩, q.property⟩, Or.inl ⟨rfl, rfl⟩⟩
    · have hg3 : g (C₃.scales.cut.allCellMap ⟨.inl p₃, q.val⟩) = c₃ - C₃.scales.cut.δ := by
        rw [hlow₃ q.val q.property, hδ₃]; rfl
      rw [hLsymm]
      show B₃.dynamics.flow (C₃.scales.cut.allCellMap ⟨.inl p₃, q.val⟩)
        (g (C₃.scales.cut.allCellMap ⟨.inl p₃, q.val⟩) - collarDrop s ((s - c₂)/4) (c₃ - C₃.scales.cut.δ)
          (g (C₃.scales.cut.allCellMap ⟨.inl p₃, q.val⟩))) = _
      rw [hg3, collarDrop_s hε₃ hsl]
    · show C₃.homeo (C₃.scales.cut.cellCopy ⟨.inl p₃, q.val⟩) = _
      rw [hglue₃ q.val q.property h]
  · -- corner caution
    intro q hy
    exact hcorner₃ q.val q.property hy

end Poincare4D.ActualTwoCriticalComposition

#print axioms Poincare4D.ActualTwoCriticalComposition.twoCriticalMarkedCompositionTarget_holds
