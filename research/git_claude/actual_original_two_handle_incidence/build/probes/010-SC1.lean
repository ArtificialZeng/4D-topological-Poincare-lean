import TwoHandleIncidence

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualStrongComposition
open Poincare4D.ActualTwoCriticalComposition
open Poincare4D.ActualTwoHandleIncidenceProof (cell_top_level_iff)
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

/-- The accepted N3 statement, VERBATIM, plus the whole-cell top-level preimage of the SAME `H₂`. -/
def strongCompositionTarget : Prop :=
  ∀ (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (_ : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c₂ : ℝ) (_ : c₂ ∈ allCriticalValues F) (c₃ : ℝ) (_ : c₃ ∈ allCriticalValues F)
    (_ : AdjacentGap U g f₀ f₁ c₂ c₃)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2)
    (_ : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk3 : F.interior.k p₃.val = 3)
    (η₂ : ℝ) (_ : 0 < η₂) (η₃ : ℝ) (_ : 0 < η₃),
  ∃ (C₂ : CommonCrossing F c₂ η₂)
    (S₂ : GeneralComparisonSuspension U (normalizedFamily C₂.scales) (C₂.scales.b/200))
    (C₃ : CommonCrossing F c₃ (min η₃ (c₃ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))))
    (S₃ : GeneralComparisonSuspension U (normalizedFamily C₃.scales) (C₃.scales.b/200))
    (lo₂ hi₂ : ℝ) (R₂ : RegularBand U g lo₂ hi₂) (B₂ : SmoothTransportFamily U g A₀.smooth lo₂ hi₂ R₂) (ε₂ : ℝ)
    (H₂ : C₂.scales.cut.adjunction ≃ₜ
      ({x | g x ≤ c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2} : Set (CappedCylinder (U:Set P))))
    (lo₃ hi₃ : ℝ) (R₃ : RegularBand U g lo₃ hi₃) (B₃ : SmoothTransportFamily U g A₀.smooth lo₃ hi₃ R₃) (ε₃ : ℝ)
    (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet)
    (Φ : AdjunctionSpace C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) ≃ₜ
      SublevelSpace g (c₃ + C₃.scales.b/4))
    (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2)))
    (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))),
    -- (W) widths: the actual ceiling `c₃ − s` and the derived lower-cut placement
    C₃.ρ ≤ η₃ ∧ C₃.scales.b ≤ c₃ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ∧
    c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < C₃.lowerCut ∧
    c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ≤ c₃ - C₃.scales.b ∧
    -- (C₂) the SAME N1 crossing and its trace through its OWN band `B₂`
    (∀ z, (C₂.homeo z).val = S₂.endpointHomeomorph
      (controlledAllStrataPastingHomeomorph C₂.scales (C₂.scales.cut.unionHomeomorph A₀.smooth.continuous z)).val) ∧
    Icc lo₂ hi₂ ⊆ Ioo c₂ c₃ ∧ 0 < ε₂ ∧
    (∀ z, (H₂ z).val = B₂.dynamics.flow (C₂.homeo z).val (g (C₂.homeo z).val -
      collarLift (c₂ + C₂.scales.b/4) ε₂ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) (g (C₂.homeo z).val))) ∧
    (∀ x : C₂.scales.cut.lowerSet, g x.val ≤ c₂ - C₂.scales.b → (H₂ (C₂.scales.cut.lowerCopy x)).val = x.val) ∧
    -- (C₃) the SAME N2 crossing
    (∀ z, (C₃.homeo z).val = S₃.endpointHomeomorph
      (controlledAllStrataPastingHomeomorph C₃.scales (C₃.scales.cut.unionHomeomorph A₀.smooth.continuous z)).val) ∧
    -- (B₃) the NEW, separately chosen band, inside the SAME gap, and its collar placement
    Icc lo₃ hi₃ ⊆ Ioo c₂ c₃ ∧ 0 < ε₃ ∧
    lo₃ < c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃ ∧ c₃ - C₃.scales.cut.δ < hi₃ ∧
    -- (L) the explicit composition of `H₂` with the `B₃` collar, forward and inverse
    (∀ z, (L z).val = B₃.dynamics.flow (H₂ z).val (g (H₂ z).val -
      collarLift (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ε₃ (c₃ - C₃.scales.cut.δ) (g (H₂ z).val))) ∧
    (∀ y, (H₂ (L.symm y)).val = B₃.dynamics.flow y.val (g y.val -
      collarDrop (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ε₃ (c₃ - C₃.scales.cut.δ) (g y.val))) ∧
    (∀ z, g (H₂ z).val ≤ c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃ → (L z).val = (H₂ z).val) ∧
    (∀ x : C₂.scales.cut.lowerSet, g x.val ≤ c₂ - C₂.scales.b → (L (C₂.scales.cut.lowerCopy x)).val = x.val) ∧
    (∀ z, ((L z).val ∈ range (bottom (U:Set P)) ↔ (C₂.homeo z).val ∈ range (bottom (U:Set P))) ∧
      ((L z).val ∈ range (top (U:Set P)) ↔ (C₂.homeo z).val ∈ range (top (U:Set P)))) ∧
    -- (Φ) the iterated adjunction onto the SAME upper sublevel, through `L` and `C₃.homeo`
    (∀ b : C₃.scales.cut.cells, Φ (adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) b) =
      C₃.homeo (C₃.scales.cut.cellCopy b)) ∧
    (∀ z : C₂.scales.cut.adjunction, Φ (adjunctionLower (i := C₃.scales.cut.inclusion)
      (⇑L.symm ∘ C₃.scales.cut.attaching) z) = C₃.homeo (C₃.scales.cut.lowerCopy (L z))) ∧
    (∀ x : C₂.scales.cut.lowerSet, g x.val ≤ c₂ - C₂.scales.b →
      (Φ (adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching)
        (C₂.scales.cut.lowerCopy x))).val = x.val) ∧
    (∀ z : C₂.scales.cut.adjunction, g (H₂ z).val ≤ c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃ →
      (Φ (adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching) z)).val =
        (H₂ z).val) ∧
    -- (Θ₂) the N1 parameter homeomorphism, forward and inverse
    (∀ q : cutFreeFace F c₂ p₂,
      ((Θ₂ q).1 : EuclideanSpace ℝ (Fin 2)) = Real.sqrt (3*C₂.scales.b/4) •
          negTransport hk2 (q.val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₂.val))) ∧
        ((Θ₂ q).2 : EuclideanSpace ℝ (Fin (5-2))) =
          posTransport hk2 (q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₂.val)))) ∧
    (∀ w, ((Θ₂.symm w).val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₂.val))) =
          (Real.sqrt (3*C₂.scales.b/4))⁻¹ • (negTransport hk2).symm (w.1 : EuclideanSpace ℝ (Fin 2)) ∧
        ((Θ₂.symm w).val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₂.val))) =
          (posTransport hk2).symm (w.2 : EuclideanSpace ℝ (Fin (5-2)))) ∧
    -- MARKING 1: the N1 outgoing belt tube, through `B₃` to `C₃.lowerCut`, the `C₃` lower copy and `C₃.homeo`
    (∀ (q : cutFreeFace F c₂ p₂) (w : BeltTubeDomain (indexTwoChart F p₂ hk2)),
      (w.1 : EuclideanSpace ℝ (Fin 2)) = ((Θ₂ q).1 : EuclideanSpace ℝ (Fin 2)) → w.2 = (Θ₂ q).2 →
      (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, q.val⟩)).val = (beltTubeMap (indexTwoChart F p₂ hk2) w).val ∧
      (L (C₂.scales.cut.cellCopy ⟨.inl p₂, q.val⟩)).val =
        B₃.dynamics.flow (beltTubeMap (indexTwoChart F p₂ hk2) w).val
          (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - (c₃ - C₃.scales.cut.δ)) ∧
      g (L (C₂.scales.cut.cellCopy ⟨.inl p₂, q.val⟩)).val = C₃.lowerCut ∧
      Φ (adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching)
          (C₂.scales.cut.cellCopy ⟨.inl p₂, q.val⟩)) =
        C₃.homeo (C₃.scales.cut.lowerCopy (L (C₂.scales.cut.cellCopy ⟨.inl p₂, q.val⟩)))) ∧
    -- (Θ₃) the N2 parameter homeomorphism, forward and inverse
    (∀ q : incomingFace F c₃ p₃,
      ((Θ₃ q).1 : EuclideanSpace ℝ (Fin 3)) =
          negTransport3 hk3 (q.val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val))) ∧
        ((Θ₃ q).2 : EuclideanSpace ℝ (Fin (5-3))) =
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) •
            posTransport3 hk3 (q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val)))) ∧
    (∀ w, ((Θ₃.symm w).val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val))) =
          (negTransport3 hk3).symm (w.1 : EuclideanSpace ℝ (Fin 3)) ∧
        ((Θ₃.symm w).val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val))) =
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)⁻¹ •
            (posTransport3 hk3).symm (w.2 : EuclideanSpace ℝ (Fin (5-3)))) ∧
    -- MARKING 2: the N2 incoming attaching tube at `C₃.lowerCut`, glued in the iterated adjunction
    (∀ q : incomingFace F c₃ p₃,
      C₃.scales.cut.allCellMap ⟨.inl p₃, q.val⟩ = (F.interior.D p₃.val).χ
        (recombine ActualIndexThreeIncomingMarking.three_le_five
        (Real.sqrt (‖((Θ₃ q).2 : EuclideanSpace ℝ (Fin (5-3)))‖^2 + C₃.scales.b/2) •
          ((Θ₃ q).1 : EuclideanSpace ℝ (Fin 3)))
        ((Θ₃ q).2 : EuclideanSpace ℝ (Fin (5-3)))) ∧
      g (C₃.scales.cut.allCellMap ⟨.inl p₃, q.val⟩) = C₃.lowerCut ∧
      ∀ h : C₃.scales.cut.allCellMap ⟨.inl p₃, q.val⟩ ∈ C₃.scales.cut.lowerSet,
        adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) ⟨.inl p₃, q.val⟩ =
          adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching) (L.symm ⟨_, h⟩) ∧
        (H₂ (L.symm ⟨_, h⟩)).val = B₃.dynamics.flow (C₃.scales.cut.allCellMap ⟨.inl p₃, q.val⟩)
          ((c₃ - C₃.scales.cut.δ) - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) ∧
        Φ (adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) ⟨.inl p₃, q.val⟩) =
          C₃.homeo (C₃.scales.cut.lowerCopy ⟨_, h⟩) ∧
        (Φ (adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) ⟨.inl p₃, q.val⟩)).val =
          S₃.endpointHomeomorph (controlledAllStrataPastingHomeomorph C₃.scales
            ⟨C₃.scales.cut.allCellMap ⟨.inl p₃, q.val⟩, Or.inl h⟩).val) ∧
    -- corner caution: incoming corners land at the UPPER cut
    (∀ q : incomingFace F c₃ p₃, ‖(q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val)))‖ = 1 →
      g (Φ (adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching)
        ⟨.inl p₃, q.val⟩)).val = C₃.upperCut) ∧
    -- (NEW) the WHOLE selected ORIGINAL cell: its top-level preimage under the SAME `H₂` is the cut free face
    (∀ q : cellSpace F c₂ (.inl p₂),
      g (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ↔
        q ∈ cutFreeFace F c₂ p₂)

/-- **The strengthened N3, PROVED** by ONE replay of the accepted N3 proof. -/
theorem strongCompositionTarget_holds :
    strongCompositionTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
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
    hΘ2f, hΘ2i, ?_, hΘ3f, hΘ3i, ?_, ?_, ?_⟩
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
  · -- NEW: the whole-cell top level, through the SAME `S₂`, `B₂` band placement and `H₂`
    intro q
    exact cell_top_level_iff A₀ C₂ S₂ hcomp₂ B₂ hε₂ hlo₂ hℓs hshi₂ H₂ hH₂ p₂ q

end Poincare4D.ActualStrongComposition

#print axioms Poincare4D.ActualStrongComposition.strongCompositionTarget_holds
