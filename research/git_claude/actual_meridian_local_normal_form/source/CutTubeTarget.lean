import CompositionTarget
import NativeTubeDiffeomorphs
import DiffeomorphismTubeTransport
import ActualNativeAttachingNeighborhood

/-!
# CL-ACTUAL-MERIDIAN-LOCAL-NORMAL-FORM, checkpoint N4a: frozen raw targets

**The actual cut-level incoming tube** (supplier note `79abb7b93`). N3's incoming face sits at the CUT level
`c₃ − δ₃ = C₃.lowerCut`, NOT at the old `c₃ − handleHeight D₃`. So the old `bandAttachingTube` cannot be used, and
`B₃` need not reach that old level.

The tube is rebuilt from the arbitrary-scale ORIGINAL model point `attachingModelPoint three_le_five λ n m`, with
`λ = √(2δ)`. Its value is `c − λ²/2 = c − δ` (`attachingModelPoint_value`) and its inverse is
`attachingModelCoordinates` (`attachingModelCoordinates_point`).

**Radius.** The open normal radius is `r = (9/8)·handleRadius D`. It is strictly larger than every N3 closed incoming
radius `κ₃ = R·s ≤ handleRadius`, since `s ≤ 1`. The strict margin is PROVED, not assumed: with
`m = min D.R D.smoothRadius`, the actual cut bound `δ < handleHeight/2 = m²/32` gives
`λ² + 2r² < m²/16 + 162 m²/1024 < m²/4`. Hence every tube point lies inside the original chart's normal-form ball of
radius `m/2`.

- `cutLevelTubeTarget` (generic producer). For ANY index-three chart `D`, cut constant `0 < δ < handleHeight D / 2`,
  native interiority of the chart, regular band `B` with `c − δ, s ∈ [lo, hi]`, and the band's own level structures:
  - an open tube `Oτ` with a C∞ diffeomorphism `Tτ : NormalSphereProduct r ≃ₘ Oτ`, with literal forward and inverse
    original-chart laws;
  - the SAME `B` transport `Ts`, with forward and inverse laws;
  - the zero slice as a smooth closed embedding of `S²`;
  - physical interior, end avoidance and end preservation.
- `cutTubeRawTarget` (original-data consumer). For the actual N3 data:
  - ONE `C₃`, the N3 trace `H₂`, `B₃`, `L` and `Θ₃`;
  - the actual placements `C₃.lowerCut, s ∈ [lo₃, hi₃]`;
  - the cut tube of `D₃ = indexThreeChart F p₃ hk3` (literally `F.interior.D p₃`) transported by the SAME `B₃`;
  - `κ₃ < r`;
  - for EVERY closed original incoming parameter `w₃ = (m, n)`, `‖n‖ ≤ κ₃`: N3's transported lower representative
    `H₂ (L⁻¹ ⟨allCellMap (Θ₃⁻¹ w₃), _⟩)` IS the tube point `Ts (n, m)` in the level `s`, and N3's iterated-adjunction
    gluing at `Θ₃⁻¹ w₃` is retained.

No singleton, transversality, meridian, desired chart or desired tube is an input. N5 is not used.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMeridianLocalNormalForm
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualCommonLevelPair RelativeMarkedTrace ActualTubeCorrection
open FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing ActualIndexThreeIncomingMarking
open ActualTwoCriticalComposition FramedSphereTransport
open ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- Transport of an index-`k` chart along `k = 3` and of its critical value along `c' = c`. Only the type indices
move: `χ`, `R` and `smoothRadius` are unchanged. -/
def toIndexThree {k : ℕ} {hk : k ≤ 5} {c' c : ℝ} (D : MorseChart 5 k hk c' fiveModel g) (hk3 : k = 3)
    (hc : c' = c) : MorseChart 5 3 ActualSmoothMorseNormalProducts.three_le_five c fiveModel g := by
  subst hk3; subst hc; exact D

/-- The ACTUAL index-three chart of the interior critical point `p`: literally `F.interior.D p`, transported along
the explicit `k(p) = 3` and `g p = c`. -/
def indexThreeChart (F : JointFamily U g f₀ f₁ u v N) {c : ℝ} (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (hk3 : F.interior.k p.val = 3) : MorseChart 5 3 ActualSmoothMorseNormalProducts.three_le_five c fiveModel g :=
  toIndexThree (F.interior.D p.val) hk3 p.property

variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.isManifold_capped

/-- **N4a, the actual cut-level incoming tube and its SAME-band transport.** -/
def cutLevelTubeTarget (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) : Prop :=
  ∀ {c : ℝ} (D : MorseChart 5 3 ActualSmoothMorseNormalProducts.three_le_five c fiveModel g) (δ : ℝ),
    0 < δ → δ < handleHeight D / 2 →
    (∀ y ∈ D.χ.source, nativeModel.IsInteriorPoint (D.χ y)) →
    ∀ {lo hi : ℝ} (R : RegularBand U g lo hi) (B : SmoothTransportFamily U g hg lo hi R)
      (hτ : c - δ ∈ Icc lo hi) (s : ℝ) (hs : s ∈ Icc lo hi),
    letI := bandLevelChartedSpace R hg (c - δ) hτ
    letI := bandLevelChartedSpace R hg s hs
    handleRadius D < 9/8 * handleRadius D ∧
    ∃ (Oτ : Opens (FullLevel U g (c - δ)))
      (Tτ : NormalSphereProduct (9/8 * handleRadius D) ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Oτ)
      (Os : Opens (FullLevel U g s))
      (Ts : NormalSphereProduct (9/8 * handleRadius D) ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os),
      -- the literal ORIGINAL chart point, and the exact original inverse coordinates
      (∀ z : NormalSphereProduct (9/8 * handleRadius D), (Tτ z).val.val =
        D.χ (attachingModelPoint ActualSmoothMorseNormalProducts.three_le_five (Real.sqrt (2*δ)) z.1.val z.2)) ∧
      (∀ x : Oτ, ((Tτ.symm x).1 : E2) =
          posPart ActualSmoothMorseNormalProducts.three_le_five (D.χ.symm x.val.val) ∧
        ((Tτ.symm x).2 : E3) =
          (Real.sqrt (2*δ + ‖posPart ActualSmoothMorseNormalProducts.three_le_five (D.χ.symm x.val.val)‖^2))⁻¹ •
            negPart ActualSmoothMorseNormalProducts.three_le_five (D.χ.symm x.val.val)) ∧
      -- the open tube region is the original inverse-chart region
      (∀ x : FullLevel U g (c - δ), x ∈ Oτ ↔ x.val ∈ D.χ.target ∧
        morseNorm 5 (D.χ.symm x.val) < min D.R D.smoothRadius / 2 ∧
        ‖posPart ActualSmoothMorseNormalProducts.three_le_five (D.χ.symm x.val)‖ < 9/8 * handleRadius D) ∧
      -- ONE band transport by the SAME `B`, forward and inverse
      (∀ y : FullLevel U g s, y ∈ Os ↔ (B.maps (c - δ) hτ s hs).symm y ∈ Oτ) ∧
      (∀ z : NormalSphereProduct (9/8 * handleRadius D), (Ts z).val = B.maps (c - δ) hτ s hs (Tτ z).val) ∧
      (∀ z : NormalSphereProduct (9/8 * handleRadius D), (Ts z).val.val = B.dynamics.flow
        (D.χ (attachingModelPoint ActualSmoothMorseNormalProducts.three_le_five (Real.sqrt (2*δ)) z.1.val z.2))
        (c - δ - s)) ∧
      (∀ (y : Os) (x : Oτ), x.val = (B.maps (c - δ) hτ s hs).symm y.val → Ts.symm y = Tτ.symm x) ∧
      -- the zero slice: a smooth closed embedding of `S²`, retaining the original parameter `m`
      (∀ h0 : ‖(0 : E2)‖ < 9/8 * handleRadius D,
        ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) ∧
        IsClosedEmbedding (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val)) ∧
      -- physical interior, ends avoided and preserved
      (∀ z : NormalSphereProduct (9/8 * handleRadius D), nativeModel.IsInteriorPoint (Tτ z).val.val ∧
        (Tτ z).val.val ∉ range (bottom (U:Set P)) ∧ (Tτ z).val.val ∉ range (top (U:Set P))) ∧
      (∀ z : NormalSphereProduct (9/8 * handleRadius D),
        ((Ts z).val.val ∈ range (bottom (U:Set P)) ↔ (Tτ z).val.val ∈ range (bottom (U:Set P))) ∧
        ((Ts z).val.val ∈ range (top (U:Set P)) ↔ (Tτ z).val.val ∈ range (top (U:Set P))))

/-- **N4a raw consumer** on the actual N3 data. -/
def cutTubeRawTarget : Prop :=
  ∀ (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (_ : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c₂ : ℝ) (_ : c₂ ∈ allCriticalValues F) (c₃ : ℝ) (_ : c₃ ∈ allCriticalValues F)
    (_ : AdjacentGap U g f₀ f₁ c₂ c₃)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2)
    (_ : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk3 : F.interior.k p₃.val = 3)
    (η₂ : ℝ) (_ : 0 < η₂) (η₃ : ℝ) (_ : 0 < η₃),
  ∃ (C₂ : CommonCrossing F c₂ η₂)
    (C₃ : CommonCrossing F c₃ (min η₃ (c₃ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))))
    (H₂ : C₂.scales.cut.adjunction ≃ₜ
      ({x | g x ≤ c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2} : Set (CappedCylinder (U:Set P))))
    (lo₃ hi₃ : ℝ) (R₃ : RegularBand U g lo₃ hi₃) (B₃ : SmoothTransportFamily U g A₀.smooth lo₃ hi₃ R₃)
    (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet)
    (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
    (hτ : c₃ - C₃.scales.cut.δ ∈ Icc lo₃ hi₃)
    (hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo₃ hi₃),
    -- N3 retained: the full `Θ₃` forward law
    (∀ q : incomingFace F c₃ p₃,
      ((Θ₃ q).1 : EuclideanSpace ℝ (Fin 3)) =
          negTransport3 hk3 (q.val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val))) ∧
        ((Θ₃ q).2 : EuclideanSpace ℝ (Fin (5-3))) =
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) •
            posTransport3 hk3 (q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val)))) ∧
    -- the SAME chart and the strict radius margin
    (indexThreeChart F p₃ hk3).χ = (F.interior.D p₃.val).χ ∧
    handleRadius (indexThreeChart F p₃ hk3) = handleRadius (F.interior.D p₃.val) ∧
    handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s <
      9/8 * handleRadius (indexThreeChart F p₃ hk3) ∧
    letI := bandLevelChartedSpace R₃ A₀.smooth (c₃ - C₃.scales.cut.δ) hτ
    letI := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
    ∃ (Oτ : Opens (FullLevel U g (c₃ - C₃.scales.cut.δ)))
      (Tτ : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)) ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Oτ)
      (Os : Opens (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
      (Ts : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)) ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os),
      (∀ z : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)), (Tτ z).val.val =
        (F.interior.D p₃.val).χ (attachingModelPoint ActualSmoothMorseNormalProducts.three_le_five
          (Real.sqrt (2*C₃.scales.cut.δ)) z.1.val z.2)) ∧
      (∀ z : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)),
        (Ts z).val = B₃.maps (c₃ - C₃.scales.cut.δ) hτ _ hs (Tτ z).val) ∧
      (∀ (y : Os) (x : Oτ), x.val = (B₃.maps (c₃ - C₃.scales.cut.δ) hτ _ hs).symm y.val → Ts.symm y = Tτ.symm x) ∧
      -- EVERY closed original incoming parameter: the N3 transported representative IS the tube point
      (∀ (w₃ : CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
        (hn : ‖(w₃.2 : EuclideanSpace ℝ (Fin (5-3)))‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
        (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm w₃).val⟩ ∈ C₃.scales.cut.lowerSet),
        (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨w₃.2.val, hn⟩, w₃.1)).val.val ∧
        adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) ⟨.inl p₃, (Θ₃.symm w₃).val⟩ =
          adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching) (L.symm ⟨_, h⟩))

end Poincare4D.ActualMeridianLocalNormalForm

#print Poincare4D.ActualMeridianLocalNormalForm.cutLevelTubeTarget
#print Poincare4D.ActualMeridianLocalNormalForm.cutTubeRawTarget
