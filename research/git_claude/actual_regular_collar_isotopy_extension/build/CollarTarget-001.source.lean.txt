import RadiusTarget

/-!
# CL-ACTUAL-REGULAR-COLLAR-ISOTOPY-EXTENSION (N4d.4c producer): frozen raw targets

The extension of a REAL compactly supported isotopy of a regular middle level to an ambient isotopy of the SAME
original capped `W`, through a genuine smooth product collar. Every original height is preserved: points move WITHIN
each regular level. This is NOT the height-changing `collarHomeo` and NOT a critical-patch suspension.

- `collarExtensionLaws O F s K Ψ s₋ s₊ χ H`, for an actual open product collar `F : Ioo a b × X ≃ₘ O ⊆ W`. It says:
  - `a < s₋ < s < s₊ < b`;
  - `χ` is a C∞ cutoff in `[0, 1]`, vanishing off `(s₋, s₊)` and equal to `1` on an interval about `s`;
  - `H 0 = id`, and `H` and its inverse are jointly C∞;
  - **the exact formula** `H t (F(h, x)) = F(h, Ψ (t χ(h)) x)` and its literal inverse with `(Ψ ·)⁻¹`; on the central
    interval, `H t (F(h, x)) = F(h, Ψ t x)`;
  - ONE compact support `F([s₋, s₊] × K) ⊆ O`, off which `H` and `H⁻¹` are the identity at all times;
  - the collar height is preserved, forward and inverse;
  - every set disjoint from that support is fixed pointwise.
- `collarIsotopyExtensionTarget` (generic). For ANY such collar over ANY models (`T2` total space only, no
  boundarylessness and no global properness of `F`), and ANY compactly supported jointly smooth level isotopy `Ψ`.
- `collarRawTarget` (original data). On the SAME N3/N4a witnesses, with every N4d.1/N4d.4a mark retained:
  - an actual two-sided regular product collar through `s = c₂ + r₂²/2`, PRODUCED from the SAME flow of `B₃`, inside
    the regular band;
  - EACH N4d.4a tube transport, as its OWN construction, extended to `W`. Each extension preserves the original `g`,
    fixes both physical ends, equals the level isotopy on the middle level, and gives the literal `W` equation on ALL
    old closed `Θ₃` (resp. `Θ₂`) parameters, with its converse.

NOT claimed:
- that the two separately supported extensions preserve their joint overlap, or can be composed into a joint
  splicing;
- protection of other original cells, except through an explicit disjointness hypothesis;
- N5 or cancellation.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularCollarIsotopyExtension
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualCommonLevelPair RelativeMarkedTrace ActualTubeCorrection
open FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing ActualIndexThreeIncomingMarking
open ActualTwoCriticalComposition FramedSphereTransport NormalTubeParallelTransversality
open TransverseSphereIntersections ActualMeridianLocalNormalForm ActualMarkedTubeRadiusTransport
open ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The open height interval `Ioo a b`, as an open subset of `ℝ`. -/
def collarInterval (a b : ℝ) : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩

section Generic
variable {E HW W EX HX X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HW]
  [TopologicalSpace W] [ChartedSpace HW W] {I : ModelWithCorners ℝ E HW}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] [TopologicalSpace X] [ChartedSpace HX X]
  {IX : ModelWithCorners ℝ EX HX}

/-- The actual support `F([s₋, s₊] × K)` of the collar extension. -/
def collarSupport {a b : ℝ} (O : Opens W) (F : (collarInterval a b × X) ≃ₘ⟮𝓘(ℝ,ℝ).prod IX, I⟯ O)
    (sMinus sPlus : ℝ) (K : Set X) : Set W :=
  {y | ∃ p : collarInterval a b × X, p.1.val ∈ Icc sMinus sPlus ∧ p.2 ∈ K ∧ (F p).val = y}

/-- **N4d.4c, the collar extension laws.** -/
def collarExtensionLaws {a b : ℝ} (O : Opens W) (F : (collarInterval a b × X) ≃ₘ⟮𝓘(ℝ,ℝ).prod IX, I⟯ O)
    (s : ℝ) (K : Set X) (Ψ : ℝ → (X ≃ₘ⟮IX, IX⟯ X)) (sMinus sPlus : ℝ) (χ : ℝ → ℝ)
    (H : ℝ → (W ≃ₘ⟮I, I⟯ W)) : Prop :=
  -- the heights and the cutoff
  a < sMinus ∧ sMinus < s ∧ s < sPlus ∧ sPlus < b ∧
  ContDiff ℝ ∞ χ ∧ (∀ h : ℝ, 0 ≤ χ h ∧ χ h ≤ 1) ∧ (∀ h : ℝ, h ∉ Ioo sMinus sPlus → χ h = 0) ∧
  (∃ ιm ιp : ℝ, sMinus < ιm ∧ ιm < s ∧ s < ιp ∧ ιp < sPlus ∧ ∀ h ∈ Icc ιm ιp, χ h = 1) ∧
  -- the ambient isotopy of the SAME `W`
  H 0 = Diffeomorph.refl I W ∞ ∧
  ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ (fun z : ℝ × W => H z.1 z.2) ∧
  ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ (fun z : ℝ × W => (H z.1).symm z.2) ∧
  -- the exact collar formula and its literal inverse, at EVERY height of the collar
  (∀ (t : ℝ) (p : collarInterval a b × X), H t (F p).val = (F (p.1, Ψ (t * χ p.1.val) p.2)).val) ∧
  (∀ (t : ℝ) (p : collarInterval a b × X), (H t).symm (F p).val = (F (p.1, (Ψ (t * χ p.1.val)).symm p.2)).val) ∧
  -- where `χ = 1`, the level isotopy itself
  (∀ (t : ℝ) (p : collarInterval a b × X), χ p.1.val = 1 → H t (F p).val = (F (p.1, Ψ t p.2)).val) ∧
  -- ONE compact support `F([s₋, s₊] × K) ⊆ O`
  IsCompact (collarSupport O F sMinus sPlus K) ∧ collarSupport O F sMinus sPlus K ⊆ (O : Set W) ∧
  (∀ (t : ℝ) (y : W), y ∉ collarSupport O F sMinus sPlus K → H t y = y ∧ (H t).symm y = y) ∧
  -- the collar height is preserved, forward and inverse
  (∀ (t : ℝ) (y : W) (hy : y ∈ O), ∃ hy' : H t y ∈ O, (F.symm ⟨H t y, hy'⟩).1 = (F.symm ⟨y, hy⟩).1) ∧
  (∀ (t : ℝ) (y : W) (hy : y ∈ O), ∃ hy' : (H t).symm y ∈ O,
    (F.symm ⟨(H t).symm y, hy'⟩).1 = (F.symm ⟨y, hy⟩).1) ∧
  -- every set disjoint from the support is fixed pointwise
  (∀ Z : Set W, Disjoint Z (collarSupport O F sMinus sPlus K) → ∀ (t : ℝ), ∀ y ∈ Z, H t y = y ∧ (H t).symm y = y)
end Generic

/-- **N4d.4c (generic).** The actual regular-collar extension of a compactly supported level isotopy. -/
def collarIsotopyExtensionTarget : Prop :=
  ∀ {E HW W EX HX X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HW]
    [TopologicalSpace W] [ChartedSpace HW W] [T2Space W] {I : ModelWithCorners ℝ E HW}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] [TopologicalSpace X] [ChartedSpace HX X]
    {IX : ModelWithCorners ℝ EX HX} {a b : ℝ} (O : Opens W)
    (F : (collarInterval a b × X) ≃ₘ⟮𝓘(ℝ,ℝ).prod IX, I⟯ O) (s : ℝ), s ∈ Ioo a b →
    ∀ (K : Set X), IsCompact K → ∀ (Ψ : ℝ → (X ≃ₘ⟮IX, IX⟯ X)), Ψ 0 = Diffeomorph.refl IX X ∞ →
    ContMDiff (𝓘(ℝ,ℝ).prod IX) IX ∞ (fun z : ℝ × X => Ψ z.1 z.2) →
    ContMDiff (𝓘(ℝ,ℝ).prod IX) IX ∞ (fun z : ℝ × X => (Ψ z.1).symm z.2) →
    (∀ (t : ℝ) (x : X), x ∉ K → Ψ t x = x ∧ (Ψ t).symm x = x) →
    ∃ (sMinus sPlus : ℝ) (χ : ℝ → ℝ) (H : ℝ → (W ≃ₘ⟮I, I⟯ W)), collarExtensionLaws O F s K Ψ sMinus sPlus χ H

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **N4d.4c raw consumer** on the SAME original N3/N4a witnesses. -/
def collarRawTarget : Prop :=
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
    (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2)))
    (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
    (hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo₃ hi₃),
    letI := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
    letI : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) :=
      ActualRegularMiddleLevelSmooth.actualFullLevel_isManifold U g A₀.smooth _
        (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
    ∃ (Os : Opens (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
      (Ts : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)) ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os),
      -- RETAINED from N4d.1: the SAME N4a tube through the SAME `B₃`, and the strict radius margins
      (∀ z : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)), (Ts z).val.val =
        B₃.dynamics.flow ((F.interior.D p₃.val).χ (attachingModelPoint ActualSmoothMorseNormalProducts.three_le_five
          (Real.sqrt (2*C₃.scales.cut.δ)) z.1.val z.2))
          (c₃ - C₃.scales.cut.δ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))) ∧
      0 < handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s ∧
      handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s <
        9/8 * handleRadius (indexThreeChart F p₃ hk3) ∧
      0 < Real.sqrt (3*C₂.scales.b/4) ∧ Real.sqrt (3*C₂.scales.b/4) < handleRadius (indexTwoChart F p₂ hk2) ∧
      -- RETAINED: the FULL N3 incoming marking at every closed original `(m, z)`
      (∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)),
        C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet) ∧
      (∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
        (hzr : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
        (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
        (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨z, hzr⟩, m)).val.val) ∧
      -- RETAINED: the N1 outgoing marking of the SAME belt tube `T₂`
      (∀ (n : E2) (y : CellBoundary 3)
        (hκ : n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
        (hn : ‖n‖ < handleRadius (indexTwoChart F p₂ hk2)),
        (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨n, hκ⟩, y)).val⟩)).val =
          (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
            (⟨n, hn⟩, y)).val.val) ∧
      -- both tube regions are physically interior: they avoid both ends
      (∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), y ∈ Os →
        y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P))) ∧
      (∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
        y ∈ beltTubeOpen U g (indexTwoChart F p₂ hk2) →
        y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P))) ∧
      -- the two-sided regular product collar through the middle level, PRODUCED from the SAME flow of `B₃`
      ∃ (α β : ℝ) (Ocol : Opens (CappedCylinder (U:Set P)))
        (Fc : (collarInterval α β × FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) ≃ₘ⟮𝓘(ℝ,ℝ).prod (𝓡∂ 4), nativeModel⟯ Ocol),
        lo₃ < α ∧ α < (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ∧ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) < β ∧ β < hi₃ ∧
        (∀ y : CappedCylinder (U:Set P), y ∈ Ocol ↔ g y ∈ Ioo α β) ∧
        (∀ p : collarInterval α β × FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
          (Fc p).val = B₃.dynamics.flow p.2.val ((c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) - p.1.val) ∧ g (Fc p).val = p.1.val) ∧
        (∀ (y : CappedCylinder (U:Set P)) (hy : y ∈ Ocol), (Fc.symm ⟨y, hy⟩).1.val = g y ∧
          (Fc.symm ⟨y, hy⟩).2.val = B₃.dynamics.flow y (g y - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))) ∧
        -- (A) the ATTACHING-tube transport of N4d.4a, extended to the SAME `W`
        (∀ e : ℝ, 0 < e → e < (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) →
          ∃ (Rr : ℝ) (Φ : ℝ → (E2 ≃ₘ⟮𝓘(ℝ,E2), 𝓘(ℝ,E2)⟯ E2))
            (Ψ₃ : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))) (K₃ : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
            (sMinus sPlus : ℝ) (χ : ℝ → ℝ) (Hc : ℝ → (CappedCylinder (U:Set P) ≃ₘ⟮nativeModel, nativeModel⟯ CappedCylinder (U:Set P))),
            radialTransportLaws e (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) (9/8 * handleRadius (indexThreeChart F p₃ hk3)) Rr Φ ∧ nativeTransportLaws Os Ts e (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) Rr Φ Ψ₃ K₃ ∧
            collarExtensionLaws Ocol Fc (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) K₃ Ψ₃ sMinus sPlus χ Hc ∧
            -- the ORIGINAL `g` is preserved globally, and both physical ends are fixed
            (∀ (t : ℝ) (y : CappedCylinder (U:Set P)), g (Hc t y) = g y) ∧
            (∀ (t : ℝ) (y : CappedCylinder (U:Set P)), (y ∈ range (bottom (U:Set P)) ∨ y ∈ range (top (U:Set P))) →
              Hc t y = y ∧ (Hc t).symm y = y) ∧
            (∀ y ∈ collarSupport Ocol Fc sMinus sPlus K₃, y ∉ range (bottom (U:Set P)) ∧ y ∉ range (top (U:Set P))) ∧
            -- on the middle level itself, `Hc 1` IS the level isotopy `Ψ₃ 1`
            (∀ x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), Hc 1 x.val = (Ψ₃ 1 x).val ∧ (Hc 1).symm x.val = ((Ψ₃ 1).symm x).val) ∧
            -- the literal `W` equation on EVERY old closed `Θ₃` parameter
            (∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3))) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
              (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
              ∃ h' : ‖(e / (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)) • z‖ < (9/8 * handleRadius (indexThreeChart F p₃ hk3)),
                Hc 1 (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨(e / (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)) • z, h'⟩, m)).val.val) ∧
            -- and back: every point of the new closed `e`-tube comes from an old `Θ₃` point
            (∀ (m : CellBoundary 3) (w : E2) (hwr : ‖w‖ < (9/8 * handleRadius (indexThreeChart F p₃ hk3))), ‖w‖ ≤ e →
              ∃ (hz : ((handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) / e) • w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3))) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨((handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) / e) • w, hz⟩)).val⟩ ∈
                  C₃.scales.cut.lowerSet),
                (Hc 1).symm (Ts (⟨w, hwr⟩, m)).val.val = (H₂ (L.symm ⟨_, h⟩)).val)) ∧
        -- (B) the BELT-tube transport of N4d.4a, extended to the SAME `W` (a SEPARATE construction)
        (∀ e : ℝ, 0 < e → e < (Real.sqrt (3*C₂.scales.b/4)) →
          ∃ (Rr : ℝ) (Φ : ℝ → (E2 ≃ₘ⟮𝓘(ℝ,E2), 𝓘(ℝ,E2)⟯ E2))
            (Ψ₂ : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))) (K₂ : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
            (sMinus sPlus : ℝ) (χ : ℝ → ℝ) (Hc : ℝ → (CappedCylinder (U:Set P) ≃ₘ⟮nativeModel, nativeModel⟯ CappedCylinder (U:Set P))),
            radialTransportLaws e (Real.sqrt (3*C₂.scales.b/4)) (handleRadius (indexTwoChart F p₂ hk2)) Rr Φ ∧
            nativeTransportLaws (beltTubeOpen U g (indexTwoChart F p₂ hk2))
              (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
              e (Real.sqrt (3*C₂.scales.b/4)) Rr Φ Ψ₂ K₂ ∧
            collarExtensionLaws Ocol Fc (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) K₂ Ψ₂ sMinus sPlus χ Hc ∧
            (∀ (t : ℝ) (y : CappedCylinder (U:Set P)), g (Hc t y) = g y) ∧
            (∀ (t : ℝ) (y : CappedCylinder (U:Set P)), (y ∈ range (bottom (U:Set P)) ∨ y ∈ range (top (U:Set P))) →
              Hc t y = y ∧ (Hc t).symm y = y) ∧
            (∀ y ∈ collarSupport Ocol Fc sMinus sPlus K₂, y ∉ range (bottom (U:Set P)) ∧ y ∉ range (top (U:Set P))) ∧
            (∀ x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), Hc 1 x.val = (Ψ₂ 1 x).val ∧ (Hc 1).symm x.val = ((Ψ₂ 1).symm x).val) ∧
            -- the literal `W` equation on EVERY old closed `Θ₂` parameter
            (∀ (n : E2) (y : CellBoundary 3)
              (hκ : n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4))),
              ∃ h' : ‖(e / (Real.sqrt (3*C₂.scales.b/4))) • n‖ < (handleRadius (indexTwoChart F p₂ hk2)),
                Hc 1 (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨n, hκ⟩, y)).val⟩)).val =
                  ((actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
                    (⟨(e / (Real.sqrt (3*C₂.scales.b/4))) • n, h'⟩, y)).val.val) ∧
            (∀ (w : E2) (y : CellBoundary 3) (hwr : ‖w‖ < (handleRadius (indexTwoChart F p₂ hk2))), ‖w‖ ≤ e →
              ∃ hκ : ((Real.sqrt (3*C₂.scales.b/4)) / e) • w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)),
                (Hc 1).symm ((actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
                  (⟨w, hwr⟩, y)).val.val =
                  (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨((Real.sqrt (3*C₂.scales.b/4)) / e) • w, hκ⟩, y)).val⟩)).val))

end Poincare4D.ActualRegularCollarIsotopyExtension

#print Poincare4D.ActualRegularCollarIsotopyExtension.collarExtensionLaws
#print Poincare4D.ActualRegularCollarIsotopyExtension.collarIsotopyExtensionTarget
#print Poincare4D.ActualRegularCollarIsotopyExtension.collarRawTarget
