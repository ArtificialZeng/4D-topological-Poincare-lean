import TubeCorrectionTarget
import CommonCrossingProducer

/-!
# CL-ACTUAL-POINTWISE-MARKED-CROSSING: frozen raw targets

The actual index-two interior point `p` (`k(p) = 2`, `D₂ = indexTwoChart F p hk2`). The constants are those of the
actual construction, not guesses:
- the rounding has `ε = (A.qI p).ε = b/4` and `r² = (A.qI p).r² = b/4`;
- the negative radius is `κ = √(2ε + r²) = √(3b/4) < r(D₂)`;
- the outgoing radial point at level `c + ε = c + b/4` has positive radius `√(κ²‖x‖² + 2ε) = √(3b/4 · ‖x‖² + b/2)`.

* **CP1** `pointwiseParameterTarget`. The UNCHANGED retained statement `ActualTubeStatement` of `c6fe32ba7` (original
  data in, the actual crossing `S, E, e, a`, the band `B`, `ψ` and `H` out, with every old law), with the new
  conclusion `ParameterIntertwining`: an actual parameter HOMEOMORPHISM `Θ` from the FULL cut free face onto
  `closedBall 0 κ × S²` (index-two coordinates), with exact forward and inverse equations, intertwining `H` pointwise
  with the literal belt-tube map, together with the unconditional correction.
* **CP2** `pointwiseMarkedCrossingTarget`. For EVERY `η > 0`, ONE actual `CommonCrossing F c η` whose `homeo` IS the
  composite `E ∘ P ∘ cut` of ONE actual suspension `S` (no arbitrary old crossing), with
  - the exact pointwise free-face law BEFORE absorption, in the original and in the index-two chart;
  - ONE band transport `B`, `ψ` and `H = ψ ∘ homeo` with the exact law AFTER absorption, `H(q) = beltTubeMap D₂ (κx, y)`;
  - `ρ ≤ η`, `ρ ≤ r(D₂)²`, the deep cut, both physical ends, the source and target levels, CP1 and the correction.

No crossing, homeomorphism, trace, marking, isotopy, correction, flow or radial law is an input.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualPointwiseMarkedCrossing
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualSmoothMorseNormalProducts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary FramedSphereTransport ActualCommonLevelPair RelativeMarkedTrace
open SingleCrossingThickOverlap ActualTubeCorrection FiniteCommonCriticalAttachments

/-- The canonical index transport of the negative coordinate along `k = 2`: reindexing by `finCongr`. -/
def negTransport {k : ℕ} (hk2 : k = 2) : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hk2)

/-- The canonical index transport of the positive coordinate along `k = 2`: reindexing by `finCongr`. -/
def posTransport {k : ℕ} (hk2 : k = 2) : EuclideanSpace ℝ (Fin (5-k)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (5-2)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (congrArg (5 - ·) hk2))

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **CP1 conclusion.** An actual parameter homeomorphism `Θ` of the FULL cut free face of `p` onto
`closedBall 0 κ × S²` in index-two coordinates.
- Forward: `Θ (x, y) = (κ • T₂ x, T₃ y)`.
- Inverse: `Θ⁻¹ (n, y) = (κ⁻¹ • T₂⁻¹ n, T₃⁻¹ y)`.
- Intertwining: for every belt-tube parameter `w` with the coordinates of `Θ q`, `H (cellCopy q) = beltTubeMap D₂ w`. -/
def ParameterIntertwining (F : JointFamily U g f₀ f₁ u v N) {c ρ s : ℝ} (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hk2 : F.interior.k p.val = 2) (κ : ℝ)
    (H : A.cut.adjunction ≃ₜ ({x | g x ≤ s} : Set (CappedCylinder (U:Set P)))) : Prop :=
  ∃ Θ : cutFreeFace F c p ≃ₜ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) κ × CellBoundary (5-2)),
    (∀ q : cutFreeFace F c p,
      ((Θ q).1 : EuclideanSpace ℝ (Fin 2)) =
          κ • negTransport hk2 (q.val.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))) ∧
        ((Θ q).2 : EuclideanSpace ℝ (Fin (5-2))) =
          posTransport hk2 (q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))) ∧
    (∀ w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) κ × CellBoundary (5-2),
      ((Θ.symm w).val.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))) =
          κ⁻¹ • (negTransport hk2).symm (w.1 : EuclideanSpace ℝ (Fin 2)) ∧
        ((Θ.symm w).val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))) =
          (posTransport hk2).symm (w.2 : EuclideanSpace ℝ (Fin (5-2)))) ∧
    (∀ (q : cutFreeFace F c p) (w : BeltTubeDomain (indexTwoChart F p hk2)),
      (w.1 : EuclideanSpace ℝ (Fin 2)) = ((Θ q).1 : EuclideanSpace ℝ (Fin 2)) → w.2 = (Θ q).2 →
        (H (A.cut.cellCopy ⟨.inl p, q.val⟩)).val = (beltTubeMap (indexTwoChart F p hk2) w).val)

/-- **CP1.** The retained original-data statement with the parameter homeomorphism and pointwise intertwining at the
actual radius `κ = √(3b/4)`, together with the unconditional correction. -/
def pointwiseParameterTarget : Prop :=
  ActualTubeStatement (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N)
    (fun F c ρ A _ _ _ _ B D₂ ε H p => UnconditionalCorrection F c ρ A B D₂ ε H p ∧
      ∀ hk2 : F.interior.k p.val = 2, ParameterIntertwining F A p hk2 (Real.sqrt (3*A.b/4)) H)

/-- **CP2.** ONE actual `CommonCrossing` built from ONE actual suspension, with the exact pointwise free-face laws
before and after ONE band transport. -/
def pointwiseMarkedCrossingTarget : Prop :=
  ∀ (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (_ : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (_ : c ∈ allCriticalValues F) {c₃ : ℝ} (_ : AdjacentGap U g f₀ f₁ c c₃)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hk2 : F.interior.k p.val = 2)
    (_ : c+(handleRadius (indexTwoChart F p hk2))^2/2 < c₃) (η : ℝ) (_ : 0 < η),
  ∃ (C : CommonCrossing F c η) (S : GeneralComparisonSuspension U (normalizedFamily C.scales) (C.scales.b/200)),
    -- the SAME crossing: `homeo` is the literal composite `E ∘ P ∘ cut` of the endpoint `E` of `S`
    (∀ z, (C.homeo z).val = S.endpointHomeomorph
      (controlledAllStrataPastingHomeomorph C.scales (C.scales.cut.unionHomeomorph A₀.smooth.continuous z)).val) ∧
    (∀ x, g x ≤ c - C.scales.b → x ∉ S.active) ∧
    (∀ x, g x ≤ c - C.scales.b → S.endpointHomeomorph x = x ∧ S.endpointHomeomorph.symm x = x) ∧
    -- η control and the exact constants
    C.ρ ≤ η ∧ C.scales.b ≤ η ∧ C.ρ ≤ (handleRadius (indexTwoChart F p hk2))^2 ∧
    (C.scales.qI p).ε = C.scales.b/4 ∧ (C.scales.qI p).r^2 = C.scales.b/4 ∧
    Real.sqrt (2*(C.scales.qI p).ε+(C.scales.qI p).r^2) = Real.sqrt (3*C.scales.b/4) ∧
    0 < Real.sqrt (3*C.scales.b/4) ∧ Real.sqrt (3*C.scales.b/4) < handleRadius (indexTwoChart F p hk2) ∧
    -- the SAME chart
    (∀ m, (C.scales.DI p).χ m = (indexTwoChart F p hk2).χ m) ∧
    -- BEFORE absorption: the exact pointwise free-face law, original chart and index-two chart, and its level
    (∀ q ∈ cutFreeFace F c p, (C.homeo (C.scales.cut.cellCopy ⟨.inl p, q⟩)).val =
      (C.scales.DI p).χ (recombine (F.interior.hk p.val)
        (Real.sqrt (3*C.scales.b/4) • (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))))
        (Real.sqrt (3*C.scales.b/4*‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖^2 + C.scales.b/2) •
          (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))))) ∧
    (∀ q ∈ cutFreeFace F c p, (C.homeo (C.scales.cut.cellCopy ⟨.inl p, q⟩)).val =
      (indexTwoChart F p hk2).χ (recombine two_le_five
        (Real.sqrt (3*C.scales.b/4) • negTransport hk2 (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))))
        (Real.sqrt (3*C.scales.b/4*‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖^2 + C.scales.b/2) •
          posTransport hk2 (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))))) ∧
    (∀ q ∈ cutFreeFace F c p, g (C.homeo (C.scales.cut.cellCopy ⟨.inl p, q⟩)).val = c + C.scales.b/4) ∧
    -- ONE band transport `B` of the SAME `g`, its collar `ψ`, and `H = ψ ∘ homeo`
    ∃ (hℓs : c + C.scales.b/4 < c+(handleRadius (indexTwoChart F p hk2))^2/2) (lo hi : ℝ)
      (R : RegularBand U g lo hi) (B : SmoothTransportFamily U g A₀.smooth lo hi R) (ε : ℝ)
      (hs : c+(handleRadius (indexTwoChart F p hk2))^2/2 ∈ Icc lo hi) (hℓ : c + C.scales.b/4 ∈ Icc lo hi)
      (hhi : hi ∈ Icc lo hi) (hε : 0 < ε) (hlo : lo < c + C.scales.b/4 - ε)
      (hshi : c+(handleRadius (indexTwoChart F p hk2))^2/2 < hi),
      Icc lo hi ⊆ Ioo c c₃ ∧ c - C.scales.b < c + C.scales.b/4 - ε ∧
      HasBandBeltFramedTransport B (indexTwoChart F p hk2) hs hi hhi ∧
      OpenFaceCollar (indexTwoChart F p hk2) B ⟨hlo.trans ((sub_lt_self _ hε).trans hℓs), hshi⟩ ∧
      ∃ (ψ : ({x | g x ≤ c + C.scales.b/4} : Set (CappedCylinder (U:Set P))) ≃ₜ
          ({x | g x ≤ c+(handleRadius (indexTwoChart F p hk2))^2/2} : Set (CappedCylinder (U:Set P))))
        (H : C.scales.cut.adjunction ≃ₜ
          ({x | g x ≤ c+(handleRadius (indexTwoChart F p hk2))^2/2} : Set (CappedCylinder (U:Set P)))),
        CollarLaws (indexTwoChart F p hk2) B (c + C.scales.b/4) ε hs hℓ ψ ∧
        (∀ z, (H z).val = (ψ (C.homeo z)).val) ∧
        (∀ x : C.scales.cut.lowerSet, g x.val ≤ c - C.scales.b → (H (C.scales.cut.lowerCopy x)).val = x.val) ∧
        (∀ z, ((H z).val ∈ range (bottom (U:Set P)) ↔ (C.homeo z).val ∈ range (bottom (U:Set P))) ∧
          ((H z).val ∈ range (top (U:Set P)) ↔ (C.homeo z).val ∈ range (top (U:Set P)))) ∧
        -- AFTER absorption: ONE `B` flow of the unabsorbed point, on the target level, equal to the belt tube point
        (∀ q ∈ cutFreeFace F c p, (H (C.scales.cut.cellCopy ⟨.inl p, q⟩)).val =
          B.dynamics.flow (C.homeo (C.scales.cut.cellCopy ⟨.inl p, q⟩)).val
            (c + C.scales.b/4 - (c+(handleRadius (indexTwoChart F p hk2))^2/2))) ∧
        (∀ q ∈ cutFreeFace F c p,
          g (H (C.scales.cut.cellCopy ⟨.inl p, q⟩)).val = c+(handleRadius (indexTwoChart F p hk2))^2/2) ∧
        (∀ q ∈ cutFreeFace F c p, ∀ w : BeltTubeDomain (indexTwoChart F p hk2),
          (w.1 : EuclideanSpace ℝ (Fin 2)) =
              Real.sqrt (3*C.scales.b/4) • negTransport hk2 (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))) →
            (w.2 : EuclideanSpace ℝ (Fin (5-2))) =
              posTransport hk2 (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val))) →
            (H (C.scales.cut.cellCopy ⟨.inl p, q⟩)).val = (beltTubeMap (indexTwoChart F p hk2) w).val) ∧
        freeFaceLevelImage C.scales H p = domeSubtube (indexTwoChart F p hk2) (Real.sqrt (3*C.scales.b/4)) ∧
        -- CP1 for the SAME `H`, and the unconditional correction of the SAME data
        ParameterIntertwining F C.scales p hk2 (Real.sqrt (3*C.scales.b/4)) H ∧
        UnconditionalCorrection F c C.ρ C.scales B (indexTwoChart F p hk2) ε H p

end Poincare4D.ActualPointwiseMarkedCrossing

#print Poincare4D.ActualPointwiseMarkedCrossing.ParameterIntertwining
#print Poincare4D.ActualPointwiseMarkedCrossing.pointwiseParameterTarget
#print Poincare4D.ActualPointwiseMarkedCrossing.pointwiseMarkedCrossingTarget
